import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371900838335818137628) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 1130534361507938372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024085) (lf 107758045659192) (lf 1024085) (lf 1024085)) (lf 3162439)) (node (node (lf 1138699) (lf 8265096207105371308084) (lf 1138699) (lf 1138699)) (node (lf 16980091053) (lf 7674728314962298044424) (lf 16980091053) (lf 16980091053)) (lf 16040911015) (lf 774708756574732316)) (node (node (lf 10671546503) (lf 738675560435449868) (lf 10671546503) (lf 10671546503)) (node (lf 48933703852103) (lf 6125057704176870785044) (lf 48933703852103) (lf 48933703852103)) (lf 16577880243) (lf 1144052854756982908)) (node (node (lf 319497) (lf 137999715598372) (lf 319497) (lf 319497)) (node (lf 15101206733) (lf 747687704002871332) (lf 15101206733) (lf 15101206733)) (lf 17249067261) (lf 1008922874427998292))) (node (node (node (lf 7158066364012550996100) (lf 8265060166213724373022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93694038668630720082395158) (lf 138002668650576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876647) (lf 127550328864824) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 9371954901322555981888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226783) (lf 140746615881736) (lf 12819226783) (lf 12819226783)) (lf 15906726059) (lf 1134996726899245086)) (node (node (lf 1302559) (lf 1071941932861472780) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 1062930883168108564) (lf 114912455614661) (lf 114912455614661)) (lf 9298262528114529304756) (lf 963857191340261406)) (node (node (lf 11745468587) (lf 91269867438118) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 7674728330355460833316) (lf 64327135043605) (lf 64327135043605)) (lf 3219847) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 7896107278036934131756) (lf 11074183301) (lf 11074183301)) (node (lf 1548467) (lf 1130538761970434152) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 8707800059272789360708) (lf 1876069) (lf 1876069)) (lf 3195253)) (node (node (lf 96217938911367) (lf 9298167937122211463254) (lf 96217938911367) (lf 96217938911367)) (node (lf 97926090784102505085681668) (lf 1062926485121597452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 918829992434565166)) (node (node (lf 1008911880251736208) (lf 1130531059349127182) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15772246155) (lf 738672806019235862) (lf 15772246155) (lf 15772246155)) (lf 17249001717) (lf 918829991159496750)) (node (node (lf 1062944631225090188) (lf 1130537658029604902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068487) (lf 1107975676206186532) (lf 135804653068487) (lf 135804653068487)) (lf 3195157) (lf 7822203199355556839452))) (node (node (node (lf 11208351879) (lf 918829986730311726) (lf 11208351879) (lf 11208351879)) (node (lf 4362575925) (lf 6125057697579801018376) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 1044943972181147718) (lf 15369543845) (lf 15369543845)) (lf 107213927612460)) (node (node (lf 46732801187861) (lf 936833943771676680) (lf 46732801187861) (lf 46732801187861)) (node (lf 98530627489893313900199942) (lf 8560027918612425900046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248936169) (lf 109956397858883)) (node (node (lf 8412526040113556504708) (lf 1062934734143586324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 1098960780235571222) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104664527037) (lf 1135007171320184886)) (node (node (lf 1071961176664227982) (lf 138004682096696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054346960968) (lf 8560172046994641551398) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3391797) (lf 7822284264148849655836)))) (node (node (node (node (lf 155655) (lf 9371954881531346681884) (lf 155655) (lf 155655)) (node (lf 134702322458773) (lf 936857584546742342) (lf 134702322458773) (lf 134702322458773)) (node (lf 1024029) (lf 1107993268392067128) (lf 1024029) (lf 1024029)) (lf 3293511)) (node (node (lf 7453250302387237781643) (lf 900819986267308086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8523358271) (lf 1153029265873731592) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 918820090991370268)) (node (node (lf 118209782145171) (lf 85221546852364) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166964745) (lf 7674584206371291693076) (lf 48933166964745) (lf 48933166964745)) (lf 16980549875) (lf 819740903752515612)) (node (node (lf 7046750217) (lf 936838892849070116) (lf 7046750217) (lf 7046750217)) (node (lf 14027399313) (lf 9076545771971115532324) (lf 14027399313) (lf 14027399313)) (lf 141304358772929) (lf 1144031962760986710))) (node (node (node (lf 1409392645) (lf 783720898397323308) (lf 1409392645) (lf 1409392645)) (node (lf 855784546461073558) (lf 1071971070926241872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892581) (lf 17180590136) (lf 1892581) (lf 1892581)) (lf 3162467)) (node (node (lf 7527046286980775231620) (lf 963880277192065096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1441187619047702584) (lf 1153051256106614792) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1941613) (lf 819749701120606252)) (node (node (lf 10671546511) (lf 1130485979371716622) (lf 10671546511) (lf 10671546511)) (node (lf 128106595147913) (lf 8560172037099036901396) (lf 128106595147913) (lf 128106595147913)) (lf 16577880279) (lf 864785696119324716)) (node (node (lf 15772016811) (lf 891803996086911014) (lf 15772016811) (lf 15772016811)) (node (lf 134154714497220) (lf 7674737337554715590692) (lf 134154714497220) (lf 134154714497220)) (lf 3326211) (lf 774704903049543708))) (node (node (node (lf 4764803079) (lf 9371864818334892130348) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 1099008061853302892) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 1062957271447437380) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 79724190736521) (lf 698139315229851656) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111747322053) (lf 7674737324360576057356) (lf 117111747322053) (lf 117111747322053)) (lf 1957999) (lf 1135002774548742190)) (node (node (lf 1368227) (lf 1130534357884059662) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 738672808166719510) (lf 44535388872717) (lf 44535388872717)) (lf 140753999134952) (lf 1135002773273673774)) (node (node (lf 1433647) (lf 138001863180344) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 9003056033251550101540) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277079) (lf 9371729701549977747484))) (node (node (node (lf 13356032135) (lf 963865983540903982) (lf 13356032135) (lf 13356032135)) (node (lf 4094074925) (lf 747672308692598792) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 9076861042636729712710) (lf 7047274567) (lf 7047274567)) (lf 105564056191040)) (node (node (lf 12147990677) (lf 1044920334828765192) (lf 12147990677) (lf 12147990677)) (node (lf 127008023060679) (lf 882783596854050830) (lf 127008023060679) (lf 127008023060679)) (lf 15906709713) (lf 963880284506996808)) (node (node (lf 100617059360903) (lf 747682760361295894) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806735) (lf 1153029266813255702) (lf 61028331806735) (lf 61028331806735)) (lf 1153060609606910140) (lf 1135012668878323776)) (node (node (lf 532527) (lf 17181925432) (lf 532527) (lf 532527)) (node (lf 1826971) (lf 8560226090190170095654) (lf 1826971) (lf 1826971)) (lf 3506491) (lf 8265042150715703230492)))) (node (node (node (node (lf 1204357) (lf 7895981169550786134046) (lf 1204357) (lf 1204357)) (node (lf 1098977826827436180) (lf 1044943975603830854) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114587295) (lf 1044943972181000248) (lf 17114587295) (lf 17114587295)) (lf 3211601)) (node (node (lf 95117487743115) (lf 9298167919530025418806) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243487) (lf 8707754990291166740488) (lf 4228243487) (lf 4228243487)) (lf 15638257865) (lf 1008913529384468508)) (node (node (lf 1237129) (lf 891797947766325260) (lf 1237129) (lf 1237129)) (node (lf 44535120437257) (lf 7231871355800711905300) (lf 44535120437257) (lf 44535120437257)) (lf 16980549861) (lf 85771571281948)) (node (node (lf 3825508361) (lf 1130531060825522212) (lf 3825508361) (lf 3825508361)) (node (lf 16309199059) (lf 936838887815708708) (lf 16309199059) (lf 16309199059)) (lf 17249050849) (lf 6346391615862070296604))) (node (node (node (lf 4630814725) (lf 7379508371979579588652) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220062870) (lf 138004279394392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876131) (lf 7674737355146901635140) (lf 1876131) (lf 1876131)) (lf 3178861)) (node (node (lf 43432789794827) (lf 1008918473160114252) (lf 43432789794827) (lf 43432789794827)) (node (lf 581699) (lf 7231862344203410636812) (lf 581699) (lf 581699)) (lf 15906726093) (lf 918841537910636588)) (node (node (lf 1581215) (lf 85221681070094) (lf 1581215) (lf 1581215)) (node (lf 128107132035209) (lf 8560226080294565445652) (lf 128107132035209) (lf 128107132035209)) (lf 17114783927) (lf 954857688666898476)) (node (node (lf 3020201997) (lf 91269867700262) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 9002902910864219226148) (lf 1761367) (lf 1761367)) (lf 3178761) (lf 9297933718055750565916))) (node (node (node (lf 2617434119) (lf 8264952088618760306734) (lf 2617434119) (lf 2617434119)) (node (lf 1466539) (lf 140754334613612) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 8707908145663846449220) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 9731940489) (lf 747682759421771784) (lf 9731940489) (lf 9731940489)) (node (lf 125908377247941) (lf 6051198666989325418510) (lf 125908377247941) (lf 125908377247941)) (lf 16040943791) (lf 900825489529700416)) (node (node (lf 3557138469) (lf 747682760227078164) (lf 3557138469) (lf 3557138469)) (node (lf 130305886871749) (lf 747680005273993238) (lf 130305886871749) (lf 130305886871749)) (lf 17181884648) (lf 954862086713409588)) (node (node (lf 7449468943) (lf 138002668585016) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 891803990382542886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408159) (lf 8264952078723155656732))) (node (node (node (lf 9731907719) (lf 7896026217641687826484) (lf 9731907719) (lf 9731907719)) (node (lf 12953559221) (lf 8707610875103090622472) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 140751447720016) (lf 7986798663) (lf 7986798663)) (lf 13087408206)) (node (node (lf 117110136348821) (lf 1071941932593037320) (lf 117110136348821) (lf 117110136348821)) (node (lf 1035937878814244998) (lf 882783598196326414) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140753462198504) (lf 954875284275494988)) (node (node (lf 1035923583015338118) (lf 1130511268676403222) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 1107967979624792086) (lf 1712209) (lf 1712209)) (lf 1720444884563640382) (lf 1135017066924834888)) (node (node (lf 12148170899) (lf 1130517868833275972) (lf 12148170899) (lf 12148170899)) (node (lf 2056395) (lf 1071947978161979430) (lf 2056395) (lf 2056395)) (lf 3408193) (lf 8265060165114212745244)))) (node (node (node (node (lf 1204359) (lf 9297942726354516951070) (lf 1204359) (lf 1204359)) (node (lf 31339772698647) (lf 1130534361642156102) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321425) (lf 114355115524152) (lf 15101321425) (lf 15101321425)) (lf 3211609)) (node (node (lf 95118293082253) (lf 1008911876090347584) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953575599) (lf 8707800026287440527368) (lf 12953575599) (lf 12953575599)) (lf 1908937) (lf 1144003926019784732)) (node (node (lf 1302683) (lf 1044920335097200652) (lf 1302683) (lf 1302683)) (node (lf 57730333810761) (lf 891794094777892884) (lf 57730333810761) (lf 57730333810761)) (lf 16443547829) (lf 1134992877669023772)) (node (node (lf 860217) (lf 1130537657895387172) (lf 860217) (lf 860217)) (node (lf 1744981) (lf 1098968476816965668) (lf 1744981) (lf 1744981)) (lf 2105537) (lf 7526983236581629083676))) (node (node (node (lf 13221568645) (lf 9297969755648862617644) (lf 13221568645) (lf 13221568645)) (node (lf 4362543159) (lf 1130533264412213352) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 8781541999571487998020) (lf 1892515) (lf 1892515)) (lf 3244399)) (node (node (lf 9961593105864873598982) (lf 9371954907919625748556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1728707) (lf 8560027917512914272268) (lf 1728707) (lf 1728707)) (lf 15906676941) (lf 1008913530458210348)) (node (node (lf 1843357) (lf 891797947900542990) (lf 1843357) (lf 1843357)) (node (lf 1044949476249747592) (lf 9003056024455457079316) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140204310421687) (lf 810743600102408238)) (node (node (lf 130303739076749) (lf 1062940781927301158) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1044925280483475492) (lf 65426780905495) (lf 65426780905495)) (lf 3162383) (lf 7084333436405832597532))) (node (node (node (lf 10134560903) (lf 9298023799943902789678) (lf 10134560903) (lf 10134560903)) (node (lf 2056363) (lf 7231754255613330292744) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 936857580050448454) (lf 15906676933) (lf 15906676933)) (lf 89620667826204)) (node (node (lf 936828446616682632) (lf 882790748243132424) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8412670170696942895236) (lf 7231862345302922264590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1144045712696983726) (lf 1144019869408149568)) (node (node (lf 810742502000967812) (lf 891797948303196180) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886822541) (lf 882787994900561942) (lf 130305886822541) (lf 130305886822541)) (lf 2056435) (lf 900819990696493110)) (node (node (lf 855780147877691534) (lf 138004279394360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12691792317210438565960) (lf 1062940778772758566) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3309861) (lf 9297978754052024352796))) (node (node (node (lf 110510650499205) (lf 9298023803242437673012) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685058221) (lf 1044909887320424456) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 1108015258624950360) (lf 15638257863) (lf 15638257863)) (lf 138549405024380)) (node (node (lf 10256632915856606773254) (lf 698136016963354636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120453701) (lf 9076861011850404134926) (lf 44535120453701) (lf 44535120453701)) (lf 140753327947984) (lf 963886881576763476)) (node (node (lf 3825524773) (lf 1130531059885998102) (lf 3825524773) (lf 3825524773)) (node (lf 1513254010252525640) (lf 747687701855387684) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 9445881521099733975230) (lf 1008918476381487180)) (node (node (lf 1482805) (lf 1130531062973005892) (lf 1482805) (lf 1482805)) (node (lf 794701) (lf 1153049059096592422) (lf 794701) (lf 794701)) (lf 3195205) (lf 1008892084881047580))))) (node (node (node (node (node (lf 90117) (lf 8265105201110486532124) (lf 90117) (lf 90117)) (node (lf 93091568025198314593337380) (lf 1130537660042870852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696349) (lf 1044942872669356088) (lf 696349) (lf 696349)) (lf 3211591)) (node (node (lf 1006739467) (lf 8265105214304626065460) (lf 1006739467) (lf 1006739467)) (node (lf 16980091037) (lf 882780299661443080) (lf 16980091037) (lf 16980091037)) (lf 16577781959) (lf 783715955829489692)) (node (node (lf 12282224791) (lf 1130493675819008012) (lf 12282224791) (lf 12282224791)) (node (lf 57729796874311) (lf 738671706507608084) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056519836713138) (lf 711654512695427100)) (node (node (lf 860199) (lf 882795697320525860) (lf 860199) (lf 860199)) (node (lf 14027432081) (lf 8560036937906308562980) (lf 14027432081) (lf 14027432081)) (lf 2105599) (lf 1135023663994601556))) (node (node (node (lf 1089541) (lf 9298167906335885885470) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407855638) (lf 1044949473161969744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 129749620555832) (lf 942183) (lf 942183)) (lf 3375457)) (node (node (lf 7526974222789667537028) (lf 918844280381472840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 17114325167) (lf 8707908112678497615880) (lf 17114325167) (lf 17114325167)) (lf 16040943819) (lf 783720904101576748)) (node (node (lf 157234323775510) (lf 1130534357749841932) (lf 157234323775510) (lf 157234323775510)) (node (lf 110514274869385) (lf 1098959680723943444) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 1008893187614048286)) (node (node (lf 11611234443) (lf 137999849816102) (lf 11611234443) (lf 11611234443)) (node (lf 134704470319301) (lf 882795692824231972) (lf 134704470319301) (lf 134704470319301)) (lf 3260675) (lf 7084324429206577840156))) (node (node (node (lf 13221666949) (lf 918828887218683948) (lf 13221666949) (lf 13221666949)) (node (lf 1548459) (lf 140754334580840) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 8781587035567761784900) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 6420178585566483398790) (lf 9372081019704308629600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97926681079912863791333380) (lf 7305793435686459179020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590605) (lf 918841538044854318)) (node (node (lf 303139) (lf 1062934733740933134) (lf 303139) (lf 303139)) (node (lf 1053954476615417994) (lf 7231862349700968775702) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577896681) (lf 95667175931950)) (node (node (lf 1062952877763674252) (lf 1130538757541249062) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122609976533143) (lf 140748494929956) (lf 122609976533143) (lf 122609976533143)) (lf 3277077) (lf 7895990175650529263644))) (node (node (node (lf 13355835527) (lf 7896125293534955274286) (lf 13355835527) (lf 13355835527)) (node (lf 4362575917) (lf 738665109437841416) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1062958370959065158) (lf 1892455) (lf 1892455)) (lf 95668451541038)) (node (node (lf 10182981059645083369476) (lf 1130517864806744072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 98531217785703672605851654) (lf 8781388847497343172622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040927441) (lf 109964249645128)) (node (node (lf 1368103) (lf 1130533258775068692) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 1107967979624529942) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153060609606975724) (lf 954868683783176256)) (node (node (lf 8781505959233624260750) (lf 138005084799032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827027) (lf 891803991590617126) (lf 1827027) (lf 1827027)) (lf 3424567) (lf 8265006121918684200988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372080982320913285148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846776247694688404) (lf 1130517868967493702) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101321431) (lf 140750642249784) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 1155085) (lf 7896107283534492270646) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 7674737322161552801800) (lf 4228309039) (lf 4228309039)) (lf 1621353597059760200) (lf 954848888547205148)) (node (node (lf 7896026205551422750854) (lf 137998104985612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259986953) (lf 738671708655091732) (lf 57729259986953) (lf 57729259986953)) (lf 16443662549) (lf 864776900026302492)) (node (node (lf 466981) (lf 90170356072484) (lf 466981) (lf 466981)) (node (lf 15101206673) (lf 1153012775078117412) (lf 15101206673) (lf 15101206673)) (lf 2105597) (lf 1135030261064368224))) (node (node (node (lf 4630618117) (lf 8264925065921484406828) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974220161190) (lf 140751448268880) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925349) (lf 1099005860212703288) (lf 1925349) (lf 1925349)) (lf 3211625)) (node (node (lf 7527046286980976582788) (lf 1144024264971239496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 17248559293) (lf 6051171644292049518604) (lf 17248559293) (lf 17248559293)) (lf 68726792478797) (lf 864785697394393132)) (node (node (lf 8191210140077751713934) (lf 738675560569667598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 7674737328758622568468) (lf 128107132035269) (lf 128107132035269)) (lf 16577880247) (lf 900814493138354220)) (node (node (lf 15771984011) (lf 1130512369261789222) (lf 15771984011) (lf 15771984011)) (node (lf 117112082825364) (lf 891802892078989348) (lf 117112082825364) (lf 117112082825364)) (lf 3449251) (lf 7822194192156302082076))) (node (node (node (lf 1543626759) (lf 963864884029276204) (lf 1543626759) (lf 1543626759)) (node (lf 1564843) (lf 1130537662727225452) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 1071964470836396100) (lf 7852564549) (lf 7852564549)) (lf 3391869)) (node (node (lf 9731956873) (lf 698140414741495816) (lf 9731956873) (lf 9731956873)) (node (lf 125907840344261) (lf 936825694213242892) (lf 125907840344261) (lf 125907840344261)) (lf 69826438094895) (lf 819754099167117364)) (node (node (lf 1400995) (lf 1130538755930636302) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 8560027923010472411158) (lf 59928820162573) (lf 59928820162573)) (lf 140753999134952) (lf 819754097892048948)) (node (node (lf 3154468903) (lf 108862053597240) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 9076843009546522525732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293463) (lf 7084360458003596869660))) (node (node (node (lf 7305658333200028598407) (lf 8265096203806836424750) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094074909) (lf 7231871349203642138632) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 1153051260267364422) (lf 7047274535) (lf 7047274535)) (lf 109964250185800)) (node (node (lf 14295474325) (lf 1130531058946473992) (lf 14295474325) (lf 14295474325)) (node (lf 118210990497927) (lf 78071231610894) (lf 118210990497927) (lf 118210990497927)) (lf 17248919761) (lf 1008916280780783688)) (node (node (lf 127005875364007) (lf 1130494776001740822) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197523471) (lf 891795195497594902) (lf 61028197523471) (lf 61028197523471)) (lf 1139548161054703804) (lf 109960827093064)) (node (node (lf 532525) (lf 891820488761327684) (lf 532525) (lf 532525)) (node (lf 1728715) (lf 8707800042780114944038) (lf 1728715) (lf 1728715)) (lf 3522875) (lf 9298059818845317169180)))) (node (node (node (node (lf 1335429) (lf 7084333437505344225310) (lf 1335429) (lf 1335429)) (node (lf 9002857884217955877012) (lf 1130531063107223622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843297) (lf 1062958370958917688) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 112709673787531) (lf 8265042170506912530496) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341871) (lf 1153030365385375752) (lf 8523341871) (lf 8523341871)) (lf 1908965) (lf 1134996726765027356)) (node (node (lf 1220745) (lf 936833944040112140) (lf 1220745) (lf 1220745)) (node (lf 57730333745221) (lf 747678907909849108) (lf 57730333745221) (lf 57730333745221)) (lf 16980549845) (lf 954848892573876252)) (node (node (lf 7046897701) (lf 1062939682415673380) (lf 7046897701) (lf 7046897701)) (node (lf 14295916691) (lf 90165859516452) (lf 14295916691) (lf 14295916691)) (lf 17249050817) (lf 6420178592157042720796))) (node (node (node (lf 9463472261) (lf 7527082324569524437036) (lf 9463472261) (lf 9463472261)) (node (lf 9076653868811560468630) (lf 129752774836312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 891820484265033796) (lf 1925351) (lf 1925351)) (lf 3195245)) (node (node (lf 43433863667727) (lf 8265096220299510841420) (lf 43433863667727) (lf 43433863667727)) (node (lf 1614019) (lf 7305649320498383061004) (lf 1614019) (lf 1614019)) (lf 15906726061) (lf 94568939372588)) (node (node (lf 1843359) (lf 137998239203342) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747652) (lf 1044916484390453268) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577781975) (lf 963864887921655852)) (node (node (lf 7315234853) (lf 137999850078246) (lf 7315234853) (lf 7315234853)) (node (lf 65426915254343) (lf 9076689887159191650340) (lf 65426915254343) (lf 65426915254343)) (lf 3211529) (lf 9371720694350722990108))) (node (node (node (lf 4764917767) (lf 819750794927980590) (lf 4764917767) (lf 4764917767)) (node (lf 1466523) (lf 1099009161364930670) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 1153049061109858372) (lf 15638241477) (lf 15638241477)) (lf 3441023)) (node (node (lf 114908697043081) (lf 1130494775062216712) (lf 114908697043081) (lf 114908697043081)) (node (lf 8412670172896167502018) (lf 6051207674188580175886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114718439) (lf 105564055650368)) (node (node (lf 88255274414894044026257412) (lf 85222083723284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306155323589) (lf 747680007421476886) (lf 130306155323589) (lf 130306155323589)) (lf 17181868264) (lf 1008905282241953844)) (node (node (lf 61026049777679) (lf 10402594872) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 936839987327336486) (lf 53332287348821) (lf 53332287348821)) (lf 3440927) (lf 9297969746852769595420))) (node (node (node (lf 110510650499207) (lf 8264961099116549947444) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953559213) (lf 1153012773199069192) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 9076861048134287851600) (lf 6912794663) (lf 6912794663)) (lf 116557896908867)) (node (node (lf 7822230220957683957892) (lf 1130534357481406472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8486466154191170060422) (lf 8560172033800502018062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857723298000) (lf 1008918473160097859)) (node (node (lf 1035927981061849222) (lf 1130512368188047382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523156041) (lf 140747555405846) (lf 44535523156041) (lf 44535523156041)) (lf 141304358953199) (lf 112159850348620)) (node (node (lf 16308936883) (lf 107762542116932) (lf 16308936883) (lf 16308936883)) (node (lf 1663131) (lf 140748629147686) (lf 1663131) (lf 1663131)) (lf 3522881) (lf 9298077833243826683932)))) (node (node (node (node (lf 1335431) (lf 8264952079822667284510) (lf 1335431) (lf 1335431)) (node (lf 65424767508519) (lf 1130538759688732742) (lf 65424767508519) (lf 65424767508519)) (node (lf 17248821457) (lf 1044949469739221048) (lf 17248821457) (lf 17248821457)) (lf 3277145)) (node (node (lf 112711552868493) (lf 8265096213702441074752) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114341567) (lf 1153035862943596552) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 774708756708950046)) (node (node (lf 1269907) (lf 1130531059214909452) (lf 1269907) (lf 1269907)) (node (lf 48933703852041) (lf 936830091722686484) (lf 48933703852041) (lf 48933703852041)) (lf 16443416757) (lf 1144000076923781148)) (node (node (lf 860169) (lf 1130538757407031332) (lf 860169) (lf 860169)) (node (lf 64327403610181) (lf 1107975676205924388) (lf 64327403610181) (lf 64327403610181)) (lf 3162371) (lf 7822131141761518780444))) (node (node (node (lf 10000375941) (lf 8265006130714777223212) (lf 10000375941) (lf 10000375941)) (node (lf 4362543157) (lf 1071984265065775208) (lf 4362543157) (lf 4362543157)) (node (lf 1990891) (lf 1153030369411907652) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 96216999387275) (lf 1135030259721961550) (lf 96216999387275) (lf 96216999387275)) (node (lf 1613893) (lf 7674593209172499939340) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 1144008874291871788)) (node (node (lf 1581201) (lf 1130512367651176462) (lf 1581201) (lf 1581201)) (node (lf 1044949476249731208) (lf 1153049057888632852) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135805995245751) (lf 819750799357165614)) (node (node (lf 130304812884109) (lf 1130533259983028262) (lf 130304812884109) (lf 130304812884109)) (node (lf 1540295949653041174) (lf 1062939679261392932) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 3211535) (lf 7379481341585722294300))) (node (node (node (lf 11208302727) (lf 7527172397661583638574) (lf 11208302727) (lf 11208302727)) (node (lf 2056347) (lf 7305541231908302716936) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 8560226107782356140102) (lf 15906676901) (lf 15906676901)) (lf 85771571191836)) (node (node (lf 1204243) (lf 1130511267736879112) (lf 1204243) (lf 1204243)) (node (lf 8412670172895966150788) (lf 7305649321597894688782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960233) (lf 918844280247222307)) (node (node (lf 1026919682631049378) (lf 85222083985428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062963875027697860) (lf 891795194289520662) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056427) (lf 100065222443062)) (node (node (lf 1071961176664260774) (lf 129752774836280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12691792317210438565960) (lf 1098969576328593446) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3227943) (lf 7379562406379015110684))) (node (node (node (lf 13490004101) (lf 8265042163909842763828) (lf 13490004101) (lf 13490004101)) (node (lf 12685058205) (lf 1062924286098341896) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 140753326932056) (lf 15638257831) (lf 15638257831)) (lf 138548129792067)) (node (node (lf 10256777044238822162438) (lf 1130481581190922252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 48933166964805) (lf 6124994653782087483412) (lf 48933166964805) (lf 48933166964805)) (lf 1990771) (lf 1008922871206674499)) (node (node (lf 2617548809) (lf 1062934734277804054) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556937) (lf 7231871364596804927524) (lf 123709085556937) (lf 123709085556937)) (lf 9445881521099197104318) (lf 1135019265948090444)) (node (node (lf 31339638464533) (lf 1062957274601717828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1024097) (lf 9076861025044543668262) (lf 1024097) (lf 1024097)) (lf 3227973) (lf 1134992876326469660))))) (node (node (node (node (node (lf 155653) (lf 9298122869240100470812) (lf 155653) (lf 155653)) (node (lf 99517816152213) (lf 140750642962500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1024077) (lf 1062957271447273528) (lf 1024077) (lf 1024077)) (lf 3227975)) (node (node (lf 9597722763) (lf 9298167918430513791028) (lf 9597722763) (lf 9597722763)) (node (lf 4362592311) (lf 8560172030501967134728) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 864780749122306076)) (node (node (lf 14429642887) (lf 747682759690207244) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453641) (lf 7231862348601457147924) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 774704907478728732)) (node (node (lf 3825524745) (lf 891802896575283236) (lf 3825524745) (lf 3825524745)) (node (lf 15101206729) (lf 8707610890496253411364) (lf 15101206729) (lf 15101206729)) (lf 17249067233) (lf 1008923973939626070))) (node (node (node (lf 872488965) (lf 9371954882630858309662) (lf 872488965) (lf 872488965)) (node (lf 135802505322663) (lf 1130531063778312272) (lf 135802505322663) (lf 135802505322663)) (node (lf 843811) (lf 130849266401336) (lf 843811) (lf 843811)) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 7896125307828606435400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 17114325151) (lf 1153049057083326472) (lf 17114325151) (lf 17114325151)) (lf 15772246187) (lf 878297596391964716)) (node (node (lf 157234323775502) (lf 1130537656284774412) (lf 157234323775502) (lf 157234323775502)) (node (lf 128107132035271) (lf 140747420925972) (lf 128107132035271) (lf 128107132035271)) (lf 69826975031351) (lf 1134993977180651550)) (node (node (lf 15772000427) (lf 882796796832153638) (lf 15772000427) (lf 15772000427)) (node (lf 117112149942421) (lf 8560172045895129923620) (lf 117112149942421) (lf 117112149942421)) (lf 3285391) (lf 7379472334386467536924))) (node (node (node (lf 13221798021) (lf 7822338316140471222316) (lf 13221798021) (lf 13221798021)) (node (lf 1548443) (lf 1071986464089030764) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 1153035866970128452) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 711647915559436422) (lf 698134917183275016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97926681115941660810297348) (lf 7674728317161321299980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127393965) (lf 95668451000366)) (node (node (lf 319523) (lf 1130533258372415502) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 17249001705) (lf 963865987433283630)) (node (node (lf 8707709974640019669132) (lf 140754334040102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116066455) (lf 8707908128071660404772) (lf 135804116066455) (lf 135804116066455)) (lf 3162391) (lf 8264925057125391384604))) (node (node (node (lf 11208417415) (lf 8265060175009817395246) (lf 11208417415) (lf 11208417415)) (node (lf 4362575901) (lf 7674584199774221926408) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 140750776631366) (lf 7449944167) (lf 7449944167)) (lf 98966986424372)) (node (node (lf 12147925139) (lf 85221278679048) (lf 12147925139) (lf 12147925139)) (node (lf 98531217821732469624815622) (lf 9076536752677232869390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248936145) (lf 954873077803057187)) (node (node (lf 3691372583) (lf 1130537656821645332) (lf 3691372583) (lf 3691372583)) (node (lf 61028331806791) (lf 882787996242837526) (lf 61028331806791) (lf 61028331806791)) (lf 9445872513900345131196) (lf 963875883037933632)) (node (node (lf 385069) (lf 138005219033144) (lf 385069) (lf 385069)) (node (lf 1827019) (lf 8560181054193896308774) (lf 1827019) (lf 1827019)) (lf 3359035) (lf 9298023790048298139676)))) (node (node (node (node (lf 1106053) (lf 6420241643651337650206) (lf 1106053) (lf 1106053)) (node (lf 1098981675319574692) (lf 108862053744710) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114603743) (lf 936857579513495608) (lf 17114603743) (lf 17114603743)) (lf 3457359)) (node (node (lf 42334217805837) (lf 8265042165009354391606) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 891787498916200456) (lf 4228309023) (lf 4228309023)) (lf 1908967) (lf 1008895937198424092)) (node (node (lf 1237141) (lf 882790748511567884) (lf 1237141) (lf 1237141)) (node (lf 48933703852101) (lf 8560027921910960783380) (lf 48933703852101) (lf 48933703852101)) (lf 16443662517) (lf 900805697045331996)) (node (node (lf 303113) (lf 137999715860516) (lf 303113) (lf 303113)) (node (lf 1008921229187940496) (lf 882795691481956388) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249050849) (lf 1144037460319125600))) (node (node (node (lf 2483200005) (lf 9297942734051098345516) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220161174) (lf 140754334384208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990885) (lf 140753058463800) (lf 1990885) (lf 1990885)) (lf 3260777)) (node (node (lf 1171471) (lf 7896161336625625464904) (lf 1171471) (lf 1171471)) (node (lf 140750441922748) (lf 6051207673089068548108) (lf 140750441922748) (lf 140750441922748)) (lf 13429720636300764741676) (lf 918828887084204067)) (node (node (lf 1302685) (lf 747682759824424974) (lf 1302685) (lf 1302685)) (node (lf 114912455598217) (lf 8560181044298291658772) (lf 114912455598217) (lf 114912455598217)) (lf 17114783975) (lf 918828891647868972)) (node (node (lf 1417261) (lf 936839992360697894) (lf 1417261) (lf 1417261)) (node (lf 134154714497172) (lf 8560181053094384680996) (lf 134154714497172) (lf 134154714497172)) (lf 3482023) (lf 7895981168451274506268))) (node (node (node (lf 2617368583) (lf 9298167914032467279916) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 1108015261108060268) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 1107993268392230980) (lf 6778560549) (lf 6778560549)) (lf 3416479)) (node (node (lf 114908697059465) (lf 738675560167014408) (lf 114908697059465) (lf 114908697059465)) (node (lf 125908377215173) (lf 1062926485121859596) (lf 125908377215173) (lf 125908377215173)) (lf 13503516619794991923246) (lf 864790095440904244)) (node (node (lf 1466531) (lf 140754333843470) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 9076536757075279380502) (lf 59928551661581) (lf 59928551661581)) (lf 17181884660) (lf 864790094165835828)) (node (node (lf 3154436111) (lf 138001997414456) (lf 3154436111) (lf 3154436111)) (node (lf 1108003719927611542) (lf 9076861023945032040484) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326231) (lf 7527082315773431414812))) (node (node (node (lf 1122313) (lf 9298167915131978907694) (lf 1122313) (lf 1122313)) (node (lf 8389107765) (lf 7674593206973476683784) (lf 8389107765) (lf 8389107765)) (node (lf 7449927751) (lf 1044949469739286608) (lf 7449927751) (lf 7449927751)) (lf 112159850332227)) (node (node (lf 14295408773) (lf 1062934733338279944) (lf 14295408773) (lf 14295408773)) (node (lf 1035945575462789314) (lf 7305793436785970806798) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248886993) (lf 112161125417036)) (node (node (lf 819750800901554310) (lf 85222217941014) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1504246261309030414) (lf 8560181045397803286550) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 210015244697662) (lf 963880281084444744)) (node (node (lf 3691421747) (lf 1130512371275055172) (lf 3691421747) (lf 3691421747)) (node (lf 2056403) (lf 1044926379995103270) (lf 2056403) (lf 2056403)) (lf 3350935) (lf 918820091125661724)))) (node (node (node (node (lf 1597573) (lf 7527055295275178770462) (lf 1597573) (lf 1597573)) (node (lf 1098981675319459988) (lf 1062958374113345606) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288977) (lf 1098987168514752568) (lf 6510288977) (lf 6510288977)) (lf 3424599)) (node (node (lf 112711552835723) (lf 7822338327135587500096) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 936823495189987336) (lf 8523341855) (lf 8523341855)) (lf 15638241481) (lf 1134992876326379548)) (node (node (lf 10067542152) (lf 85221547114508) (lf 10067542152) (lf 10067542152)) (node (lf 48933166948361) (lf 8560036929110215540756) (lf 48933166948361) (lf 48933166948361)) (lf 16980549813) (lf 963856091828633628)) (node (node (lf 7046733833) (lf 1130533259848810532) (lf 7046733833) (lf 7046733833)) (node (lf 16309215443) (lf 1044925280483213348) (lf 16309215443) (lf 16309215443)) (lf 141304224555201) (lf 6641539521041959993372))) (node (node (node (lf 10000343173) (lf 7822230229749414133804) (lf 10000343173) (lf 10000343173)) (node (lf 35737953558581) (lf 138004547862616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 8560181070686570725444) (lf 1990887) (lf 1990887)) (lf 3244397)) (node (node (lf 9961448981879698046982) (lf 8265105227498765598796) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1630403) (lf 7674584201973245181964) (lf 1630403) (lf 1630403)) (lf 130307900154029) (lf 107213927071788)) (node (node (lf 1286289) (lf 882790748645785614) (lf 1286289) (lf 1286289)) (node (lf 936859236700815496) (lf 140747421188116) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577781943) (lf 1008900884195442732)) (node (node (lf 7315234829) (lf 1044926383417786406) (lf 7315234829) (lf 7315234829)) (node (lf 48934106488855) (lf 936838888352776228) (lf 48934106488855) (lf 48934106488855)) (lf 3195149) (lf 6641611578635998052380))) (node (node (node (lf 4765048839) (lf 7896026214343152943150) (lf 4765048839) (lf 4765048839)) (node (lf 2056371) (lf 1108016360619688046) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 9076861041537218084932) (lf 15638241445) (lf 15638241445)) (lf 3506559)) (node (node (lf 14026940557) (lf 85221278416904) (lf 14026940557) (lf 14026940557)) (node (lf 7822338331541218279556) (lf 6125057700878335901710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911023) (lf 1008911880586788928)) (node (node (lf 99517413499013) (lf 137998641856532) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 8560036930209727168534) (lf 114912724033677) (lf 114912724033677)) (lf 2072827) (lf 1135006071808557108)) (node (node (lf 96218744414351) (lf 16845045816) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603593) (lf 91265371144230) (lf 48934106603593) (lf 48934106603593)) (lf 3473695) (lf 9371756723147742019612))) (node (node (node (lf 13490004103) (lf 7379562419573154644020) (lf 13490004103) (lf 13490004103)) (node (lf 12953559197) (lf 882780298319167496) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1062977062656868440) (lf 16040927463) (lf 16040927463)) (lf 123154966773827)) (node (node (lf 1237015) (lf 140747891343368) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 1044913185855569934) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753462198480) (lf 138551552344142)) (node (node (lf 8486322024707295297670) (lf 85222218203158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412365) (lf 8707908120375079010326) (lf 53331750412365) (lf 53331750412365)) (lf 9445881521099734106334) (lf 954875280852942924)) (node (node (lf 12282388627) (lf 138001863344196) (lf 12282388627) (lf 12282388627)) (node (lf 1126021966727823514) (lf 8707908129171172032550) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3547567) (lf 9371864809538799108124)))) (node (node (node (node (lf 1597575) (lf 8265006123018195828766) (lf 1597575) (lf 1597575)) (node (lf 65424767508503) (lf 140754334302278) (lf 65424767508503) (lf 65424767508503)) (node (lf 140752589668560) (lf 1062963868517138488) (lf 140752589668560) (lf 140752589668560)) (lf 3293529)) (node (node (lf 112711552835717) (lf 8265105220901695832128) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 1044909887320686600) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 878296495940796446)) (node (node (lf 1269899) (lf 1062934733606715404) (lf 1269899) (lf 1269899)) (node (lf 57729796874249) (lf 81369766494228) (lf 57729796874249) (lf 57729796874249)) (lf 139104664461525) (lf 819742003264143390)) (node (node (lf 7046897673) (lf 140748495478820) (lf 7046897673) (lf 7046897673)) (node (lf 48933972254741) (lf 140748494667812) (lf 48933972254741) (lf 48933972254741)) (lf 3187075) (lf 8264852999531353325596))) (node (node (node (lf 11074117765) (lf 7527172396562072010796) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371881738282) (lf 1130534363923857512) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925315) (lf 936856480538820676) (lf 1925315) (lf 1925315)) (lf 3309935)) (node (node (lf 96217938927759) (lf 9298122900026426048596) (lf 96217938927759) (lf 96217938927759)) (node (lf 46734412161093) (lf 882782497342423052) (lf 46734412161093) (lf 46734412161093)) (lf 16980484301) (lf 864786796906020910)) (node (node (lf 1843345) (lf 936833944174329870) (lf 1843345) (lf 1843345)) (node (lf 15772262603) (lf 9076861015148939018260) (lf 15772262603) (lf 15772262603)) (lf 140204310323383) (lf 864786795630952494)) (node (node (lf 846771849111306380) (lf 1071947981182058534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164807) (lf 1071946878650351652) (lf 135804116164807) (lf 135804116164807)) (lf 3244303) (lf 7527055294175667142684))) (node (node (node (lf 13355786375) (lf 900815588220796974) (lf 13355786375) (lf 13355786375)) (node (lf 9224227824150015983770) (lf 630578720528236552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 8707800060372300988486) (lf 16443547845) (lf 16443547845)) (lf 89620802043934)) (node (node (lf 1543675923) (lf 891797947497889800) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 7674584203072756809742) (lf 1630279) (lf 1630279)) (lf 17248936173) (lf 918844288233209928)) (node (node (lf 1026915284114751620) (lf 1044920335634071572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936861435992506508) (lf 82469278122006) (lf 936861435992506508) (lf 936861435992506508)) (lf 2072701) (lf 963870385479794742)) (node (node (lf 1071952929991475342) (lf 138004547862584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549287205854937160) (lf 140748628885542) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309863) (lf 7527136358968959959068))) (node (node (node (lf 13490069641) (lf 8265060178308352278580) (lf 13490069641) (lf 13490069641)) (node (lf 16980091061) (lf 140746615619592) (lf 16980091061) (lf 16980091061)) (node (lf 16577847527) (lf 9076861061328427384936) (lf 16577847527) (lf 16577847527)) (lf 139648916652158)) (node (node (lf 10671546515) (lf 698139315498287116) (lf 10671546515) (lf 10671546515)) (node (lf 57729259987013) (lf 675621311724306452) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691) (lf 1135023667417153620)) (node (node (lf 7046750245) (lf 747687708499165220) (lf 7046750245) (lf 7046750245)) (node (lf 14027432137) (lf 7305658340891777351716) (lf 14027432137) (lf 14027432137)) (lf 9408965512754617893054) (lf 117657408553038)) (node (node (lf 64325255864357) (lf 1130533261996294212) (lf 64325255864357) (lf 64325255864357)) (node (lf 794653) (lf 891820483057057848) (lf 794653) (lf 794653)) (lf 3260741) (lf 8265096193911231774748))))) (node (node (node (node (node (lf 90119) (lf 9298167905236374257692) (lf 90119) (lf 90119)) (node (lf 103915996881045) (lf 140754334285892) (lf 103915996881045) (lf 103915996881045)) (node (lf 630813) (lf 1071964470836232248) (lf 630813) (lf 630813)) (lf 3260743)) (node (node (lf 13624254603) (lf 8265006136212335362102) (lf 13624254603) (lf 13624254603)) (node (lf 4362592287) (lf 8707745983091911983112) (lf 4362592287) (lf 4362592287)) (lf 15503777959) (lf 900827138327379996)) (node (node (lf 14429905047) (lf 1130494775330652172) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745223) (lf 7305649324896429572116) (lf 57730333745223) (lf 57730333745223)) (lf 13724904574675183108148) (lf 810733704497758236)) (node (node (lf 7046897703) (lf 1130512369127571492) (lf 7046897703) (lf 7046897703)) (node (lf 123709085524113) (lf 9002758795676143108132) (lf 123709085524113) (lf 123709085524113)) (lf 17249067201) (lf 1135024763506229334))) (node (node (node (lf 4630585349) (lf 7527055302971760164908) (lf 4630585349) (lf 4630585349)) (node (lf 135801968320663) (lf 1062963871671484496) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 135247849783352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539297)) (node (node (lf 7527046286980976582794) (lf 8265060189303468556360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9371810785588483047582) (lf 9076861008551869251592) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9224444023324234301610) (lf 810742501865848876)) (node (node (lf 1288063580368977934) (lf 140754333827084) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 114912455614601) (lf 882786896731209748) (lf 114912455614601) (lf 114912455614601)) (lf 17114783987) (lf 783720902826508332)) (node (node (lf 11745452171) (lf 1130511269750145062) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 8781532974780047196196) (lf 134704470204565) (lf 134704470204565)) (lf 3293443) (lf 7527046286976412385308))) (node (node (node (lf 1105927) (lf 8265060173910305767468) (lf 1105927) (lf 1105927)) (node (lf 2056381) (lf 1130534364192292972) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 1044942872669519940) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 783713206178758790) (lf 698136016694919176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97926681115943859833552900) (lf 882782498684698636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298226494919463764140) (lf 107214061289518)) (node (node (lf 1351843) (lf 1071941932995690510) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 7674584207470803320854) (lf 59928820162629) (lf 59928820162629)) (lf 17248985321) (lf 1008901983707070510)) (node (node (lf 1062952877763625100) (lf 107762541953080) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 8781695104366632828964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211543) (lf 9297942725255005323292))) (node (node (node (lf 13355901063) (lf 9298077843139431333934) (lf 13355901063) (lf 13355901063)) (node (lf 8389140541) (lf 8707601867903835865096) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 1153049061244076102) (lf 7986815079) (lf 7986815079)) (lf 100066498052150)) (node (node (lf 14295408787) (lf 137997836812296) (lf 14295408787) (lf 14295408787)) (node (lf 98531217821735768159698950) (lf 747675609374965774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17248919785) (lf 954873085252239432)) (node (node (lf 88859811120685952352403462) (lf 1130493676490096662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523106831) (lf 8560172038198548529174) (lf 44535523106831) (lf 44535523106831)) (lf 1153060609606975676) (lf 1008911879311720512)) (node (node (lf 4362461229) (lf 17181139000) (lf 4362461229) (lf 4362461229)) (node (lf 2056415) (lf 936839987864404006) (lf 2056415) (lf 2056415)) (lf 3391803) (lf 9371810766343270563868)))) (node (node (node (node (lf 1138821) (lf 7084324430306089467934) (lf 1138821) (lf 1138821)) (node (lf 1098981675319574676) (lf 138001997561926) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 17114587351) (lf 108857557303352) (lf 17114587351) (lf 17114587351)) (lf 3178833)) (node (node (lf 9887797121270128132100) (lf 8265060179407863906358) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523341879) (lf 8560181037701221892104) (lf 8523341879) (lf 8523341879)) (lf 15638257865) (lf 1008892084880957468)) (node (node (lf 10134659209) (lf 1130511268005314572) (lf 10134659209) (lf 10134659209)) (node (lf 57729796874309) (lf 747678905762365460) (lf 57729796874309) (lf 57729796874309)) (lf 139104664576213) (lf 918820095554846748)) (node (node (lf 860197) (lf 1044925283906158628) (lf 860197) (lf 860197)) (node (lf 14430150867) (lf 891802890870915108) (lf 14430150867) (lf 14430150867)) (lf 17249050817) (lf 1144052853481914492))) (node (node (node (lf 4630683653) (lf 7084360466799689891884) (lf 4630683653) (lf 4630683653)) (node (lf 1107986125593821334) (lf 127553751547992) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876163) (lf 1108015258624950328) (lf 1876163) (lf 1876163)) (lf 3309929)) (node (node (lf 25840603750411) (lf 9298167929425630068808) (lf 25840603750411) (lf 25840603750411)) (node (lf 565315) (lf 6125057699778824273932) (lf 565315) (lf 565315)) (lf 16980484331) (lf 918828892922937388)) (node (node (lf 1302673) (lf 1130494775464869902) (lf 1302673) (lf 1302673)) (node (lf 128106595131529) (lf 1153030366190682132) (lf 128106595131529) (lf 128106595131529)) (lf 17114783959) (lf 94567664304172)) (node (node (lf 59926403964965) (lf 1130517866820010022) (lf 59926403964965) (lf 59926403964965)) (node (lf 134154714382484) (lf 8781541981979301953572) (lf 134154714382484) (lf 134154714382484)) (lf 3547567) (lf 8264916049926136627228))) (node (node (node (lf 4764852231) (lf 9371954890327439704108) (lf 4764852231) (lf 4764852231)) (node (lf 2056383) (lf 1130538762238869612) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 140750642413636) (lf 15906709733) (lf 15906709733)) (lf 3359103)) (node (node (lf 14026940559) (lf 1130493675550572552) (lf 14026940559) (lf 14026940559)) (node (lf 117111478853765) (lf 9076861010750892507148) (lf 117111478853765) (lf 117111478853765)) (lf 17114718443) (lf 864791194952532022)) (node (node (lf 1351717) (lf 1130493676355878932) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1153011674626949142) (lf 114912724082885) (lf 114912724082885)) (lf 16510779624) (lf 98965710815284)) (node (node (lf 7449468967) (lf 114359611818040) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553853078) (lf 882796790993584166) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359007) (lf 810733700068573212))) (node (node (node (lf 1188989884648439812) (lf 7822239241346715402292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8389107757) (lf 8560036922513145774088) (lf 8389107757) (lf 8389107757)) (node (lf 7449927719) (lf 1062963868517204048) (lf 7449927719) (lf 7449927719)) (lf 112163273441356)) (node (node (lf 14295670933) (lf 1130533257969762312) (lf 14295670933) (lf 14295670933)) (node (lf 963880284776317062) (lf 7674728318260832927758) (lf 963880284776317062) (lf 963880284776317062)) (lf 1153052362330144976) (lf 112163272900684)) (node (node (lf 1035927981531652258) (lf 137998776074262) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1504262754050629646) (lf 1044917583902081046) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 210015244632126) (lf 1008916277358231624)) (node (node (lf 12282405043) (lf 936856485035114564) (lf 12282405043) (lf 12282405043)) (node (lf 1728667) (lf 1062940778773020710) (lf 1728667) (lf 1728667)) (lf 3375425) (lf 7822338307344378200092)))) (node (node (node (node (lf 1138823) (lf 783713201815928862) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (node (lf 193520556769360) (lf 1107994367903711288) (lf 193520556769360) (lf 193520556769360)) (lf 3178841)) (node (node (lf 95117487743109) (lf 8265060184905422045248) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953575607) (lf 8560226073697495678984) (lf 12953575607) (lf 12953575607)) (lf 15638241481) (lf 1135014318951071772)) (node (node (lf 1286299) (lf 137998105247756) (lf 1286299) (lf 1286299)) (node (lf 57729259970569) (lf 882786895388934164) (lf 57729259970569) (lf 57729259970569)) (lf 16443547861) (lf 1008892088102420508)) (node (node (lf 466953) (lf 1071946881670430756) (lf 466953) (lf 466953)) (node (lf 14430134419) (lf 1062939679261130788) (lf 14430134419) (lf 14430134419)) (lf 2105569) (lf 7084261378811794538524))) (node (node (node (lf 11074084997) (lf 8264952087519248678956) (lf 11074084997) (lf 11074084997)) (node (lf 3825655861) (lf 1062977065811017832) (lf 3825655861) (lf 3825655861)) (node (lf 1892547) (lf 8707755023276515573828) (lf 1892547) (lf 1892547)) (lf 3309933)) (node (node (lf 9961593105863866925062) (lf 9298167931624653324364) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1663171) (lf 738667310608580620) (lf 1663171) (lf 1663171)) (lf 16980484325) (lf 963877534184423468)) (node (node (lf 1581213) (lf 1130511268139532302) (lf 1581213) (lf 1581213)) (node (lf 1044945627757707400) (lf 8707908119275567382548) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577650871) (lf 1135001673762045996)) (node (node (lf 59926403915789) (lf 1130531060959739942) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254295) (lf 8560226089090658467876) (lf 65426915254295) (lf 65426915254295)) (lf 3244301) (lf 6715398554930970476572))) (node (node (node (lf 9597689991) (lf 8265006131814288850990) (lf 9597689991) (lf 9597689991)) (node (lf 1400987) (lf 140754334629998) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 1153051260133146692) (lf 16443613413) (lf 16443613413)) (lf 3539327)) (node (node (lf 14026940553) (lf 137997836550152) (lf 14026940553) (lf 14026940553)) (node (lf 8412634141899923931268) (lf 738668407972724750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718383) (lf 1135012670153392192)) (node (node (lf 125906229502117) (lf 1130511268542185492) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 8707610882799672016918) (lf 130306155323533) (lf 130306155323533)) (lf 2089211) (lf 864791193677463606)) (node (node (lf 131403384938639) (lf 127553751547960) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348809) (lf 1044926379994841126) (lf 53332287348809) (lf 53332287348809)) (lf 3490079) (lf 8264961085922410414108))) (node (node (node (lf 9731907717) (lf 8265006135112823734324) (lf 9731907717) (lf 9731907717)) (node (lf 16980123837) (lf 936823494652919816) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 140753058463832) (lf 16577798375) (lf 16577798375)) (lf 123158389719136)) (node (node (lf 47832447049751) (lf 140754333794312) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 1071934784022446094) (lf 1646665) (lf 1646665)) (lf 140753462165712) (lf 963886879429279828)) (node (node (lf 319525) (lf 137998776336406) (lf 319525) (lf 319525)) (node (lf 53331750412361) (lf 9076861016248450646038) (lf 53331750412361) (lf 53331750412361)) (lf 9445881521099734106302) (lf 963882480107700300)) (node (node (lf 16308953267) (lf 1044942876092203076) (lf 16308953267) (lf 16308953267)) (node (lf 794709) (lf 9003056034351061729318) (lf 794709) (lf 794709)) (lf 3178821) (lf 954848888547295260)))) (node (node (node (node (lf 1335435) (lf 900806792127774750) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 114359611883600) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 1098992666072973368) (lf 843877) (lf 843877)) (lf 3342681)) (node (node (lf 112711552966797) (lf 9298167925027583557696) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325175) (lf 1062924286098604040) (lf 17114325175) (lf 17114325175)) (lf 15906726091) (lf 864780749256523806)) (node (node (lf 846763051944411276) (lf 1130533258238197772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745161) (lf 1044916484390191124) (lf 57730333745161) (lf 57730333745161)) (lf 139104664330421) (lf 86871082909726)) (node (node (lf 3154485291) (lf 140754334023716) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 7305793448880598712356) (lf 64327403610133) (lf 64327403610133)) (lf 3195139) (lf 9297870667660967264284))) (node (node (node (lf 13221601413) (lf 900814488709169196) (lf 13221601413) (lf 13221601413)) (node (lf 1564861) (lf 1130537662458789992) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 8560226106682844512324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342703)) (node (node (lf 96217938911371) (lf 9298167936022699835476) (lf 96217938911371) (lf 96217938911371)) (node (lf 97926681115943860034904130) (lf 936825693676175372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16980484269) (lf 900815593925050414)) (node (node (lf 1843393) (lf 1044920335231418382) (lf 1843393) (lf 1843393)) (node (lf 13758980235) (lf 6125057705276382412822) (lf 13758980235) (lf 13758980235)) (lf 9372058511608756486326) (lf 900815592649981998)) (node (node (lf 1062952877763674276) (lf 1130534359494672422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 118211661586583) (lf 1098968476817227812) (lf 118211661586583) (lf 118211661586583)) (lf 3326223) (lf 783712102304301084))) (node (node (node (lf 10134610055) (lf 7896107279136445759534) (lf 10134610055) (lf 10134610055)) (node (lf 1548349) (lf 8707538817509052563464) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1153035867104346182) (lf 16443547813) (lf 16443547813)) (lf 94568939913260)) (node (node (lf 7748434236364146507923) (lf 1130512367248523272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834058006599) (lf 738668410120208398) (lf 47834058006599) (lf 47834058006599)) (lf 16040960209) (lf 109956397858851)) (node (node (lf 1026919682161262724) (lf 1130531059751780372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062963875027697804) (lf 1044917583901818902) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1711436585663037500) (lf 1008906381753581622)) (node (node (lf 1071961176664260750) (lf 130852286480440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549291054346977352) (lf 882796792335859750) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3326247) (lf 864776895597117468))) (node (node (node (lf 900799099506311300) (lf 1008905279020580916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992669) (lf 7305793433487435923464) (lf 12684992669) (lf 12684992669)) (node (lf 16040911047) (lf 9076870070726705397868) (lf 16040911047) (lf 16040911047)) (lf 734173611149213724)) (node (node (lf 14429642899) (lf 1130484879725854732) (lf 14429642899) (lf 14429642899)) (node (lf 40136939708425) (lf 8559964871516177481748) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 1135030259721961539)) (node (node (lf 466983) (lf 90170355810340) (lf 466983) (lf 466983)) (node (lf 114912724066449) (lf 7674593222366639472676) (lf 114912724066449) (lf 114912724066449)) (lf 17249067261) (lf 138548129792078)) (node (node (lf 64325255864341) (lf 1071964473856475204) (lf 64325255864341) (lf 64325255864341)) (node (lf 696397) (lf 936856480001851448) (lf 696397) (lf 696397)) (lf 3293509) (lf 9298113862040845713436))))))
set_option maxRecDepth 524288 in
private def p19439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5760a3815c82db05240b642d585660b5216dc2b305b5129e2ad84a68acf15542b345658aaa15922b1c5550ac50bce15a82f282b3051c0ac412b823204aa2b5c5550ad50b5e15982d685a70acc1694a6580ca29920bac06902e92ed61598cb69753013c02a8ad4838f0d5416b40fd81fa00820e0c1c10486071a5d0c5370a9d03e61918cac815f02bc07c4b9180ba32b20b9c17303322e422edc02f0bb52dfe23f8cac968f01746554b0999da0b8a1acc45906b118a614e86288bbf17b42ef4add867e0d7a532c149044e32a231cc5a10c0518ce19d8cac8b5316a407d45db855e1114670449185621242162c2af058912461da82e485cf01a46504173976e05cc23c82b509220bdc67b82e714c90bc61e08cfe85cf01741784173972218cc0b98a6481730734239814505620dac56e86390c7e190c2f686050bb616fc173816701ee02e20b9c17300b6341a56ec36b1313126c2664633975212441848bb485b31924319417397522edc5c88d0909222ed417d8ba1176e0bdc1848a651722262468380e78566114c01c82d905ae05240b8817300fe039c56e8b090a9a0eb427383eb07260d7c04980209613151c285843f09a212c427a4add8292150c29583ad087e0fac06884b106bd16e632385b88ca3190c31c45e5836a11241a68d048b9b19442f2823c892317342484ab581ba18ee1ce802f01c5187e06e8029016917362e6805b16fe05fc5c8460d88da0dac17145cd9722065c532449199ee29945db84910b930ad423c832905e116ee0a4860c8b3f14dc117449199ee29945db811117522d1c2cf8bb5076a2e441978ba100a612445bf82190b7512462cf8ba9168e2ed41da832f17421244029814902e6085c2ddcce301ba0e7407d83dd0b5317342f6861e8b3f2d1c5d4859f16fe2e4410c847300a60ac45da83b505ca181c31d85c901f60374671459f88f605240b98b4717522ed41da85a70eda2d1c23d814902e6085c2cf45a78a6e0f32073c2b308a60b5c16c80e70042069c04980bb194d167e02982b1022603440658bb516122ad456e83b501ba00a407d85c70b92192431d859f0c0e336c21282e4816b11cc02a81450562020c0e68cdb0b52169c2cf85ed0c42192430585dd0b760b940b380f70169343e15982d89a1b0b8c685c0b70b7a1812684c47b1a0f05fc5bf45f58bea0a7412881d88bf300bc1ce80dd058a03ec2fb85c58c8e17121acc2b3007e0d621f0c5f9073a192430c83e09a0b126c2564d0381ba03ea094c1290189340621b843900410d661ac82d699ff0ef41fa4cfd8a4e10fa67dc04908e133e60a48172879f0f3c2d9c5b300dd33de0cb8b9099eb182426686210c79001600280fa99e7073c2664cf1835209722d9c5b30bf111c6158847107660b92677c043022933b630a860299d31824674848a99d70f941ad443b88761362674c6210c5d0f3e157844b07360b121e6c3cd07c60f3a673c069195533961c783ca99c7044c5844ce1873a0b1266fccdd01f516be15985ae99bb21e4303423189060174179422f845e09241184cdb8096020c00545bd8c8616f2176c2b505d921e631d85c8842b018c1784211842a090410848398c4a048a306c0690c1920be07583ac84df20e443c826f105d20e6133826104c620e232bc531197d194e0a3803d02b10e961d283f48beb0a7411445eb8cae08f42fa85ea8c8b088c32985e38c8a178a66cc0850145335e08e8117014533561c885028c8319243204cd3810a0312668c14b03460082667c01b087d333623982e385620b8a665c149090210fa4b2c1cd0e8516ce32485b28c03162430745b18c02191c2d845d993c607ec4b24153828617640a942c3855e0b0a2c4c6470c0115e61f9835c81570abc222830f0585029e053800f0155147614880b30249143e28e850f087d15a62ab829b081a16242bc847d04ee15a424e8cc68b5710342d54cc98aaa144c2b545ab8aae162414d857a87770eec2d585d2998f15542b3856909fa115c21f4cc580860b522d0c00b0b42167a661c4a306850bd603382f4878b155c293857907c6140a17ac2b5078a120c17a4cc188a60b4a65fc29f0aed0e8e1d183f4997b104c0a0461b8a36153a2d2c5a50c360f72657c117195d15f62ab857c99770acc0a38045004132e61c783f4993300240008c988b8319242e049479292251c1fa4cb788c2011416b45ff8c4217fa64cc0e319320f7265ac325196711e46564089823a0222316c62d196318ec30d4caf87ea091c08f42ef856a0bba656c2b505e132ae15a8caa8bab13240ef436d86da16b62d685d49957121c1784ca9890a05ca653c33f011103b607380ed004132960d081de99470ad417a4ca1856a121c17a41758292121c0ba45b78bf6190c2db45c38c76170a31ac6430c69326664c85c0993f15542b446158c9217e2306c48702e516b62d6860c8b5716ac30a45d98bfe18842ec4c9d87ba326e2fc8c998c9218622bbc5570aed325e2fc86490c55325608c811d0189324e0d081da9923052c0a6825c991f06840e14c8d80ae01fc00780c48bc319342f04c8b856e0ae41fa462983de17ce0d0827904b916be22e82d88b3b16bc2f944278b3a18a42134c89871e0eb2325c64d0c95321e2f785cf8ca2173a312c6550baf18942eb464f8ca2193a642c64f0ca217ba641c28702453206253825707e9) (ReplayFast.packedGroup 6 0x1242452c05d10a70ca403f46e582262cf2324c187185d089e26084f281cf075c32440af815e016c11380e719422b6a073c227015e039c17b8adf0dca2b8c236811115a6014c1da84910c0e21e402d811315a22b5c6818217043a33e42428ae48dcb2b7c158805b05ee120467c8217022604445688ad300a60ed468188790c0e124420f84690bf22b841978ad88923014c248422781ce126411345df876a2d022dec02b06920b861bc86110c1e18542c48cfa844f177c027817306ce02bc02d80e705ee1b945dc885301a22ae4041888b178e12040b88cf9039202dc2de860505c211c41da8bcb044e2d2a445c04f0c1a074468548538dca2ee40b985df06ce1df41da811116951b962ef86e502e60d9c073807d0efa0ed40888d068dcb06645c946db890a05c22efc5df19a9191e0d4843e8c1733a417145df815e016c65045b78bb6325c24540af815e2b540bf8ad687bb1124041802b036a023c2db82c2815f039c0b9807d0222214c1b38647015e1b6c5c040af81ce0bdc088885302e6191c158811305820cbc2398cc50dca180c303860b10f232c42ef80af076a0f740bf8b0290a7039c160832919ed1b960bf8b8c815f01340a2811102262e4c5a48b0b043203740178167015e16821eec39d07b91b8665886068dbf110c24546db876a1df2326c47f19450f861f085da8c0318041bc40ab805602aa310c44b0589184e01c85f588a60b5a073c74f0c26039c01981110bea2b4c56f8adb076a014c08980d115a2109456b8ad5043211cc6818cdd05c917d63a7861301ce00cc08880d1084a17d432386211a262e4a2facb8f168a2df410c81cd0eb217d439f4647968205fc59f4621876a1db230fc60710f2340a309c0e7006603443a784251a29166e43480f710a5109602d807e882b05242408cf9004207d406f42c18c9a2e540c18b7881cf039c0888173082a0b045558ad915a62b7c1a486e115b60ed4452811315a20e7431088ac858305cc07384150222109467f81130c26012c1608bab17462adc58582b106ce00ac041834901ba1b7a160c04b02e6187c5cf8ab3160e0abc0158083069203741ce82c10bee166c36d86e50c430eac1f5835c8c272d141b38b4d115110960b980e7082a04443098621084a2eac1b38ccc884b012c089861f173e2eb45598b07055e00ac0558445010603742fb86150b3618ac212848a8c432ab45a58b45168611a41b3804f00562c24055461f86ce0ed4454461382e6039c20a811100ba08c430e8113045e184c30f8bb91702061c5c9461f8096187c5e58b83043e346230fc621171a2c0c5cd8b79055e111410f861e8c43061c5bd8b0117120abc222821d0c3f0edc2fc461396962d040c38b3e882b191c02e8613174a2e8c1878bb881cf044430f8ad3125618840b98adf082a2b8467f8adb076a2b5c4548c8108ea039c0bf8ad4882b2b4c3708adb00a60ed423482e50c0e32c420a83de8dc32b4c02e82310c3a2b9456a821f076e08bc445461f9a221884088817302261b841b388a91a2e2d341da83b913162c2c5e0861f08ee039c5c04b4d96920ecc5a68545169d1b86688845319fe00e468782d702260d14310811102e62d144c28ab317562e3c583804b0106037401486e1175e11d40738b7d176208641178bb31a330edc44540e780b6039a370c6e10dbf1b7c2d0861106f134463a78621022205cc666836719a933364548cd51a220ed46668b929a2f2ab41da8ab69a232d2c683c19916812ebe1b48367175d0e9e1d385ae8e9f0174177462182e618843a78cff15b60c0456f4cff80ba184a3a7cd1700b60174038801b007218842298d0f05ae0acc088874f08ea136c1af83eb094610fc285811307591d3e0b981130e9e150c688822f1a0e33fc5d78bab17660da41db877c99ff0c041b38b8119fe1d6a68bc0390c420acc68b814908f6039c08e811b0041345e31086131a2b05cc6888cf70602344e0bf8b80977f10440954bb18a860eb41f584db06bd1d3e688821117620c041b38b0b0e9e2efa5d8cb07175e2ec41b4874f83fe1d3a688cb8f06022e4a683cb4906022d12310c1731a0e01743104d09867e02224c3c985130e0fd2683c17305de188267fc21904362d3267dc2c3083e0b8a67bcb7d02fe2e3a66accd5171d2e9618c830d174933b61a2837899c711a417140ab869202aa670c55309fa154266dc45905ad33560cc8bac999b06645dc4c8186ce0d9457146218c422eac1818bb88c9b06640bf8b828c9312040b846478c8e2eac17c8ba28c8f0c341808b9e8c87170c005462186320c045d6461d890e0bca309c47905e517b602b8cac8173013405c45ab8ab632020e3c2b3038d15a62b485aa857f0abc15f42c1855e0b02163c2af058d059e0a2816685cb0ac417242e185620b822edc3130bb516fe2f685be8c13188430e45e98c4218222e5c6210b95168e32685a28bcf190c30945b58c9216d22cdc6470b3508f62f4823c8b47179c11e400b8b46002a2cdc59b00153316239805506ce0b8a661c47f05d91836027860c84630ad41184cc1861233ea10ac2b5042932de2ac8cd4995701546664ca9856e330a653c2b319892ede1598cc081bf046c06f45038ab2140a2bac5570ae915ee2ab857a82e305240b8416f829205ba1a1c2b70685047e08b811e82c3051c0b0415f828e057a0adc14702b5)) (q (ReplayFast.packedGroup 6 0x464063811b023a34bc0a4802105661a722d2cd310b4a2472502c431048a095c0e183f30236093408e8361056600840a481db1a3e34bc3528d31140a2472698c1b1036a264a697cd2f03a207344de4d2f87e60fa41f7892d039e251a68fc11d0232031a502c90511f224040e681b30d491ace08d811d0d6510c668f824504ae070c08d811d086206cc0da89010d6705740a3842f004110c612282570386281468f843107e60d843598c950d5e033c69646b1850e0aa2357c11b023a1abc35880209a5b34b41a58347121934b6489834d13dd34ae0658c948d67095c08d824d023a04640ec86a50d3a0084359869b1a561aba34ec1190d6a1ac434e8d2b816624d41a688f88863091412b81c3140a046c08e8cbb086234a6689832f1a4f349c0bb818d11a1349e4be81811199344e689818f030625f2689c98f02ee26d2218c24504ae070c08e811b056600842188a0507e60b5c1af8d13031e05dc27189b49a27047408d8cbb12fa348c08e811b0566008465d824d1a2624ac0e686a49a4b033464a4d23819e325268fc24504ae070c502811b023a26e468f8021028e348a68fc24504ae070c50289b91a3e348e0bb89929a3f10bc0ae4d1b819a030a502c3f3023604740a48021056610bc1b08a05123a346c0ae89929a370acc4fd81b10d620d24513818f09c628da502c3f305660d8468d81b30d62281468f8d21831e246268fc3f305660d840d986b1140a24341a384e312252816159834d069628144f74d1d89c627da502c2b309ca281268dc42f0566346c0da86b1069a05744c14d1b82ba2402352c11b023a1a9435180208b4b06cc48044718766169423844b9896212e421f4d1985720ad41e44d1788b2115c1d44ca98b1632a268ac58b050633fc64f85091a15128e2ad84a307e9344e0a5814903b1344610481e09a1712dc257843e9a0f127c1a14cff8506159a67dca67178a06245c241e188be05820eec1e10496077267bc4bd06b533b62c28ce989ae335266ec0eb07553356151857a82df12140b74ccd872e037a2b7c2950add16562ca8c9e8bab02b42ea415b88b6056a662c45f08b615aa654c283193d32862c18c7f89ae195a63ec58d18f314542b34c73897612cc21f4baf851215b204bc281175d024604b809098d3068415181de98ab039c117409181220082617c1ef041d2fee1f2835e979b11646874bcb81de0eb25e3c5e30ba52f0622e82d6976712040b74bb189ae0a8c0ed806103bd2ebe2c88b88974b06f422d815e973f0e3c1e44b9b80c200825c4c4bf193d2dde26085ad8136070a1b7c5ad06dd17ae29281ed0bd52d3e3128124969b120c1764b49899615ba2f5c5eb0ae12d1e292856c968b11ec0b74b4189062e4259fc3ad0752010c66d4b3d81ea148c1164b0b88aa056a584c06705dd2c1e1ce802f193a0b12581c455006e0572580c32919fd18860318b7e87430e8431040e780c2039a56dc46115b52be6230804515a12b96020845f0412057a571c461008a0b6a570c08719512b6e0228d0e8253017c0944ad788a60cac0e343a780860e9a0e3c03f038d04a6067812895a7019c6594a4f88f2293a567c0ef041d2a9e19e84a6949f0c9410a4649890e05c22d8c46d009200941b2806f80de0b8a052cc2f014a065c553406f8b6201ba2fcc45f02bd0d162148cac814b029456b41d584f2323a052c5c9014903fe07f80de814b2b5c1a28c6915b62f340528c7903aa0bec1808c5518e60e0c5da41d5814a192405281d515b62f3401b845502be17e41a28c69028e02940688367009e09e456781c3010609440d2888b18fe11d42de8c550566343c21f88538a3632da2fcc34518d22b6c5e68037014a31e406580d701a22be46398acf009e0c041b385f918fa1b9622a815c8bf311a417185bd0c0a31542f38ced17690d1605281d50bf202940398adb179a00dc5278a4d06e20ccc56983448c93032c57c45f9865e2b5a0eac0d718e502d61ce82c4814b044405a8acf00660754634805d014a214c63e40a583aa31a402e80a5076219246508bfa814b02940c18bfa814b07546348b77014a2be40258c7915c20bdc1918c55055e11142dd82170bf21b92570c1d5168e31a20eac0a5016a2b3c0198c7905ba0f3457081d5084a2fea570c2f716ee0ed457c804b15c231f423482e50c0618545718c73065a31542ed86e495c72ddc1da8aad15f12b865bb83b515f20cc46398aad86ce1df2052c0a5068b2fec0eac17f185d029602b80b5159e00cc0428149014a31a415a84870b7600840b8829d03ea08b2052c05701ce31fc05a8acf006601fc17b808516ee31e45278a4d00a60ed423682e50c0618545568c7d065e2b4c23d8c55179a05c42268031058607541a280a519b209fc0df4ad5876a0c0417240b5816a2be456a805700fe00dc5e68adb831630ba56ac0b515f2015c56a8c6906520c9c63e84f30306039c5fd4ad598f22ddc16e83b5079a2b5456bcaad18f92b56045832f06623154639836306921dda556c199185d02d65568b7702262cf406e8029185e01d403d82f7149e29340c58bcd033231f41948ad318d202d45fd4ad388f61154568ccf902e2057c314815c957311840af4ab38496070a556cc2f03162f3401b807f00b605fc5fd4aab88c205722e4c05d0b91262e24883b50b4b1694303463981ba020c01482b10c72) (q (ReplayFast.packedGroup 6 0x46c08e82f9126a00e4010892109b634bc35186c50362320249ac983126a26940d88367039a20a2490c303060228ba361c93904ae16f403b83f305660d7447a824d03b2256c36186c79a5e136c68945bd91ea169403b83f304ae046c126811d028e32ec01b835d0042248449c81d912b61b0c69784db0d8e26d449689a506060d9c02785bc8d8f07340c1893e8d871b0c363834906ce24d24adc90511f225661b381cd0d8d24e669585a492430ad42d2891113d60d2433780cb056a26a412b824d03b224e40e686c291fb051c01b802091eb26b40bf89ce8b6b1374515408f91ea2442003c2f900560de42de8611000e16d404748f586ca248246ac9ff126a039c4d248c989b6294c2a18a548e57065c4e545a58b4a232439548cd8a12140a464c0771192139c0cb89e6919301dc445c4e711e920fe468883382fe2352413c9ad134a25f41a481b110791cae34e88e88dd313a403b46ad89be01da352c0411a211a760cb89d68cc3020c1b5888a8bcb063c46645a58336066446a44fb893a332a218c3b50dd10d860aa81bc859f0d4c16b42b18236047468040c785760bdc2f28153058501de218824504ae070c1f98077123a031c1b089fb056223b401b85a513260b3c27d80790bda289c31bc331031e28da2f6c3490e5913ee50a84fb12863494513834905f220f227dca1509f617b4318c2fb146517b606b872a89f7285451382f906ce20fa167c077048a095c0e18431018e27ec15888ed006e16941f98361123a0b3c5bf8079064e1cb41a48a26859f01dc21882b111da00dc4c98257049a05dc0c789b9146e11ec0b883290bda077a158c07701c1053e0cd8a3681c3065c4ed40c7808a00e4352899280ef10c4122825703860fcc15880c709f606d40a7803906c201dc03c80e1104e0b3c696872c859f0cc40c789f681c306d41a6872c80ef0fbc01c803507560fcc1b0803709f606d403b834d108a03844ad863716fe2562070c1170f4e091412980e080ef00e40da8827059e34b403b42cf831e34720a7c24504ae070c21882b1018e13ec167814f069a209c2718630829f031c1588431048a095c0e184fb029e2dfc46e88e5036a34c431bc3f305760bec1b0883c829f10c415880c7048a095c0e184fb059e0fcc31b82bb069a0d840a74637904e23641958631831e23a20a7c2f708620ac4063824504ae070c27d82cf036a348c46383dd029d0b3e47281b5048a095c0e183f306be23841a5872d01b218dc0a782bb0c620cea0a7c1170f4e0914129882711b2053c02188c9059e2114070c0e1041620ca31bc83d0c420c0446e463189c223d227dc3f3118a00e401b803506c21694480818f1232138c69688fd121a0fbc48a83ab073a2112063c0c703af065c48440c7856210c41228257038613ec06386310c6e066c49f8d1f03ae06044da4637833618dc4fb8045031a263a31bc2ff07b918c6318819b142118c61f9847f195a0bdc19083610c62348c0da8935069a0e24396463187ba1982063c4fb0c6e1a741f9835f09f606d403682b10862091412b81c30e5a036431881b500da1ab441e80c706751ab617b831d0c422842063c045023a046406381d71a251a761f9835f09f606d4036824504ae070c16e86370c620c1419c883c8c6f0d2c318c19b144513ee0c684fa8bff17fc504831b141917fe1828309143d179608b87a707de34ca27dc4fb0b57065c0c089a089f70ac423a81b50862091412b81c302e216ac26884fa87bb0d341ee45ab81ce01b4271824504ae070c1f9835f01b205cc1a5872c89f700541228253008211545858ccb084f143410742b1932e065c48489df07e610c41f483ef0b56095c126869d03b6265c0c6819b032e26f41b081df0046004c00a8245038606d4158842709f60d346968a4f13d513ee4e381b5022e1e9c22485e51a3618da213c9f7069a1cb406784f285630ac44fb84490bca0d3417f86370bfe0b0a158c46d056206d424d847b12fe271c22a84490bca0d3421f86310d5a13ec21349bd808a25fa4cbc431137a265c15d8d31904e062c46a4997937a23140da824504ae070c218899700460fcc08b836111b211242f2834d0c6e1e9c68dc5ff08060b1a4dec257049a1a740ef80cb023a046412b824d0d3a03140ef4997932e062c4ef499791e200dc4cb4827904e011401c88cc904f236401b89828d3b1a7441389bd119a349c0cd817108f6263a4dec8270d3a349c0c6818f02e211ec47448278d3a209c480818f02ee246450289049093047408c8d1a904f0fcc218803906c2091412b81c30d3a26f42d280391a62260c1a68827039e21244be4d318072063c0bb8077069a27dc50289a480ef01dc39649bd932e063c0bb89bc8d3b10c401b869d1a6223c2699c0e107562112698c181033626f64de8a3b140b11ec0b8469d87e6047408d8cbb06c210c401b824504ae070c34e88c5030224140b8847b0336246234ec11d023206d434e834d104e21240638d2e9093209c1f4824d02e212142be88490996210a34ec8d9030226940b8847b0cc3066c4fb4431848a095c0e186b30862091412b81c30236093408e8a050b4a1abc34e81df03b6052401082b31a6234b406786609a631694159891d132627ec1a48661144e0334352c18d11d91a762d2811b023a1a9434e8a45039e26e40a48021086e05c234ec6a5023a) (ReplayFast.packedGroup 6 0xf4476819513250ac62bc8a370562285415a811b023a10f401089b9028e05f44c94431807e0d5466b42b18af228dc0358a270b6a0d544fd82fd05ba15e451b8257048a045c1f483ef023a066c4768033014228cc08881bf12f60f2421882b08b6b095c1228117023a028c053803d037d15e603b806b144e15e465a8a1501aa32544a1836b09c629122bcc06b144e15e44768cb5142a00ac56b89fb05fe03543b5457980ee02360698073806601fa035c3710af2023448e806b04ae09140df80d100e515e6476806b031a264a21ec11b023a0524034802080e70fcc08b811d014e028401f835a80d7023448e837107e6046c08e803d0b6a26e40358cbb06b6335c03980c90b7901ce046891d023a00f408d806b028e008415a8a150b6a26e412b824d128607644ac406b80d601cc4bd406b8bce285421e85b51372095c12680f50af2250c1b381d900d625922bcc0570af101ce2da89b900b216f2035c257049a02b41b381cd00d60764039885c8bcf01742bcc8ed0b6a15e221ec5e7087a23b22f3c5e700ba28541808a328bcf023448e803d028e046c08e8cbb00420ad44fd82f9142916d62da85a580b616922dac11d0236023448e803d07e60dc465d835b19ae03442d2c0e111d90236045808d128616d42d285bd830223b22dac9b900c200aa2d2c08d1286022c02b80768563046c08e88fc811b022c15888ed011a0d9c50a805d00ed02362d289b9015a0dc41f9808b06be095c1228117049a070c0ec81cd0f7e218404688288b4b0ac4476808b00b601da158c0ad06e20fcc045835f04ae091408b806d0af200ac0e180d900d20ac450a4579830226e221ec31b14650ac61b382b08873122c64b80aa86eb321c15442cf80d21922158c7110e5e02343b940798056003412b824500f2231c03082cf0562222c167c02b00f2231c03088d1030623a203cc02b00f22374034883e81c7190c07142b183861b9469340c786a6070a03cc8e505ba02b401583e907de20cc468806511960f241da807911c203645564079805620cc468806511960ed41f483ef05ba0f244628257048a046403c81d111e2137c0e188ed036a2044059884a80f300ac41988d100ca232c1f483ef05ba0f240568257049a01e40ef80c7076a231412b8245038623b40da873309c60e2447483071081031e12b80ad049a137c0ef40798056019446583b507d20fbc16e83c900f223c41b5886880f300ac03288cb076a0fa41f782dd07921d1427188e9060e0e2442f402b80ee16940158079011f116401c832d059d01e603c80c70b4a0ac401b808f0332063c4bf42b1811e169408d811d0042066415a83e907de044c08883ab12a60f244b689c71396274c1ce80f9876a1be2063c1470292344a047c08f0d5a00aa047c079005616940478d2500f228ec12b824d03be24fc0e880791476246401585a504ae0914424864902e224fc50882b106d600dc0de898f036220a2047c9b502fe275a03cc6e9005700ac04785b500ed00ae2d280f9029223d401580c700f20c0c18789ea80f3031c01580f9011e12040b881c906ea13242d2814911ea058c03c89eb11aa11a4027808306ce343203cc11d023603e40a4807900420dd41f985a511ea0d741a4866f00fa1b7203cc0c7005601dc07c85a5029223d404784db01ce0dd401b8079069202ac2fd85e706f2063c49583671309031e07c85a50292023c240811b023a0ad4010807b195901e601b843c805701dc07c83f30b4a052447a835d011e136c073837504ae046c122811d13ee0d240158079056a008401b8035037a263c4ae81b1089a031c41e830d145d01e649f88f513ee046c08e8a1105f20d9c37788a30ee601e40104375811e01dc1ba84db12310dd607c808f01ce23e42d2814911ea243408d811d061e0dd401b8021056a24441b386e300fa19c21bac18f1201023e2de85a501f2052408d811d011e288c1ba82b5004200dc0c7817286eb16f40478a231452169407c814911ea27bc489811d0232282417e8661087224f2047c5a501f2095c126811d0232023c01b82b10af1023e2d280f90b7a1acc1f9814911ea0d7403b8257048a06f41ba808f090e1a0c21e85ed00f232b2047c3f306ba023c421843d06921a0a21ec9f7031e260a047c08f087a0d242f68079107a0be41878a10887b27ac1b289fe86eb046c08e80210d5e10bc21e84c70d6a13dc1ba85910d711ace0d686bf006e1aca35fc6830362263c0cc897e8d07348448045bd8b4a03e412b824d023a046423d857982e2077c21cc0cb0189001e1a4800681f303e464a80f90196169207cc5bd00ee1b1c361824d04ae076435f82450b7a06f42d281170dda10e43518683036202344c286c101f215e2376c6bf0b7a169447a882705ee344c1f983e907de32cc37648f58236047415980390041209e36182570d7e09142de81bd0b4a0fcc1f483ef06ba344c41383290ddb1bb44d448279a260fcc1f483ef1966209c376c177130d1b0e2de86c28d8b15fc2b346bf8b7a1afc361c90502ee240235fc24d04ae24e40ec83f30d8609142de81bd11ea169403b86c50d7e0d7449a83490dda24840d8883d00f217b2490c97d175224ac23983670106073468646ed8236047401086af12421bb235fc24d04ae0764362811b023a00e401086c70d7d24860d8836712551afe69486be8d8b)))) (q (q (ReplayFast.packedGroup 6 0xab2158c3cd00b60ac246ec197033606045eb48d582fe29aa468c48d0aa1140e1ca85290a1a140a42fc29510bd232e2cc82ac919329cc0c18aa4918f07bc114410f821e06f2462c8d7033223aa456c2510385030e02b807f001e030a41cc2950bda03dc41c4205840a0972445c1ef0a6208aa42fc1a103b2324c05684c910be0492434cbb302de15da36dc05b0db5218602d8cf88b0f161c156485f8c4a15ba30ec4bb0c3901960b7817502da01941e6484383de055c3148559108505960b2889090971454424c58b19fd210e0f78629053a156c0b548418a3603bc10848338b1620ca41fc499067120ce25f843c905f13040e04829825a208a413c6c1090a076a40bc4bd193d05960b2886c902316ec1e647bf8ada2cf409145d583420a8c26b83cf0d821214649459d8ade17540924411869a2ffa0abc27902ae146410641018822167207ec10101f91dce02b807e813f027c08f475d8a32124c2a9472f8b06195a2f9c38f105d030608d81f10be502fe06080be8e570df4113415582aa33620b8c06502e11c4616483628df316f41d746f785961ab2323c2510486095c32340bf817e0082376c0e50041140e0f985028dd30834107804102b91b760f9850d07891b1e20284090fe114f60f880208a7314f429c46c38d5a003401c8ca306711b060ed86b903bd191e648864704b91afe03183368d73018467c421383e60972093c0f7024d07160e282128d67097464881a5087d1abe0ab81c089ff13fc21f46ad86760ccc02e8ca28d3b0b241ad45398a7210fa341c1a5154d16762ce82a88ce309fc04f81c28cdf0694253464981ee048a321c3eb06b518e607783ae8c6f0b241d7416b887e18c40b5822a838b09440e246318a5614d421f461d84f2055c309c1a1037d135626884d5087d0f8618983e08bff119436f45b1860a16c22fbc05315a917b61478b46887b09f421e432180ba0c821d0c02f0741179e22a815e8bcb0dac23681d1131116f60228aaa8b2b09dc2ca45b5865e184a2d5c0690c3915b614a856c8b4b14ac29a84b88afb0e0420e44118b9e193c091821d0ad90eee28d83ac86a3245c48a83f4854b0eec09140e388220a942be810318aa0d42014c0830052038a2cdc3e30af3146c5e5443d8a2a1592218c1db03be02145cd43e9898a327a1e7c2a309ae15da1abc52d19f90d461528bbe864b0d441fa4321864e0232158c48519f1094e02d848515f109360068cac83af144c2b341b983722834504830d13d506e60dc89f3060227ba0dcc2fb05f2287a0a7c1110795043e26080a281f300746674079864201be1a98bb480d7019c012c02500de0094035807911d202d42f2406f83361a72012c4db01f202d40358079004a065c4ef402580d603e405a8079005616ac034872b021e0184037836b0049043e27485fe80df065c498402588da01ac07c80b500f2075c012802b008e01ba05ac03d016903e6035888b031a139c4ce40b588b606e40ae406b8222044c05a80f9021e09341978329029e016c1ab805b022e0474015806b19ad053e1f483ef07920ac40bf83ef0756046c08e8951136226a40a789a4849b03e408783e9049a094c1f78325084a01fc114805700ba0f24158817f136226a41da892d089e095c122824d04a607640c5897d02be083c282875d0e8a08740e888c8856305fc4b4410f8562043c212805b06af0344015410f9342043c192c0d100e200aa158c9d312a625b408d83e907de047419783290756271c1e489cb029f0e741da86f90dee01d4010410f92da01440a289d312a60fa41f7807f00ae017449883c913960ed4239810f011e0d644e78909060218e2087c9d312a60fbc1d589c7073a0bec45640b5816a03e60068033005502d607c89d7016a05fc4da40f9816a06640c189a0816b046c08e814900b623d4010802b056a034405a80e1866601fa05ac35719ad01de0e9836b0b36205a035c4c10141019e0358a2700ce01dc4c980e10c6e23b203bc0b5001a00f403b40b581f22b9403382f7016a28dc0358a2714660c9450a833111da012407c8961029e27ec1ce854308e2029207cc06b144e019c05a8a37066223b41928a150092053c4fd802714660bdc1e78a48816b051c0a789fb00ce01ac513811b07d20fbc08e819b11da0c9c5198a15056229241d4839b016a01d4087802112f6346407c40b580d6289c033819b11da28cc158814f13f60c9c50a8469088a051c17b811b048a094c08e8961005e02d42fb8589092225ec02c8021085e083c0af42b180ce01ac513819b11da0c9c50a8a33029e27ec22282f713b62b944b08b07030e0ecc1da89b9149a29944bd414f80d6289c033832d11da0cac0a7406788620ac42bc897b00b2019c21e457980d6289c2bc88ed01ae0ac402e85a5142a03d44dc83e9049a094c1f78a330792276c11483b504321d722d2c431056201a402d843d942a23b41848a32886310f44fd82b1008e01ac513857911da015c02d805d00b2035c4a189b9142a25ec2188a3302260514239891d0c7225822bcc19b146e10f44fd82b1001a01ac5138ad704ae09140e1818d0dca264a21ec2b10b4a26e42de89b9087a0ac412b83e9049a0fbc02b805d00b2250c0ec8a1512f628cc1e481cd076a217a21ec43d11da0c54519443d856201743188a14856301dc0358a2701aa15e451b82b10066) (ReplayFast.packedGroup 6 0x283e4db817f13b10c860ac801d0ab615640a38a37087e11544fc82fb1461056601b82f700fe035c17b803700fe00d412c8247155a01e603c8159141e0be45104159861a0bec505407993da27c418089f4806b0bdc53c8079006e017439e82b504b20fc40a3803506420334044802102b203943a7415984b2091c0ac815f08b6070a01ac2f7006a29e403c8ab914920bdc53c80790e7a09641238aac95731cf45558259048e27e4556c5bd16ee2ed253cc0351556066c4fc82af9556051c23089d7038f06044db4079806a236c17b8aab11d629e447185bd08c20964123807901b7071c0e14035806a036c18982ae94e7060c46942af828e275c0c189b281b700d4189831705ee0d1402e88e6809b0ad412c83f1048e051c1908089038600840728158806b2aac17b8a7311d601741a28aab14e623ac17b805d006e1cf415a814713ae057c4db8029144a0c345184029828a07e4157825907e203340698941123602240268021006a036c4af8029073a28c2555c14708aa256a553c31f141d18ce66584f280d30dc424380690c65275e2ad8559056a275a53dc30711cd29e618c88e694e70c545184a6f8622282c535c4ed143923de27688f692b7156c2ac82b512b5299e518830b11cd295650e8a53940e0bfc47b4a4f949e239c50782ff13e9293e52788db061227b2527c2fb062a237a524ca4913ea0c3c5104a4d93aa0c1c4e64a4986260c644f84a45822225e251dc9cd00aa268a51bc55b0ab2051c1598461087d111e223839b068e0afa394c05b0e5128ce22e8c889273166449c400185f20d1c22482e300020b0a482c2930a3a132c2eb89048c8309f463e4153889a054a283c5070c821862514ca2914662a4a1e0c3c11699289e5138c5f18760c346324a3398760c546324a2b82fe29ca514ca2915420bfc6274a2985f60c245444a27944e313c17c8c70944f0b741808c4505f6317a50ac40b173d28461f1841c858f276c03941918322299c53d817914e106461638191030a2e12163cb9702f62f620a9c153058d271e675841c937314544e349b587fa26d44dc83f70e26282625e89ea8b2709dc2c988169307163c4c149ff854615da4fdc15102e527be23c82ec93d7162c4a949e781660dba093c28d024d1b1e1fd86c684af0a4c5a4424584ae01ac2548245038510c648a84308bd70a3c2f542e185f20b82409ca83061e2a721d3c20d074e082a37cc81315ce073c57b45a7820e169a07fc0ef0a361be442040a9802e003405440e581ca03fa46ac8d5179e060453a48d5832e23524efc45d05b5276e00b800d0141275e243843e939f29941e341ab8356129a030c06105a9272e4ce89a19506268454e42f388520bca4e3c27d0ad526960a389a482ab09e40df8155038526f632f81e50cc526e61fd83fd0e311fae1fd83fd0fd50e4e1c9810a936b0ff41fc870e90a707cc42949b1862e30f228fc4bf0a3d231646289ad832e066c4ec49a9807e343a4cec99d188e0bfc63049a5829606fa4d0c2fd15192676185831718651bf61fd83f70df9265e56d836281ff0e5c07f499388a21154106498f88a6343a4c4cb5d184e087c5ea47ef87fa0fe41fb87ee80c3011403048dd87f20fdc37841f191ba07c40c1819914d107c646e8a6f02fe29e207fc1f101fd261e1fd83fd07f21fca49ac3fb07f21dea3ffcd17098d1ace13c86b28ddb0fec1fe83f70ffd10462088c1c807700ec37648c798b231b41858a94901f11641694035806a1bb2406c80d101d1ec6132826304ce1ec239ec05d0e5300dc03f41c5806e1dca030c279007e010c0e2405f80be018446347278e4e1ca229ecc910a7a0972394c7290e79204e0e881cd17e1203e40981e5101d20360f481eb10191c9e0f481eb0e4d1ca60f287288033006400680f2904b142c49a465385120a1c412415b8b7a056c32983628ce307b4338496d92da22124c2c00f001a031227fcc8b09fe0fd2111c1ed051a088a4a8c0f712a1027e13f809e8a330a3c28c459d853a1672476c277052e23b24c1c27703ad072e0e582208ce3067c13485a2887713043384435886a10ea1f4c28107d125fe2978ce492fb12fc4988564840707b4101497b8a460f324b6c235112125a600682da92cb00cc0514961897a158a261c4c312bb14442b1495b88f210fa4acc5130aa5254e289856292a30a3c29286450bd9038e29880e282d305a40ec494383ee1efe2858cb68b3b173c32787bf04a2167229bc537020e167c16783cc8e230df4388493f8a2e154a142c2850551167614a859c8c930a34324493d808a2ae2111c0f704462f1c0914873927a21cc11d8886927b08dc11c887692730a6415649358a2e10fa498c1c3037e00f42fc492d803e004c051492b858224ac0c7818d14f124ae0c582c0924300f401d820a8adb15b42f7451f84fa147c2b5491d852a04922afc2e9067106be0d7855e9233132405681dc922f0e3c16483aa922b052c0a481da922715bc14a8b4e8ae3077c0ed806119a51466292857082d707bc28c850d02d524462ad8cf08427156410946c584fa1454362490d8a2a15fc67f40f18a3603c23dfc2950b9e193c3df40f181e2322211ec5d704792426106845b0dd1241632a8570920312f42b5456d8c9e15b247ec531045923e624c85528b0f0a6c2c348f589a615da309c4bf0c2523c614c88ed8b26)) (q (ReplayFast.packedGroup 6 0x166425681eb1129013622386150c561b7a014c4a90992000c003c37109e5000e0008003005212a402680e103c6284c00388ea83c72aac46f83311606138c038807780ee2862070c04d000600040708a13000229aa0e9c9cd08f606144d5415d830a26da070caab135901de01b84c9006a096412787290ee626ac49d81e303a61cfa026c003005212a403b808b006e0174193873d019a01c402682f302b9022e24488c480ef0004023c199139900a60008029142e13ac50e4029828e0ad4555804713f228e422d89d7136e0604475803700ba0c9c39e802902bd011e0a3804713ae116c673832701a5011e0c1819b11a6001e19380d70e79000e0008a0b1556001a000c00100ee000c003ca2503322742001c0770002124422a800100ee156c2ac8147000610fc23d89af02fe2742001c0150dca000403b800306ba096412381c313a2007412c824f032e05fc47189af01f2077c5024003800201dc2708a2c8003011c01a80070006136c270808b068e00044a680e7138a05fc4f4408b89c22942001c04700060d1c1a4808b147202d448d408b800e011c0018349011602d426e89268117001c0238003069203842348347006a10e41b383208007001c03b835d006a022c00180b512360b8c07088fa8007022c003804700ee0b7401a844b1472246c000894101ce26dc0c088eb01920ccc0e240018892013c1b3837905c21844307800305b218542c485b9000202dc21081e50959112e003808b006a038421c83670c02215221cc1991265038603b82dd01ce10e401e81830336234c02b80c901c110e60c1890685c70b74171408b8896011c03b835d006a022c12c824703860b7421c8a39036a0ccc41e444b808e001c01a84dd0872290a081c941030624ba003c047006a001c0818a47016a248c2258a3d087311a422284388897139c52b4103800e011c01a8449068e040c4798049004e16cc1614103808e0d1c254800700ee0d7408184f285c70d9c1714103806a156c12c8559048e051c22a8b030b6e0d9c4a481c301f3015c01b80c919b204b4669400780ee0d7402380f90206011c1b280b500ee0d742ad855508b6131c0d6800708960d240cc890a88970d9403b835d05ba00d4171c3331145001e003891a820701dc1ae804709e603e61b280350ab615640a3845501f21b8c21f40f986ca11ec22a80350ab609642ac824f028e123c2db83470692112c4dd81db039e2172023c66113f2011c4fe84e7140d011e03b89f1095628041b284ab140211b403b86050cc227e422a89f106ba00d42ad8559028e16dc07c834b0c7a243c2f4808519560b8c4d380470092014c23d86b911b625c40648103018912ae30280e7134e05fc4e440f98cc227e422a807706ba00d42ad8559028e16dc07c846308ea11ec50089a7093633ca07cc55b0ab2155421f80f90dea12ac50384e1140211b426681c9039e28144d345b791461bbc2db46058cc227e422a807713e200d449b83670c1a1944302460d8ab61564655860d134e280466586e389321b8a328c6510bca28042708a06917b269c0c389c890ab013c1b38ce286a328d405a83508e8728e42a180a48c17292c05a89248b6f123c21f454f89320cca248c4e71459112e05a84e7124d0f661a383490777258c05a88fe80ef01dc46283bb00ee00d41ec8ae50896153c248819912a9153e01a807707760f6457286610895124601a807707760f64572844b08d211142db444b93f2257c1ce811112f20ed44c5841f160d0f761d98c9908e10f661dd8077006a0f644fc8a3f148a112c1da8b070226257a1ecc3d90332278a1ecc3d907ba0eec01a84690306269c1cd898a87bb0f64088896b030e25ba1ecc3ed07520f6403b854e87b311a41dd803514ca0f6424883dc87b30fb416e83e7077629941e480350aaa181c658860b0cc20e6c1ec466183322722305ca6507bb06644b743d9876a0f641fd88bc877701dc518819913a90c864a289fd009e111430540d393ba06744774077893201dc06984ed064211ec0c089c48643115401a855b0ab2051c335843e81a7033c06a84e3049e09640ef803501a6248c47d81d106d62172069c4e3049e09640ef8077006a0fc412383e707da13a40e186e5001a2814069894714020f7452340d38cc20604497407789d223dc22a82dd0ab609642ac83e7049e0fb401b83311606138c03881c500fe016439481e301f211dc03b407184b2091c069403585ee01c419083bb176a00d43a184ed14a51d0e3a1830505fe27c23a1c8e305f2236a01ac07105ee0eec5da80350642237c53789ec87770c84038803505ee0eec56d874306bb0fc41ae80b506b50eee1dd8321008203bc2f3474389da29521ddc071006a0eec49e8a4e87770fb41dd4321864201c401a88eb14260c24533432180e200d4190830b154d0c8653d88de81a7034c0e1415986ce1d0a038c24f02b2015c02c805b003a00d42ad82590ab209540a38071064224ec4d5897310aa284c22a843f03b211dc0e682331436087c39d485582b200d402d89ab030e2152190c15900b60c841838855030e26ca42ac03514990c860ac824f00ae0f9c02c805b006a09641f681d90642283c23b847500ef0f44127825504660f9c095807712d605fc4b7407780ee24bc0bf893280ef01dc4d189c3137e0ee410e81d110a901de03b817f13c1) (q (ReplayFast.packedGroup 6 0x3062047cba303163002045c2f7002a0074001807f019a022c5de8bbb156e2b7c0da836b0d69022e0bb818b011606cc0d88acc811710dc00e82b50d6a0b7c35b85a719f22f52042c085187a0bf4636408586060be4623406f81ae01fa001c2b3056a01bc038800309da28a2038c99d06120c7c18a8c3480df000c04284ed00de01c2042c2b3056a28a2037c2b5056601bc03bc2fb060e2a12003c513000d012613885868007000c02440318062054a038c2b505662682037ca7f009b0c4c5474049856a0acc0248a83151a0be454a4049856a0acc02482b5056630f417f8c588007000c15a82b3009901a61a586ee809b013453f83011501013618682fb1515012618883051865000e18a8002808f09c449c40458cee011415a82b301ae153a022c2b505660e2419a403b86fa0d8a01ac2890551009e09e866a800f0acc15c83a880070ad4159831b061230c2000c0070006274400081991449000600180070002274451b847b02fe26ba001c0270116000a014c533078d009e000893d07da0cb42bc8ada8007000423085bd04b2091c001832d011e036a001c03b000228dc23081470006009c55589d702ba23aa013c04711bd000e00085bd04b2091c014803b0006000449e802715ca28dc0fc803507320114195895f11d60f74520848502b9011600084610b7a0964123806f01b500ee0018001146e00d402288d700762764555847708f60cac0e989e514762b6c1cc8470808b000c0008a3708c616f40228035065a023c038873d00fe2b6c4e680590732262c4b7403b800211840a388d7007627344eb8189134500ee00088d70006118415980350ab61564024803b13ca330423885e9073218bc571818906a6268c0698ccb0bfe278201dc001146e12140c189a2800700042de8003000227545da832d0656239c0ce8a3080070d541a98002804f00042de8259048e009c014cae306aa031a013c001127a091c12a8ace800f001c0008a370052121401340298052000449e80070912186a014c007091200042de84610566156c2ac8adb15c600a4665872a8053001c013c1830332268a003c0270002001c1978371146e24f423085bd0566156c2ac89d902fe26dc6658485044e186c5714007804e00a40038001127a16f401a8bb515b600ec2608a16807703bc1cc81f9048e095410784c10e86258c1ee8a348053000415d83231571009e0008027005200ec1578001146e011e0e98a128077066c014c001004e11840a388df1556275c53988ea804f0b741b88001146e1184159855b0ab2009c23d8ccb067200042de8371044e2ed2013c035000228dc013802905ba001c1b885bd007611d451c84c106722ed201dc007030226ec4df80b50b62241a014c259049e234c475847503b623cc1b281cf091e2172013c19b14e5001e00084a9056611840138029000e23ac1b8855b0ab2060c31988d2800f00a400085bd0952096412381c3146e011c003848100760134509403b800e00042de84a904b2091c0e1803b146e1204014806906ce040a034c001146e001c23e84810b7a12a412c82470386011c01d80d10222093c12c81d907ce09541f6812b07a208cc3ad806902b2073438f877d01ee25aa034c92f1252087c4a54007895200a4003403b800224f402282b304aa0fb40a3803a808f00042de83230e7a026c5da403b80ae03240428cd3197603f401d80de805300042de84a904b2091c0e18027146e118c022803507ce093c2ab8255155611d423b847b00520cbc2da8adb013601fc0e2805919ca04ac119804700ee0d9c1b28948808f22a445588891072207a014c8df11e6234c24d8365039e33d4655402789520dc40008a37004e2aac23f84f2804f00042de8259048e070c51b8035004e11d423d848f176a026c3b5802906ca02aa014c181137d009e00085bd04b2091c0e1806d06e228dc01a833909e62ed423e809b03360f9c1f683c700da0dc419c8a31142629041d9876c8007096412381c2800300040138aab005201b40348002804f00a40008aab0336071a000c001004e284c0cd8028804f00a400089ed004e000c01a8047142e11241a382c30bf618d407c81ad1a0a038450c40f9800200a422a855b0ab2051c372801503a610fa055c9ab030a2732014c00306e20d7400080350ab609642ac8247028e00a422a8aab13da237c5818047142e070c1a380e1143216dc07c80aa81c3138450e404780022aac2738a1c805300a402340ab86d224ea023c001008e284a026c183135500a60a38029009a02ac477845b13ae29ca055c0ab01c206644ee40e1856a156c2ac814708b6275c21f847f030626fa055c147015627f422d89d7117902ae2328003006a1114245862b0c2a02ac0f185db01c2182c57283ba83c70fc41f383ed06a1038601a846500061114245862b0c2a0e841cd82bf02260f62026c029056a000c1b8835d006a156c12c8559049e051c51c89f911d602d422d891b13ae10fc1a489b708fe28f40ed81cf10b601f43a04029856a000c01a855b0ab2051c01488c5009a27e451e847f087e117c51f8a31088e17f42e18111022625e44af89d903fe2ad2026c661009a01740a389d708be16ec2438ba1194501360018347088612a415a837106ba00d42ad855907da051c279847f087e117c0c189c113660ea4223839b009a17ec210863509f2) (ReplayFast.packedGroup 6 0x52c0ed81d909920572131c26304ca1a0214cc1ed12a106360a48147030b06140bb818d14d100960128012816f05240a580b684eb0a0430941cf86d2073c366427189be077205bc2a3016d073e11c86ca832310340c841b5881a33b205ec5ef0b9e193c05e41b38b2e15f20c8c5850af9034e34983fb06d61a3205ec91d123215ba05bc4d703b500ae0a4814b054202f200fc3770da5006e2b681ce8027004c14c839a8027004c12388ca8027007c00d84990025006e0a481470371004e009801b01a5007e05b802b003e04ec32f401f84ea004c00f81b5032204ec05041918292051c0d9818502fe2aba015c14b029a097409d802a816f01ac05b8c90817b02f40ec40b784e20aac1cc81910276051c32f811102a202dc3338237173906460a381490372052c0c884db03b60e6e09d89bc873304ec332402b8026006c00f8117014200aa012c14b029a09cc4d2802504b9043e13980130296051c00f810f13490dae09e836b0cf204f409c84090cb10de60f48662833b0e140ce40b78292053405b436b8272163409e839906f20daa1ccc013003e02841f4892c86f3052c0a381eb0cbe0a040de43758afa0e0425e8bfa86d704f409f866886d308dc11d86ce86cf041c2cf4365881e25fa1aec52d0a4e08cc4f54357846a088a1aac4af06aa15ec1f28c9f0486129a1aac23f193d0ade15b8cbe8537077c14d81d886a701dc53f40bf83be245405f40a3802e0034051412386ea048a1a8c04f176a2102195c40f0ae90c864f3851c85e701ec03a802083a711f464f849d03a5018e03182ee85c7075c4f58241047e0f142bb84d304650b8629885508053102c1c780288007000c35942d9800614f2160c003104905ae001816a817f000c05f42bf8006191a15cc00310850ade0018538856b000c21842b380060d5a157c0030b490a6e00184fa852f000c63942858006135212ac0030c6103b600180ec849f000c68a42338006342a114c003097102460018090844f000c20a420f80063342100c003199507f6001850e83c7000c2b441d38006331a0d8c003087d00860018020831f32b4219834282d3103c2978574819b03343b94037806e057a065c03905a901a603480010332063c4c04079846a0a12034c06900df000403788d70316233a037c001031a065c4c04069819601a4088811300de00cc06884250a8a01e42a381e280f30fb41f383cb00020954123820b036201e40b4898c836300040b4898080f3093c12a8229000201e40b4896680f3000403c8169133501e610e83b710e101be0008255048e082c034825907e20fb40de84e700de06c40e985b5075601e422881e3106220d415e89f514060e7c4ab41e38002078a03cc3ed075615540008255048e082c2ac852109da01e40f1c1e3130226640ff894e80f320c4353895b00f1078e2ec81fd040225520e9c3ed07ce0fc46578259048e00040de806900de06c42da87a70756100c42241b189da0d7a0b4c18b02ee268a065c0011322062c4ec406f8002032c0378994819706cc0d8891e80df06d448140698002267c0c589e880bf0e3c1d4404580060a740d081ef0c52030408e82451242008402f8168804f009c0228acb068e2b1a022c34b069a30f2013cc6f159a0d24624400784ae189428e4003804e01141fe8003004e011400388dd0dfa0df4034400780de0acc15c8cdd000d000e0018027008a032c01383fd0089032e34380cb07ee1b9a003c0070d2d02d62e7864f190602d45d741cf84ca00d20e6c29f0af5071e04c81bc838b0e240ce41b98582062c0c7817717ad067624c84f6830b2de40c08a6282bb02b4489415984fa31e20a9c00104b2091c0df40db8546036a095c00115a1032e07580ca823f12fc6544103897a32a207ec281097e159207cc28117110386075809e81b7135c0ef40d3827601fa065c2b305720eaa064c283023d031e0f7829f11f9011600180450dd502de14b8228816b03d44bd40ab85360ab2037c409004e01bc1fd869080df0fec013806e810b0a7c445406f826a19da027c51b0c71009e0278499004d01a615b82b319ed013e02780278006009a027c2b505660e14199401d8a42154a00ac40b0791000e05a808500d20c0406480c701560acc00184e109ce310c6208015019603445778ac5009e17941b581d1010618fc2df80b6802b0bdc001801d002a01fa034c00305ee007400a806f01920bdc00180b5010a02ac00e801500fe0acc15a84e7186e138461c8c31019603445768ac306c60da403440c9816a021400182f7056a007400a82b305f60c4c18680c718b601fc068811309ce151c5648b2b18ba0d8c1d7839d069a1bc2063c00305ee007400a806e816b000c17b801d002a01bc15a82b3144d02ae15a82b3015630d418c8c3081570c1c1808c3e811f102c20e4085886e10bc15a801d002a0214000808f141a303c568817f17c5023e00a801d00060bdc03f80d7002a0074042842f086e023c17c8001056a0acc0dc8c1915a205fc5f3408f885e005421b8001003a0acc4f98c0115a2022e0bf8bde810b0ad40428bab056a062c6074085856a0acc045808509d2139c5134085802a007400182f700fe0acc042408b802a007400182f700fe0acc045808581ae0212045c08b09c60acc047408b80060bdc00e82b3011e02340e0808a811f023c17c81730316))))) (q (q (q (ReplayFast.packedGroup 6 0x10fe18f8313150110ee2468020887313dc27a848d02a110be241847706710186169845d00c10d961fd83fd0fc90cae1c7840f0a5e0d942c1842f065510de1fe83f70fc110c61e5842f878e04145bf4019995a006408a43e7847e2aca00fc3e7012a007a212c23b04721d2a210ca7703022f4a0f8c4ed03e1105e0d281c28513169c673836682030a2431181010c4d1056253802087cf0f9c00f440d87f60fdc3c143f182ae000a102c00104090fb61ca83ca87d315141e643e7841e342203cc26100f10f7625f8c8e87b306840de43c58a460f3a07ec58b050212fc12a80fc84eb135c13a83cf0a5a149c1b7814712b90dbe0c689fe850b037407d800b90f2002a0a9c4850a7d002e142800a817f0a142d0409d854204642608279034218740ea821302a602740a680c1017d09fe19984830d5909de20d8c4e84bb130438841cb87fa2012090c5d10ba6168c2f181ca81a7147405984cb06dd00960698785004a0f12069c0250e4202ae09689b4804b00943c280d3036a1d1409f8276804b00942c180d2804b00940698557024202ac08b827f07b21d1415181a104ba068415184d7079e324c2b88501090a054464743d9815604dc13bc1e90ec902ae209802501a604840a082730155009601283e90ec9009609b80250eca1ccc069812103ce1d140da8140804b09dc0698025136a1e1213bc3dd0f0d034e3c480d30e8a001c3be40d381a60f6408f827681a7034c1ecc73304ee04dc1ec40d38f0e09dc06984050eed09de13b876507ce0fa60f5873287cf0f743c3858b07ba1e1c38a83e9080e1dda1eec4090e290f660f5876484ef1c54204878704ee23c21e2c1330e410ece2c080f885c70e540104285850a0ff4171402b8056158a1ccc1b10a96124c4a18020870f07dc46642638a0610f428a81470a661532027c04f1082146c230854d11f206341a884cf04c616f21bdc013096e12bc1bac5330a520082142c2e3050a0dd4379840308121bec50486fe86eb101c171436b84ca03dc0914359899e09d2127c2c9049d0d162c581490a662342179c4d302d10b8e17182850d1e0fdc34583f90d120fec504869485c70a1409a867505c604d41fc866c85c704d408182e307f619ea171c2850ce90b061978c60857f276c1774285827a0a12157c4f5052f14240a64285850a165c157838103660f9414b84bd1412130c16082be852f0a5c204867a855f0abc33642c193520d6a15cc2ed05de10a400682d6856f0b5c02f42b385aa0b4c0068344850b0a142c882af05660dec1c3866c856704f4142841d07ca0abc3368817097a0a0c34e865b080619ca157c407052f04f409c865a850b04e409e867b0812196a12ac1a11261093e24c837d0675091e1db83b316b508ce02085e684532d6c5b183b316b9004e0098398841b004c17141fd80260dd20f1c01306b1076e00982b683a7004c17941cf8026074a022c013008906fe009895a8373004c27f41b180260b020b5c01302d506b600982b8831b004c159417780260aba0a8c013052d053600982848297004c12a40ed802603b20a4c013049d051e00982328123004c114406f80260242015c01303f9009600981e28043004c0d8401f8042004e01580130276053401280130292051c0dc817702961b341b586d500de01f436884e709da06fc3558151003e05ca037c149028e349c0c6806f1922073c14e83c4829b00940a48147037205dc0a685470419009611f8247004a05240a381b902ee052c27081db0789004e0d680130cd105de0a4814702ee05fc0c58b8a82ef05240a38b9d02ee2f721e8c17f031629821e2c3c5005707ac01543c58d7a079401541ad835a00aa0bdccfb078a2fd40bd8aa2878b06540be8a708777102c0d943af8b76273a0b7cbb302de15d21d5c4f7093a13e21d0c58d0ac507d60fa8ccc873714ac0fb822c8733144c2c589eb096e12bc2b385490482123465b81b086f3124c49f421d81ba087407d4375823602441224369927a0d8a1aec51b11f20d421acc5830e5e14c426784d305821532171c57f06ba144c1714355853a09440fb829a833b165c0ce42bf8b220dd203bc30900ed0aae186844684a7000412942758b020d5212cc24b04b100de22a803684c712d4341416b853a05aa030c80f00c1096612c82be84bf0ddc20b41c78a2621220ddc59d0bdd05762c08816821f144c14180eb199218dc1d783590191034e0d0843a816f0a0426285ac8133026c417402b84c6043c015826301322694140827f01a602dc4d240998056098c04c814b028e12fc1bc81c701a7034c0f484090d910266131815d097e1b5c2048685013219a20aec2630296051c0de80b7850209fc36b84090d0900ae131815d04be19a4015869f0292052c0a381bb016e06f20ddc1470296071c34282750376102430986d684eb00ac34f8149134a02de11f885f016e1b6212fc263021f04ec09b810e82bb098c0a3825f04ea02dc33c867d04ce057432e8409025a196212fc14b028e071c155825f04ca269425f80d28557051c0a581c700560aac33f827508121a82155c1470296071c05b815d028e1a6413a84090e01071e13f81c682bb05240a3815d017a08fc0bf818b134a06e42738b8a84c7052400986ab03d2197c351802b016e1a6c35d826302ba02f414e82390d5102f605e86b084c704d4131415d8292) (ReplayFast.packedGroup 6 0x6a426b827b0b060f8c1b784931a2e13c2009c013086e00ac4c3838900fa0364054838900fa20fc2c580c90c9a0712009c4370056261c009858b13d6144c1aa80c9085a075c11f824305360e4459f402b886e018c044824f005502d607f84b90f4100ae1c1802b07fa03b41958583016a0f5c0e540b598e20fec3f583770ff502261c184c500c70ff40448063086e282405a40ed8f4a079c3dd40b5816a03b400382a481db0fec3e340b587f6202a044c06305622032031c3fd086e02241c1806300fa0b24076833b066a0b9c0ee84e108b5018e21b80ff06fe0e0c50481f100c60404238828907f6202c3e987d900f208d42f780b5017904061eb84ca80c7018c1fd81cb10161fec14487d90202097c3f5447183d61eb2031c3b100c6131c23884cb83d61e92263c1eb0f5111c61bb847086ff0ff424e40ed80fa0b241bf8917066a0bac07644b587fa0fe43cc4437886e0ff425a44c581b606a414a444f847606ea14ac4d7052a160c1a9844f06dd130e0f583f90f4d069e11a81a68973079c0ac44b583d60fdc3d544ad890e160c3e38c7f0fb11276158849c89571e8c1c1815b13f512760f58790856304b41fe82b1025e1c12158c3fd026204bc158424f80fa093a13ec5ed190a01e20b5c259094d03fe07f827d026a05aa13dc58319d105ae13e884b0819045e074827b022e07bc14e816b185d09f6376827d0b1631e21a9c4d7067f160c27a40b599ce02d2158c1eb0e15069e07b812280e316ec0388cf8818333e40ee40bb98522f0c0c98c76812703043ba4089834e02ec19f8093011101de2dd82b080e312141e6404d93960d4c03880770099126e1828c6082d724440b5419b83362322248c9930dd110b621684290a7d097604d825c891f13d427b848d012112063f680070fe90b661fe83f71002001c3fb426387f60ff43cf425b87fa0fdc3cd41cb87f6072a0acc15904b6056439c425b826a0ff43da415984b60fec09d81590e91096e1fd825a810b160c042425b84b6098c419813507fa1f1a115c4990455098e0558481091e098c42c81eb1059098e28a827d1202098c16c86c509220ff43e488390f6d124643184070f85123e40c87930a2a09f448084071029120609a825b8156104c12d814088eb0ff41fb87c088e30b7c62c445d892a1bda21fc7df06ee1f6a055c12f01550da604d84c1132e0262152c1e70f51068e0d18d0884d314ac4a142038706026c2608369013106be0f682690be206bc2f08202852b160c26b84f684570e2419c41af8bde17c42e6864b035d056e1c1815a82170a4c1154011802200340854293852610fc1ea4293861a0c6418d8a84851f2a5c4638307151508ae4098a94841b010c16b4189953e31d40c48bee83cb1b0c4ef415d88fa0082093c463024e057425e89b882bb04bc0ae812705b2162c09d81e5051e145447c826304fa075c1158821116622d410688a68457049c0ae82d90b1604ec0f2828f0a2a23e4131827d03ae117440e889d1136224c106c0f70a4a0a920f2c88708ba223a0aec1270d8a05720e8c4711141049e09d812710760744157847483a304ec093883b08ba211a093c13b024e07ac43b4127825e07940098523141208340ae858b03ae090c11f822b019204ec240881d113a221c0f6812710ae21cc14a84c9104d049e134819f052617ac2e881d1024d120622e8821116a0d5c44741e589020abc09d81eb03ca215a240c13b09021174459813508061fc2243c58b097a158c2848817047e130c1ac818d11ea0082240c89b07fe225a0aec13b1142117445c402b897a16041ac815d005608fc269857708ee13ba157c58b097a0e0c26182af0ac50d562c5829d13d6075c25784b706aa090c0a587bf053511d60f4882a88e3001c44c4295852a03dc29286450a310a0e0c6854a807b0a0c662803c88c7162c07c446183d6213a22ec135080e0aa60f587ae837706ec15442d98b160b62222c4d7079e14b436042ed892612ec27c406380c60bb221ec52506ad0f7620d8c1a87ab30fc6368315152d018e03183d486a7272c038835287ab11fc1c3cce703b90a961ea82a486c3124c010428d8852134c0ed40c78f7a079c3d340858cae021414680c685b309f428a843d03de2422115c22b12a507f62c184d70e5e1752060c4070e2501be2ab82a30182068413c80db176202ec0fe806f06c20b6212dc84b0e9108ae00984b7095e052a0d6c551045a08ac2468170808b06b412d804482b3163c0ac40f581ea2042149c2930ce10dae25d86ae851b12040b84207851a0daa102c20704090b0619182c084c7162c131437b8b2e23e2027c583009d0d0614083dc81fb20cc07e42758afe09d2179c58305e50ab6295838682470a1c091404584f20112137c51f0f9906ae14084bf0ad505863db80790f6903261bd89ea80830d040d5403d82c2010401e80c883e31ec4222826e82ff07c40bf427384e60ab4125897c83ef07dc010445b88b62f740c08a7c88b7065c51540658a6e019222ac03905b5114659981871625066e0cd818117f1083e0ff839f10dd007e0888113199a007a018c34d0061037e12880df041d07d61ca832480b3016402e8b9e821304240fa44218856057a0d8c1b10a9105fe210819702fd112e01c89de878f2b4c1e3401d99c200720bfc17f14d9111e1fd83f910cd1116136826b0fc9)) (q (ReplayFast.packedGroup 6 0x69e009884c8347004c423419f80261eba0bbc0130fc505d6009880882cb004c3f4415580261c5a096c0131175048600987f8823f004c44c41198026219207bc0130f8903b6009885681d7004c41140e1802622ba064c013114102ce00988c28157004c3b740a9815202ac059817d16be0ed460840c78326061c5c340b797ee2f240bc8c2a81672f441da8b50815730840be8bd481532e4c2ef8b8e80af015c35f408d8146023204fc14d04b2077a04dc013027a227a049c5590ab60082015c013006a04bc40e88770fc609ac44e8857052201f4049883b033e02a401588868127004c093889f0406101444b407d806a04bc04f4035802604f409380b3006a2304403812f104601f400982870b06049c44280ed1122088c0f680f70c92148c2e983cf0bc60594110407d8026078c20188be806b004c09e812f016600d43e880131036220c2c1887f00fa02ac0fe80b70136024a055c013106e101c063407d802621fc44185831102032441b81fd040601f4049c09310fa02ac43d40c980260ffc063c87d018e079c0494035802602cc2c1813d025e1024401879d08021ff40f187d7002600d41ab83c50f8902a62c180a88167004c09e81270166032445b8013024e080c0f5884c8193004c059813d019222e410184608193004c133812f0ca6032407082030812004c15440e1802622d4458882104fa001c11d888f03762192064c01308121f42059c407002604f40938405100d02ae28e82df06e602cc1b64079802604e409680e901921d9c3918013050e1e2c07087350ea6011c01280ab01d617cc48b850505121d7c11a81af00f103a600980e90193011c064410b82160a4c08c83d50622311a08cc31d1361045e10a838681ff004c3b3873503ce1d1a070c11f01c103b6009896c81c304e407680e1015503b600980e9827203fc3c540ab802602ac3c540b58cde008204fc01310ae074440e4047826e004c09c8767008e004c05a80e9013e03b409c80ff880a1de2076c0ed027202b2076c0b501fe045c09c855d025a03b205ac13900261d4c09b8119013a02d4009875f04da04b40d387228233027405a801301fe04b43918ca10f1a194c136844e803b1264090801c816b004c3c58155023202d409680130e4610f43af4155825a004c0aa8887103a20e408c4155802602d444f4119802603fc08c8155118620a400982611942069c448415581fe004c13a878c8233004c44f8275114103fe09c80130e8e04dc00981e90ecd03b600980ad121a1c8c3af88390f1902b6009878a815710043c0409d80261d9a031c013008f07ac39a4013815603b400980ff04f20684031804702320a84109861d013a05340ef8155097e261a023c01300c602ac02381748027018c00983fd07f603b438c401380260a0405680aa82eb32f4076c06301da10340ba8934815b12fc12a81aa815702ac03189b502ee068c0568175088d02b609b817703d202b20d1c40d02ef05dc00984131066162c139814082ef047c009417581c2004a0b4c50d087505860a5855082b712c40bb88d1073105662a8855308be0632092c52f0aa102260b484cf05e6103c24c849305c60222090c42906fa1172054c72f099e02a4298829f19420b840d6849303ed040e0488102821f0b34356410389ea13e4080c4cf06c100d632480f704c208d40f6803481b7090c360407d8712126403e822b038a0cec17689690c9902de1c48499038a0bb405b40d98a5a23d204dc383013502de1d584d3031a06c204dc09b0982080c1af83eb0af1018e1fe813500c50226297843102d1018e031801303fa018c044838900fa160c24c883f05c205d40cd408980c6004c0fe8063025e004c1fd83b304c61fac4c387fb0f8e13041c183770642132419f4063825e004c03180d90112068409080b704ba1bb2044c3f90112097416c847480c70fec1fc8013021e040c260809b0706036c1af83eb00c606841a08100821f004c0fc810f0406048607e8986821f07e408783f90026080c044410f825e03b413140638af2018a081c3f9130e09bc3f740d9896a097412d406186a2018204cc4c10132036404d81d482031f4c3f9827916ed03b6231801280c704bc3ca80630fa9036e1c1836881b3080c0ad40a988660a32049c15910a100f604a81a2806b0a2c090401387fa0fec009803d006a04dc4c18718807b004c09b86ed00260fdc01a8593012500d609d801387f600d400980a90ed1004e0098035007a032205dc5330aa100f601a80a90026071c3b18013029212342c580ff007a0f4c05d40c9868a0092054c3f903d602a401a872c816b162c0a4848d0a6a1542054c0a9006a004c08180ad87f61da2054c1eb006a004c05483fb021e1cda054c1eb006a0fdc3984035826a004e1fe8013056232f2009c035015200d400987e7090e0d92009c2b1006a1e5c00980ad123a175c32a87df04ae1ee41578364806b0ff426182b1197a004c05680ff093a0a1c09285cf0bde00d406380b503d201e40b084ad03c610043e04035815a0a1c09285cf0bde03fc0f587a10f66098411d8034818f160c1c184d7079e149c24740138562104c0098140805707b411e864880270ff4015801301530fe43ee402b87fa03fc00987cb086e093c21f84aa80270ff4009802b07f2031a044c4810f79018e0ac80070f9d004e21b801301b6) (q (ReplayFast.packedGroup 6 0x3dc624819d18a103de10a801918e903860fa81ed189102b612e80e10159038e21582d10685026604c8c4f18e207d45504099813231140f68a888133049400c8a9a810b02140f1826c810b02240718ca1010a03f2037c06f00f2004c110827b033e0264363406f824209cc0e2806f02ea001c07b406f81ea05dc03c827b033e022401a806f03d203da13dc0f503d605da13ac3ab0eba0472139c12f00f109860d7840702ed079e02f841b04c209cc0f281e718ed09ce5498c67033a319205ac151016901d61c4838500f1007e03d8075003d09c6532807084cf2a240db8a9284cb2a941038a88847f0f6411f8ca484c7296452d81b714b909865508aa503c22a4a082c105142908166448393075903ce10280f284b316a40fb4255881632e2123ca110029090e234824183ee1b8411142298452090460783b9184d09061da82468357154413f81ab089610ba08ec5530aa2047427b415d87ce3292023c011029601e420580250812011c385411d89fa057208dc11d0236074a11ec1dd0e4d03e6125823f01f108e617b848a84270bdc10941f785ee07da11ac2f7058908b617b82c284470bdc1724019862a006210ac3170031081e189801883eb0c4400c41f1861e00620f6c31b0031079e185801883cb0c2400c41e1860e00620efc3050031073e181801883970c0400c41c785fe00620dcc2fd003106de17d8018835b0be400c419d863e00620b7c31d0031059618c80188207160c08141478b06051a0aac58304a9054e66a816e81b3160c06c414b81361da20a4c453036d051e15184448007024c0014141812606e2092c30d003102262c18089024904de0f581e9046904c6672838f078d04a629483ec8217341c1fa40ff826a04e403c40f1877e0f0c19240e982160cec00c40e186961042000c001176a2b6c1a78cb881b707d4048405f8672017c00c40cd8736027a056c25d157a0d1c55f404d809a006204ec2bd003101e603180ad00f2027406680f10802079a066c09d0157011c012407980f20272054c4c10702271a04bc4b3099e13d200cc019012e04e409b801108121dc204bc13d003302ac00980e1026a102409b40118aba03a400d813f002200642ae80e9003604f404b8011091a124c09f858b01fe10741f280a9028e14242b3823f04861b0439340a98742327c2848243082900662ae80e9003604f404b80db0e4d00462ae80e90036162c09e8133012e190407f8ce10aa61544288814100320444008802506ea12bc27840118762054c00881e1125500662c5855d01d2006c2a885530a220504094895902620e0416984190272025c670813f027a04cc32080ff003200945a681530152045439381dd130a0332054c1130d4a0134054401982521574074801b0b16190407f83750a6612bc64f8243094e0fac1e48b91003105061ac818c8263162c07f84f6815304c40548237047221d2094c55d01d2006c07f819c81b703a407f858b09d2123464f823f01b503a609484af096e162c0b080e90252162c274848d028e284415640e98282004c09484bd01d104a665481290283004c04e412981fe162c278848d092613d41d08c9f0a12150c120823f0486008411681ad03be010409440ff82ca004c07f848d0292027207fc1410b1613e42ae8165003623b425b84af029612fc009858b0a96055407f41ab83ca1ab20b2c1ab02ca162c0e385610aa5071e0b2858b039e15420d5c1650282162c27c4165812e136c1d0859502aa04f4393414189be15740b2801b0716025c0a0859502aa1c9a0b2c14102aa23b40b2838b012e1c9a0b2c01309be32a404e414189be162c47c814082ab144414b41418b1625841d08013071904de0b2813d0e1904c60f8813d0eb1048e16b8a3305a903f601a814081eb04dc07a40f9974a0f9a07ac13b013b03e404e80f501fa08f207cc0ad0812055204ec1ab01f204c40f5809c81f3050407ac15501ea23b420480ac81eb055405ec409003501e609b80788037018c0e5858301f202b40d880b304b206c40f68239025e03ac09a822104ca081c00d8123017a071c29180f48397018c07c80ad042a098413181a70132088c1ae83ff0395098e0f581b084c306c412cc1e90455085603180f9015a04d411081cd036106860d080cf01aa09c41f381d884070bb40a68438839b07ac0d3820304b103e6031813b0159018e0318013026e05540098593080e0852031c013013a162c07c801300c5017e130826704c607345464043856e017c0218c8884df12342498092824f0e74093426d82ee075e20181d684d700e4677423d813a07a411e41cd84ce0c0c54e416f839a05ba133c26104c60c641808a8e84c70c7418d849a84c30a3c463831f0612316a123c247182d097e5ed817d016d09766028c1d06922b0201fc03f0be9067e0cf813d0e090966204825884b704d401541f383e6109a12cc4070445095e0f581a684ab149c28686dd03e6152c11f8490836f0cbc01c8d0e806306dc0184127862632742ed40138026049a127c01307c108f60098746846b004c415422b802621b2111c013116d08860098806842b004c3bc421380260f6a0fbc01307bd07c6009888c83db004c44841e780261e020ebc01311350746009886a8397004c45f41c7802623020e2c0130f3906ee009881c8363004c44f41af8026225a0d5c0130e69) (ReplayFast.packedGroup 6 0x1740388217014e2bcc0258258814f0c9c19480e709e502860cc8b28800b00240cc800480d30284053808706b500161d88111065201ec193801b011e044c002818b1619001608983b102220ca403d83270036023c5988b3700d22ce41a38aff0236017422f800480d301a41554005966e112417483b102562c5410c805103ee186430b86150b8a0014116408f873a049c01782130c3218542e08235088211342248b75021a2f12004c11102260ec4047807b01b60ccc03780f1020e042c1ce8127005e084c30c86150b8208d4220844d00122db45d6810d821a2ad2004c02f073a084c30c8615046a1134220841f0c2e16242e0812704460024029863b169604360fc815e8217066459d4107811e036c199806f18a6023c06d833300de0ec40fb86170b1230ec08883b108d2088c0298b6881e3023c06d833300de044c1d880e9985a2c940938c0a81b70444003808f03a600541f783eb079a036423b8331018e01e2047c111002a0e541f583cd0166025c06b80d9051201dc047847707d201e42718c8d03ba124c05ac0b50e4d023e06d806f00d7023c0b2806a811f023c0e581251869023e0478c3e81b7036403c80db01d2081c63340ef81b603a45978c67049e3192032c3eb00c903a60dc81b718ed036e61d811703c2314a049c01b09e5023e0db8c5a80d7034c0f08207186101a664d81f680cb03645a0814e8037006c088806509ce1724097406581aa154c22b803480370364074801b00d6017c032808f071e01a4192810b19b5023e4078bcd04d601a4078401b803601ae273808e803703a422c84a901b2017c2af82eb012601ac06d810b05b60e3c1fa849f0042041c08a83cb01de14ec138801b1255041e1c780b301b2043408382f5040a0ebc42985f91255042e06c800f04d60efc08540e981d2139c24c809880c704d409b81cb00c504de5ff81b7181904d66078c19035a3002069c0d3187a30cc0e78c4681a7034c62c81b918d9034e0d681f118c1001e069800681fb03f40034133942a001a097c247000d02a60548006820b04140034015802a001a096c255000d047e1dd8006823b2844003411987ba001a08bc277000d04061bd800681f306cc00340f5836a001a076c191000d023e0478006805300a400340eb938e001a06cc40b000d035e09e800681ab165c00340b38266001a04dc381000d01e620e800680df106c0034063824a2ff202bc0070816023c2a28130809f11e408b404d80ae334a022c337009900ae0f38006802706140cb83d0800f03d4003802b00f2004c027810080570114044807901ea00ac12d404581ea001a015c079027601e4009802b06a6001a015c079002600ac06c813b000d00ae03c813b1942001e00380ff0055006e49e823301d1001e037806300f2026c0e6806300f2026c12b80630166006c13980eb025a0114003822a80df03fc03740d3872e0052067c0dd04b102461c7809102a2345c3ff8093093e0bc2063c49509ce13840208140816f097406380b68193067400c8c52817b09945504097827e03d2042c1ed0396049453f407d982205245fe406580ca01f4511819d11c101f60f6816511d101960ba88e480930124008877a809301e409c84090e1d00d61d5811c80571024037401387160e0c009802b027601240f580348093068c20281a6806b06bc20281b0805703540678035009200ac26b815c805701d41c180d5006a07045da80d70056339c0268061968a281400680bd0bcd00d606780d500560e2c26f84eb097612cc024803518d2076c0a9886902da00342cd80f8800709e412281c309e209442468002805704d41c580f50342012401a804f011200aa024c38b01ea0e0c1b880d501ae04bc032807d010a025c0bf807506ba018446a81e90091025e13c807519ce025c0f78221009a02f60f7824509d211ec13783e702e20e6c1f8409786d601d40b68b45001a0b5c026407d81aa032406b80cf070601d40d08ce7012d01961c5813500de03d403281a100fa0d9c05e4065819204d406b80cf01aa0e2c07a838300ea339c04b806500f9025e03a815d047e13a404b40c981ae035426f84e509c6032413c836b03aa070c21a81a50402066a064c0750706035426f81c1176a097c6738b7f08fe0684006842109b1025e5da804c810b03b4064811f01a606ea024c119013a0742001c157000500d603c8097006a04041c1858300921d74042813504c2160c09b814709ae06a41b74103838e313c0e28aa0820300d404b81030b06055427a84f909a60402081c035020601240424103806a025c09d815501b204d40ac85830206134c2474159812e04dc13040d9828e128414a4035826a04ec0378089006a075a04bc13501ea02242c181fd00561d7404b80d502b21b7406c415984f2160c12483e7037a082c25984e902b1025e2c18097031a04740b4854c81b30dac122827901b2000c0a888ac837b0dac13c858304960f9c0de84b309d20824141425f89c6035c0264085826a021212ec25f173108865da83a6841b18b411c41e384322dca0e3c26703ca006461d41c5838e31920cfc19f187a2a040f28c30833f067c00c81c718b1067e54581b7152905de1788b4c81c704940fa8a9e802f08341d2842901c6005c6564175943e05bc5174121953e077c631410f8852125c08740fd881616ec1d7801481ef)))) (q (q (ReplayFast.packedGroup 6 0x4bc0138bef16a62fb4221805308d2088c2f4803a804f009c5f48b55005a107c211854117ee07dc0ff839f0a0d00b601e85f6804f11a40fb86170c121624317822300a62d5c2218238803f2c4c57d8b1500a6090c0f040158222035c002802f0045002e00480050222035c01781330292044c1d8802700162f5458e8b5d181e308403b80dd00a611a410b801e8017044406b8005005e001c01381d30102002400a83ef026605241e682bb02260ec4018807d17ae2c7c5af825300ee03740298b95042e340c0a1802d001500c608880d7000a00bc004803100462f42018c11101ae00140178027065a006c00381d3001200541f783eb079a04cc08983b108d200cc03b82170082112c22a84410062307c5b08b230bee014c30f403188d2090c029803115f9010636d848501b20b2c0a084d1008100ce1d88b5100a6090a013c009000a044406b802f02660524144807717aa2f440f08bd68013044406b8005005e04cc0a48009004e00cc02581cb03c20464616404b804e00241d8847300aa0902019c02708e6015400483b1048200ca01ec607196207da019c0270012001408880d7005e04cc0a4803902260a240f08adb0b5e00cc0bc8b4a806708440b1821902f202dc1078b0c804f001408880d7005e04cc0a4802700662b6c0c38179175900ce0138009000a044406b802f026605240898033030e2db2019c13302920ec40288219030e033c59640278012044406b8005005e0f3409982bb02260ec458c807d08d6009c196801b025e304c22180310a823052018c39f041a084a013cadb02fa2e3a004c0d7000a00bc0048027181d00be01c805d064601fa013c03901b2009c03f805900ba05240c38c60804f061c1604009800a044416e8133029200240258b5c8013001408882dd02660524239805502260ec4004802704462b6c0c381791771009e10c81630c0e21e407d80dd08a10026002811105ba04cc0a481831841001608880b301ae0014004803300de00c4032802f004e06e45b98219184213a42718c8d1846309405c8aea804f00bc0888005004e00c4032803d00d208644bb8975009a2daa034c02f02220014013803100ca00f44ea89d3009a303a017c065006200cc0378009000a044408983b1064e001c0e98081005e2dac10c8c0e805f051402a84730446180c0f18b1d16ba00bc06e80be80cb00cc0378027000a2fca018c03300de009c0028bf3006601bc002811100622dca026c06505e100c60a2803300de009c0048005022602cc06b83b100a201a41448b35009a01c43ad8c8d006202c438e407189c632340ee86f90e7501a6028814500660024002811102260ec41938331000e074c040804d163a061c599404d805e0a12025c18716dd00ce0888033012617241f4812e807b262410c821b16e100ce00d811101aa13e42e484e1025d00c6575818715e9009e08880770512009c018801b00660ca406a84f880670a2409784e1066500c6088807700ea0a22013c11100ee009c144832700360ca427940278222008e2d38076803f337c1114009800a044408983b118022d9459380dd0046009c03b8289001230cc00f8053189603ec23688790c0e088a00fc02701ce007a004c111004e01dc144800906520c9c0738092804f00140458c0080472d9410b821900ee2f7a004c0051802035c004832705121cf42dd8ba302f22f7a004c01f022200145b28af10096300408980ff01ae006c61e80091896312402e8b2716ca0ec40198069114a01fc623844308ca008c62683bd01be009c0c18bde804f0b3c2dd822502120ad2011c03d0439007e088800516ca2bc402589f502262c9c60089f301fe035c1d880270066008c00d8c4900d200c402e88a500fe311c221801f189a0874233803d8b9600ee3178238803f0444019805d02260ef406f80d700fe11fc06c807905e2128c2b9808715c21364113801f04920762018c01b0066044407f80d701b20f3400a812f08fa0fac32180a312ca01fc0638332804f001406b8009187a008e002811680130dc400d8363004e0122002c111022602cc06b83b10012001414485bb006200ec58b8b59179e008c10f8b411811008e028873d171a050c06e805d00fe00cc55e80231a06171c2e580bf0bba020c57480c30c4207240268c06807700c406b800900ba001403f803300460a242dd873d0226044405983b1007600f45bd8b431562051402880dd043203ec2e385cb017e17740418ad9018618840e48ba7009b11bc0b3403d800a0a2400480310b76064c0bc85c917c100ee5828179162100c6002800901ae044c39e82890b76017403f8033007600f4018806f16821542018c207024a006c0b98031166100f62e48008806304941ce81fb02f22aec0188bea807700242e48005040e049408983b1023203a2002c00900ba044408980ff0166035c1d8832900f60c9c00d800500e2023c58d8b1f16420d1c026803b00d2060c2798049161e00f43218226809b013401dc03b009101c60028009064e006c19480b301ae01c4574804d007602b40244071800a00241948c03064e006c602844302262c5c0888b5901ba0ec402581f704b2182410b862f0b7608e42358bce800b0024194811102260ec400280a103322d9c06e807117c20864028825880e30ec4089811100120ca4193801b000a02840cc8b6701ba) (q (ReplayFast.packedGroup 5 0xdd429984a3012213c200fc11f01b2124c09885430085004e01680d5023e001c00f8bb5002602ec656401f801a0de416b4013800e001401682890052041467c892a800f047c016800701962edc015802d023e0acc003c02d000e001406a801e800f001401680d7023e012407f80110512001c0098a75180207945fe85bb11a9004e04e871308121e0a003c0310926123401680d70512025c01785030042039405984e309d203fc044800707d60fcc25280fd006632d4569804f001a045415380f3002500ce01680d50205001e06b8007016900c601680d5000a0262017c4250eae08dc3a6402d81b201d406a80788037025c06a8039003605242d785528037035c016801b023e009407c803902220b442cd807f00b600bc114822f084a011a017c11301aa04741d68543006900b601c80cb0bea0b5c28b80d50aa50066016802f145e00644fb402f833a08544f9402d91d2239410388d8802f330c27b40018002005c01681df03ca31ba000c001002e00b462e81ed024100b6000801715222a640e58120802f000400b806f18d6079463d401780de2aa2000c001002e038c54c801918dd005e03780011552006463d4001800200b4673801703022fd200bc031002e0004017806708f227bc6598ad3001a263c019812c8063005c04d803080670364094833d06c100c6019802c802f0004017802d00ce005c628803100670384620403189da315a00bc2b901b2005c091800f001a32b40c7842905a60e8c021402f947227f422981be805b00045438aa308a611e4016824d05ad00b622988ef00ce27bc659800d1a1e04b41a78056800300b45438a9f02ca2a644778067000202941e0802f09062d3400b8cad001a048a017c34f02ed000654f81651532035c244806719ce00bc06c800102f500be0128b09076e297a016c02f0059005e00b8ca6805f0674244802f0b560622017c19d02de31bc03380d9000206545dd402d891203da013c0d50047008c6388aa103be3192011c02303da079462f40239526072c54d401f817a032463b8215189d006e002874e802b01ac069400b81a203fc1634009833e02140cf8009150606b45464009833e077c0fa8c32800f00840a6816a800b001408880d7005e04cc013832d000e074c00d802d002a002c00481490046007a016c5bd15c6025456e4027802a002c00480050222035c017813302920a2456d8077003f2df40c98be4802b002c00480050222035c0178133029200e408983b1002a007c0138adb0b5e084401681e117062fdc0fd839f0ea100b65f681931701009e1d881130222001406b802f02660524004800b002a007c1e6832d0036) (ReplayFast.packedGroup 4 0x1c0a003c0070002000c1648005015601d4204870704760a6406a870902b603aa003c097008e03e2001c0010022001406a801c8003001c005809b000217d400780d7176e02cc00680c509d22ed456b81c108a6138c06b80970012000c0608726800709a4393829d013d00060028007001627bc27680d70156026c000808d0205000600380d700260054005800513de138c27484ed0136005c0e08061000600041318049069a2352001c3e70382044c01b800304f207ca00bc0970e4d00560058493091a02cc003800513de138c276801503ba040c0888861053a033200ac0d7191a040a009c005000e002c4f784ed00da040a005c00501aa002c2a88b4d0055002e06a80070136154c00580391781002e00380050e9e035408980ee800f001406a800b0036001c00a82310aa1001e059800b01ae3234005801b000a2c040318493091a044c003818b015e00dc581827903e600840a8841680170354002800b13de008a005c0d5000a005c02f400988f608f2003c007000a035c05580090026002c013400981ae028c0398009007e017a009c0d5000e02a400d8022800f001406b80ab000e035c15f4007800a035c055800701ae028c17740078982001466189ef09e5001601680d901aa0044003838f000a007c00983a9008a006428585170aa2))) (q (ReplayFast.packedGroup 2 0x15441018523120a1d22001c001000a126406a800300ea001a004c003080a0122003c1ab0201000e001800100ea035424c82748007000405980ed0022001403a809700060b2400387250f1e052c3aa823b05321d8406a8499021e058421986ac800f03b400280ab000e102438d4007800a02ac05980070812) (q (ReplayFast.packedGroup 1 0x35c00880970012052c000878f01ea07a43a440018012004405987250002025c0a5807501aa126408e80030af21dfc3aa81eb04760a6439b876104d2) (ReplayFast.packedGroup 0 0x2001406b80248003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19439 : (runProg 6 (evenMask 217) (s19439,get4 s19439 0) p19439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h46 h47 h60 h64 h76 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5177,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,Z6556,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2335 45) 46),(R (R Z7690 u92 92) u108 108),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3642⟩,⟨⟨Z194,Z5633,Z194,Z194⟩,⟨(R u93 Z1535 93),Z6840,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2614 113),Z4130⟩,⟨⟨(R u76 Z543 76),Z6046,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1823,Z7202,Z1823,Z1823⟩,(R u113 Z2934 113),Z4730⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z6360 u92 92),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u120 Z2070 120),(R Z7494 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 Z3292 120),(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5280,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1381,(R Z6604 u108 108),Z1381,Z1381⟩,⟨(R u49 Z2495 49),(R (R Z7712 u92 92) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3756⟩,⟨⟨Z294,Z5746,Z294,Z294⟩,⟨(R u93 Z1593 93),(R (R Z6868 u64 64) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2714 113),Z4246⟩,⟨⟨Z724,Z6086,Z724,Z724⟩,⟨Z1845,(R Z7243 u92 92),Z1845,Z1845⟩,Z2997,(R Z4778 u8 8)⟩,⟨⟨(R u93 Z1070 93),(R Z6406 u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,Z7523,Z2156,Z2156⟩,Z3320,Z5089⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1485 93),Z6668,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z7743,Z2522,Z2522⟩,Z3843⟩,⟨⟨Z343,Z5855,Z343,Z343⟩,⟨Z1734,(R Z6987 u92 92),Z1734,Z1734⟩,(R u120 Z2776 120),Z4386⟩,⟨⟨(R u80 Z827 80),Z6148,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u109 Z1917 109),(R Z7309 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3079 124),(R Z4817 u8 8)⟩,⟨⟨(R Z1144 u88 88),Z6440,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2232,(R Z7550 u108 108),Z2232,Z2232⟩,Z3413,Z5108⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5551 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1501 29),Z6793,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R Z7776 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3992 u8 8)⟩,⟨⟨Z478,Z5998,Z478,Z478⟩,⟨Z1787,Z7089,Z1787,Z1787⟩,(R u120 Z2871 120),(R Z4559 u103 103)⟩,⟨⟨Z934,Z6214,Z934,Z934⟩,⟨(R Z1975 u110 110),(R Z7350 u92 92),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3202,(R Z4847 u8 8)⟩,⟨⟨(R Z1199 u88 88),(R Z6520 u92 92),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7591,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3564,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1353,Z6570,Z1353,Z1353⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z7695 u92 92),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3649⟩,⟨⟨Z244,(R Z5664 u103 103),Z244,Z244⟩,⟨(R u29 Z1557 29),(R Z6847 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2628,Z4155⟩,⟨⟨Z554,(R Z6058 u92 92),Z554,Z554⟩,⟨Z1827,Z7207,Z1827,Z1827⟩,(R u124 Z2973 124),(R Z4756 u8 8)⟩,⟨⟨(R u20 Z999 20),Z6370,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u120 Z2075 120),Z7499,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3300,(R Z4893 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5423 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1407 u92 92),Z6614,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2506 113),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3765⟩,⟨⟨Z298,(R Z5762 u103 103),Z298,Z298⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6877 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2734,Z4322⟩,⟨⟨(R u80 Z755 80),Z6108,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1854,Z7251,Z1854,Z1854⟩,(R u124 Z3028 124),(R Z4802 u8 8)⟩,⟨⟨(R u93 Z1083 93),Z6414,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7531,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3327,(R Z5094 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5480,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1489 93),Z6678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R Z7749 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩,⟨⟨Z380,Z5962,Z380,Z380⟩,⟨Z1749,Z7001,Z1749,Z1749⟩,Z2787,Z4414⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6156,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1937,(R Z7313 u108 108),Z1937,Z1937⟩,(R u124 (R Z3099 u108 108) 124),(R Z4824 u8 8)⟩,⟨⟨Z1148,(R Z6496 u92 92),Z1148,Z1148⟩,⟨(R Z2237 u108 108),Z7554,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3427,Z5114⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5560 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1505 29),(R Z6807 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),Z7789,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4006 u8 8)⟩,⟨⟨(R u76 Z497 76),Z6006,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1799,(R Z7118 u92 92),Z1799,Z1799⟩,(R u120 Z2878 120),Z4568⟩,⟨⟨Z979,Z6242,Z979,Z979⟩,⟨Z1987,(R Z7361 u64 64),Z1987,Z1987⟩,(R Z3208 u110 110),(R Z4857 u8 8)⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),(R (R Z6532 u64 64) u92 92),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2321 109),Z7606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3595,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1357 u92 92),Z6578,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2424 109),(R Z7699 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3690⟩,⟨⟨Z276,Z5700,Z276,Z276⟩,⟨(R u29 Z1567 29),Z6851,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2662 124),Z4172⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6066,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1831,Z7217,Z1831,Z1831⟩,(R u124 Z2983 124),(R (R Z4760 u8 8) u103 103)⟩,⟨⟨(R u20 Z1003 20),Z6380,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z2115 109),(R Z7514 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 Z3304 120),Z5058⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1411 u92 92),(R Z6632 u108 108),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2510 113),Z7733,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3810⟩,⟨⟨Z315,(R Z5791 u103 103),Z315,Z315⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6949,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2763 120),Z4336⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z6126 u92 92),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1863,Z7266,Z1863,Z1863⟩,(R u124 Z3032 124),(R Z4806 u8 8)⟩,⟨⟨(R u24 Z1107 24),(R Z6422 u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2189,Z7536,Z2189,Z2189⟩,Z3351,Z5100⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5516,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1493 93),(R Z6688 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z7754,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩,⟨⟨(R u80 Z390 80),Z5978,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1755,Z7039,Z1755,Z1755⟩,(R u120 Z2817 120),Z4514⟩,⟨⟨(R u20 Z894 20),Z6182,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1956,(R Z7321 u92 92),Z1956,Z1956⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z4831 u8 8)⟩,⟨⟨(R u24 Z1158 24),(R Z6504 u92 92),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2241,(R Z7579 u92 92),Z2241,Z2241⟩,Z3462,Z5122⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5592,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1527 93),Z6813,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z504,Z6014,Z504,Z504⟩,⟨(R Z1814 u103 103),(R Z7130 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R Z2888 u88 88) 120),Z4596⟩,⟨⟨(R Z985 u84 84),Z6256,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2030,(R Z7381 u108 108),Z2030,Z2030⟩,(R (R Z3237 u47 47) u61 61),(R Z4866 u8 8)⟩,⟨⟨(R u93 Z1286 93),Z6540,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2325 109),(R Z7614 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3615,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5233,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1368,Z6588,Z1368,Z1368⟩,⟨(R u80 Z2470 80),(R (R Z7705 u92 92) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3726⟩,⟨⟨Z287,(R Z5727 u103 103),Z287,Z287⟩,⟨(R u93 Z1581 93),Z6858,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u120 Z2671 120) 124),Z4186⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6078,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1835,(R Z7239 u92 92),Z1835,Z1835⟩,(R u124 Z2987 124),(R Z4766 u8 8)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6392,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2136,(R Z7519 u92 92),Z2136,Z2136⟩,(R u124 (R u120 Z3308 120) 124),Z5064⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1418 20),Z6656,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2514 113),Z7737,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3821⟩,⟨⟨(R Z325 u8 8),Z5810,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6953,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2772 120),Z4352⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z6134,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1869 u108 108),Z7280,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3038,(R Z4813 u8 8)⟩,⟨⟨Z1140,Z6430,Z1140,Z1140⟩,⟨Z2209,(R Z7546 u108 108),Z2209,Z2209⟩,Z3382,Z5104⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5540,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1497 93),Z6721,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z7769 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3978 u8 8)⟩,⟨⟨(R Z402 u88 88),Z5990,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1762,Z7085,Z1762,Z1762⟩,(R Z2839 u103 103),Z4550⟩,⟨⟨(R Z930 u84 84),Z6198,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1969,(R Z7343 u92 92),Z1969,Z1969⟩,(R u109 (R u93 Z3150 93) 109),(R Z4839 u8 8)⟩,⟨⟨(R Z1195 u88 88),(R Z6512 u92 92),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2263 u60 60),(R Z7583 u92 92),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3495,Z5136⟩⟩,⟨⟨⟨Z180,Z5606,Z180,Z180⟩,⟨(R u93 Z1531 93),(R Z6833 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),(R Z7825 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4042 u8 8)⟩,⟨⟨(R Z533 u12 12),Z6030,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1819,Z7165,Z1819,Z1819⟩,(R u120 (R Z2892 u88 88) 120),Z4652⟩,⟨⟨(R u20 Z991 20),Z6272,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7490 u92 92),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3260,(R Z4871 u8 8)⟩,⟨⟨Z1307,Z6548,Z1307,Z1307⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z7622 u64 64),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3633,(R Z5167 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1329,Z6560,Z1329,Z1329⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7691 u92 92),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3644⟩,⟨⟨(R u1 Z195 1),Z5638,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1536 93),(R Z6841 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2615 113),Z4134⟩,⟨⟨(R u76 Z544 76),Z6048,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1824,(R Z7204 u92 92),Z1824,Z1824⟩,Z2942,(R Z4751 u8 8)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6362,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u120 Z2072 120),Z7495,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 (R u120 Z3295 120) 124),(R Z4887 u8 8)⟩⟩,⟨⟨⟨Z35,Z5305,Z35,Z35⟩,⟨Z1383,Z6606,Z1383,Z1383⟩,⟨(R u49 Z2496 49),(R (R Z7713 u92 92) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3758⟩,⟨⟨Z295,(R Z5753 u103 103),Z295,Z295⟩,⟨(R u93 Z1594 93),Z6869,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2719 113),Z4314⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6088,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1848,(R Z7245 u92 92),Z1848,Z1848⟩,Z2999,(R Z4779 u8 8)⟩,⟨⟨(R u93 Z1076 93),(R Z6408 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2170,(R Z7524 u108 108),Z2170,Z2170⟩,Z3323,Z5091⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5473 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1486 93),(R Z6672 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),Z7744,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3854⟩,⟨⟨Z347,Z5868,Z347,Z347⟩,⟨Z1735,Z6992,Z1735,Z1735⟩,Z2777,Z4388⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6150,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1920 u103 103),Z7310,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3080 124),(R (R Z4818 u8 8) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z6444,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2233,(R (R Z7551 u64 64) u108 108),Z2233,Z2233⟩,Z3417,Z5109⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5553,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1502 29),(R Z6795 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R Z7777 u108 108),Z2575,Z2575⟩,(R Z3994 u8 8)⟩,⟨⟨(R Z483 u12 12),Z6000,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1788,Z7091,Z1788,Z1788⟩,(R u120 Z2872 120),(R Z4560 u103 103)⟩,⟨⟨Z936,Z6216,Z936,Z936⟩,⟨(R Z1976 u110 110),(R Z7351 u92 92),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3205 u110 110),(R Z4852 u8 8)⟩,⟨⟨Z1200,(R Z6524 u92 92),Z1200,Z1200⟩,⟨(R u109 Z2318 109),(R Z7598 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1354 u92 92),Z6572,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z7696 u64 64) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨Z247,Z5666,Z247,Z247⟩,⟨(R u29 Z1564 29),Z6848,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2649 u56 56) u60 60),Z4163⟩,⟨⟨Z564,(R Z6060 u92 92),Z564,Z564⟩,⟨Z1828,(R Z7208 u108 108),Z1828,Z1828⟩,(R u124 Z2975 124),(R Z4757 u8 8)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z6374 u108 108),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u120 Z2076 120),(R Z7500 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 (R u120 Z3301 120) 124),(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1408 u92 92),(R Z6626 u64 64),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2507 113),(R Z7720 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3794⟩,⟨⟨Z299,(R Z5767 u103 103),Z299,Z299⟩,⟨(R u80 Z1648 80),Z6887,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2742,Z4326⟩,⟨⟨Z776,Z6114,Z776,Z776⟩,⟨Z1856,Z7257,Z1856,Z1856⟩,(R u124 Z3029 124),(R Z4803 u8 8)⟩,⟨⟨(R u93 Z1088 93),Z6416,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7532 u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3333,Z5095⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5482 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1490 93),Z6680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R Z7750 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩,⟨⟨(R u80 Z384 80),Z5966,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1750,(R Z7009 u108 108),Z1750,Z1750⟩,Z2807,Z4422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6164,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1940,Z7314,Z1940,Z1940⟩,(R u124 (R Z3100 u92 92) 124),(R Z4826 u8 8)⟩,⟨⟨(R u24 Z1149 24),(R Z6498 u92 92),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2238 u108 108),Z7555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3428,Z5116⟩⟩,⟨⟨⟨Z139,Z5567,Z139,Z139⟩,⟨(R u29 Z1506 29),Z6808,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),(R Z7790 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4012 u8 8)⟩,⟨⟨(R u76 Z498 76),Z6008,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1800,(R (R Z7121 u92 92) u108 108),Z1800,Z1800⟩,(R u120 Z2880 120),Z4572⟩,⟨⟨Z980,Z6244,Z980,Z980⟩,⟨Z1996,(R Z7363 u108 108),Z1996,Z1996⟩,(R Z3209 u110 110),(R (R Z4860 u8 8) u103 103)⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),Z6534,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2322 109),Z7607,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,Z6580,Z1358,Z1358⟩,⟨Z2435,(R Z7700 u92 92),Z2435,Z2435⟩,Z3691⟩,⟨⟨Z277,Z5712,Z277,Z277⟩,⟨(R u29 Z1568 29),(R Z6855 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 (R u120 Z2665 120) 124),Z4182⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6070,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1832,(R Z7220 u108 108),Z1832,Z1832⟩,(R u124 Z2984 124),(R Z4761 u8 8)⟩,⟨⟨(R u20 Z1004 20),Z6382,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z2116 109),(R (R Z7515 u92 92) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 Z3305 120),Z5059⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1412,(R Z6634 u108 108),Z1412,Z1412⟩,⟨(R u113 Z2511 113),(R Z7734 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3811⟩,⟨⟨Z320,Z5797,Z320,Z320⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6950,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2764 120),(R Z4338 u103 103)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6128 u92 92),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1865 u108 108),(R Z7272 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3033 124),(R Z4807 u8 8)⟩,⟨⟨(R u24 Z1108 24),(R Z6424 u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2197,Z7537,Z2197,Z2197⟩,Z3352,Z5101⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5524 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1494 93),Z6690,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R Z7758 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3883⟩,⟨⟨Z392,Z5980,Z392,Z392⟩,⟨Z1759,Z7054,Z1759,Z1759⟩,(R u120 Z2818 120),(R Z4522 u103 103)⟩,⟨⟨Z908,(R Z6190 u92 92),Z908,Z908⟩,⟨Z1962,(R Z7325 u108 108),Z1962,Z1962⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z4833 u8 8)⟩,⟨⟨Z1167,(R (R Z6506 u92 92) u108 108),Z1167,Z1167⟩,⟨Z2243,(R Z7580 u92 92),Z2243,Z2243⟩,Z3463,Z5125⟩⟩,⟨⟨⟨Z174,Z5593,Z174,Z174⟩,⟨(R u93 Z1528 93),(R Z6817 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),Z7810,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4023 u8 8)⟩,⟨⟨Z510,Z6016,Z510,Z510⟩,⟨Z1815,Z7131,Z1815,Z1815⟩,(R u120 (R Z2889 u88 88) 120),Z4603⟩,⟨⟨(R Z986 u84 84),Z6260,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2031,(R (R Z7382 u64 64) u108 108),Z2031,Z2031⟩,Z3242,(R (R Z4868 u8 8) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R Z6542 u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2326 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1369,Z6596,Z1369,Z1369⟩,⟨(R u80 Z2481 80),(R Z7706 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3729⟩,⟨⟨Z289,Z5733,Z289,Z289⟩,⟨(R u93 Z1583 93),(R Z6862 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2682 49),Z4194⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6080,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1836,(R Z7240 u92 92),Z1836,Z1836⟩,(R u124 Z2988 124),(R Z4767 u8 8)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6396,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2150,(R Z7520 u92 92),Z2150,Z2150⟩,Z3317,Z5066⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5459,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1424 20),Z6658,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2515 113),(R Z7740 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨Z329,(R Z5830 u103 103),Z329,Z329⟩,⟨Z1712,Z6963,Z1712,Z1712⟩,(R u120 Z2773 120),Z4366⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z6136,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1870 u108 108),(R Z7282 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3041,(R Z4814 u8 8)⟩,⟨⟨Z1141,Z6432,Z1141,Z1141⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z7547 u108 108),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,Z3384,Z5105⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5542,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1498 93),Z6722,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z7770,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3979 u8 8)⟩,⟨⟨Z406,Z5992,Z406,Z406⟩,⟨Z1763,Z7086,Z1763,Z1763⟩,(R u120 Z2867 120),Z4553⟩,⟨⟨(R Z931 u84 84),(R Z6206 u108 108),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1971 u110 110),(R Z7344 u92 92),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4841 u8 8) u103 103)⟩,⟨⟨(R Z1196 u88 88),(R Z6514 u92 92),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2264 u12 12),(R Z7585 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3501,Z5138⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5612,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1532 93),(R Z6834 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2605 113),(R (R Z7826 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4043 u8 8)⟩,⟨⟨(R Z536 u12 12),Z6032,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1820,Z7175,Z1820,Z1820⟩,Z2893,Z4655⟩,⟨⟨(R u20 Z992 20),Z6274,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2067,Z7491,Z2067,Z2067⟩,Z3261,(R Z4874 u8 8)⟩,⟨⟨Z1321,Z6550,Z1321,Z1321⟩,⟨(R u46 (R u45 Z2332 45) 46),Z7625,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3635,(R Z5170 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5181,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,(R Z6566 u64 64),Z1341,Z1341⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z7692 u92 92),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3645⟩,⟨⟨(R u65 Z221 65),Z5645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1554 29),Z6842,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),Z4146⟩,⟨⟨(R u76 Z547 76),Z6050,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1825,Z7205,Z1825,Z1825⟩,Z2946,(R Z4753 u8 8)⟩,⟨⟨(R u20 Z997 20),Z6366,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u120 Z2073 120),Z7496,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 Z3298 120),(R Z4889 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1404,Z6608,Z1404,Z1404⟩,⟨(R u49 Z2498 49),(R (R Z7714 u92 92) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3763⟩,⟨⟨Z296,Z5755,Z296,Z296⟩,⟨(R u93 Z1595 93),(R Z6873 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2726 113),Z4316⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6092,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1850,(R (R Z7247 u64 64) u92 92),Z1850,Z1850⟩,Z3018,(R Z4782 u8 8)⟩,⟨⟨(R u93 Z1077 93),Z6410,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2171,Z7525,Z2171,Z2171⟩,Z3324,Z5092⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5474,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1487 93),Z6674,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),(R Z7747 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨(R Z348 u103 103),Z5954,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1736,Z6993,Z1736,Z1736⟩,Z2780,(R Z4390 u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6152,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,Z7311,Z1924,Z1924⟩,(R u124 Z3083 124),(R Z4820 u8 8)⟩,⟨⟨Z1146,(R Z6448 u64 64),Z1146,Z1146⟩,⟨Z2235,Z7552,Z2235,Z2235⟩,Z3422,Z5110⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5554,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1503 29),Z6798,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),(R (R Z7781 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3998 u8 8)⟩,⟨⟨(R u76 Z488 76),(R Z6002 u108 108),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1789,Z7093,Z1789,Z1789⟩,(R u120 Z2874 120),Z4561⟩,⟨⟨(R u20 Z941 20),Z6224,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1983,(R Z7355 u108 108),Z1983,Z1983⟩,Z3206,(R Z4853 u8 8)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R Z6528 u92 92),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2319 109),Z7599,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3589,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1355 u92 92),(R Z6574 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2411 109),(R Z7697 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3684⟩,⟨⟨Z267,Z5667,Z267,Z267⟩,⟨(R u29 Z1565 29),(R Z6849 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 (R u120 Z2659 120) 124),Z4170⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6062,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1829,Z7209,Z1829,Z1829⟩,(R u124 Z2976 124),(R Z4758 u8 8)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z6376 u108 108),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z2078 u103 103),(R Z7512 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 Z3302 124),(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5429,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1409 u92 92),(R Z6628 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3797⟩,⟨⟨Z300,Z5768,Z300,Z300⟩,⟨(R (R Z1654 u88 88) u92 92),Z6918,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R Z2757 u56 56),Z4333⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z6118,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1857,Z7259,Z1857,Z1857⟩,(R u124 Z3030 124),(R Z4804 u8 8)⟩,⟨⟨Z1095,Z6418,Z1095,Z1095⟩,⟨(R (R Z2185 u108 108) u110 110),Z7533,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3335,Z5096⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5501,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1491 93),Z6682,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R Z7752 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩,⟨⟨Z386,Z5974,Z386,Z386⟩,⟨Z1752,(R Z7017 u108 108),Z1752,Z1752⟩,(R Z2810 u56 56),Z4426⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z7318,Z1943,Z1943⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z4827 u8 8)⟩,⟨⟨(R u24 Z1154 24),(R Z6500 u92 92),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2239 u108 108),Z7559,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3430,Z5118⟩⟩,⟨⟨⟨Z141,Z5579,Z141,Z141⟩,⟨(R u29 Z1507 29),Z6810,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2587 49),(R Z7797 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4015 u8 8)⟩,⟨⟨(R u76 Z500 76),Z6010,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1812 u103 103),Z7128,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2883 120),(R Z4590 u103 103)⟩,⟨⟨(R Z983 u84 84),(R Z6250 u92 92),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1999 u37 37) u47 47),Z7364,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4862 u8 8)⟩,⟨⟨(R u29 Z1255 29),Z6536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2323 109),(R Z7612 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613,(R Z5157 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5226,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1359 u92 92),Z6582,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u46 Z2446 46),(R Z7702 u92 92),(R u46 Z2446 46),(R u46 Z2446 46)⟩,Z3719⟩,⟨⟨Z283,Z5718,Z283,Z283⟩,⟨(R u29 Z1569 29),(R Z6856 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u120 Z2666 120),Z4183⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6074 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1833,Z7221,Z1833,Z1833⟩,(R u124 Z2985 124),(R Z4762 u8 8)⟩,⟨⟨(R u20 Z1005 20),Z6384,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z2121 109),(R Z7516 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3306,Z5060⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5436,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1414,(R Z6636 u108 108),Z1414,Z1414⟩,⟨(R u113 Z2512 113),Z7735,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3813⟩,⟨⟨(R Z321 u8 8),Z5802,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6951,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2770,(R Z4340 u103 103)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z6130,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1866 u108 108),(R (R Z7277 u64 64) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3034 124),(R Z4808 u8 8)⟩,⟨⟨(R u24 Z1111 24),Z6426,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2198,(R Z7539 u108 108),Z2198,Z2198⟩,Z3373,Z5102⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5526,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1495 93),Z6694,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z7761,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3885⟩,⟨⟨(R u80 Z394 80),(R Z5986 u92 92),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1760,Z7082,Z1760,Z1760⟩,(R u120 Z2820 120),Z4534⟩,⟨⟨Z926,(R Z6192 u92 92),Z926,Z926⟩,⟨Z1963,Z7326,Z1963,Z1963⟩,(R u109 (R u93 Z3141 93) 109),(R Z4836 u8 8)⟩,⟨⟨Z1186,(R (R Z6508 u92 92) u108 108),Z1186,Z1186⟩,⟨Z2244,(R (R Z7581 u92 92) u108 108),Z2244,Z2244⟩,Z3464,Z5126⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5598,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1529 93),(R Z6829 u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2602 113),(R Z7818 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4031 u8 8)⟩,⟨⟨Z512,(R Z6026 u64 64),Z512,Z512⟩,⟨(R Z1817 u103 103),(R Z7152 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R Z2890 u88 88) 120),(R Z4644 u103 103)⟩,⟨⟨Z988,(R Z6266 u108 108),Z988,Z988⟩,⟨Z2032,Z7383,Z2032,Z2032⟩,Z3258,(R Z4869 u8 8)⟩,⟨⟨(R u93 Z1292 93),(R Z6544 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7618,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3620,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1370,(R Z6600 u64 64),Z1370,Z1370⟩,⟨(R (R Z2482 u108 108) u110 110),(R Z7707 u92 92),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3730⟩,⟨⟨Z292,Z5738,Z292,Z292⟩,⟨(R u93 Z1590 93),(R Z6863 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),Z4196⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6082,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1837,(R (R Z7241 u92 92) u108 108),Z1837,Z1837⟩,Z2989,(R Z4772 u8 8)⟩,⟨⟨(R u20 Z1009 20),(R Z6398 u64 64),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2151,(R (R Z7521 u64 64) u92 92),Z2151,Z2151⟩,Z3318,Z5068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6660,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2516 113),(R Z7741 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3824⟩,⟨⟨Z334,Z5841,Z334,Z334⟩,⟨Z1723,(R Z6982 u92 92),Z1723,Z1723⟩,(R u120 Z2774 120),Z4378⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6138,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u109 Z1905 109),Z7285,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3043,(R Z4815 u8 8)⟩,⟨⟨(R Z1142 u88 88),Z6434,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2229,(R Z7548 u108 108),Z2229,Z2229⟩,Z3385,Z5106⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5543 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1499 93),(R Z6724 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),Z7771,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3982 u8 8)⟩,⟨⟨(R u1 Z408 1),Z5994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1765,Z7087,Z1765,Z1765⟩,(R u120 Z2868 120),Z4556⟩,⟨⟨(R Z932 u84 84),Z6210,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1972 u110 110),(R (R Z7346 u92 92) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3158,(R Z4843 u8 8)⟩,⟨⟨(R Z1197 u88 88),(R Z6516 u92 92),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7587 u64 64) u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3505,Z5139⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5620,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1533 93),(R (R Z6838 u64 64) u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2612 113),Z7835,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4046 u8 8)⟩,⟨⟨(R u76 Z539 76),Z6034,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1821,(R Z7177 u92 92),Z1821,Z1821⟩,(R u113 Z2921 113),Z4668⟩,⟨⟨(R u20 Z993 20),Z6350,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u120 Z2068 120),Z7492,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3263,(R (R Z4877 u8 8) u103 103)⟩,⟨⟨Z1322,Z6552,Z1322,Z1322⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z7688 u92 92),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3637,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5185,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1350,(R Z6568 u64 64),Z1350,Z1350⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7693 u92 92),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3647⟩,⟨⟨(R u65 Z227 65),Z5658,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1556 29),Z6843,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2617 113),Z4152⟩,⟨⟨(R u76 Z548 76),Z6052,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1826,Z7206,Z1826,Z1826⟩,(R Z2970 u60 60),(R Z4755 u8 8)⟩,⟨⟨(R u20 Z998 20),Z6368,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2074,Z7498,Z2074,Z2074⟩,(R u120 Z3299 120),(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1406,Z6610,Z1406,Z1406⟩,⟨(R u49 Z2505 49),(R (R Z7716 u92 92) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3764⟩,⟨⟨Z297,Z5756,Z297,Z297⟩,⟨Z1604,Z6876,Z1604,Z1604⟩,Z2731,Z4318⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z6100 u64 64),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1851,(R Z7250 u108 108),Z1851,Z1851⟩,(R u124 Z3026 124),(R Z4799 u8 8)⟩,⟨⟨(R u93 Z1082 93),Z6412,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,Z7527,Z2182,Z2182⟩,Z3325,Z5093⟩⟩,⟨⟨⟨Z88,Z5476,Z88,Z88⟩,⟨(R u93 Z1488 93),Z6676,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),(R Z7748 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3866⟩,⟨⟨(R Z352 u103 103),Z5958,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1737,(R Z6994 u108 108),Z1737,Z1737⟩,Z2785,(R Z4392 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6154,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1936,Z7312,Z1936,Z1936⟩,(R u124 Z3089 124),(R Z4821 u8 8)⟩,⟨⟨(R Z1147 u88 88),(R Z6494 u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2236 u108 108),Z7553,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3424,Z5113⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5557,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1504 29),Z6801,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),(R Z7786 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4002 u8 8)⟩,⟨⟨(R u76 Z489 76),(R Z6004 u108 108),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1791,(R Z7100 u108 108),Z1791,Z1791⟩,(R u120 Z2877 120),Z4564⟩,⟨⟨Z962,Z6240,Z962,Z962⟩,⟨Z1984,Z7356,Z1984,Z1984⟩,(R Z3207 u110 110),(R Z4854 u8 8)⟩,⟨⟨(R u24 Z1203 24),(R (R Z6530 u64 64) u92 92),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2320 109),(R Z7605 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3591,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5211,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1356 u92 92),(R Z6576 u108 108),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z7698 u92 92) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3689⟩,⟨⟨(R Z270 u8 8),Z5675,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1566 29),Z6850,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2660 120),Z4171⟩,⟨⟨(R u76 Z593 76),Z6064,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1830,(R Z7216 u92 92),Z1830,Z1830⟩,Z2978,(R Z4759 u8 8)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6378,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u109 Z2110 109),(R Z7513 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3303 124),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1410 u92 92),(R Z6630 u108 108),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2509 113),(R Z7725 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3799⟩,⟨⟨Z314,Z5781,Z314,Z314⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6946,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2762 120),Z4334⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z6120,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1860,(R Z7264 u64 64),Z1860,Z1860⟩,(R u124 Z3031 124),(R (R Z4805 u8 8) u103 103)⟩,⟨⟨Z1102,Z6420,Z1102,Z1102⟩,⟨(R (R Z2188 u108 108) u110 110),Z7535,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3339,Z5097⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5502,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1492 93),Z6684,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩,⟨⟨(R u80 Z388 80),Z5976,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1753,Z7029,Z1753,Z1753⟩,(R u120 Z2815 120),Z4470⟩,⟨⟨Z883,Z6180,Z883,Z883⟩,⟨Z1951,(R Z7319 u64 64),Z1951,Z1951⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z4830 u8 8) u103 103)⟩,⟨⟨(R u24 Z1155 24),(R Z6502 u92 92),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2240 u108 108),(R Z7578 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3460,(R Z5119 u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5591,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1509 29),Z6812,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2588 49),(R Z7798 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4016 u8 8)⟩,⟨⟨(R u76 Z501 76),Z6012,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1813 u103 103),Z7129,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2887 120),(R Z4592 u103 103)⟩,⟨⟨(R Z984 u84 84),(R Z6252 u92 92),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z2001 u37 37) u47 47),(R Z7377 u108 108),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4863 u8 8)⟩,⟨⟨(R u93 Z1281 93),Z6538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2324 109),(R Z7613 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5227 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7703 u92 92),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3725⟩,⟨⟨Z285,Z5720,Z285,Z285⟩,⟨(R u93 Z1580 93),Z6857,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z2668 124),Z4184⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6076 u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1834,(R Z7238 u92 92),Z1834,Z1834⟩,(R u124 Z2986 124),(R Z4763 u8 8)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6386,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u109 Z2122 109),(R Z7517 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R u120 Z3307 120) 124),Z5062⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5438,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1415 20),Z6654,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2513 113),Z7736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3816⟩,⟨⟨(R Z323 u8 8),Z5809,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6952 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2771 120),Z4348⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z6132,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1868 u108 108),Z7278,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3035 124),(R Z4811 u8 8)⟩,⟨⟨Z1114,Z6428,Z1114,Z1114⟩,⟨Z2199,Z7540,Z2199,Z2199⟩,Z3375,Z5103⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5537,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1496 93),(R Z6700 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z7762 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3886⟩,⟨⟨(R u80 Z397 80),(R Z5988 u92 92),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1761,(R Z7084 u92 92),Z1761,Z1761⟩,(R u120 Z2822 120),Z4546⟩,⟨⟨Z927,Z6196,Z927,Z927⟩,⟨Z1966,Z7327,Z1966,Z1966⟩,(R u109 (R u93 Z3147 93) 109),(R Z4838 u8 8)⟩,⟨⟨Z1193,(R Z6510 u92 92),Z1193,Z1193⟩,⟨Z2247,(R Z7582 u92 92),Z2247,Z2247⟩,Z3465,Z5133⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5603,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1530 93),(R Z6831 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2603 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4032 u8 8)⟩,⟨⟨Z531,(R Z6028 u64 64),Z531,Z531⟩,⟨Z1818,(R Z7154 u108 108),Z1818,Z1818⟩,(R u120 (R Z2891 u88 88) 120),Z4650⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z6268 u108 108),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z2035,Z7390,Z2035,Z2035⟩,Z3259,(R Z4870 u8 8)⟩,⟨⟨(R u93 Z1293 93),Z6546,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z7620,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3632,(R Z5165 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5269 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R Z6602 u108 108),Z1380,Z1380⟩,⟨(R u49 Z2490 49),(R Z7709 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3732⟩,⟨⟨Z293,Z5745,Z293,Z293⟩,⟨(R u93 Z1592 93),(R Z6864 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2713 113),Z4210⟩,⟨⟨(R Z722 u110 110),Z6084,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1838,(R Z7242 u92 92),Z1838,Z1838⟩,Z2991,(R (R Z4776 u8 8) u103 103)⟩,⟨⟨(R u29 Z1044 29),(R Z6400 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,Z7522,Z2152,Z2152⟩,Z3319,Z5071⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5465 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1484 93),Z6664,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z7742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3825⟩,⟨⟨Z340,Z5845,Z340,Z340⟩,⟨Z1733,(R Z6984 u92 92),Z1733,Z1733⟩,(R u120 Z2775 120),Z4382⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6146,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u109 Z1906 109),Z7307,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3051,(R Z4816 u8 8)⟩,⟨⟨(R Z1143 u88 88),Z6436,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2230,(R Z7549 u108 108),Z2230,Z2230⟩,Z3390,(R Z5107 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5545,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1500,Z6774,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R Z7775 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3990 u8 8)⟩,⟨⟨Z455,Z5996,Z455,Z455⟩,⟨Z1770,(R Z7088 u108 108),Z1770,Z1770⟩,(R u120 Z2869 120),(R Z4557 u103 103)⟩,⟨⟨(R Z933 u84 84),Z6212,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1974 u110 110),(R Z7347 u92 92),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3180 u61 61) u64 64),(R Z4844 u8 8)⟩,⟨⟨(R Z1198 u88 88),(R Z6518 u92 92),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7590 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3506,(R Z5140 u103 103)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5627 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1534 93),Z6839,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2613 113),Z7844,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4122⟩,⟨⟨(R u76 Z542 76),Z6036,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1822,Z7182,Z1822,Z1822⟩,(R u113 Z2933 113),Z4703⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z6358 u92 92),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z2069,Z7493,Z2069,Z2069⟩,(R u124 Z3291 124),(R (R Z4881 u8 8) u103 103)⟩,⟨⟨Z1323,Z6554,Z1323,Z1323⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z7689 u92 92),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3639,Z5176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19439 ok19439)
