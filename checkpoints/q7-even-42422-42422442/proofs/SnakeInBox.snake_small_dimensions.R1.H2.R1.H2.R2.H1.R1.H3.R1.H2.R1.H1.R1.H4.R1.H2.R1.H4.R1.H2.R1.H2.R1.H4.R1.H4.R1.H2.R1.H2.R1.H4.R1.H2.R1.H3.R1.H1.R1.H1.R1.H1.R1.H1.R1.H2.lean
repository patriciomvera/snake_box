import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698305241579536) (lf 936830091722686484) (lf 57349)) (node (lf 11342758024) (lf 774698305845559312) (lf 11342758024) (lf 11342758024)) (node (lf 48933972369429) (lf 139649520484396) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775538359) (lf 137998776074262) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 40133315338245) (lf 13087604812) (lf 936856480001851428) (lf 40133315338245)) (node (lf 8929043885775664726162) (lf 1144006674933071902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980386013) (lf 1144031965176905780) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 17181925432) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671480971) (lf 1135006070465912884) (lf 135247849783352) (lf 10671480971)) (node (lf 8389107757) (lf 9298275992726942973982) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 139651399532616) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1099008061853302892) (lf 3490079) (lf 3490079))) (node (node (lf 14429905047) (lf 1117009263874179139) (lf 1108015258624950360) (lf 14429905047)) (node (lf 57729796874309) (lf 1144050656069271672) (lf 57729796874309) (lf 57729796874309)) (node (lf 138554371817644) (lf 140746616168456) (lf 138554371817644) (lf 138554371817644)) (node (lf 3178841) (lf 76971719819276) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597573) (lf 9664225296) (lf 1071938082557329428) (lf 1597573)) (node (lf 3020251173) (lf 98965710602256) (lf 3020251173) (lf 3020251173)) (node (lf 135804116164759) (lf 9371810776238875213870) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968232630) (lf 138001863180324) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 13490004101) (lf 954857689941966892) (lf 17180590116) (lf 13490004101)) (node (lf 31339772796951) (lf 6715425577628246376478) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1008906378532192310) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 140750642962500) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5435957257) (lf 1135014320695902262) (lf 936856480538820676) (lf 5435957257)) (node (lf 17114341567) (lf 900815594260594734) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 123159530176596) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 5534662808028219293704) (lf 3309867) (lf 3309867))) (node (node (lf 1279072875734794252) (lf 15033983072) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 127556839309448) (lf 9150395803058917769260) (lf 127556839309448) (lf 127556839309448)) (node (lf 7852679251) (lf 1044920335097200652) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 9002947933666353479692) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 819744752982736926) (lf 1153012774138593302) (lf 1409392645)) (node (lf 3154436111) (lf 900799095412162576) (lf 3154436111) (lf 3154436111)) (node (lf 778333) (lf 9150593962542034059310) (lf 778333) (lf 778333)) (node (lf 141303956300021) (lf 135250333057060) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1155085) (lf 819750793317302307) (lf 936839987864404006) (lf 1155085)) (node (lf 1107989974220062870) (lf 864777994974527518) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 117660629696576) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 17181139014) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 1144019866924613667) (lf 1153051260133146692) (lf 5570224147)) (node (lf 1614019) (lf 900819992307105846) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 9372081019704308629600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 747672309632122888) (lf 3309881) (lf 3309881))) (node (node (lf 303139) (lf 1144050653250650179) (lf 303139) (lf 303139)) (node (lf 100344827939109294114897932) (lf 963875884916801580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 112434676557187077582389300) (lf 936833944174329870) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3359091) (lf 936826793187803150) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2617319431) (lf 1134996726899245086) (lf 1071939182068957206) (lf 2617319431)) (node (lf 4362461229) (lf 123154966773776) (lf 4362461229) (lf 4362461229)) (node (lf 1728667) (lf 105565196386356) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1130538757541249062) (lf 2072701) (lf 2072701))) (node (node (lf 94567664820362) (lf 1135002774548742190) (lf 1062957271447273528) (lf 94567664820362)) (node (lf 2056383) (lf 963886879093719070) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 139650862661696) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 138005084799064) (lf 3178773) (lf 3178773))) (node (node (lf 14295670933) (lf 14362894412) (lf 140753326932038) (lf 14295670933)) (node (lf 1468213065706651654) (lf 13423149128) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 16040960235) (lf 85221278531592) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 936823495189987336) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 774711504548495376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750363153) (lf 1144008871808434220) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664330421) (lf 137998641971220) (lf 139104664330421) (lf 139104664330421)) (node (lf 3416479) (lf 9076870019049658892302) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 90119) (lf 819744752043212816) (lf 140747420925972) (lf 90119)) (node (lf 127554691580040) (lf 9297933711458680799248) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610133) (lf 963869287981154350) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775440087) (lf 137998776188950) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1188989884648439812) (lf 136350717468792) (lf 5906153508) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 7822194193255813709854) (lf 64324987412517) (lf 64324987412517)) (node (lf 8523620447) (lf 138550545711156) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 936856485035114564) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745353871) (lf 900819985864613942) (lf 140753058463800) (lf 11745353871)) (node (lf 4362592303) (lf 810742502201393196) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1117009263874179148) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1108016360619688046) (lf 3227941) (lf 3227941))) (node (node (lf 1237141) (lf 123159665205344) (lf 140753863868504) (lf 1237141)) (node (lf 57729259970569) (lf 783720898263105580) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627318318) (lf 666609718919331852) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3342681) (lf 882782497342423052) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597575) (lf 1134986279256350736) (lf 9076861015148939018260) (lf 1597575)) (node (lf 3020201997) (lf 7379517363785671557136) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951382) (lf 9298059828740921819182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 10402594852) (lf 2039929) (lf 2039929))) (node (node (lf 110512261177481) (lf 1008900880973979692) (lf 91264163184678) (lf 110512261177481)) (node (lf 65424633258007) (lf 8264952079822667284510) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585320401457315920) (lf 123157516910646) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124213952) (lf 10402594886) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 114908697059469) (lf 900827140743299136) (lf 9002947964452679057476) (lf 114908697059469)) (node (lf 12819226783) (lf 1135002774884286510) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 9298276022413756923988) (lf 16577798375) (lf 16577798375)) (node (lf 3309873) (lf 639585918575034376) (lf 3309873) (lf 3309873))) (node (node (lf 1288081174635470870) (lf 16643981347) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1925323) (lf 7379517379178834346028) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 1071941932861472780) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 140746884317196) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 86866519416862) (lf 1098960780235571222) (lf 4630683653)) (node (lf 25841409253391) (lf 9150485859658302554128) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765696389844770111562) (lf 9372062977818008420398) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1153058410315284712) (lf 137999849816102) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140957189) (lf 95668450983982) (lf 1062940778773020710) (lf 1140957189)) (node (lf 66524816023605) (lf 9150449838557864919070) (lf 66524816023605) (lf 66524816023605)) (node (lf 876611) (lf 116561118134336) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 138002668650576) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 117661166534723) (lf 1062963868517138502) (lf 1220629)) (node (lf 46734412161093) (lf 12215189558) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474212521) (lf 698134917183275016) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522875) (lf 140746615619592) (lf 3522875) (lf 3522875))) (node (node (lf 1368227) (lf 756691608480759824) (lf 1368227) (lf 1368227)) (node (lf 16040730767) (lf 9371810775139363586092) (lf 16040730767) (lf 16040730767)) (node (lf 136905641320629) (lf 1062934733740933134) (lf 136905641320629) (lf 136905641320629)) (node (lf 3277173) (lf 882783596988366862) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 9076861016248450646038) (lf 4764852231)) (node (lf 1369129474180087824) (lf 139647641436176) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1810525) (lf 7822320306140008218676) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 138001863180344) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 17043571204107) (lf 900818892459933748) (lf 127550328717368) (lf 17043571204107)) (node (lf 1400987) (lf 9371900839435329765406) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 954873077803089992) (lf 1990851) (lf 1990851)) (node (lf 3211543) (lf 17181925464) (lf 3211543) (lf 3211543))) (node (node (lf 30238650327047) (lf 1597516) (lf 1044949469739286608) (lf 30238650327047)) (node (lf 1646665) (lf 123156577386572) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1130517864806744072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 1044909887320686600) (lf 3293511) (lf 3293511))) (node (node (lf 100616656707719) (lf 900812294115098640) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399313) (lf 9298113870836938735660) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 1130531059751780372) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3359103) (lf 6124994653782087483412) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548875) (lf 954852740864573456) (lf 81369766608916) (lf 548875)) (node (lf 90068884478223274941366282) (lf 963865987432955920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 963870387492798510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 1130537656955863062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 92918464454791) (lf 139649252048963) (lf 114355115524132) (lf 92918464454791)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843423) (lf 864791189114060854) (lf 1843423) (lf 1843423)) (node (lf 141304359002361) (lf 1044942876092203076) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1140973581) (lf 954863182198366262) (lf 1108019656671526968) (lf 1140973581)) (node (lf 4228309023) (lf 94569274900524) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 15033172044) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 10067542152) (lf 136353804124227) (lf 9076870070726705397868) (lf 10067542152)) (node (lf 57730333745161) (lf 9371729710346070769708) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 747682759690207244) (lf 16040943791) (lf 16040943791)) (node (lf 3539291) (lf 7674728317161321299980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 1144003925214478352) (lf 1044917583901655062) (lf 1335443)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332425) (lf 11677564974) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295513) (lf 138004279394340) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1006739467) (lf 13087637548) (lf 140748628885542) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 9371756724247253647390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305041) (lf 139650191573046) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 129752774836294) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 117660629622848) (lf 1062957271447437380) (lf 9731940489)) (node (lf 4362575929) (lf 900818892795478068) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 1144037465016746080) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 7674512142180183867400) (lf 3326259) (lf 3326259))) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388921869) (lf 8264961094718503436332) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056519836713138) (lf 140754333827084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 666610813934665742) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 117658347921438) (lf 82469278236694) (lf 13221568645)) (node (lf 131404458746023) (lf 9664299024) (lf 131404458746023) (lf 131404458746023)) (node (lf 2056413) (lf 8264961099116549947444) (lf 2056413) (lf 2056413)) (node (lf 140754200461544) (lf 137999850078246) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5167489029) (lf 117659421663278) (lf 9076861025044543668262) (lf 5167489029)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 1008923977160851520) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1071971070926241872) (lf 3293449) (lf 3293449))) (node (node (lf 5704425477) (lf 1117002666804314179) (lf 127550328864838) (lf 5704425477)) (node (lf 117111478853765) (lf 954868685393788992) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 85221278253064) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506497) (lf 8560172030501967134728) (lf 3506497) (lf 3506497))) (node (node (lf 10773348927599370608674) (lf 7084261372214724771856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130855844003982) (lf 109962706092076) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104933028069) (lf 1130485979774369812) (lf 139104933028069) (lf 139104933028069)) (node (lf 3309943) (lf 140747018387470) (lf 3309943) (lf 3309943)))) (node (node (node (lf 9597689991) (lf 95668786282531) (lf 936839987327189028) (lf 9597689991)) (node (lf 3691421747) (lf 774711505488019486) (lf 3691421747) (lf 3691421747)) (node (lf 794717) (lf 9298059832039456702516) (lf 794717) (lf 794717)) (node (lf 1153060609606975724) (lf 138004279394360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 25840603750407) (lf 117659824316468) (lf 114355115524152) (lf 25840603750407)) (node (lf 4362575925) (lf 1144031963700510750) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 116561655005256) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 1130534363923857512) (lf 3375389) (lf 3375389))) (node (node (lf 1252030384766599174) (lf 139648916504652) (lf 9003056057440805912656) (lf 1252030384766599174)) (node (lf 40136939708425) (lf 14228455508) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1130531058946473992) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1153051256106614792) (lf 3457357) (lf 3457357))) (node (node (lf 127005875364007) (lf 11275468816) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512450370236071954) (lf 1135024765385277484) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 2023543) (lf 1130537656821645332) (lf 2023543) (lf 2023543)) (node (lf 3506559) (lf 81368558370836) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 936830092259754004) (lf 1106053)) (node (lf 11745452171) (lf 7084360451406527102992) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 864786791067549742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 137999849668644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9731907717) (lf 819749693805658147) (lf 1107999865461932068) (lf 9731907717)) (node (lf 134152566751380) (lf 963865988372480030) (lf 134152566751380) (lf 134152566751380)) (node (lf 14967038111) (lf 9371810780636921724982) (lf 14967038111) (lf 14967038111)) (node (lf 141304358969537) (lf 1071964473856475204) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 5435957263) (lf 12215148598) (lf 1044942872669372484) (lf 5435957263)) (node (lf 8523341855) (lf 1116987276863143980) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 16912449612) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 7674476113383164837896) (lf 3309863) (lf 3309863))) (node (node (lf 156134677839884) (lf 139652339056707) (lf 1153056760375722092) (lf 156134677839884)) (node (lf 128106595131529) (lf 7822230229749414133804) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 85221546967052) (lf 17114718383) (lf 17114718383)) (node (lf 3440993) (lf 76971720097804) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 774708756708950046) (lf 747680006213517334) (lf 872488965)) (node (lf 129753983303820) (lf 7379562399781945344016) (lf 129753983303820) (lf 129753983303820)) (node (lf 1549291054346960968) (lf 14362722350) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 66528306077753) (lf 138004682096676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624254603) (lf 1135014320024813612) (lf 1153029267886997542) (lf 13624254603)) (node (lf 855784546461073558) (lf 8264961087021922041886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 9150485886046581620800) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 134150821412934) (lf 3260675) (lf 3260675))) (node (node (lf 936828446616682632) (lf 13087801408) (lf 140750642413636) (lf 936828446616682632)) (node (lf 565315) (lf 1116991674909655092) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 136354475212896) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 7674521149379438624776) (lf 3424567) (lf 3424567))) (node (node (lf 1581201) (lf 17046986878) (lf 1581201) (lf 1581201)) (node (lf 59928820162573) (lf 9371765739143089799212) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867061) (lf 747682759824424974) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162479) (lf 140747018108942) (lf 3162479) (lf 3162479)))) (node (node (node (lf 882786900221427845) (lf 10603749406) (lf 936831191771381782) (lf 882786900221427845)) (node (lf 1071952929991475342) (lf 9150539902853831098384) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056415) (lf 7379562419573154644020) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1130533259983028262) (lf 2072827) (lf 2072827))) (node (node (lf 95117487743109) (lf 11677491246) (lf 1153055656166457382) (lf 95117487743109)) (node (lf 11585104751533025017898) (lf 117658347995166) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876131) (lf 1144031965982212160) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 138004279394392) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 1144024269602144328) (lf 17180590150) (lf 14295408787)) (node (lf 1026930679425286276) (lf 1144019869743693888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 137997836550152) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 74772696842248) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 86871082516496) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 117659287519276) (lf 1712209) (lf 1712209)) (node (lf 136905641205941) (lf 137998641856532) (lf 136905641205941) (lf 136905641205941)) (node (lf 3187075) (lf 1044913185855569934) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 105564391079971) (lf 127550328602660) (lf 11208351879)) (node (lf 12148170899) (lf 1008898686111711262) (lf 12148170899) (lf 12148170899)) (node (lf 8389369933) (lf 116560312827956) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 134150821412920) (lf 2089087) (lf 2089087))) (node (node (lf 96216999387271) (lf 12080930868) (lf 140751447654456) (lf 96216999387271)) (node (lf 4094074925) (lf 9371954882630858309662) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1117010368754810952) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1130538761970434152) (lf 3490077) (lf 3490077))) (node (node (lf 12282224791) (lf 117661972848724) (lf 1153055658985029712) (lf 12282224791)) (node (lf 57730333745223) (lf 15033761888) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 1098963530357309448) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375445) (lf 1152999579327774732) (lf 3375445) (lf 3375445))) (node (node (lf 8486285992611741450374) (lf 6641602564839673528336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 9298167914032467279916) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086666477846630) (lf 85222217777174) (lf 13798732086666477846630) (lf 13798732086666477846630)) (node (lf 878288798419763216) (lf 747678906701889556) (lf 878288798419763216) (lf 878288798419763216)))))) (node (node (node (node (node (lf 90117) (lf 878296495001272336) (lf 81369766494228) (lf 90117)) (node (lf 15570641062) (lf 7822194185559232315408) (lf 15570641062) (lf 15570641062)) (node (lf 64327135158293) (lf 9298276000423524368428) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672231) (lf 882787998591647766) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1188959098322862084) (lf 123158389915744) (lf 107758045659172) (lf 1188959098322862084)) (node (lf 1482805) (lf 6641602572536254922782) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 123157382692916) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 107762541969476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745222795) (lf 1144013272338382900) (lf 17180590136) (lf 11745222795)) (node (lf 1024061) (lf 9372062969021915398174) (lf 1024061) (lf 1024061)) (node (lf 6778560549) (lf 9298276015816687157320) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 1130537662727225452) (lf 3522847) (lf 3522847))) (node (node (lf 118209782145171) (lf 1135023667417153620) (lf 140753326932056) (lf 118209782145171)) (node (lf 44535120437257) (lf 1144052855092527228) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371768492) (lf 140754333794312) (lf 138554371768492) (lf 138554371768492)) (node (lf 3211609) (lf 1107962482066227212) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138823) (lf 13087408144) (lf 1098959680724205588) (lf 1138823)) (node (lf 3020251149) (lf 9150395787665754980368) (lf 3020251149) (lf 3020251149)) (node (lf 135804653068439) (lf 7822320302841473335342) (lf 135804653068439) (lf 135804653068439)) (node (lf 9150697582724241866934) (lf 10402447396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 110512261111941) (lf 117659287257123) (lf 1099005860212703268) (lf 110512261111941)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 12986944728738600517712) (lf 12214435894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956119745) (lf 140754334285892) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10035389073414974177288) (lf 1144014371850010678) (lf 8560226106682844512324) (lf 10035389073414974177288)) (node (lf 12819292335) (lf 95668786528302) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 136353669906516) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 6124958618387998687240) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 127557309112456) (lf 9297969755648862617644) (lf 127557309112456) (lf 127557309112456)) (node (lf 111830139851395719213236274) (lf 1130531059214909452) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3162467) (lf 1153035863212032012) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 819741998096760862) (lf 82468070162454) (lf 2483134469)) (node (lf 7449468967) (lf 7822320286348798918672) (lf 7449468967) (lf 7449468967)) (node (lf 761931) (lf 136351119769646) (lf 761931) (lf 761931)) (node (lf 136905775554793) (lf 138005219033124) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957195) (lf 819750800632234030) (lf 8560226090190170095654) (lf 1140957195)) (node (lf 35737953558581) (lf 7822284265248361283614) (lf 35737953558581) (lf 35737953558581)) (node (lf 843843) (lf 12885524544) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 17180876870) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1144019866924638272) (lf 1153055658179723332) (lf 12013707411)) (node (lf 1663171) (lf 100066833039414) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 138555109113976) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 7674593206973476683784) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 14027415695) (lf 105564659515436) (lf 14027415695) (lf 14027415695)) (node (lf 112434528969722038816768052) (lf 85221681332238) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3178869) (lf 78071231610894) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4764803079) (lf 1134993975838007326) (lf 1098960780235833366) (lf 4764803079)) (node (lf 3154485265) (lf 9298167898639304491024) (lf 3154485265) (lf 3154485265)) (node (lf 2056395) (lf 9150449850652492824628) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 140748629696550) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 94567463469188) (lf 1144009973803499566) (lf 140750642249784) (lf 94567463469188)) (node (lf 1466539) (lf 116558836432926) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 9298276011418640646208) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 138005219033176) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 123156241842252) (lf 140753461166150) (lf 954862087049461892)) (node (lf 12027736542807803314182) (lf 1117002670025932872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 74775045652488) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 8560226073697495678984) (lf 3211591) (lf 3211591))) (node (node (lf 100617059377319) (lf 783718703803252752) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513254010118275088) (lf 8265096202707324796972) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 134705544077493) (lf 85222083985428) (lf 134705544077493) (lf 134705544077493)) (node (lf 3441021) (lf 1153052356020912142) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155655) (lf 864770297789153296) (lf 7674728321559367811092) (lf 155655)) (node (lf 15570641032) (lf 9371720687753653223440) (lf 15570641032) (lf 15570641032)) (node (lf 64327135043605) (lf 98967723868206) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440055) (lf 137998776336406) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1188989885118226438) (lf 138549740724348) (lf 127550328717348) (lf 1188989885118226438)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338079) (lf 139650057355316) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 1130517868833275972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6420178585566483398790) (lf 900827140072210486) (lf 1108015258624950328) (lf 6420178585566483398790)) (node (lf 4362592287) (lf 819749701456150572) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 123159664394316) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 140754334679156) (lf 3260709) (lf 3260709))) (node (node (lf 10134659209) (lf 1753123) (lf 9076861061328427384936) (lf 10134659209)) (node (lf 57730333810761) (lf 963865989312004140) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538450182190) (lf 698140415009931276) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3359067) (lf 936825693676175372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1153055654958497812) (lf 1204363)) (node (lf 7315234853) (lf 819734302119346192) (lf 7315234853) (lf 7315234853)) (node (lf 135254360342678) (lf 9371846805035894243374) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528440393833) (lf 8255111204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13490266249) (lf 1008913530458210348) (lf 91265371144230) (lf 13490266249)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401323098192) (lf 9298167919530025418806) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1157564758855778496) (lf 16845045830) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 9731956873) (lf 105558217064483) (lf 9076734940747651481668) (lf 9731956873)) (node (lf 17114325167) (lf 1144009974139043886) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 9372081013107238862932) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 7674485120582419595272) (lf 3162419) (lf 3162419))) (node (node (lf 1288081174635470862) (lf 16644333688) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1663115) (lf 819749695282135084) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 1098963530625744908) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 1153049057351761932) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630814725) (lf 107212987531294) (lf 140747555143702) (lf 4630814725)) (node (lf 61026049810447) (lf 9298059812248247402512) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827037) (lf 7379517383576880857140) (lf 1827037) (lf 1827037)) (node (lf 140754200477940) (lf 882796796832153638) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3020038157) (lf 95662612439086) (lf 140748629147686) (lf 3020038157)) (node (lf 1405189058262908980) (lf 9298023791147809767454) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 942147) (lf 9150539929242110165056) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 1044949473161969744) (lf 3211529) (lf 3211529))) (node (node (lf 3556941843) (lf 117661167542344) (lf 1098992666072973382) (lf 3556941843)) (node (lf 97926681079912863791333380) (lf 1135007172930797622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835670185) (lf 698136016694919176) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 882780298453483528) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 6346391609265000529936) (lf 1400995) (lf 1400995)) (node (lf 16040681615) (lf 900814488574951468) (lf 16040681615) (lf 16040681615)) (node (lf 139104664576213) (lf 1071941932995690510) (lf 139104664576213) (lf 139104664576213)) (node (lf 3211639) (lf 882783598196326414) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2617434119) (lf 94569275613228) (lf 1153051257046138902) (lf 2617434119)) (node (lf 167128854790160) (lf 9298275985030361579536) (lf 167128854790160) (lf 167128854790160)) (node (lf 6510321749) (lf 963880283500249140) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 10402447416) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 17043571204103) (lf 900818886352986164) (lf 129749620408376) (lf 17043571204103)) (node (lf 2056363) (lf 1008923974879150110) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 13422395464) (lf 1990819) (lf 1990819)) (node (lf 3227927) (lf 1062977065811017832) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 136352529055820) (lf 1062963868517204048) (lf 10256632915856606773254)) (node (lf 44535120453701) (lf 1376332) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 85221278679048) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 140746615881736) (lf 3342663) (lf 3342663))) (node (node (lf 127005875314855) (lf 92368641032208) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206673) (lf 9371900847131911159852) (lf 15101206673) (lf 15101206673)) (node (lf 9150688575524852891828) (lf 1062934734143586324) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3383707) (lf 675621311724306452) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 954842291477438480) (lf 1044916484390305812) (lf 286739)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 134704470204565) (lf 8264961095818015064110) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 1130538756467507222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 110510650499207) (lf 783720904101576748) (lf 1044949469739221028) (lf 110510650499207)) (node (lf 93091568025198314593337364) (lf 9371720695450234617886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17114603743) (lf 963875885587890230) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 1130531062973005892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 44531361898509) (lf 117659958534198) (lf 140753863868472) (lf 44531361898509)) (node (lf 8523341879) (lf 954857690277511212) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1117015860944044108) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 5534653800828964536328) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 136353804738680) (lf 1153052362329145452) (lf 1302683)) (node (lf 99135754527523827993837576) (lf 7084360466799689891884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114718439) (lf 85221546852364) (lf 17114718439) (lf 17114718439)) (node (lf 3318163) (lf 882782498684698636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 1143993478645571600) (lf 1098960780235407382) (lf 1597587)) (node (lf 11611226252) (lf 9150404794865009737744) (lf 11611226252) (lf 11611226252)) (node (lf 66526963769429) (lf 116559910174766) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295481) (lf 129752774836260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033287691) (lf 1116987273641295907) (lf 882796791127900198) (lf 5033287691)) (node (lf 135801968418983) (lf 7084369466302363254814) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 900825483691229248) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 138004547862598) (lf 3195139) (lf 3195139))) (node (node (lf 114908697043081) (lf 12885426211) (lf 1071964470836396100) (lf 114908697043081)) (node (lf 1441187619047702584) (lf 98967321411636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 16644751480) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 1153002877594271752) (lf 3424565) (lf 3424565))) (node (node (lf 1302673) (lf 16912449603) (lf 1302673) (lf 1302673)) (node (lf 59928551710733) (lf 100067101294636) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 698139315632504846) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 7674512145478718750734) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10000375941) (lf 117660831694878) (lf 1044917583901933590) (lf 10000375941)) (node (lf 131403384938639) (lf 1116971880478769168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810587) (lf 100067638165556) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 1044926383417786406) (lf 1024123) (lf 1024123))) (node (node (lf 5167751181) (lf 1008901984982138926) (lf 1153051258119880742) (lf 5167751181)) (node (lf 499763) (lf 9298059819944828796958) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 14362869824) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1098992668690514000) (lf 3326217) (lf 3326217))) (node (node (lf 5704687637) (lf 1117002671837872200) (lf 130849266401350) (lf 5704687637)) (node (lf 125907571875973) (lf 1008911880922333248) (lf 125907571875973) (lf 125907571875973)) (node (lf 9150634525732254580904) (lf 137997836386312) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522881) (lf 9002893888271801679880) (lf 3522881) (lf 3522881))) (node (node (lf 10773348923200854310916) (lf 7379409277394614468624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978771065159822) (lf 9150485875051465343020) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104933028053) (lf 85222083559444) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342711) (lf 936826793724870670) (lf 3342711) (lf 3342711)))) (node (node (node (lf 10134560903) (lf 95668787241006) (lf 140748628738084) (lf 10134560903)) (node (lf 3691405331) (lf 819747501761806366) (lf 3691405331) (lf 3691405331)) (node (lf 6241820749) (lf 9371846808334429126708) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609606975708) (lf 129752774836280) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9961448974183116652550) (lf 1008905283517022260) (lf 1044949469739221048) (lf 9961448974183116652550)) (node (lf 4362575917) (lf 123155906297886) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 9298113886230101524552) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 1099005862830047336) (lf 3391773) (lf 3391773))) (node (node (lf 1252030385236402182) (lf 139646433067075) (lf 9003074071839315427408) (lf 1252030385236402182)) (node (lf 48933703852103) (lf 1144030864859971668) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429720636300764741676) (lf 1062934733338279944) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3178833) (lf 1153055654153191432) (lf 3178833) (lf 3178833))) (node (node (lf 127005338427527) (lf 1116985076229275664) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 1144031964640034860) (lf 14430150867) (lf 14430150867)) (node (lf 69827109511283) (lf 1130538756333289492) (lf 69827109511283) (lf 69827109511283)) (node (lf 3539327) (lf 936830091722522644) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 9002947938064399990804) (lf 1138821)) (node (lf 15772016811) (lf 7379508356586416799760) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 7822284274044454305838) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 10402332708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 92918464454789) (lf 819749701120606252) (lf 140751447654436) (lf 92918464454789)) (node (lf 134152566751380) (lf 8264925058224903012382) (lf 134152566751380) (lf 134152566751380)) (node (lf 2089183) (lf 109963377180726) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 1098986071620747332) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1140957193) (lf 12214362166) (lf 1098986069003124804) (lf 1140957193)) (node (lf 12953575607) (lf 1135001675372658732) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 17046683724) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 630578720528236552) (lf 3326247) (lf 3326247))) (node (node (lf 156136825323532) (lf 15033172003) (lf 9076897093423981297774) (lf 156136825323532)) (node (lf 128107132035209) (lf 963869287846936620) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 936833944040112140) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3473761) (lf 140746884169740) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 878296495940796446) (lf 747680007421476886) (lf 1409359877)) (node (lf 15839109260) (lf 864770298393133072) (lf 15839109260) (lf 15839109260)) (node (lf 1549304248956297300) (lf 1117010367009980462) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 66528305946681) (lf 134150821412900) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476787339) (lf 1144008874291871788) (lf 91265371258918) (lf 11476787339)) (node (lf 1107989974220161190) (lf 100066161770526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 9298059838636526469184) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 138005084799046) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 1116998268757762112) (lf 9003056050843736145988) (lf 1204243)) (node (lf 581699) (lf 1135006073419169844) (lf 581699) (lf 581699)) (node (lf 1621361843598311496) (lf 138553498501216) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3178809) (lf 1153003977105915912) (lf 3178809) (lf 3178809))) (node (node (lf 1843345) (lf 17046683715) (lf 1843345) (lf 1843345)) (node (lf 59928551661581) (lf 7379562415175108132908) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 85221681070094) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244399) (lf 7674593210272011567118) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1153035863883120662) (lf 1105927)) (node (lf 1071961176664260750) (lf 9298113855443775946768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1826971) (lf 864790089602433076) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1071947981182058534) (lf 2089211) (lf 2089211))) (node (node (lf 774698310208405636) (lf 13087653934) (lf 107756837699640) (lf 774698310208405636)) (node (lf 1564851) (lf 1008893184392658974) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 123158187999296) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 129752774836312) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283283) (lf 116559171977292) (lf 1099005860212703302) (lf 117110136283283)) (node (lf 8412670170696942895236) (lf 109962437689416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 882790748243132424) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 1044909887320539144) (lf 3227973) (lf 3227973))) (node (node (lf 10846928735012479320070) (lf 9150296708473952649232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395977) (lf 1008900880974053420) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641074869) (lf 882790749048438804) (lf 136905641074869) (lf 136905641074869)) (node (lf 3219847) (lf 140747018534926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 105564391891008) (lf 135247849521188) (lf 11208417415)) (node (lf 16308936883) (lf 11275583518) (lf 16308936883) (lf 16308936883)) (node (lf 761933) (lf 9150539922645040398388) (lf 761933) (lf 761933)) (node (lf 14093884496544902529118) (lf 138005084799032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731956871) (lf 12080144436) (lf 127550328864824) (lf 9731956871)) (node (lf 499765) (lf 136350046027806) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1135024767264325704) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 140754334580840) (lf 3522845) (lf 3522845))) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 1099005860212703320) (lf 14429708439)) (node (lf 48933166964745) (lf 16644374648) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817700) (lf 1130537656016338952) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391829) (lf 666609713080860684) (lf 3391829) (lf 3391829))) (node (node (lf 8486322021408760414342) (lf 6715389541134645952528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 9371954890327439704108) (lf 14430134419) (lf 14430134419)) (node (lf 13798705064518622167094) (lf 137998775910422) (lf 13798705064518622167094) (lf 13798705064518622167094)) (node (lf 92369916657680) (lf 747678907909849108) (lf 92369916657680) (lf 92369916657680)))))) (node (node (node (node (node (lf 155653) (lf 783715955024183312) (lf 1044916484390191124) (lf 155653)) (node (lf 127554691580040) (lf 94567664025616) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610181) (lf 9372062976718496792620) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672215) (lf 1130511268676403222) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9740205138888510980100) (lf 1376419) (lf 140750642249764) (lf 9740205138888510980100)) (node (lf 31339638579221) (lf 7379472335485979164702) (lf 31339638579221) (lf 31339638579221)) (node (lf 138553499295956) (lf 9298167918430513791028) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304358953199) (lf 107760394485828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671480967) (lf 1144013269854871604) (lf 1099005860212703288) (lf 10671480967)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1008922871206674508) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1108015261108060268) (lf 3178789) (lf 3178789))) (node (node (lf 118209782210711) (lf 1144030864524427348) (lf 140753461166168) (lf 118209782210711)) (node (lf 57730333745221) (lf 6641611587432091074604) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 698136016963354636) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 140746883891212) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 1116982327450206224) (lf 140747421188116) (lf 1204359)) (node (lf 7315234859) (lf 9297969740255699828752) (lf 7315234859) (lf 7315234859)) (node (lf 135254830145746) (lf 963880283097595950) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957162926262) (lf 8254963748) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11342585993) (lf 1008900880973791267) (lf 1108015258624950308) (lf 11342585993)) (node (lf 65424767508519) (lf 7822230222052832739358) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348696) (lf 116560447045686) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124410592) (lf 114359611818054) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 79724190736521) (lf 1144014369366499382) (lf 8707800059272789360708) (lf 79724190736521)) (node (lf 12819292319) (lf 11678318638) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 138552693194836) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 639585917635510280) (lf 3211569) (lf 3211569))) (node (node (lf 1288063580368977934) (lf 1135030262339436640) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1044949476249731208) (lf 9371756731943835041836) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577896691) (lf 1062934733606715404) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 1044912086343942156) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 864777994370547742) (lf 82469278122006) (lf 4630618117)) (node (lf 7449600047) (lf 963880281084330000) (lf 7449600047) (lf 7449600047)) (node (lf 778323) (lf 138550143057966) (lf 778323) (lf 778323)) (node (lf 141303956300009) (lf 17181138980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3020005387) (lf 819750794189783086) (lf 1153035864956862502) (lf 3020005387)) (node (lf 66524279136309) (lf 963875883977277470) (lf 66524279136309) (lf 66524279136309)) (node (lf 843811) (lf 1116998268757835840) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 17181925446) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 954873077803057219) (lf 114355115524166) (lf 14161191059)) (node (lf 1728707) (lf 117659959361590) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 139654620758136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 74771488768008) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 1144052852273938499) (lf 352291) (lf 352291)) (node (lf 16040845521) (lf 9150449846254446313516) (lf 16040845521) (lf 16040845521)) (node (lf 139104933028083) (lf 1044920335231418382) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195253) (lf 1098956382189060110) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1543626759) (lf 1135014319085289502) (lf 140747555405846) (lf 1543626759)) (node (lf 4362461201) (lf 136349106503696) (lf 4362461201) (lf 4362461201)) (node (lf 1663131) (lf 9371810779537410097204) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 140754334040102) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 94567664820356) (lf 819754092724666420) (lf 114354578571320) (lf 94567664820356)) (node (lf 1466523) (lf 9150539910550412492830) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 9372062987713613070400) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 17181139032) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 123158389325900) (lf 140753863868486) (lf 1237015)) (node (lf 12027736542807803314182) (lf 1135017068535447624) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 137997836664840) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 9002947931467330224136) (lf 3227975) (lf 3227975))) (node (node (lf 96218610196615) (lf 810740301567524880) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513262256791060496) (lf 116559775957036) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 9298276040563618513108) (lf 137998642118676) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3506557) (lf 1153056754067488782) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 900799095143424016) (lf 882786896731209748) (lf 548871)) (node (lf 1400875) (lf 7379481334988652527632) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775308983) (lf 1130531059885998102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1188989885118226436) (lf 138551552704636) (lf 134148203790372) (lf 1188989885118226436)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523603999) (lf 9372062981116543303732) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 107762542116932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1187857) (lf 100066497495094) (lf 140753326932024) (lf 1187857)) (node (lf 8523358271) (lf 864785697729937452) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1753164) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 140754334695542) (lf 3309861) (lf 3309861))) (node (node (lf 1237129) (lf 1753155) (lf 9076897090125446414440) (lf 1237129)) (node (lf 48933703852041) (lf 95669054717996) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718443) (lf 85221546688524) (lf 17114718443) (lf 17114718443)) (node (lf 3391835) (lf 1062926485121597452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 1134986279256612880) (lf 936831191234150422) (lf 1335435)) (node (lf 7315365933) (lf 7822239221555506102288) (lf 7315365933) (lf 7315365933)) (node (lf 135254830145686) (lf 954858784151928878) (lf 135254830145686) (lf 135254830145686)) (node (lf 66528440393817) (lf 16845045796) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7379454313395251101828) (lf 11543085091) (lf 1044926379994841126) (lf 7379454313395251101828)) (node (lf 93694038668630720082395158) (lf 9150395795362336374814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321425) (lf 136351656640566) (lf 15101321425) (lf 15101321425)) (node (lf 1157563659344150720) (lf 127553751547974) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 114908697059465) (lf 105558217089088) (lf 1153035866970128452) (lf 114908697059465)) (node (lf 17114325151) (lf 819754099502661684) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 15034138720) (lf 16577847527) (lf 16577847527)) (node (lf 3195187) (lf 639585919782993928) (lf 3195187) (lf 3195187))) (node (node (lf 10671546511) (lf 16643981379) (lf 10671546511) (lf 10671546511)) (node (lf 15772246155) (lf 7822239236948668891180) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 1107970729880502284) (lf 16577880243) (lf 16577880243)) (node (lf 3260777) (lf 9076861010750892507148) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9463472261) (lf 954849988058832926) (lf 882787996242837526) (lf 9463472261)) (node (lf 131403384971431) (lf 9371846788543219826704) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810643) (lf 7822239241346715402292) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 91269867552806) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5167521805) (lf 954858789453594670) (lf 8781695105466144456742) (lf 5167521805)) (node (lf 1405189058732695606) (lf 9371810767442782191646) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 548899) (lf 9298113881832055013440) (lf 548899) (lf 548899)) (node (lf 3227913) (lf 1130531063778312272) (lf 3227913) (lf 3227913))) (node (node (lf 5704425491) (lf 13422362691) (lf 1107999865461932102) (lf 5704425491)) (node (lf 97926681115941660810297348) (lf 1144014372185554998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425608) (lf 698139315229851656) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375425) (lf 7674728314962298044424) (lf 3375425) (lf 3375425))) (node (node (lf 1466531) (lf 6641539514444890226704) (lf 1466531) (lf 1466531)) (node (lf 130856783577290) (lf 7822320301741961707564) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104664576181) (lf 1130534357884059662) (lf 139104664576181) (lf 139104664576181)) (node (lf 3252619) (lf 936826793187917838) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 94569274826796) (lf 1153055655092715542) (lf 4764917767)) (node (lf 167130062749712) (lf 9372062961325334003728) (lf 167130062749712) (lf 167130062749712)) (node (lf 6510321741) (lf 109963242962996) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 16844898360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 25840603766799) (lf 98961147322420) (lf 134148203790392) (lf 25840603766799)) (node (lf 2056347) (lf 14362591262) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1117002666804346952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 1130533264412213352) (lf 3277079) (lf 3277079))) (node (node (lf 1252017190627065862) (lf 138546787221571) (lf 1098992666073038928) (lf 1252017190627065862)) (node (lf 48933166964805) (lf 138549740404812) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478797) (lf 137997836812296) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457353) (lf 1153049057083326472) (lf 3457353) (lf 3457353))) (node (node (lf 127004935774343) (lf 954855489643642896) (lf 127004935774343) (lf 127004935774343)) (node (lf 123159329702032) (lf 1008923975818674220) (lf 123159329702032) (lf 123159329702032)) (node (lf 9298262528114529304756) (lf 1130533258775068692) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3408255) (lf 675621313871790100) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 117657408397328) (lf 1098959680724058132) (lf 548883)) (node (lf 11611234443) (lf 9371729694952907980816) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364932) (lf 100067235512366) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 140754333909014) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11342520455) (lf 810742501865848876) (lf 1071971067906097188) (lf 11342520455)) (node (lf 12148162708) (lf 7084333437505344225310) (lf 12148162708) (lf 12148162708)) (node (lf 1827031) (lf 105565330604086) (lf 1827031) (lf 1827031)) (node (lf 141304359002305) (lf 1062957274601717828) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1140973577) (lf 1008906383028650038) (lf 936856480001867844) (lf 1140973577)) (node (lf 4228243487) (lf 1008900885806055468) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 1135030259721961548) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 6124949611188743929864) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 138552827412547) (lf 9076897092324469669996) (lf 1269907)) (node (lf 128107132035269) (lf 7379508371979579588652) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 882790748511567884) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375457) (lf 8560172032700990390284) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 1144021517400522768) (lf 140747554979862) (lf 7158066364012550996100)) (node (lf 15839109290) (lf 9297978747454954586128) (lf 15839109290) (lf 15839109290)) (node (lf 66526426865737) (lf 9298113871936450363438) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440164409) (lf 138004547862564) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9597722763) (lf 1116987276527599660) (lf 7674728331454972461094) (lf 9597722763)) (node (lf 135802505322663) (lf 819741998700740638) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821457) (lf 7822320312737077985344) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 130852286480454) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 12886237248) (lf 1098986069003272260) (lf 14026940557)) (node (lf 17248559295) (lf 1008905283852566580) (lf 17248559295) (lf 17248559295)) (node (lf 1621361843598311524) (lf 16913186940) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359031) (lf 6124994647185017716744) (lf 3359031) (lf 3359031))) (node (node (lf 1581215) (lf 16913031292) (lf 1581215) (lf 1581215)) (node (lf 59928820162629) (lf 9150404810258172526636) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329415253) (lf 698140415144149006) (lf 68727329415253) (lf 68727329415253)) (node (lf 3195245) (lf 7674521152677973508110) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221601413) (lf 1008895937332641822) (lf 1062931982679851030) (lf 13221601413)) (node (lf 855780147877691534) (lf 1134986279256686608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827027) (lf 9297978767246163886132) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 1130531060959739942) (lf 1040507) (lf 1040507))) (node (node (lf 81000834017446539126980612) (lf 11677319203) (lf 1153052357631524902) (lf 81000834017446539126980612)) (node (lf 1007677) (lf 9371846796239801221150) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 1117010368217940032) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 140754334384208) (lf 3195149) (lf 3195149))) (node (node (lf 10182981059645083369476) (lf 1135017070347386952) (lf 134148203937862) (lf 10182981059645083369476)) (node (lf 1026937276696404162) (lf 12886278208) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117020816129196200) (lf 747682759421771784) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3547567) (lf 1153029265873731592) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 711647911062257680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130856783577230) (lf 9298059827641410191404) (lf 130856783577230) (lf 130856783577230)) (node (lf 139104933028021) (lf 137998641692692) (lf 139104933028021) (lf 139104933028021)) (node (lf 3424633) (lf 8560226076996030562318) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 98967322124340) (lf 4698079268) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 864783498035593246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 12080218164) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606910172) (lf 138004547862584) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 96216999387275) (lf 1008913530995081268) (lf 1062963868517138488) (lf 96216999387275)) (node (lf 532541) (lf 9150593953745941037086) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 9371900862525073948744) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 1130537662458789992) (lf 3440925) (lf 3440925))) (node (node (lf 12282159251) (lf 139651063988300) (lf 9076861048134287851600) (lf 12282159251)) (node (lf 57729796874311) (lf 1753256) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845393964) (lf 1130533257969762312) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3244369) (lf 1153056753664835592) (lf 3244369) (lf 3244369))) (node (node (lf 6715398561535624495238) (lf 1144006673993547792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309199059) (lf 123156845821996) (lf 16309199059) (lf 16309199059)) (node (lf 69827109511223) (lf 140747891441684) (lf 69827109511223) (lf 69827109511223)) (node (lf 734173610343907344) (lf 81369766330388) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1044916484390453268) (lf 1204357)) (node (lf 15771984011) (lf 810727102864588816) (lf 15771984011) (lf 15771984011)) (node (lf 9003002017000365523092) (lf 963875885051019310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363734) (lf 16844783652) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 110510650499205) (lf 94563100811308) (lf 127550328864804) (lf 110510650499205)) (node (lf 16376045716) (lf 95668115193886) (lf 16376045716) (lf 16376045716)) (node (lf 1826975) (lf 9150485880549023481910) (lf 1826975) (lf 1826975)) (node (lf 141304224751841) (lf 1130537660042870852) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 44531361882121) (lf 13087719478) (lf 1107993268392083524) (lf 44531361882121)) (node (lf 12953575599) (lf 1144008874627416108) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 14363033684) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 9002641686692668473352) (lf 3162411) (lf 3162411))) (node (node (lf 156136825651220) (lf 15033720928) (lf 156136825651220) (lf 156136825651220)) (node (lf 127557309112516) (lf 8264952087519248678956) (lf 127557309112516) (lf 127557309112516)) (node (lf 1990771) (lf 85221547114508) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 936825694213242892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 783715955963707422) (lf 8560036930209727168534) (lf 2483101701)) (node (lf 1433647) (lf 7822284257551779889168) (lf 1433647) (lf 1433647)) (node (lf 1549304248486494280) (lf 1144031964774252590) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 66527500640313) (lf 134148673929252) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624270987) (lf 1144021519279570988) (lf 1044926379994955814) (lf 13624270987)) (node (lf 1107989974220161174) (lf 9297978755151535980574) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 827459) (lf 9371846814931498893376) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 135250333057094) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 1135012667535654947) (lf 1153049061109858372) (lf 1543675923)) (node (lf 614467) (lf 1144013272673927220) (lf 614467) (lf 614467)) (node (lf 1621361843598295112) (lf 139653010145376) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3211577) (lf 936823494652755976) (lf 3211577) (lf 3211577))) (node (node (lf 1843393) (lf 17047249022) (lf 1843393) (lf 1843393)) (node (lf 100344237589254090412032012) (lf 864785691555921964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329300565) (lf 882790748645785614) (lf 68727329300565) (lf 68727329300565)) (node (lf 3285391) (lf 1153012773601722382) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 1116979577060089886) (lf 1044917583902081046) (lf 1006706695)) (node (lf 1071961176664227982) (lf 9371900831738748370960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728715) (lf 7822284277342989189172) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1130537658029604902) (lf 2056435) (lf 2056435))) (node (node (lf 79174300680324) (lf 1116988376039227438) (lf 936856480001851448) (lf 79174300680324)) (node (lf 1564843) (lf 10603823134) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 136352327729216) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 138004547862616) (lf 3244303) (lf 3244303))) (node (node (lf 12147925125) (lf 116553870311491) (lf 140753058463814) (lf 12147925125)) (node (lf 1026937276495052932) (lf 954873083440300104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 882780302010253320) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1098953083654291464) (lf 3293509) (lf 3293509))) (node (node (lf 10847144912193109418018) (lf 9297870661063897497616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388905489) (lf 11543347244) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664461525) (lf 1130511268542185492) (lf 139104664461525) (lf 139104664461525)) (node (lf 3375485) (lf 9076861011850404134926) (lf 3375485) (lf 3375485)))) (node (node (node (lf 747680011046158471) (lf 109962438402120) (lf 17180327972) (lf 747680011046158471)) (node (lf 12282388627) (lf 1116985077168799774) (lf 12282388627) (lf 12282388627)) (node (lf 1024093) (lf 1008923976355545140) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902529086) (lf 138005219033144) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 96217938927759) (lf 13087703092) (lf 129749620555832) (lf 96217938927759)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 136352864600136) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1071986464089030764) (lf 3359007) (lf 3359007))) (node (node (lf 12282159239) (lf 14227767363) (lf 1108013059601662040) (lf 12282159239)) (node (lf 57729259986953) (lf 16912810108) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1107970729612066824) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424597) (lf 666609716570521612) (lf 3424597) (lf 3424597))) (node (node (lf 8486322024707295297670) (lf 7084324422609508073488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 136350985551916) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 747682760361295894) (lf 140204444672243) (lf 140204444672243)) (node (lf 774698303698001936) (lf 8560036929110215540756) (lf 774698303698001936) (lf 774698303698001936)))))) (node (node (node (node (node (lf 548869) (lf 810737552788455440) (lf 1098959680723943444) (lf 548869)) (node (lf 127554691580040) (lf 9150359758868735950864) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972254741) (lf 9372080991117006307372) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672183) (lf 85222218055702) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9740205138888510980100) (lf 1597608) (lf 114354578571300) (lf 9740205138888510980100)) (node (lf 64325255864371) (lf 774706002426953758) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 136351522422836) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 138001863196740) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11745222791) (lf 900819991971561526) (lf 1108013059601662008) (lf 11745222791)) (node (lf 4362592311) (lf 783720904437121068) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 14227767372) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 140754334613612) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 1144030862041055299) (lf 1108019656671527000) (lf 7896026205551422750854)) (node (lf 48933166948361) (lf 6715398563727063498796) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 698139315498287116) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293529) (lf 1153012773467504652) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335431) (lf 1116971880478695440) (lf 9003056024455457079316) (lf 1335431)) (node (lf 59926403964941) (lf 9371756716550672252944) (lf 59926403964941) (lf 59926403964941)) (node (lf 122060220809366) (lf 109962840309806) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372058511608756486326) (lf 16844898340) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13490069641) (lf 1008900885470511148) (lf 140753326932004) (lf 13490069641)) (node (lf 65424767508503) (lf 963869286907412510) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457348688) (lf 14362787894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124410560) (lf 138002668585030) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 9731956877) (lf 1144021519950659638) (lf 8781587035567761784900) (lf 9731956877)) (node (lf 17114325175) (lf 1116988376374771758) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 139652204838996) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 7231763262812585050120) (lf 3244337) (lf 3244337))) (node (node (lf 1288081172555022350) (lf 1144037461594194016) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12175328511995280900106) (lf 7084369473998944649260) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443662547) (lf 1130533258238197772) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 1062926485121859596) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 1044917583901818902) (lf 2483200005)) (node (lf 7449468943) (lf 109960827043856) (lf 7449468943) (lf 7449468943)) (node (lf 778315) (lf 139649654702126) (lf 778315) (lf 778315)) (node (lf 141303956283625) (lf 17181925412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5167489035) (lf 900815587817930787) (lf 1044926379995103270) (lf 5167489035)) (node (lf 66524816023607) (lf 105563719991326) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1135012667535753280) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 114359611883600) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 1044949469739221062) (lf 7748434236364146507923)) (node (lf 1613893) (lf 1008906383364194358) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 139654889193596) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 936823494652919816) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 14966988943) (lf 9298023798844391161900) (lf 14966988943) (lf 14966988943)) (node (lf 136905641320661) (lf 1130531059349127182) (lf 136905641320661) (lf 136905641320661)) (node (lf 3228021) (lf 140747018272782) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2617368583) (lf 1144003926154002462) (lf 9003056025554968707094) (lf 2617368583)) (node (lf 4362444817) (lf 138548129792016) (lf 4362444817) (lf 4362444817)) (node (lf 9224371956932425629850) (lf 900818886621462580) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 107762541953080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1171471) (lf 864790088998453300) (lf 5906153528) (lf 1171471)) (node (lf 2056371) (lf 9298113863140357341214) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 9372081002112122585152) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 17180876888) (lf 3162391) (lf 3162391))) (node (node (lf 30238650327059) (lf 622659) (lf 140753998102598) (lf 30238650327059)) (node (lf 1468229558381068294) (lf 116559507521612) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040943819) (lf 936833943771676680) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 1153035862943596552) (lf 3260743) (lf 3260743))) (node (node (lf 127005338443943) (lf 819747500822282256) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206729) (lf 9150539918246993887276) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513076) (lf 1044920335634071572) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3539325) (lf 675621310382129172) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 79169938022416) (lf 1153029266679037972) (lf 155659)) (node (lf 3154485291) (lf 783705505100316688) (lf 3154485291) (lf 3154485291)) (node (lf 102762089264516544363790356) (lf 7822239238048180518958) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310421719) (lf 1062934734277804054) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9731907719) (lf 139649252352126) (lf 17180442660) (lf 9731907719)) (node (lf 64325255864341) (lf 9150359766565317345310) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101321431) (lf 7379562420672666271798) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 138001863344196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9346855575561) (lf 954863187500105782) (lf 140753461166136) (lf 9346855575561)) (node (lf 4228309039) (lf 900814494748966956) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 139652339056716) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 5239505895649074839560) (lf 3326245) (lf 3326245))) (node (node (lf 1220745) (lf 1753283) (lf 1153055660595642472) (lf 1220745)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 137998104821772) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490139) (lf 140746884055052) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1135014318145765392) (lf 82469277958166) (lf 1597579)) (node (lf 7315234829) (lf 963870385479532560) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951382) (lf 117659421737006) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393785) (lf 127553751547940) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1138699) (lf 11544059948) (lf 1098969576328593446) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 9297969747952281223198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248821471) (lf 138550679928886) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 138004279394374) (lf 3162371) (lf 3162371))) (node (node (lf 14026940559) (lf 954868679756505152) (lf 1044942872669519940) (lf 14026940559)) (node (lf 1581121) (lf 864790095776448564) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1117015867252473952) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 1152999579059339272) (lf 3309875) (lf 3309875))) (node (node (lf 12819095695) (lf 16644595832) (lf 12819095695) (lf 12819095695)) (node (lf 59928820162635) (lf 963870387358580780) (lf 59928820162635) (lf 59928820162635)) (node (lf 16309182643) (lf 140747891376140) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 1153052355886694412) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 954870333990141982) (lf 1153029266813255702) (lf 10000343173)) (node (lf 105015105872015) (lf 954842291477512208) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810635) (lf 963870387895451700) (lf 1810635) (lf 1810635)) (node (lf 140754200477928) (lf 936839992360697894) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3020005381) (lf 954858784151855150) (lf 9003056034351061729318) (lf 3020005381)) (node (lf 1405189058732695604) (lf 963880282023854110) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 106994141370981130044981282) (lf 9371900858127027437632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 1062963871671484496) (lf 3260681) (lf 3260681))) (node (node (lf 3556941829) (lf 13423370312) (lf 140751447654470) (lf 3556941829)) (node (lf 125908377215173) (lf 105564391178304) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425576) (lf 698140414741495816) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 882780299661443080) (lf 3408193) (lf 3408193))) (node (node (lf 10773132750418740527108) (lf 6715326490739862650896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 122059750981774) (lf 963880282963378220) (lf 122059750981774) (lf 122059750981774)) (node (lf 134706483601589) (lf 140747891392526) (lf 134706483601589) (lf 134706483601589)) (node (lf 3277175) (lf 78071231725582) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4765048839) (lf 107213927809068) (lf 91264163037220) (lf 4765048839)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 8389402717) (lf 9150485879449511854132) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 16845045816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 25840603750411) (lf 954862082686738484) (lf 17180442680) (lf 25840603750411)) (node (lf 1126004372394033306) (lf 1117010365936238622) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1876069) (lf 1135017065582264392) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 1071984265065775208) (lf 3326231) (lf 3326231))) (node (node (lf 1252030385236402194) (lf 138551552344140) (lf 140751447720016) (lf 1252030385236402194)) (node (lf 57729259987013) (lf 117661972627540) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429645) (lf 1044920334828765192) (lf 68726792429645) (lf 68726792429645)) (node (lf 3162443) (lf 9076861008551869251592) (lf 3162443) (lf 3162443))) (node (node (lf 100617059360903) (lf 117659019640848) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 14362705964) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 1071941933398343700) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3441023) (lf 9002686729286012026900) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831580176) (lf 140747421040660) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 6715425569931664982032) (lf 15772000427) (lf 15772000427)) (node (lf 990909030104334484) (lf 7379562416274619760686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 91269867290660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13490004103) (lf 810742495423397932) (lf 1098992666072973348) (lf 13490004103)) (node (lf 16376045746) (lf 7822203200455068467230) (lf 16376045746) (lf 16376045746)) (node (lf 17114587351) (lf 9298023804341949300790) (lf 17114587351) (lf 17114587351)) (node (lf 141304358969569) (lf 1130533261996294212) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 44531361898505) (lf 12214255651) (lf 107758045675588) (lf 44531361898505)) (node (lf 8523341871) (lf 11544100908) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 16643981388) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 630578718380752904) (lf 3260711) (lf 3260711))) (node (node (lf 1269899) (lf 138552827994236) (lf 1153055660864077932) (lf 1269899)) (node (lf 114912455598217) (lf 810742496027377708) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 1130511268005314572) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 1153029266142167052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 92369916772382) (lf 747680005273993238) (lf 1089541)) (node (lf 129753983303820) (lf 9371765723749927010320) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769417) (lf 9371900848231422787630) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 130852286480420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476770955) (lf 1135001675037114412) (lf 882796792335859750) (lf 11476770955)) (node (lf 135801968320663) (lf 963870386419056670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942032) (lf 109964048269376) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 138004682096710) (lf 3227907) (lf 3227907))) (node (node (lf 14026940553) (lf 12885450816) (lf 1107993268392230980) (lf 14026940553)) (node (lf 17181450430) (lf 12080971828) (lf 17181450430) (lf 17181450430)) (node (lf 1621353597059760200) (lf 17047404670) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408183) (lf 675614715594063880) (lf 3408183) (lf 3408183))) (node (node (lf 1843359) (lf 17046683683) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 9297978762848117375020) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 85221680906254) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244397) (lf 936826793187639310) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 140747555258390) (lf 13221666949)) (node (lf 1071961176664260774) (lf 116557896908816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827019) (lf 9371765743541136310324) (lf 1827019) (lf 1827019)) (node (lf 1007731) (lf 1062940781927301158) (lf 1007731) (lf 1007731))) (node (node (lf 95117487743115) (lf 11678277678) (lf 9076897053841562697766) (lf 95117487743115)) (node (lf 1007679) (lf 954849988058906654) (lf 1007679) (lf 1007679)) (node (lf 1876163) (lf 1135024766727454784) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 127553751547992) (lf 3244301) (lf 3244301))) (node (node (lf 12147925139) (lf 1144024264971190339) (lf 135247849783366) (lf 12147925139)) (node (lf 954873085387358340) (lf 1116998271979421760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117020815994978472) (lf 85221278416904) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178821) (lf 936823494653034504) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414894044026257412) (lf 7822131135164449013776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130856783528078) (lf 954857684640301100) (lf 130856783528078) (lf 130856783528078)) (node (lf 136905641205973) (lf 1130494775867523092) (lf 136905641205973) (lf 136905641205973)) (node (lf 3449251) (lf 1153035863346249742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 100066833752118) (lf 114354578456612) (lf 10134610055)) (node (lf 12282405043) (lf 954855490583167006) (lf 12282405043) (lf 12282405043)) (node (lf 761941) (lf 1116991671688069172) (lf 761941) (lf 761941)) (node (lf 1139548161054703836) (lf 130852286480440) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 9731956875) (lf 12080021539) (lf 1098992666072973368) (lf 9731956875)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 14362935368) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1108013062084804712) (lf 3473693) (lf 3473693))) (node (node (lf 14429642899) (lf 117661971939395) (lf 1153051260938453072) (lf 14429642899)) (node (lf 44535120453641) (lf 136353804517496) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 1071941932593037320) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342675) (lf 7674485122781442850828) (lf 3342675) (lf 3342675))) (node (node (lf 8486322024707362447522) (lf 6420241635954756255760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916691) (lf 9150593961442522431532) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 140754333892628) (lf 69826975260727) (lf 69826975260727)) (node (lf 711647910458277904) (lf 1044916484390027284) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1062930883168370708) (lf 1335429)) (node (lf 1417261) (lf 7822230214356251344912) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 105564793733166) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957968363702) (lf 107762541953060) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11342520453) (lf 107213927055404) (lf 129749620555812) (lf 11342520453)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 117659958607926) (lf 17114587295) (lf 17114587295)) (node (lf 141304224751809) (lf 1107993268728021060) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 5435957261) (lf 1135007172595253302) (lf 140750642266180) (lf 5435957261)) (node (lf 12953575583) (lf 819750800967778350) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1135024768069632084) (lf 7449927719) (lf 7449927719)) (node (lf 3260715) (lf 1152998479547695112) (lf 3260715) (lf 3260715))) (node (node (lf 156136825651212) (lf 15033172035) (lf 156136825651212) (lf 156136825651212)) (node (lf 114362699776136) (lf 98967589650476) (lf 114362699776136) (lf 114362699776136)) (node (lf 7986913395) (lf 137998105247756) (lf 7986913395) (lf 7986913395)) (node (lf 3514795) (lf 8707800028486463782924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 810737553727979550) (lf 8707610882799672016918) (lf 4630585349)) (node (lf 3154468879) (lf 105562780467216) (lf 3154468879) (lf 3154468879)) (node (lf 1549304248956297288) (lf 123156980039726) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 13872496543863466033208) (lf 138005084799012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7453250302387237781643) (lf 810743601377476654) (lf 140748629000230) (lf 7453250302387237781643)) (node (lf 1107986125593821334) (lf 9371765731446508404766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 827427) (lf 954868679756578880) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 138005219033158) (lf 3350935) (lf 3350935))) (node (node (lf 3422740499) (lf 1135014321366990912) (lf 9076861041537218084932) (lf 3422740499)) (node (lf 680003) (lf 864791195288076342) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 9298276029010826690656) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 140746615455752) (lf 3277113) (lf 3277113))) (node (node (lf 123158188507280) (lf 1135043458626453624) (lf 123158188507280) (lf 123158188507280)) (node (lf 100344827885064449117683724) (lf 7822284272944942678060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329169461) (lf 85221681184782) (lf 68727329169461) (lf 68727329169461)) (node (lf 3482023) (lf 882783596854050830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 1116999920575774750) (lf 1062931982679998486) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 14362476560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056403) (lf 963875885453672500) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1107976778201088038) (lf 2056427) (lf 2056427))) (node (node (lf 774698310208405636) (lf 1116988373153112110) (lf 107758045659192) (lf 774698310208405636)) (node (lf 1564827) (lf 1116979577060163614) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 138551351017536) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 130852286480472) (lf 3457297) (lf 3457297))) (node (node (lf 14295408773) (lf 116561319460940) (lf 1108015258624950342) (lf 14295408773)) (node (lf 1468229558448218178) (lf 117661167321160) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 7315742763) (lf 1130511267736879112) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 140746615734280) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 9371657637358869921808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395921) (lf 1135001672419475500) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461493) (lf 85222083837972) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391869) (lf 1153051256509267982) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 11275624524) (lf 107756837699620) (lf 1122313)) (node (lf 16308953267) (lf 1134999475678314526) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 14362771508) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 17181139000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745239183) (lf 1135006073083625524) (lf 134148203937848) (lf 11745239183)) (node (lf 499757) (lf 139648580960286) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 138551887888456) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 1130534364192292972) (lf 3408159) (lf 3408159))) (node (node (lf 14429642887) (lf 14228676692) (lf 140753058463832) (lf 14429642887)) (node (lf 48933703852101) (lf 17047027838) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833233580) (lf 140747891343368) (lf 130307833233580) (lf 130307833233580)) (node (lf 3539285) (lf 936825693676011532) (lf 3539285) (lf 3539285))) (node (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610195) (lf 138550008840236) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775538391) (lf 1130494776001740822) (lf 136905775538391) (lf 136905775538391)) (node (lf 774708755769425936) (lf 81368558534676) (lf 774708755769425936) (lf 774708755769425936)))))))
set_option maxRecDepth 524288 in
private def p34705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc15a82eea61f1d2c3e9530d8fb61e94267530b839207ea984c5090aa54c1e03192f701094c1601580e2a137425c323909aa4eb148c93a408d8ac215fa045c08b0002023296cd2d90af54c0e2d286690bc94c0637986fea5ff086c177525fa4be1d6297ec03f25a94bee0e1852503c149a60e182a324d2022a97cc24103bd0d863a5876b06c14bde369874b0ed6444297ac33b256d4bce322909aa5e3421c03192d2a5630a8c31c828f24764ac2977d2d701114bb63ec86c901114bae8f48762a5d31e4c38c52e78a5a1a1494292e589c6166a971d2df0a714b861b192dfa48e1ea296ec03b03123fca96dc24303bd4b6627185e4a5ab0ce427f84050699425679e8369210e4b5484a90870a3a018c95dc33b06ca1d843ec86c90112022c01b92cd25754b5e369874b0ed60d8a96acf3d00c6094c7db811525a7022c968c6d30e961dac967c33b06c14b36086811524fe3eda216c33b0ece0d82215c42b08aa10b2965c05703214b261f98428a58f169428784eca58b063c7f952c3880e0d32960d2b725734ae40b851af868246ba95fc05324fd4af615592b0a57700f401c8f7ea5734a8c3b352b78a420d9295ad29d00c61ebc368c08905831e4c36842bf857e0b6c16052b380ca02c400b523f838248fa958c1c325554abe38a86dd8f9a1b72956c1c303be499c04452ab8a3201ac0f052a9838604f415181e1254f05c4952c71725471ef437652a18caa122418c867f253f46940d451f1892a10922f7c32b23e117a61ca85090a99160e2f784d50bd116062c184d30b0102f61ea83cd017a042a94ec5170a714a6e2d285e6a52b169428785e6a5270c8c15c528fa51e4a549499168a533134494bc4d30b354a5694790f2a52718ec8b847b18e961ec2948c7d90ec20d8a0e9c1c1008608c40e9528fa51e45b431c90f0a51f18f431b90f6a51b16949424625816a042a06fc0b501bd188631084dd0c494a2e0e492898a6207f2943c31d23e51f5e3f9874985b21d543a447398fae1ce2942c52d0d0a187a941c2350476085406e52818c3e187415b8426a4ff02d406e527d832e037293dc3f50b611f163ed87c4a4f3072c10a8034a4ef1a142cd525780c6495a93ac2a503c1461e01384eca22314941b1c33b06c5440688886390c6e4402888d1110c7a461a939c70b0f931ef43e4527184ee0bba937c62f0c5a43ea936c2e9046549ae0e4852f09d949a60f092678ea61b22932c491079d498e0389238943f498c51285b7143d498e2dc85bb14b5498604387078e0e497e3ed86ca8e4f1f34393525d8a6e077c92dc7530f5149663ec8722a4af0cec1b180870ec21f64364525584260952929ce7b051637c2928c40d0fc61df63eb877ca49f166408583cea49b149c2a7524b802e1c143ec86ae8fab0bd419946c18d821f521a5c3390695492619d835ea48f1f643b05245854a2d02921c1c103a5169e32e85a6a4830ce427a83810695169e2d38466a47f0a2c27b804703a948f627a83850a7148ee16587110fb21cea91cc2130176042a91bc5e10ce548d60bd84990361039624f832d0d190386070801b01c948ce32d84970c321a2a918c5dd0b9613b2915c3010ae2199233ac79d0f3e1d42221c65b0642124c34d868b0a5a120433a856124450f06249922a877f0efc22183c0a45f11ac21884a2a45b196424185d30ced48ae32d869b24530c843465227894a10240ce52258752197c24d858d0d1a0b742b452238cb219cc33a85a50a1613b2910c05706ad1ad600b86b50d65487e2538681243b1fa43ca51df801a00048ef521b86561a3a90cc50906a9485e27b81d2a42b18643555213894206fa908c52b03f5483e13f82eea41b09dc15d47858e1e1cf235dc6bb0f0a10f2347c65b0d1d1cfe3de873e86bb0d041ae51dd801600048ee46e38fb61b8a3dcc7d90f7137366e68dcb08cd482e38787aa8ebb1e4c3ae51dd82aa477421e52098f061c3e3ed87068287050c17746bf8d7e1c3a05fc197017d477e21e91df0699481e3d692058f7a1e128fcc28f18f51bf68fc86fca407161412d46c78dfa1b1c900c795094d47fe32d81fd0a5e14c434751fd8a6207ea8fdc1c903f947e63f58794a3ef05640af8034a3eb04248f9c21304b547c632d849b0b321a323adc75b0daf1f3436b51ef9a221a4c68c46e58f7a1b923dbc7cd0f6d47b62d285e4a3bb477437151eb8cb219d28f4c7db0eb1479e3798796a3cb1f7c3cb51e38eba1e4c38651e1887a477e3ac91dd8fb61e0a399c7330fae1bd28edc54b0c9d47663ac87db0f55475e1868317182d47562dc82fd0cc5474e39987d70fc5474610982568aaf14a42a645558aaa13442ab51cf8d861f928e6c0c10ad6470a8e5c52d0c3d47263f487dca38f1f7c8dfc2fb237d47160e581cd05dd470e1098236a383291c1338bd0a363194c8d851bf8ca611f42dc8662a37b46cc199471d8e9e1bce3f086f28d631ac438e8210a3770d0c1a28466a37309dc8dbc21305dd46d623e819ca3671f7c3a751b188fa198a8d7c50f06b546b638287538fb21c42362c6c50ea51e8e35887a3099d46ae1f984188fbf1f843ef51a98e9a469e3f586fca34b1fc4380c79f0e011fa63f587e8a347030411b51a18fd21fac3a646c38d861be2255c47105ea0672254c48b061606a2220c4ab088212a28cfc56905d2119a8cec3a90799) (ReplayFast.packedGroup 6 0x16c2344c65b0d111a2e32d868a8d1b196c34641f9839207e20fbc1c903ed07d60e481f486af0d041ab45698cbe15a2339c6590ce519c632c86708cdf19643374281839a0a020d8c193036119de32c8676a3630c0c8d8435986820d621aac34106a947f603d91fca423126c90f51b9864e48ca072c65b01c9426617182dd05750d7e28b833b25c60d7a843c3f3084940b61c2923c82d73cf40c6902d02d601b484350978756119a848c44f07a5420603581c326464a949555077870a4b0a838c04925853fce2b0857a8ec3143493a471b864646e237cc6f905b21e7c3a346ed8e961c6a0b5cf3d031e05aa1b2c1c3048649721adc561233907ee24b921a82d73fcc0b590870a2e41dc0fd9071261e4aa20fdd08702d641dc848863d06f23fcc28b833b1e7a072403a930f205a04f4908836521321d843b385310fb21ef43c086ed087a4c8c1fe8409080e0a7c84b908103f6143c1a0805101560d6a987c18d1e794aa6954902ca47b012491e91d925851bbe98786eea3fb072415b91fca4230cec9085345a5c214da959d2b302e11dee3f0877aa5870ce427a92c2828b0514233434d86720d320f0c1c303c14cae0e1851926554d0e0878086a51301ec0e482b725114c0e2859302a683145c1b1533f89e618dc94e533b8076022299bc10300694b6e0e192daa64f146497c52bb89ea144c29b4f3da10e3cf4031816b06fa145c95d52f38ac6119a3d8c6d30f6214da92cc7b10da5487e2cc921aa1370454041509380d64aa23e5c00f01e51ed6244921e8f4b146c3d243d58fb61ed20b5c7cb210e424c0b5909106f63cf483b83d50a56496483843d582d642441b6908121260da41bd8f3d20ee18a41ea907100de14949799099054a0d8438d874b0fa617ec2cf909aa5e74bcc84943d58a1207fc2a843d187a2115c1ea52c5854a48ec1b046db8fb21b6a3ddc7cd0f754a9e11784fb07764c9a388c71104d50aae15592a725f51f2e843816b212241dc3e5907106f63cf492cd2590a4a01bc95492c4a5e302bc07947cba12205ac849837b06da3cf497890808e871fac3a182d88f4b156c2fd87cb0fa61f6c3a587a50dde133c0098170a66b1bb43de86cea663151c27646b383860454120808b24ce076a0b5c6b302d54cbe09e84070092055297cc1c325f14c8624884b6a63f169430e46b3a10e1acc03a807300b641c42929077205a0cec98f4fb78a0a0232359cf3d210e016c359807b20e206247f9803b25991ace83b908700b640b47db92c10d6641c2960c33b26611ace3598f3ca4230a9c9604fb780b6421c9698f3c8d6701e4990441f85464bea0b5c16b1e7a424c20f818d210e3edc1cc9081212202ac83b902d00da1acc9088629266d484683b90871f6e02ac81686b3212201b41cc90810676484496246b3853e0a8c3595211a65e1d5c277933a9f6f496483b810d00da4844056801f00a2013c8408ff3266a18a47db909120e214ac0fd829f265d4cd60869211015a013c7f980512102007c036833b21224cd4838852525514cd629581fb0aa60a7c2778756a42301b499a4b638c1a0afa20fc16b1e7a424c20f8b628d6741c40e49210883f0634359441b8836113420f46b3a10e40b4359909120ee0e64840806d0c524cfc83882a3266d4cfe3599087205a42441cc90810a7e152c0368629039207ec14f9337a58a4cbe09e840702e210f4959c6ef0e961e22359d02d210e1acc8388fb7a0ee0a8c292806d06760d943b387bd0dda05c409e92c48d6714ac0ff81c903f6421c7bf8a45205a14ac0ff81c903f60a7c3594f7f8c1a10aa359c06d0676063c098812b1fe63dfc7db813d008205c437486ed0fb61ef43598767256613141b24b63a12605ac5b18f3ca6130d041ad4b63a0ee421c99784ef266e2d8c848933b26114cf607986dd0ec94cee31a933b21312d8e5b19076a66f4cdc92c532fa65e496299dc5290a9d4cce22e845708494cbe83b9087067601b49979332a63f0a8c98f8364a6730b8c12a532fa10e4cdc036833b039214ac97881fb21020a7c9979090a66f01b483b9335867607fc999d0712663070c29282a326620782997c757258949660c6902c8e2349643884b63a65e2d8c84890990c7614a484b85070aa54cc638d874b0ed60d92997cb630c6a4242984c0a713e54bc629581ff07324c223abc049080e04f41a681710eae1b9e3ec86e682d7424c0b592f0a65b0a9c2fd44bf897e12e4995c2a303c14ca622e8424a4eb0d0402a835886c3070c93a416ba10e05ac9798360a64f156c2b953258a12153a991c13d02e105ae0b59086a64304547db52b786760aac95b931fa5f64ba6974876882d705ac1b0d09900c6046c7bf92f50ec21f64364836125ef018c04452dd80be02221b0c03b06c23fca0b5d08702d641c403092f720ee018496e52ed892a119a96ec089000a4bb496e902ca5db01841518171085b1bb43de842ca59b4444976876082d705ac84350958a3a16223acc51d06c50d8602992cc82d7043408a811b1f6e05ac7bf41fd80a603720b5d09100c614a403f816b21020e7c01f854d0112141c36590970fb61d6496a416b816a0cec0e485290682142402a854d006a425409d81fd0c4a0a7c15b81a3205a05ac1b086eea63b1c443ec86c901154c6e0318362a63317f4276531780c64bd298ac5a905dd4c4e24d868ea623)) (q (ReplayFast.packedGroup 6 0x140c1a553898a0207529c3c16105314e1613b82bc8f0b1e141655369a6d205529c1c40720ed4d269a486c8a58304ec7b792c106e2015489f538182763dbc1c69180a6ff0e1c8c052c182763dbc1b4837125814df61ba8536a6f7010c1149242a6f3012414581d4a6ef1cfc167537580d60a8c0f0537180960dbc0ea920b25394dae13b832305794d9e2258428a5e305848d552ed82ee051a09dc13b21494b7e3d7918126e614f2436c70f0f5614da09dc13b025621b49b3524b87e64bb2436c13b02623f7403281c102763eb411d8043045202c40c79029027a0294885828b10da492a915c04b0a061eb4145875f0d7e0752400c06f0a4a4b6a3d6c40706991dde1c29076827706348af906902763f7403288011f5a01348c0842b0eee48ac868931f2316145c1bc910b214a0d8c31e84f70f5948ae032804d04821494915918b26e20d8c1b692c1a58244fa915c52506f248aa3bbc36920d23f7403292df2316145c1b1876323d24bc48ba8397227e1ddc9b553738c7a442a978cfdd0232297a96fc36920d23f74032839b22ea0464967876b07a21bb429392df21a207fc03a83d103f2063c11e92f0a6e31dac37692df883e442a09dc13b08562dd209dc0ab02751eb696f929c827746044008fad221601c402680b520d21eb4314863d0c76462c8ca81ff0a0e434403582a326e61c5c951813b0a994bae1b983628277137c270813b006927be293854c8f5b013483490a513de1cf439d873f0e1e1d4c3d6937125d6462c0ff90d126e748d48af52eba5d642929b8c071053e0a8c868931f26c6462c8c884f70a2614d24f7d0a513de0a7c9b882a3231607fc8685371a14a01c429984f704064d8c8c885130a6a1eac38792eba47e4daa4f7c2cb05164daa09dc13b02e120068349181100227bc89f8051031e442c814813d00824dc4852828b039e1c2c372815507fa1024984850f232927be02289ef25d64dc611490a4a5d7063c8148407214a41de281924323c60d324f7c36d22bd20068c0906910023f7403880ab20ee10ac4f7507786d2047c8ba936f0736063c8af913f231640a403680450a2e4bac83b4801a6d641a409e81110162019488590a5008203040e08229051608ec400924ba496073a9b7c051072e02b2957c13d255e05c29b6d3610d771aec3b3532f80920ce409e919f265d4dae0c79028a6d31b943855367831a41a29b2c52500de090c915536384a614bc8fd521784a6485a8ecd1d920e149269a79248a6c301b41b1530f8f2a1292978c069259e205c3b2925d0dba4bc4987535f894a1cbc3cb533d80d21d64123933ca6bb09dc14a535b8a6207e2914c27f24514d6610d84eca6af116c23283cea6ab136c2bd5353893a06c29a5d34b25491d6e27d80b1008a08bc06a875b06954d4628385290c86153a9a7d2050ecd19be240866ea65701ac995534d88fe105a9a5c7a92693491c88852418ac21e4a838c045248112ee27f834c86cb0d9438a84bb20e14d1e24e832503611ade35b80f2a47b090491e533f8ece4a8c99140b981720372993c6e30dd14c7e0ff807501594c5e2948643263d4c3e0e4852f261600d413e81468d6f1b7435b52eba5d60d8a849c52521254c0e1ac83570a1e106229ec53d097214ea840c2a321014bee20991aea5c7149c2a852c7831e1062961c051258314241ac52b7893e06c2155c13d05554ad67118e2708cd4abe9518016a55b14142a851d9a3b24a92955c067264d4aa628c81dea54b13d429b5281a2224ba491a5241876e490293dc6510b4a193a915d22b222149be2868358a4bb115422e83cea47b03cc95781dea46f4444292824124571dac913c6ed03bd485e29781f8a3ff47fc844836b210547fe1bf837320fd1fae22587eaa3ab13c429a519f8dca005a838c7bb0b111fae22783ce8fc311c491347db8a624a023ecc06125591f3e1be92b486cb14641b247cd80c24b12155c06f05551f0603792c08f7f07248ff47bd8cbe467a3d3c379267d1e7e02e93268f3b018497c44bf80d612fa3c9c341258d1e4603792b6883f01bc20f478f8c5649ba3c6c1c1242d1e2e329922a8887196491b43c188860f02333c6530ccd07460e081d083af07040eb41cf8382073a0eac1c103a9076e0e181da83bf070c0ef41dd8386077233ec6550cf91a0e32a86828cff195433f467b8caa19ea3c3c65323a9198e329866286cf0cec1b346658ca61992340c6550d011dde1c290708eab190498147038eaa1c0a37dc7550df51cc63cf87308e971e7c3ce471f8e961c7a369c74b0da51af63c986bc8eeb1e4c3c347698f261da236cc7930db11dc63df87708edb1efc3b646df8f7e1b7a397c7e10e5d1cb63f0872c8b471fac2d147458fd61d1239ac7eb0e691dbe3de87ce8e8f1f343ba472b8fb61caa36ac7db0da90e9e3ec83a68e431f6439046af8fb21aba2d1c7c10b45133e3d384ce88931e4422447458f161122398c78f08911cbe3c6844887e31ddc1f843a78ede0e9a16cc74705b11cb63a282d884eb1cbc13a472b8e5a09d2390c72b04e91c7e398827484231c8410846b98e3e084200bc6b9002d1ade35b80168d5f1abc00b46bd8d7a005a3acc0690eb148d603792faa4670dec98b52298cba49ea0e9c4fd03a544460379110a443064c91a521f8682488290dc65b245148661a09218828f06540a345b18cba) (ReplayFast.packedGroup 6 0x90472d4dcd88ca116c22984611b72090c6e65457916222bc01a545586160ccaa29d45307720ed46ca54539b360eec7445451825a042aa27c51724ad5136436878ca89708ac6c654498f5e0b04a23c08900c63662221c48308851aee35d92f4a88b034c0cf544383c60822a20c161032129262188433149150fe52b843314c950f61a28426a87714342858414a87311bc8de8664a86f197c2b38466a86b072c0e48254a867122432a84710e5d50c61f98416a85f086412d542d8b9a177c276542b89124b3490e84a4a85311c4a0c52cd86264b32a13c4712832479c252542588e25064a11d1e7094d115e22e8457085150860d5941f8dfa1292a0ec7e9234e0c649fc81ab0b0a039c1eb541b87e612548f884270be20594950541985fe032c0cf54178912122c5665415863e0cb4355541383ca0802a08c1e90401503e24a83d6a81b0cac12ec605092e1a2a12cc25d05ba0962a05c60524214fee0f182be993b18649fd4c4b993a31bc1638c4a993b0b241618c9ca813426412b540789261a5ca02c32b0d19500e2dc85bb19e507de29881f6a80311bc3c353ff87f6051a9fec44d08514fee0c082bca7f30c642468680a7ef125c90d53c1875602fa972c1492781137626e92e48faf19542fa82710fae19fa901c0e724054fd6303868aa59b1224966478b88f21e2a8e9c5bf23a54fce0f28034a7e31a749f7c5d50ce54fb61d580f7017d4fae0f79292a7d316cc8d853e7861a19fa9f2c7e726fd4f8e17e85bf0cc54f8613c8294a7bb03649ee53df842603fc2cc832b04b54f7606b8034a7b709dc14c53d98ba64f529ebc50d26114c162469304a7ab1a749e9c4810ce54f460b08418a79f076415751d385fa474c33153cd8a1e0d629e5c7e90d014f261fb81468eff1bec3bf53c7852e4f163348234a7870fcc21353c18b660a629dfc07900694ef60bf842a98d316dc2dc8c6889471f943a584a2a7770c6433f91a503554ee60608232a76b03042b58236a3a7474c14953ab85c608d29d0c3f308294e4616e8234a70311d42db8662a6ff16dc8d851c9a392198a9b1c31d04b54c1618992cd8bea19fa144c2890e8546068c083bc83430be423980d302a606828c0c7710ded45d6119915f842e15ea885c41521a3015c93750398a16179c271857a9e8305942f882bc9e6f078c12a4f35a0723cdc037806d1e693cde81c8f4100d63cda81cc05f00c2018c81c50a580c20dec966509b8a064dea814d389051a1e127d6c50721a13dbe02e909a8d674de4383808a8a77012c9c491e325a904ee09d8f6f27223eb429d86b322be04ec7b783c922ea0ddc8c093049f5b14ec359915f02763dbc1e4917506ee460436586c90e1e491c1b184b9214a442c9bd803d248607547d6821f051602d481453058242021a90bc52503bd465693885eaa05340a402980e2a3174dec08d9260a30304ec7b7806322bd44fe03c9362a1a3149c323854ea0d3124c34544bb881612ea7eec079242d1ace885913f02763dbc7ee805d232a43448c0906905461aca8c0c189260944fe8c0937f227d46068c591808f3f1b243a9879ea3174ed47d68fdd02763dbc9d5918b273645d408b938127414eae09d8f6f1fba0e4408a93a1a7564654868813b1ede3f74364875327421e7c8c553a18d92491c9da8fad232a43449cd917527024e829dbc6d301094ed68c0813b1ede457c1bd919521a214947ee92d780ba4b5c96053a1a222457a9c6c28b039d4c16814813b1ede4654868803b1fba017408a80830d921d4c97c852522bd4b7e28082910106466638381d4a32b4b7c8c58fdd0a7614bc982913f2216429409d8f6f0a12045402e803d23320a2c9c6828d20521b248ca841300ae491c9848369259e457a982d2df23163f7429d852f221642948cc813b1ede00fc7ee805d022a4dfc04286cb0e1e4294281937b1f5a4c1428190a4a60b0a0c09d8f6f007e3f7402e811526fe0214365870f23d20d341fe91810f5a40a402990a52486087c9828162a6ff04ec9bf8f6ea73316a4140519982763dbc01e811500ba020c365870f27124654364924703aa12e49cc938f23314e6609d8f6f00ba0da49d052df9fba4e6496f53b383f21c6c98552df82763dbc08a808b05824b7a9d8c2c101054ebe02a8356a75b045492b5395822a4e529d5c13b01163dba9d4c4f726f54e9e11489e0a74b0b043d7853ca73b145c1be803d26e713dc9cf534583120af29a1c4f70a2621b49bd52c1807201749a1453b8a7646028c8c06125b514ee9a282c10f5e4e748c892c12316144c9b9853aa68b4e749a28fad02763dbc9d1c11b01154e861b1915ea73f1ec4043539982764e647b7539d82763dbc960939923154d16960918b02763dbc9a29399872246029b4d36903a94d169a2915ea72f1ebc160808aa68b4644960918b0a2604ec7b79345021a4e5a9a2c13b1ede018c8c892c12316144c9cc8055227e13d49a2539982763dbc031919124fe3f743ac876b0da6022409d93911edd4b0609d8f6f273204848ba811b1f5a4e6c89f803f22be4b048c8851d00c64bba948d2910e094e6e284839524e94e6609d8f6f22be4e641bd9180a73346448af851d02763dbc9cbd0a5007a495a97dc05725f54e5601f9256a5b7147c96d5393824e037a9c8c03d21494e261469388a71f141c323854ca71b04ec0418f6ea717))) (q (q (ReplayFast.packedGroup 6 0x8bc03483bb17ae161c6f187b11bbd161e172874680d311842298051009e105c117803707aa376c0348e8928a6047ca2e406989fa07041178e8326f60cec3828137079236f4058811100d2280c0a686ae8ae713f428b83790eb50f96174823728ae026c004826d045e35ac39f85731ac20f941dd83d51ab613f402b81d30e1e1eac2c38d6f0a2e0de429b458788a6118490c858708310f96004809b28ae0ba411b826d0e7e15cc6b08d6b045e00dc3d883d503a61c2436b83e50f6702c408880d48f630db45e54573a8ae026c00482e9046e09b439f87b1077615ca3d8c36907aa356c27e83951ade358428b875b90da074a2b9c36928ae026c00482e9046e09b439f822f0792352c08885730eb51cfe11782e9046e1cfa3adc2e51ab6015c6a6835117ae1d1e0a98295172d1cfe6b383b917b90f961e48d4a84db00dc6a48051009e3654a258d8d07ca3684136873f28a6361c6ca845308c2367420b840717ad1cfe293839b271e36ba136cd871b1a365422982e508c236ac14d841d04d90f9627d878d0e1e1eac6cc836f0a2e14da004c0091b32002404d945707ca361439f837b1b391cfe01b811500c6021c365870f1b1a13f439f43e5806e0f941e48d9b06ee018c04392570d9612e4387873fa896490c6c643e582420f246cd40098136515c01b811b00120f9439f87470eb60f246e2475b80c613c41be8517273d1d1e031811b006e1d1c71781d327621c323a3c4f106fa145c3d892c08e7f00dc39f86cb07923dbc6df473f88ca116c22984610e1e074c95a46d5a4ce4b021f2c3e500123a9436a8727871e3ab236ace231d5a15d69d4870d05824e8a1f2c009045e0ba411b8bdd00c6046c1dc8ecb273a05aa004c11b28ae00dc1f284fd26f61c3416085750e4e13f49bd870d05821c2436b811b045e00dc041800901aa0ee4752457587ca13f49bd870d0582026ca2b80370aea462c9608063079236fa2bac57509fa4dec38682c1023600dc36a872780c6020a36ac22f05d208dc75c845305ca118475483871d06015c14d8ddf08320a442048b988aeb13f49bd870d05821c2436b811b045e00dc2ba945e8d9b1b34752838d1d511b361bb837b1d8d15d627e803705d208dc1dc857500ae1b341b483952316018c75246cd877213f49bd870d058208bc2c38ec727460dec7524587a432149c2f4938f0bb62e7c73f828b1be915d61dd84fd0a4e15d49c78ea08aeb0da48c580631d050f961f2857500fe08022bac22f05d208dc58b43e58136149c08d822f00fe515c01b802108a611843668db707ca15d405885870d961b5406a83bb1c3e015c28483950bd2486493585c708311b3608d94630d9a0f243a3816b1c460ee41bb83e28aeb386c04d8527023608bc03f9457006e36dc1f280b10b0e1b2c36a80d50776387c2f485750b2247ea2c3c0371edd15d6314811b045e00dc14f94630d961b3c36a873f01aa0eec70f80571ba60b2c1478e450c8e38ea2b9c3bb0eb50f961748237027205ac1dc8a0084db102c1488b988137026ca2b803704da0f941ea822b09fa490c38287b90ae635dc0288e988ae708f42ad85890a3a35840288e8287cb0ba411b823d07ca38dc2ad85731a924a9c3d987b9212a35822b9d44b0ae636321f2c4fb006e08ac92187050e121ee43db83e51b5235dc2b9c3bb013e2c421f2c55b0b124a9c44b43d59c3e01446a8426d813608f4a2b8037289609b427e92430e0a1c243dc872704d608f408d8da90ab6225c2c4426d806e119422d845308c2512c6c6811b04d61ca416094608137026c2b985871aa2046c174823728ae3b442ad944b032e064ca3186cb0d9a0f543938747171209b41358db70612042c097816b07720f8c1f28a870aea0e34237946589165082a31c11b006e119422d845308c251860418063256915ce27e858701360ba411b94571da2156ca2581970326074c38487b70e4e15cc5c483b928c2359c5c28d4aa8c3161c08d944b08ca116c1e682e9046e2814097919188ca116c1eb4b85825e042a2c3c09b05d208dca2b8ed12896114c22d846508c21ef401b8d8d1a9213f492187050ea6161c8c88d908b0f156c6c684fd006e490c38787ab0e0a070400f802105ca51846d0852b23f6364c2c38d950672225c3d1859d09da141c6d58297051a2e7a44bc51d1b31161e6c98d8d0382007c01082e500ae14246c3829509da0a2c2ce8897170a1e8c28d85871b5a18445d254618a2614dc1c88d9c81370ba411b94571da2512c04d8d8d09fa01442ad803724861c243db857328a651446c28247013e2c1aa28c1970326514204dd45700a20ba411b8ed10ab6512c0cb8193013613f40e987090f6e1c9c953857328a62e24a288dbc9713091c088826a813701440cb81931c3e0eec5c48b11048e026c0858db6a8bb02645004ed1a89636a471b945d1da235dc02894611d313b46a2e8da9006e046c4f081d30e121c3436b8ed0a8c30eec5884ed1858236a408d8ed1025e3dbc6e54ed19da236a2a2ec4fd1b5200dc0e9870d05821d74a2e80511aee046ca304ed19da20ee4a2f54618106018c75a545f81aa0024041545d9b5200dc74c83bb0696517404f8d76a8bb0dc475a545b8a5607e2a2cc3bb17b94a961c88e8ca4b34964952545785d208dca258195032e515aa25d45928963692a2cc229045e38ca6e6cdcd048e) (ReplayFast.packedGroup 6 0x1160228d9b10061d1c1a58fdd1b82044402c81c91b563a24004856108a60ba423082331e1221bc588804f013a2c3c1a4857f1626142c20e434b80b2200c0e480090e8e15841748195032e08cc04f8e790069011602c8803039236ac6ca8f6f03fe21b47488e2f1d5a0edc02282290a06490c1b591e3069521b6232845b08a6118484a886d20e247643af85170d7e4ea495a486d9d06387c28b93a909ee21b284ac37507023a0a7b7c8031ede1d1a6cac8030e8e36547b7cfdd26ad365602c8803039236ac6ca81ff1b42364c6c6809f009613d41c081951b32145c9be87ab23d21c3c1a681d5247e0ff414181631b0d3c266cd822902d5398e7318d949beb0604520c60d0579200e52082e90466200c6fa8d991da6047c5024ed388ca116c22984611b3208a495a4ed19b8a09047294e7f9c2e4aac7174dab832a065c1a08051006936a634886729483119422d83cf1cfe0ba4119880300b200246d487471b563b4c520837506d63a42520c11f1da2027409580a39482034c4ff409d814602744f580d313c13b460ca81971da13b4e0ca819700a23b4601a811f0256207a6d5c00905d236aa6d4cd91032a065c6d48d950a1a014401a84e70afd36a6292836b26ca36a47db934b1b4139fe27282e90466002473cc4d70afd398e1148e1e9c3704ac41148039d4a393c6cd805900121194174845b032e064c0378525100604340888dc102160f342cb823d0ac208cc0b581df0e261c6438787692752426c9bd91111d963a24277850106d2153402893d70afa174c7694803900637d602c846508b604ac1e7486f832a065c435886f006927de119857e9007393c0cb819313ee042c11e852500de366c02c82e9032a065c119816b04521ffc40181df006a1c4c028870f21363a224fbce4f1b360ba416f82551b820904119816b045227da6e7c28d161136ae1198fb680b30164232845b1bea0f325d0cd7f0cd235e25c2c2010aa11dde2e285b08ab312349dd453d810e499c96d40598a7a01646b78da1023600e46fa8eef1d5a147476b837b24ad0166174823300b1148e01c803f1b29026e5098a3f00d3098450240598012026c0cb81950a0a15fc27284e7006a00dc034855900b20da42918d8d1c3e38a471d93a324be4bf2291c5231709016604d800900d2065c0ca85050afe139427380350b02114c33984db0ab237d417482df0aa2153410086450d3e1ddc12d8058970b2e8404586cb0e1e4e2474d909b1b55148e08d8d951b2636ac29d8d9c813700242c082df032619a42918b85025e0cdc04d4d7d8a3a495a5d0cd931cd6399c70d80630a06462a5c2c2e91bea0b7c12d80090a0a15fc26d8b8503f237345924b858a4637d416f845b00121604334868d0a0a15fc27184610a962e143ed8200970b0ba46fa82df04b600240cb81950a0a15fc27284e7006a136c034820100b30b7c17291fb268a0162291c0090b0219a40cb81950a0a15fc27284e7006a00dc26d80690ab237d417482df05ca153432183370a4601643bb825b268a47ea3bbca01025e470465b4523801201a42ac8df505d20b7c0cb819304ae2e143bb8d7d1e12396c6e58523174135f63bb8e630a3e373c5d0c05d0f3a2e8438c80b1058236746ca8387010d2e8602e923c80d314142298461072a43441aa857f0b02136c03485e88ab337d46a480090b02356c6bb85051aa215fc2ac85030452070419c909b0e0a35fc5d087a30a3a35825d0cd571aa20b943348d79052e167c1468d7d0c8a2e8431d8d6a9beb00249368fb71be9397e01e80391b1937d6004926d0aea14f46d08d6f1d2200e471785031c8a37d48c54e4586e23ab26fac0631d5936be96880869acf0ba416f859b07920952500ca0106e20e1c7544a019d060dec746453d8a7a28041c8837d1d51280629e8d6106f235aa3adc389254915d6286808c8a7b14f46ce875b0aea14f471448979d061ec470f47b79b1a36643d8c06327391dde08a811b1b091d6e29e8d6a8e8f119422d83cc8e1302c4088933c8a7b002417487090e8e35246ad850d046635449d493430e1e35dc3d585610a7a18dc6bc8d7f0cd215f23a3c7470eb6363401e94490a791d6e9d293a28e8f0024174863d0c6e08cc73c87471b5e15d472247478cd21602384c7470c7a1c246ab47558eaa14bc2968e5e8eab3c242988e5a8e1300243a3863d0eaa18c431b86cb23d2496428b803f09ea0d341fe87088eab00fc6c9811b010e018c735474789ea1d5429c87ab0f5e1c3c16087471a92426c6a847558a2e14f43d782c11ac21d1e01f93a3288d1cfe2b0926a8e133af476087551d710f9628a86310a71026e1f381be80d3174c20c4009a8ae00dc1748237001236940348e95013635cc027944b1c6637ac1f2809d0e123b3c1cd8eeb1db6101c3bb4709823e0edc50043e59d620f946e487091d9e0edc1b58bca8e1304b42c3857393fe03345e543e59d6204441f285730b0f0db476d4573826e27fa1f2c0e726ad026e004945700d2369474a8e3321361c3416093a306e23ac2034cda5006e014402b944b1c6635cc6f5806901363b6a136c05f0105026e9d1837b1d6101a6365870f271a39ca004d45705d208dc04d800904da08bc1f2805100d202742c383d51d1a15cc7449453023e28022b9c39b1d2215cc7414587845e5162034c46108a60144027841704da)) (q (ReplayFast.packedGroup 6 0x3aa2522c37d06f63b5a517cdb70eb238da3dbd26d00b21edc58b80d316d5274e30c842e901b393c1208dc08f971f2c0b846d58a1a0d047148391039211940ca845b08a611840cb8057006a4ad403d85171bf24d843b3920506ba0ff4209843d0c6e38ea08bc131011e0112040c019009a0112004c009022e3b3c36a8d731d620e6c7758edb01023a54719850306d220348f487ab253a18f4739480d8012045c76786d51ae63ac41cd8eeb1db6020474a8e330a06012c1b48195069a1eb41fe8deb009e058c1418e730c7a4dc236acedb1d62018c0408e951c66012c004836908b6118436a8e0f084e0224004807f01020e847588e951c66140c025836908a61b2c36491e9248e4bf41a6923326c23c041fe8f050a3a141c2d28643262e3bf42f2868523d51b56758806301023a547198503009600241b481891bd61eb492f933a8b0f18d435d4081822e3b3c0408da5026a21ba040c1171d9e00241cb8d7300723ac403183951dd6145c1b492ee8013002436a80811b9201c4406410f8a020a449b440818daa00240408e0f00e62032040c10f010235cc01e8e328103043c08b8ecf010204cc6d280431c6502060878a2f0daa161c74a810d010221bc6b98da50082327a087c10f001202540b280e713a601f4004410f822e3b3c0878d73148a04dc517c9d302ca395c22d82df05ca11842138e7305720a8c5174a458012043c6b98eb10676274c72b81c30b0e3a5402d810d10de3694058818f1ce637ac15192ae821f161c74a8a45021a043c4378da4948b039c4e98e57022e3b3c17482df04aa09044f18135046e512c58349d38daa002403a880d9d6235cc1bd8eda8dab002408b8ecf148a35cc36a80791b923ac440681351b4a4b04364924700b64b3a406c0090daa3ac419d807b1c1e01e46e48a451ae6161c74a805b032621bc6d28039021e4b0405889d3101a27a436581e90d6a059c51446d5948a35cc2c38e95022e3b3c36a8dc9025e21bc6d280391a911b5672b8a451ae6161c74a8eb10a4a1b5443792d71b491b5608b8ecf026a369436a879c948b064c004805b022e3b3c22d846100e201d403981371b92395c7588e0f084e14949b08acf148a1dac07692268b0f002461280751ae600fc03c8dc9022a161c02d801905d2065c04386cb0e1e353c25c8e33046a490c071944a9a9f00246128eb100f237242c38075272a35ca612cc251ae600fc6a4ce571ae63ac48528eda984b395c2c3800905d2116c16f846100e201cc6e48255084e09046124c9f831e37aa2c3c5871d6128764fc80d31439002600481171d9e04d408e486f80aa49f208ec2e9046a038208bc117023a369417482350262038208bc86f1b9235cc02e81171c6600f464f80870d92491c9678eb0979f140c0259261248521be08e8da505d208d409380e0823b03046a48dc91a9e2f3c6b9811d1a9237241ec80c1001201840ec807710dd353e72b807900892f3e6a48dc901822f3a6a4c0e707b24d5a64fc38d1db530be24681aa979f01c4004472786ee1c9a5b3ceb51cb6429476f4b1188fa0c0c33249e1a3520cca443c193037d21fe19781be8f6f1edc6d0486f9cae383c7588e731d9e14941bb92688aeb01142ba8d4b00ee016422d8461084e03ec52f471184861c4496d45758aea35823b2d19f02a915d66b5804510de355403d845b08c2109c6a482e90eca091c6bb8887008a01ec6a482e90466354411485748ecb01144378d5500f6116c23084271a9202c402c805b10fe07940f989e101e61b743b28367259e145c1b492ad1add27866a482e9110f08dc6b9822f17dd15d62ba8d5b06da116c2308427179e3edc1d0487f88b61184022807b084e35241748c2f0466034c5c5486f808a14946a480b100b2016c91e409d8c0a109202cc059013a044408a8d48813b0164022809d1a92361403c80771b3236446c58d931b3a21b61bd87c0813b016408d809d1a950f562928366813b011403c807708b61184213811b00b2353c6aa82df05ca355c15c82a3019a327a02cc04500e601d40388059013a063c1ea81111b7636e48498db287ab364c6c890931b0d02766cc81111b7d01666c581111b690116022800900b20f541a5809f0139200e436880306de0e14754486d9d063a441bc8e8c9007200c75643d5832a065c1ea84d709b200d21eac197032a0f5401a84e500120ba44fb43d580120ba427389f686971434028839706b10276022805905d20b7c04e81c9046621ac1a5822907aa51441e4825687ab07246c882df286a3614120887286973634069887e813b0ba402c834b0466027402283d5009e00dc09b886d1b0e376c6f1822927520e144f0870d019a1d749c5486d88c2114c027841710da398c1148d9d070a101c0508b5c90db0b945898153052a2c221eac04f00fe114c23083d51b1a374c09b8e29082e101c58980cb13d90d2e0ca8197110e00d204ec059069636ac04e434b86963684174801f046638bc114886e813b0d2c748809d1b42016402283c91b8a04442298461026e063c76b84171bce101c52b480386da3b5a04ec34b1d223684022805908a6118404e812d1006063c76b84171bce101c0668b6690070d2c6d082e904664e9c717409d85d20b7c12d804500b2119422d809c8697011402c800908ca0ba422d82df0a0a0e6c2a885270a56095c04ed45107ad) (q (ReplayFast.packedGroup 6 0x1b3202dc45b0826114c23284610012000c03081df011a3a0c02e8d990da20164022805b010e1b2c387909b2569017693e8129021a36fc02e84bb1c45077e0ef806104a512ee0cb86d483bf104c022805900b6009c0148009000614146cc8039010e1b243a9935700f2393496d8eb50ac2149c2bd84ed0976077a209c4131cbe0024001806108261b44129c46508b6094c93e46d1807a00fc0468e1e88270184209927d08ca116c09a82528d6700a48c344bb8ac2114c58386852445104e03180591b5d0d9601380290a0a0ba416f85610a4e13b42a8854d06ca166c0ef83c903ca09521b2c45b05be0b9423085fd0d164e3c2d841df88ca116c0ef859a84a7049c1e741df820e0f3a046c39524dd018600c804500a6015401b8061011a077c12980630976104c1b2808903da1b249238a2e86cb3a641b28dbc882700640228053006e37bc2098d7c897739dc6dd83658a3a4eb20f6c1ed0da21c32129ce831bbe388c6df8e6b0a06045435941df80c2023400c804500a6015401b812701c2087c0ef806301121b2c364870f248e0d8c25c851d248638da0efce831bbe388c9c18ea8811b006402280551401018600c804500aa2804004800300320114282808d01b21e4410f805300aa00dc3ac86cb0e1e01846ed8e1f271a399a030c009000601842958019008a14f412980210a0a023406c8791043e16140298055006e077c08a84bb0825077e0ef8bcf1c45077e004808724ae1b2c25c852123d21c3c9218e1f06ca374a030c0610032011402a800900060ba416f8e4b1c2e3934031837103be149c3aa853d1c9e095407f8121179e087c07041df8032011402a8e4b1c9a0dc401b8e5b0e4e14749d68db880c300640228055000600240ec806114021d1c3aa87271b9a1d64364875325b6077c2928eb48eb300dc04447558ac2149c6b385990a791d1e00c804500aa28040ec80090006141403f8747073e149c5c2474783b200dc00c87270e8e36fc9b28dca8e8f018408a80870d921d4c92392db22223ad2393c2e905be095c022819703261d1c094810a8a7b007c010850508a61584276859b184a15ea0f6c50326f1000e00481ed00060da43b0875b000607b400483690ec239147484523826a49f2001c00303da3ab471780630a463a4401f85030a7a014c6f38727021a048408a8ecb1b8a0f240708eef043e147494892428e4f140c031803f010e1b2c8f487ad1dad14f62918e91032e14f436ac727179d14f6086927c8a4700240ca8197068201543b080e324fa087c0868e2f007a148c72981c9006a3ab402d8079010e371436586c90e1e491c921875925ea14047778ef70eaa2b3a291c03d021a01fc03080870d961b243878753248612e43ce8dc502520e8a25dcdb72706370a209c1151b650d9625d8e371c8238ec2b085a50a1649aa001c1ed00fe00240018365006e00fc01e803b0a46104c1ec879f1c3d104e004853d1c3e374c286835d082638a436a8e3b1cfe496c3d34365832e0d943c687b1821a03723c6c7b106ca513c0cb8ea524fa04a40718dbf043e017471180870e0e1e323d8c36502421ec4365808700b6018c02e8791024e36fa3d8c12108ca116c2298461032e1c3c071821f0f1a513c95a479f87461d821b2c0090ac20d9400c807f08ca116c2298461043e03643cf870f0f1a4ad4a278115024236dc1e48f3c8f3f1e443658763010e045409093411b7e0f247524791832e064c031806100ba39346df825302150d96029805501c204341b286cb01150d96004870f06ca376c70f84f703aa15fc148850b1d350d968f48009289e377c25d8eb90a1615fa001c1ed000604341b280630a2e1e4493e80e1006e087c71b92910f191e4628b879124fa038401b8055043e387c27b944c8f23145c03192e125750d9675a927d10de038401b8e83043e388c95d920b0f19000e0f683650392000ca278eb50a261e449cb92ba8f2306540cb8e830682015401a852300b64dca393c21f01c514f60cb8db701ba04a40b54003839206540cb8037000600fc01e8e370a464cf46db8079006a0d0444b452388ca116c229846125690d96291851903da0d9475a853d006e495a29ec36500c21d1c93e81291b9638dc01e879f010d0d9628c806104860d9496d45239c9a1ec470b41ed808a016402d81ed00f201dc2918a450a7a1c9c6c88e4d1bfa00e428b80870d92491c9b04727808a07b403c8523148a14f403b805b00b2146439380391b1649a46c94727808a016c02c80870d921d4c9548243008a01e45b3453d808a016c02c8da11ca63bbc01c853c8a4707b41e4804503da01e402c87270a463ab46d08e5300724c1a291c72700b24c740f68727193e00242b0804500ee01e4013802900b2114c6a4851724ae148c01c850d0f2214b43db4d4983da1c9c64f8009008a01dc03c8e4d1c0e4af475e852d0e123b0264fc04501f2016403f83a3148d1c9e3938ecb06fa3a923c8cda11b1636446d6837d0f213096583870924452c1e22d82df05ca11842d886690d151ede38492231fe51c262b0927683db011402d80591cbe291404386cb0e1e07b47568ed30f1a388a0f6c7b700b2397c522944f008a01fc10281ed00b2016c72f8009148a021c36492470d961c3c0138e2f1b42371484d918b0e124bd474885011dde3bdc567d2411de529165228ead0722) (ReplayFast.packedGroup 6 0x438a76fc2331db70b8c14a4ed788f20ee43324ed3a4ba109a0fac1f703ea01ec2154d9184ee393c38d865d1b213b4693985c28827127c19684129d9f0bdc3314ead8c321a3a366c6cd1b5d36b62f88a448d9b3ab432c86cd1bbe36b42b582f50006344438d84f519521bc4379874f061a0ccc696886f1cd62bca765c16508553af623b819c9b2309dc38d83230cbe364275cc5db1d6b058414e4eb18d2217ba731c21b1b89370e6e184269a830ea42c68568984b46ec9114887a42236f429882568d9b36bc6ef8e631a8204347568b791b5a34f44d08c250aee15e419588870d993ab67318d3a9bb72fd444b8d208827104c6ed8daa9d4b19a414e4d418cb619646a04e9b82ba0a5274cc2f509e93a5627a8d129cc7398c6d74e919cd606fa746c54b0ca13a0e6ce87f29c9b39345d847cf85b60b8c3e74e7fa53e291273cca451e8206a2731cddf04260bdc7314e4b861a392a73bc18b040139ce9fc9203185d39ae0bd880c9ccf0eec86e4e639b5a08cc2b5847d1cbf03043684e5b8fbe1bcc23e86d5239a19926e4c5991b91395e3ef86f308fa28bc36a866505c64ed2729c65f042e0bba727c5d9052d39365fb93051515362e2468d8a9c971f743f38e4590de36721dfc56b077d390603880ac9c77181c6e04e379b262fd26f1cde3187d1efe0c7829c820b04143df4e33821a06fa717c47d0cc938a613787429b3f367c3d64e23862a06aa70fc107266d385e0ca8279236d383e23e83031bfa0672703c15d053937f68e791b0994313d46504df985c6095a6f7c179101937ae0b281909bcf0b8c1194de381da2bca3dfc1010069104e94487bf00f2104a6efc265187d376e89f87bf00f606c26e0c49b0d150ba617182e91b81374e17182969b9b02ac1054dcb84f616c24cec99d134213b26e4c32b23e907ee30281fa9b8b0ea42b446cda36e471413d84ec8c2f0c0423e86cd1b25184630b86109b8711741e64dbd84ae36f412d4dc1a38a4d641774dbf86160c1c55c4dbd80f24c2a6ddc27b05dd362e07681aa9a0b13d468244d589aa1344311429b9b160a6a6dcc2ef238a085c2764db789ea2da26dac05506b916ae2d584ec9b67126c3444daf84ce2fd26d6c2651b0a30fa6d5c49f065a1a3a6d2c59509d9184630884ec9b430fd420a4d9f8c0e48426cec6c50665366e8d881490b66106a6ccc6f309e936560b0841a9b2711f4a0c4d9189da18040f882ba9b1b09dc14b4d8b85c608e2300c6010c1613b26c3c49507a5361610982349aff011c96f47b58caa1ed2129c36f04a5045e02381169afb0bdca1c4d7986f64bda6bbc50326e135ce287835480c31404030406984ca01a264ec327193935be04a94109acf011c9c64d5780da4baa32bc06725f1168e32b85a287e30cfc1f84721838e1c8213ac1c704e91c7e0e3871e8e57071c3954211838a0842358c1c50d610e9e19e83a68d73071435c4d5585fe2f3a522c48d14891b5618186d48c07126c3014d5180964e2a384c52d0e11353e03792169a9b11d49f14d4b870e4bf2315d1010c5618cc31890fe901b12744064d4987324b0a64fc319234e1fa42468a45035217c40b28428984b0cac2ca81e723a12f3e23d9444974311ec199871d28892e163b0823296cf12d41f64b07891a1f748d387e903562b3e12393f8948b0c6433f4a2f860611f437987df033a4b948d849e983c64a4a4f1c493064e1a2a44bc477283121be24691a70fd206a4153867e89eb11ec27a480d865204240d84803891212923e7c2790ea91edea0587ad8d5a17ba3d3cd9f1b3a119a0c2c185268d1d9605880410ec91e7e252879da43a19fa3c8c3231e6d1e3624f832d0d151d7622584550bb64f423adc675094d1d662ea86708eab095c12d80b5277d1d1e9d582968e4f0bdc9c046d588fa067a301c5930c061a22368c19f0d9b1bec3f386648d97181432546c980f24a2a2bac471094d14f62c684ec8a471b1c0d544f5819a067a25dc603263111961328a4688270cb495b43658a161cfa129c03f0a2e4bba0efc127257d04a601e84f70f9d045e204829102a9023628592d880c30a440ea405b8ba619ca001c003011a4d5a001c00300b63584001805b022e35bc6b5857506f2145c291805500c1045e004808d05d20b7c08b825b0ac2000c02d85751ad614149cd8fb70af635446ad8d61043e012c1b69077080a2e8208bc08d0006016c2ba80090252045c29591910a7a148a08bc08d2322016c09481170a5e082c0fc41298006016c0468d4b1ad635540338d61025235bc1bc92368253000c02d8d6b011a352c6aa80671ac215d49cd8d5b06da48da08bc05b000615d400c8522811b0234001805b1ad615d493e886f01c200dc0298d611ab6087c6a68d5106da4e0a046c00300b6049c2ba408181023aa4752837f1d0502060408e8d06e63a22040c36d06d63b1a02dc1170102016c93e804480b7025c046804500b20b7c03a82e900e20954094805b00123b440ef809513d1077e401834b101a0dd41c58ea8825302544f1405b811a0114004836500b50236040927c810f063421440619ab6018400181350ae9018627a800924fa038401b8053043e35346a8805d20ee1c34387840b0eba1eac6bc85390a1618a46bf86690096140c1a683fd25b1017602585032485016e232845b00e20f5a001c00900c2016c0018a01011a))))) (q (q (q (ReplayFast.packedGroup 6 0x76412a4ead864e3ab29d3c2710df22f3a43fc87f1a7509360f1879104b20b8c12653a38a9608229cec32303c64e7438087f1148a4fe42f8858528114e7618c848d185e06a40738165256f4ea43c84df98b6646aa6e0c1a702ca4fec4f486851bf121fe5fa93a31b82043443f4e3b864e38ea6e0d3a31b824adc66d8d930df61f9c9d3939727394e9e1318c3ea56f4adc66d8c3f063a364c3788303263137066e093a6a7530b8c4f44dc199b6364c37d87e7273a0c9c30386991b814e9e6c986f127464adc5798c3f06464d9469e4da5860636929d2c27d13d14e8e0da8daea73f08843a1539da72a2f8a9cbc6990bdd19ee2c285f10cf54e568df8d38a71b07bc12a538384fa0bba9bec31b066d4d968d387e91cf20b8c739531d8426396c3f686ff1ce54c5e3069307830210aa97bc181092a4b22972c5070bd94b6617d847702a606728e9c47d02a6474a8f1c74f1f070c1c1994e73863239ca779c7dd0f0d393664f86f09c6f14a43134ddb8de606726d2c6f30fbe46d4697c28f23612fe628385e68e670c7419b42938e660a4a5f1c0df19052f6e2eb84ec8ccf11f418186670da922ae1a28341082922a62fa8d2e914b4b643a647cf8b1e3692366ce770f9d037e77992e517f2037c0e7c6950bdd037e972831d16f2037c13b89e903c606340c481810576510c98b829881bf043436692e517f22de418e81b5066e1a7c0e786691c0e478c06f86590ad6000c8e2866b114a0b8c13c9365263922969728bf916f20c740da83370d3e073c3348e070cb215ac00191c50cd60a641778189031e055c10c9365006a387c116c1e500f9037e2b58003063a38dc983822d01be36ec39f8254839f34f436692f7039d08b6017802101b5073e5fc93730cb24b943668283021a038402c91c5045a22ac45488a515162ec45fb8bdb1c9a2f8c2fa847b0fda156437980e701d603a492d814d02a21af438681cf26fa0b8c13c931d04b6381c9468f82845b043436680e117f24dcc97293831f1a08b46548af31bb64e2e71486f0a70732a45798ddb10df0c4c43786f0a6fb1b345ed8e4d08f61fb4379925b02920a529bcc48d063206a29b9c5e1090619da9b8c31910dd30be18c8c2ea6d30da46a85365931212548dd535b8a0e0a72769c4951da536be6d78cdaa6b316140738258a697138c26d8622a68b142c2be4e839d061a02126c68504994d0e10c93c0a683072c0e48256a67b0ea49255337892e1a3a98ece1f04aa4f049f95319995234f47148af2a5ff079c12c51cd8cbe4bfa126c24d057539de2c8859709d938de98c8e369c531fa492b86550622469c3f48c2f0552039c71487429c6f0c7406f930704b538a6106825a97f33bcc9728bf916f209dc0f189e91cee0a525fcc6cd17f24c748e68d3b195234e471b85b30b6e194c18086170de2348411281b502c22bcc14c83111c512fe65fc80cb263b1b345fa4bf9a5ca0c7419b86990d9a2fe42d98bf51a7634f465486531c6e0c0418986170de208943a1826f052d0aa6189848d148a0aa40d44dbb8cba36ea98cc05305392fe68e68bf8a60f0b8c10c80db25fb014c14a51cd9bfa34ea5fcd1cd17f14be612d82550a5e4c2a6d4c5d51b514bde06580cd17b54bd61fd846692c7258c4b280349cf3123418c91a70fd239e2977c32727e94bae101820b00ea47ea972c6cd25c34adc61f52df836a2a2a96cc7e914894b5e30382bca58746cc8d852c18c324e1295fc5310c3d4af63708154a57709dc64e52b784c62fd26fecdfd1b25199e37d866695f30c5418b8af8a55f0a843a152ab8896105a954c6f1062e469c6c5449f893e46ea8cfc527233d4a9e38e8332a4cf163493352338c4a006493f4e5f80e201d412a417d82fa4faa366ce5f0d9a336c72fce5f021a48cc18e8213066e4f1c119823504f615e4334829d03be07f412d8255005e1cfa919ce5f16f204349538337246609dc14b8295278e17342ef821703123f940f5899ca467397c5bc810d254e0cdc95486691ba648cc14e52a9a75608d43a38295042e17342ef818f0402082c29586b323f54a9e16d82dd06360a54919c2332466063c10052a586ba0154119529f8a5e166a948c695066d49a624d868d0d16163430852678b2650b2930c5df0af219c292fce530b3539fe2f881651cfd496e066819aa4b30c0c27a52578b0a4fe2920d23d0df61f9c9f4523d829248de18191b4a46707f401191fb031e14ac105522787f217fc2e48dcaa42f191c3525203831a10aa779cef319b5097e2cc825ea3eb0c64246929f27f1478e14e91d98a0a063c1054eef86323bba72dc3031cb53f9613b82b89eeb3f9408a8f748da30c0c23e86d0a39b37f436a46678fce199a8d2c10526a5397e69d83031cbe0a5c14a85b3029246c48e791b49cbf11f418182e3275608cc2b58e5ea33f14a43475191a472189411b51878e1210aa888c5f50ab1440624a83cc9b8712546e150ff8a0e0a5a0fcc53100f207e2868c5290c3d426e18191b50df64f9229ec49b0c0614f43465095842e371283bc1490321395e1818e56a0e301341194f6f8be21a0a7a0c00300b204762b5811c9e7b01dc91c4eef842609548e880e70b0a3bbc6174f3780ea4d6a784c25b04aa14bc782c07526153c060c782948a730da429c4efd8416080c77bc07525153bce19786cc9ddf46949fc4eeb880a) (ReplayFast.packedGroup 6 0x51d602a841aa8e71b1c6175471a7560a52a37c2f5033d519ea33912f06e24542a36c1cb046951aea338f4f28d30dbc7ac546786fa0e2488b4c2d88da11ac6164a7194ea29c44e454638ad6000a976c3fb25d94cd699a816c9fcb06047f25461845608a47cf4cd586aa487c287829c95df17d466a4ae195de10cc5704f179e2e047c7a3545fa85a19da9f9c44b27e51e7e244879ea8bb122c36381a6a5db09e49765459803600640854e679cce43d2a2bc1c90401514e8a2916906fa3d82004d4530011514628683549b6b14346da4a7394ea29f41638a728dfb1bf40d4541f8916507c0d4544f82ba055c082544b80aa015c14d54498a0e1d1aa23c15702ba387aa22c17b084d50e603b80791fc929c61338a70a84311bc767541187c233ba524c74b094d290e5248a59086e290aa04c48b094d4fd608a81191ec14fce22783cca7d701dc0388190a7cb1c9c17b91bca7c7122c185852295bf2b7c6658431197132d64f081aa95bf10dc2198cb495af2b5c2198adea7af122c1859420a7a311741eb53cf89d2137c3114e738fd2469c10983231ce54e56052854127292f6e22685b084930c5412445c78b8e2f6a94bc483246219ca717c1f10b2e09626dbd24d0a4e4a5a39ac3030de61f7c36a8e2f055b03046db42938b760a4a124d1a70e6a1d0c0d2824905594ea61f98c9ea74b078c07f8254a73b09c45a9539583d60822921c321066d07b601f81ec8e0f022438392428d672a6c35984eca6cb078c84c8790a63b01ec8fd531987da0f428dac04d24fd00960158025021516ae8dd85ab08cd1ace359802f021542462bc85d10ce13f5e1018201015615327bac09f04013bbe2d682809d2b120c20a4e7f8a1617b2719c1752749378e2ed93869bbf0bec98c4d8b862e362a69fc32326c9344e13882929957125464f4ca185ee1992620c5ff07f2109231fc5f10c7d2d4e10782f90e5921fe0ff864e8b530c8c0f18319091a27a473f82ba861f0c3c08681bf10fe16a46e48b52982717143394be38a1e17aa5a9cddf061e336a149c2fb05252bde287919485270a4c96c4a9b805a009c08546118aee15e43084a798c0a4b22187c5a9061e073c43f85a9061e2a6c5bc80df19062d4c1908b3504260bec53c8d3f1956345457b8271058a13d418886f10e6a48442cc85f1279e474253ccd39237e1f943618a7896a716646424a9b90fe0c3c6e485a8861f16a419092910b5221fc5a98d3b17c60c0c32981b5166a0c3c6208a9b182646fc13883110fba1f943a186c3041a29e2187c3030ca6378c27a86d50182344c8df87dd19420c3c1388743041a08ca6f1c6fb0fce4e526dbc56b04752d4e5a98be29b5f126c27686110b261a3a5a9c5a9036a34ec59a9353187e378c5798d391a420c548df87dd234e06ac0d28d2d090e05945a3c61925912cd61908699066d2be672d874e8b5316a469e45af8b5e0fec1404a79a7721b522d4c87f15f2084c06f85a9166a0bec6d78a791c662d4c6db86f10de61d3c56d8323168e3a0e1618f829c6736bc53c887f01be2cd417d8213063a36dc56d86f09c530c7498e4daf836a037c59a82fb16a637bc5a382c31f061d3c3798db6955317d445245a9955216a47194d0583c60c8c7774cd188964242642c1e306464742628c30d1d052fde9df868095eb203408f81211e3d14d6905853491533f5c08a8f66901b3e8c08d8f668b53064c57c832910fe084c668865905de09bc5fb8aa901be1aac6c285791bde2bd408491f304aa1cfc2d685a9101a19cc0b2818d090648847ba8c8511523142668caf9065221fc6c2810923e61584406818d041614142bd4bf795f22aa443f821317ee08cc06f81930652084c32c82ef1bde2bd413791c5021209540f38d850aee15e427685c50b5e16b44068165031a48840c4820b0c96152c3358761083a31f4642c65505f634143788ca906264ea41618cd097f70a042d6864c97ef2be4194887f021247cc4068591031a361410585470af52bd6274803305012ae6015801d01b92aa657c887f036a2aa418e80df1b5e320c10982fb15722b6c3788e952632328256dd1a70fd239ca55cc2fb15722bd456d831304e20b142fa84f50de21fa439a867d055e16140ec91d095530c745fd80df17ee321498e8aa897ef0c745fd8daf236a0bec9ce8af71a2a38a45fb539da63a2bca8dacab9263a32aa6d7d39d15e52be657c8d3c97630bc45d84af9987e36bc8da8af91b161bfc37980df1a2213d417d8c82a36b36bc5794d0585f64b646824173822230ba0b7c173001605ba6fcd1b5236205246fc53c78de64b629a9d2d9239e35320bcc17926a54efe18193bea783027c10553bf8fda1fcc6cecda51b394b860e48202a5bf0f249a94daf836a377c66d405b8906016a5fdc69f066d2fde37884f48527054c1494bcf809a0372545c4d10b3521fe43f92e11516073c6d74a8b951636ba5d8c30d162b0b241994a8b979e2fec06f8b9d05f62c54970887f063a4b7c5d881b50e662a2c34f8bf7263317d498c52df97f64e7496f53bb815606423ecc37b0a4a1f625e7cbcf1b5d4ed60298162a75b014c0268190a6330c4c1628271091a29142ac87d70fde039c1068739279e09525e7cb7905fe21fc9d6869525c20c740da8af31a2234f45e7939d26321bc29d8c5a50c3d4eb639992e0a7531cd43a182ad041a)) (q (ReplayFast.packedGroup 6 0xa8c82741178c521914321803900160b2c08b83690a520e1c1b683310d7e3b147af8ec122ca13fc20294b100960a349c487050e161d4c3dc87c90b86131c260859d0cae3f4409683ed07920f1c1e191630486162c0ee8679053e189c21084b108cd0cc619886450c8600e400582cb2982045a198c6290c8a190c01c800b0596045c1b684052962415c14682b0822f44e48c4916f2142012c9c487050ea64564292806f0cae4b6c08b42cb87b21afa005d02b0c8a002c16584bf0662432a25fc4bf06e63bac0ff90be897f4314198c1ff1dd50b2e005836900721efc32186451dd6014498482cb16b645e41fe86290562063482d42cb8c8a002c77583690072190c165918922b24284146850106621c143a9841f031a4192198c1d126f608ac7d4876123050b2e00586450f7e00e4321862906e60da48479165051a140416587050ea63bac028930907fa1c2c3e485c309824dd40c69056859707449bd822b1f361d848b042b185460b2c39d82b10ea612fa158c73d0e761f143a994c884e7015c0288190801735240054061808608a43d980610db212e4386937a822f3f6c1e491848017191432186290f7e00e4815800b0401018632b87b30dae1c52007d23b2469002e9cd836903fe352c7b9800b00ae0d62005c87b022e002c7998f1f00820184814870b001e4dda005c03d00164e2208bcf6b22b240947d480631ecd003e183870b0f921b94382850103b217c40058d811e663c7c1988409022e08a42e1800f027a09cc2638f3b05624a2439b823d0d621cb2005c70d05821c2c3728d79202e3e6c08b811b001635fa7b9d1891ee60dec8b2502b86d240263df85290aa13d9e08d8d7e9dd73bac7b3915906ee45ba7b3c37b071a453a775cf6b1ece0dcc7af4d4b9e7e42841bd908e8d7f1afc8a7911f06fe456243dc28b051a40aa43ad11f070e45623afc75f1ed60dc489c475f86da0dec7aa46bf8d7e44e41b5916e8d7f0dcca65408590ee21ec161887480731efc294803906d2154401c86bf0c8a440c0428f4906f643ba042c1ff21de41f4858837300de149487c834b273644347c781d30e0a1d4c32b92db1f8e0f2488740398c8a00e47a48085031a412a042c6450d7e00e47a490ef0f7e440c32191130732352c29486290aa207fc858852526d900e6322875f2096017c7758f8f0072402408d8084a01319143af904b21de017c9684eeb8c8a1d7c82590ef00be4b4c32286bf2736048487c4d4b87fa1024984805720111d7e32290ef0c8a018c6a5875f2161352e35f86430c8a444c3df91fd0a9641f4280803d231649d47c7475f8c8a4d24031875e8d7f190c3229113220618a48718eeb298e1afc7a491e11a951d7e0c4933b20111afe32294c70c86438c881911320fa012c96a875f0d7e13fc0ea9113296a41f2a65d12d06da453aa64c5c309824dd2a59c22b00b949ce93981d4a0030a448004f45a1ce436c1c38f44966710c48b747bf8a8e15145b086450c86142459994b30f7e44e47aa837b223d52cea64864316660a7432294b329963dac1b89158a997190c3df8b32a9670e1c20294b2a9932ccc2a38eb916e13bae77591129667151c5998b36a98f1914a634b338a8a151c5b08b330c8a1424a64828d298f440ca6390e2a9931424a58d4b121412cce2a38b3316aa53241618b490c1a2dd2a64c6450c86444aa63c36d21dd531623f8414a98742fc1b690b8a43b122c253921d148953061b69164a97f2f942b88d06a97b123c9e154bb88fe1054a5cc455096d45ce8b59173080a4492a5bd4b7148e0f6c52854b787c20f7c67554b58522063c80454b3831e3dcaa46c4890f392d6e0b59179051a43e2599c5470a1215143218645296606f45998b6b08f22d845b88b7907b62dd40da860507e62a0453d948d16fd2cce5ad85bf296a2ccca3e833696b72d6ca5acb6116f22da61a4843122712d6e5ad8b6908624622a46c41508965232a59c5470c861414322867116f952c6847836d210952be3508672a95b11fc8d552f3a87615ec32f92f2a9574c040d4462f85ee200c3cf87970f421f7c3628ecf0c5e0cca9c3c277270d1b3613d86cca953175433b54a78d3e016aa2dc2f116294d1e17d819ca68701e4a2d41f983f24d1a92dc47b24b5094e03182529af300f46bc528d8c824a32030c04700c14d0608193429cc716447314755a6821d52a0ec48d28391f5e18987d68eaf0ce43ab4c0d86263032953c2f5254d2c1e1848b06a79712249e584a4a94b519ca298f4f07023da2a51c29729434bec14a549f8602198aa4ec2ff033d2a06244848b1501252e4a5949b886225e2953d2a7033d4bb60ab92eca93312242458af0a92f143c1ae5495a39e1e2a8d1c6f3145e1b5417191a28fab0c2c3ea5493848e30ba711c0ed1c455246a2b85529e33045408881191e31523e24a84269e1f048408f8f0ea7a311549e8548d993e480237ec6fd094d522e24586f10de6469c3cb9489835604642534569843a15a29fad3f51fa60484796548796be10c45b74fd3a7ea3f4aa34d4671e9e51a47b4548588ba113c20c548385fe06723cec79d094d4f2e9e58794a90312249f3547f997a10c46674179864a05e29a3d1fd268e07daa3ec2db052d4ca699483d6a8f70c343da4b6d88de11b45b6547985c609dc6de415b84f2056c14a547786322caa5d0c2ff1741) (q (ReplayFast.packedGroup 6 0x2c20d842b29362622441c36909be135c1a083730716154488c4881876610741a088811106268e4bd8f4b06e63d324bdc37f06da3d5a441cf6111060dac7ac488386823d3a440c3b3083a0d0444188810f2e13f4220896b87060ddc88b44fd870e13f2440c881083a0d049bb8ea109fa44821d9c3b3132523d6a4a8d54876723d41d9834112d61e5c6cd897e92d70f6420e847d0882129c21b8487091612240d988ab10bd100e0e281c70e590ece1ec841d132610c422087970de61f7c91b91b1080623d40d987df16221bcc36a847d0ca625a442d83b309161cba47ac41d06d20fb220ec94f12d63a2c004897b26a6268c47a40099d1610740048ee51f2e49cc4bf4f97896212cc8b74ee5883a00247cb92731f023b1c24891ba9d8f3b1c25a8ee49f033e047744f9792fe3a2e9a4896b132502761a2809c93470d044d1496b92d6107474587971d431bcc3ef86d507762c42745c00908fa129c243848b068a263ca22885a91570d14455496b801211f44b5841d06821e5c205895f9b36257a20ec009129e365c20e83e9132625a423e882324b2033437b86f30ee21e5c1de8447094d3a2606691809c370d0440dc54b01560e8220ec41d0012365c4a78341068a44b440d839d0c8a25868f88988903700241a08e891d1610746cb847d0cc2194c40d84a70f2a1e5c37987df246e1b548d88b111b3612148dd849512c225e41d984030e89206e1a284870916122440d88ab90a60274434481b86860f3c0d6943d131d10760048d9708fa206c75089af00120d044558d971036253c23e8343083a03340698f9723621f943a584a7090e0e7c70d83ce9f2f00241a088ab1f2e18ec86e4f978b7200246cb881b08823e5c3cb441d80120d046cb881b08fa19844b5841d0f2e366c2424f978fbe2c442b588b1234623f2455c94f1f2e0fa44554f978012365c40d847d1d431b5437b86f30ee21e5c2538447077a25ae253848712d522ae41180cd0012365c40d88ab089611f43308341090a25ac6cd879692d70d14253848b12c2511442548ab92d6107620e8149213648dc4af86fb0fce46c42d988aa883b0d041a2841d0fca1d2c2208433082e257a20ec30306820d148d893810b6610744af4d979b2e12d42588ea09b2f0d048968e8b1d124dd240dc94f0682206c4d1c3e926f5206e4d1847d0cc2135c2748341103623d406f93530f0e179c4bd87e508361b0c91e40098012253a0d3c30d066500261ec8341034e0e7c053866109ca135c010802f0af603744b4936d13261244004499389ca137c26b84e9133923d640d80df11e900261a083d90012365c1dc91411d2e264a6cbc3411f2e365c4c95375895e264e25991ba834f264c0d3879726ee25a24c9c3d906820e7c243898f031a50f20d3c1a7131d19ee2198992834f11f4252867b034d25d6055854e834f4dd41a281a712be25d42198497013a25aa0d3c1a726ef0c0c37987df1dae1b529bac3411b36069e37f83d906820e7c1a18345092a523c1e7816501ce069c24a80a7068a51149ba467b87b20d049bb897f0cf6366e37987df1b3648da9bdc0a7073d4dde9bb83030de61f7c198537787b219ee3f6867aa6eb1fe41ef884a8cf70d0c1a291f10cf644029b6c3b7076a1b42205c6f30fbe48dc20591b0a6930d041a2847f2692490420b534986820d14a62533b8ad603043685273880a101c7074ea186823a8475184ad237513f61a0838d06f644520eec4fd03b915962b0856504b513fe280804b24e613fa955c3f325564f0a96ac5e1270d4b4e20b93cd08314b4631c8b38a53718e48144a8b8ac22a2c2bd528180960d32922c481295d48ee3048424a3c33a0431e8efa90eb4d84700463190ea18c477151bd860646f458851df87be345a8eec4270c4146b631b863d1cf546160c78de08b0f47742c34ec9831e37a235dd1df0d752d765b28b5d0b7e2cc25a2ce710be2116417082e708be383421782bd054e2d1215dc2bb248935b612b8b2184862c826b4cd691aca3a9c1c68eaa9ad33b246b483731ad93b261bb837b1d91460e6b88eaf06f63baa889c7c71ecf0df48c147c7a22635923e1cf671aca0dbc6af47a386da3b6236bc6d70f463aac1b58ec88f470dfc1b68ea68daf3a1c74583731d1d03563e187c70f461b5c00880d4a3070e44755516387d2253a889c3791ad940ae32e865b0a620adc31350258cba196c30f829f2501402632d86a5191f06f43534c4b9896323c62c82c519713e0625a8ec89ee718f431c8ee09ecf0df41c48e869dd73b641be8d6c9b033a8c1b88d829aff35fc6b68eab06e23a3a6bfcd7f1abe0dec7434d7f86da0e1c6b24d4b9cde0de47364b5b9d0218cc78646318c6218f473e487b90f60dbc1bc8e8e90f73aac1c28e8690eb18cc3188e6e8f8b3acc1a58ea68f673b741a58ec88f073abc74983711ae11d7e2928657235a017239bc22b1f011c5628794ac8e1b299c2b88a5089ff101427f85c28bf714842fd470780da0d9a36cc643253518be186846f0c5d1ac6219846b10051676245846f0a45162e8048554898f12049f844bf8e9e1d441e3c6f30fbe1d2c198c7e123610b2e1638f8283bb08ac38341178b861f143c1400b8c8a40ac005811703ba07fca6190ca83bb1914005812d8ebe21d47af41178c52191432180390016045c8a1911f0ebe52c4146818d001e) (ReplayFast.packedGroup 6 0x20423883d9117a25544b784890f6a0fa425382d1105e36643cb4741807e1d043fcc32125211d0600489a108e209341ec858509ca137c010802f0b360f140da86d70ff20fa4434883501ba122c25387950f2e1bcca148741129f084c11947f9801226841ec86d707d21fe245ec081138d212e244848b10d120ee17582348e830d0c45e941d107509361268033129e12761a08974849b161427284df013a166c24e89bd10b64fe43f88701063200244d08741068a06a40b2824c893b0d0c24e8109079d1fe623884890f6a129c16883190f2e1fe46cc884a92d3208c1ef896892eb25d41cf45c18b82208a4bac4df09ae0d044ba839c813b02744c7496b87b225aa4bfc6911c7525ae24d8029068600bc92783cc8ceb19d419948b9905e50a445c4965892e0d140c089d2893f064c24f4961865a0972432c08110c9127e32d849e92bf0d1424c477fa5b21dfc208493f83524c0496c492184ee22aa47ed1b328a922ae2ea8298911b09dc19392d68c7f16cc31f449989325112441c41b0bce22061a083450906105a40bc71d03391f2689683bb1f451ec6186879e8edf05943afc5f108551d062438489091622aa39ec6a90c951cee1ef84a68e0f00cc4aa893f0e0e260c21989bf1c36223227fc5f109fd1c1e1a08707137e176c6ca47178be25202383c341132e0584955817b03020594432892105ea12a48d482ca80131b5c1f384910e0e12dc2408033001226d2383c6d707ce0d041cf870709be135c38b869d12e91c5e36b83e709be0d041cf870709ae25d432284ff0102265a388c48109261a4c25b470786821b5c37ec3e707391b5e019894e8bf702044aa45c190b603b446d452192d215c445844fd84e2474a205c48f084d0ece18e9254859f0c748e842cd84561d7a019c033068a0634126d48f131d020e193824c80c308a47d340338682102c35f84d709be0da42a685fb00661a4401fc081136900ce1a0840b0d7e135c26f83690a9a17ec03083b30066107427e86a880670d0420586bf09ae137c1b4854d0bf619149c787110c521b5c1d980330d521984041837122ae45542cf803f2111020e36b8341081644dc89a859f210600fe01e93890a020a3438587c90b8100ce1a0840b0d7e135c26f83690a9a17ec9c787110c521b5c1978033053e0b3439e870f010600fc1b8915527124222041c341226a420c01e93888067135c1a0840b0d7e137c1b4854d0bf60cbc32287110dfa18a436b806107b200cc0148021036a1104238879709fe1bcc0c38717032205240b18283059e1cec3a092470582020c88b91370a421c1a041c40b00be00fc041811b03351c5e36b840b068241441b8904c8e231b5c205834121ce0dc486f46fd89d20ecc26b84df09ca267236bc34108161afc1d9836909be135c1bd83870a9a18a47a2812d00164e3c88e911b1326167c1c3837b068210c483f803d0a024e241468ed08d7f519c1bd8391070e44622fdc3410259154e1b683791ea110762e986be80c3018420e440b86d2137c1a085fb081651ac2a98f6888170d042fd84df06d2102c1b683850aa63d6a35fc341068a3a522fdc98f0bf60d04a358f6909ae137c1b4854d068a125435f45fb931e135c26f836908160db41c28f5b0a9a3d741a083450bf6105422586bf801610922fdc40b080a25fa2a9d38f025913fe1a291f089fb06e41f6440b86823d3c1b483b3025a135c26f8f4b06f23d442a6800b271e102c218898f12fe10ac256c1890835102e1a28960813b126c04e43b3868235fc2058061095a0db41bd8d5b076512be1c28f5a895b102c03083411afe12b46b083b2895b102c03083411afe28041d9440b868235fc205841d07670d0c1a283b2883b0d0420e8f4f1eb20dac7b0441d868225ac1a0912106e24512205c341140235aa1c1c48b06221bf2040c41d001e0e0c1a084ad081602041ec84b51d8e0db476044ad87060d0436b83d9096a3e041b68ec488170d0c1a0834526ea1afc1d9c4b1095a119a1c1c34306820d146cb83d90d7e12cc25786d70102119a007c41d06d2137c26b83410766154c00786bf00c20e0c205837f071644640ff90db23fe42cc2a6938f0016446c88e828d054a23f448e947d2419102e872816b068244541c291470d7e0da426f84d70a9a4e3c314800b22964534146859f09fd0e0e20e806106821afc1b484df09ae0dcc1b68379224607fc86e816b216a01bc1c1912713de4e3c314800b225244ac2cf8361054a1c5c3b785fa8707198427284d706824b6c389870f07062c4489287e50d8615f491b821f1acd0e0e96d87130e1e00841a0802f0456074c38887b11f21018627e83411345003e007841d08160e041b5936d0706154c1a083451eb245440ff91ff217622041f08061031a523c40b4061826204ac7cc80611f9d2206007840b26da2592205c00f13260d04220879708163a844af400f86820ecc8908341222e154c1d9841d06ea0ddc1b484df09ae0d0435f8f4f225e07fc86f91ff216e15341a086290c8e002c89a9137051a0a940074553876610741b484df09ae0d042a988812242445c1ba8551225d22061b484df09ae22041b583810aa24542440c36909be135c8a2836f0aa245a22a9c3b3083a22041b4818d031e137c26b855306fe0e141b68551228d154e1a086bf06d2137c26b8883222a0de489185530c8e)))) (q (q (ReplayFast.packedGroup 6 0x197c32e865905ce4bec28782951bd213b42f385ed051614c431483fd1df2161c76c44ff9b461d8477644fb9c5a08ac3d9887a89bf114422f9302893b354c1158d74856f127415b8e34893b08ac1148da6883b0bac119876110750d1627d804b0456513215bc22f1b1d0a9658782a504562c8472c42a588be114420a8e190f86090c61141d39c7208ac77f4129826a0382005c00b1df60adc1a281d31b06391c0948ec480170adc1a28e811c8e074c6c182e71dd2002c1528f0b052e192c1468c6f06f63b12152c00903a6360c7748e47007a197c32e8507054a13b42958ec5214a3992152c00b1e1a074c6c18e811dd20adc1a28e470392399415287cd120e0a2c1c38df725f63a8a005c009056e3a04723865f0cba0b9c29483430f7e190c00584ed1e160a5c14688e8868b3a04314834506863c3431a8ee8868b478477442b79d8a00241a281c903a63a04723865f05d6197417382b71df614ac27685070a12141487f8f0b1b023c1c11a828d04562e5215bc3451c8e074c6c1865d08b20b8432d82e708be0adc15e81290c521f6a15bce4703a6360c1a282b716b604a21a2c29f1c8e074c6c18e651d8a48d438c82c11af23ba21a1c65d0cb643421a0cb2d165e0b1c59c41d383a6399400481c91dd2391c74082e1066e197c175865d08b2196c22f8ec506820d0c1a284250a6247f43ed82b709da07fc31486510a16143c77d8f07046a3a8c1158d7717520b0c5dd43459dd23b141a083431d0240ac786863519f221fc5af43439d02391c22c82e708be109c0c78df7052a0a2c63543418012072432f865d06f20db477d8ea30a56142427641d39dd23a040c68e151d8a107c3e087130e1e391c1b9837906da3b5477d8ea327360d2c6d881d31e0d0aee17082e70be20aea169d40318d231c20d3c30b05ea11c4a45819e813b0024191821304ee1c6c70b819724da4bf401a943927190206190933680671efc2a8402f805e00cc7ce83b51f2500ce1dc83bb224100be8b58fa7076e44c2007c3e9074900262ba885b09be00244d0800f08e24f5c073802f034d00861698332801f00244d081a7013a15d41a2800f10be10cc429884f092e109c43281891101003e00489a1034e0274019867b0916137c185800f08e20204010814909561bc437991a70f2e06ac25380e70b81008600489a1034e0274010852111021c1a019c0091342122c0d3809d09be0d144b28497084e059425491a70e9a1e54019849d07b2107425340338066069c04e84df12a613a448541a7801226842ba84df109626f40d38341131e13fc0198953108e10cc1a189470de217ec2908149095513fe4c784ff0c3917ee1a08161006622042fd461d8d6626f42ac80e70c391ace1a085750066211a30ec9bd0012268426f857510964f9c3f8874b001e11042e0c3d907a10d061a0841d801211c44d043418012268426f89bd0aea212c1a083d9094e17043ca4341893a069e00489a10aea212c1a0861d0f2a069c23884a707b20e7c0538968834f18743ca8033001226842ba884b08e2020425284a712aa10740d3894a8c3b137c00489a1137a17063f494810be2469c2e084a902ca10ac4c745c190b615d64af898e89d30bd416544e584ee39e226fc0211271135e35584428687469c3f484a90ede4f9a167d3d7048e4f2a122c4930d11069e007834307b2440201fc2f5034d00860dc8020805f003c1a1802e804306d401082450e661a7c01f424591b600244d0896900122684010809d10b60c5442585c10356469c3ca8574804300844d7402f89360f5a014c31b2709008601085f1005217c44de85f5123a4c1c4c74029801e0c8498940218c52137c01482cf036a00848fd831b066e1d0446d8009134211c400489a11096137c27284e909ae1acc007834307a20f5c1ec8495094e18743ca87e90b82003c7f082450cfe26f2010c02f001e4a1c109802124fe08ca167c1b5001e00bc16788db0012268442d85c108e2122c18a81ab234e1e5400489a110b6122c2ac84a712d626f23e4d19b0486435a39dc4890e751b5e34a921a8d7711bca4f452189ae13a41a08882805f1aec0dc800913420c8401783d90a411aee0dc81b5066e00bc1ec800913421aec432848b08e20204a1188b88d7700bc1ec800913421a54290c471104626f424484a70f2e1bcca1488b084632b6c900413b8916509a017c6d706820e7427284d70afe20bc1b4834102d61274314802f0a4221a48a4912522d6191c322850322e61aec09d402f905e12740b584e509ae15fc34f8021068200bc8bb80e30f9208c47d1486989ca135c2bf852122ed20be0dc800912d226823e1ce2d1c42101471f42318462227a3c6c3d90b0a51ea3c1c3130f691d0634a803e8a4314844da449f81ce030409c43c586324f2a126c1490182066a0bcc7c30f05003e2c284e509be00cc00489a1049a0f643a0800f0b360f140bc8659093e0fa44ac892908e251ea24fc009134206fc0c98def237611a449c849f061a0c1c493449f8f6a26f20bcc82f1341003e004809d093e1d04356824d0066003c1e483e902f1003e007895482f302740df832d02f21e3491093ce893f00244d0809d0e8209341ec83c910d206fc24f832d02f2120c49c922105ea22f43d086c5135e0b2c48e48bd888219ee33d897890d309340199162906b0bfc117819e905f) (ReplayFast.packedGroup 6 0x4d8498d8dfb0316354a114c45f08c6116422892b50cba19642128cf90c9a143c2f683fd249210f20eac17908be116403182b900160a9429982e703aa17c42128cf918d6528432641d5801205e40e9845f08c6116422892b500c60ae415281c90cbe1974721853109da13bc1af41d3801205e400582a50392197c32e845905ce117c0e9850f25f613b414a8531084a31ac03184f702f20ae4152800b03a64bec1af8e6d051637820e9c00900c605e415c800b054a0724299865f0cba116422f81d30a1a13b429884250c9a33e20e9c06309ee05e415c82a503a639d47598f030a2e4a7414687ab0f521c3c92381d500020d8a0e9c06309ee05e415c81d1054a08a40e984ff0a2e4a743d487af248e0b049b0822b03123802115c28d1af238440c58d7a84530b9c14b82a5045620ec5ca41d180160a940bc806308c61164228845f1c5a39bc27b8eab05724a743d5870f247e379497d8ee104524e240e880430f4e1d84129400b854a05e4031800b1d1e38b427b865d0cb23aac15c8d77253a0a0c11487ab23d21c3c940805d07fa17b4285825384563b72005c2a502f2018c00582bb09ee0ae41298e691d0e145c94e87ab0f521ebc3879247058248fc9b08d791bba38140c58d5e84a70ae41558e6d0a2e13dc129929d205a35643d48dd90316491c43a42b98cba116432d845f0c521f6c31842ab89ee197422c865b08be18f429d82ab0572094c75d82e1009613dc32e865923d21c3c940805d03aa0ff414185ed0a1608ac75942b989ee197422c865908be35946bd8d77253a0a0c3d591e90e1e4a046a8805d07fa17b42c1850b0c8235d4212857119f50aae15582b885c31eac1f28ebf0c821f6a15cd22b23090aae915853b0c7a13dc32e84510cb2117c6bb929d05061eac8f4928107fa063c6f882ab0bda142c15c42bb88c61164228845f1c424ad428b8e1d0c7a094c8168d53031e375215ccded1be614541a242a580c621ec0318179057616cc15c84f3054a38b41148eab0a2e14d475583750a663bac71684fb03a10a9615d85b305ce0a5c1c883790716389c1528d651d4e0d2c7598e27083a08ac5cf42bb9a963d9c3e382bb06f20e2c1a182e10f8a21ea1a1c3790012197c32e887b1d763adc287926a85c30aec31e83790a2621ec75d8e2725f637848ea920b247d0aee770887b001238b427b81c90cbe197428792fb09da37942888531247e18c429a417980c605e488980630a6605e41038b6085733dcc8d68e6e82f3018c00582bb05c20b9c0c682b90a66080c22c845f0686127421382e700a20b8415c865d08a2196c22f862709a205e21a1c5330c620d0c3268b7a8687014497d84de85770b84173800b00c6063415c853304060aec24e887b0685127622c865b08be19048ee434388b2117c2148b5e85770b841738063031a0ae4299820308a2196422f8297082a0aec5a08b5d1cf639741518e10857721ec03142ab8c82160c94a8416854b08a41bc81d2845339bc1468ee083a73aec1468e6c82f34b1c984406380c605e40e941ed9cd20a3474e41d38cb2197400581ed0556197c17585210452074c2848505046a117c22884150cb20a9415d83431c5a38fc710838716b90aee22f8451082a196473d82bb16b90d0e1a1822b1dba3a5c78183870a750d0e5878b09051a3a741c38ee0854b35646a9849d1b9e35ea0e9c65d0cbe08a40e984e10aa1074e004865d0cbe08a432c84ed0a56074c20e8343083a197432f8229054a35a49cd82b7162d0a9632e865f04522d820e9d2e30cb219740f682ab0cbe35fc2bd82eb05c2095c11a8b0f054a074a114c00928ae08a2290c6592012002a15dce6f1cd20e1c6ac41ed8012197c32e82e7052e43fc32381ed09da14ac100855483db1384a48417980c6002c32e82e10cb20b9c0c6818f052a0aec0268131263e0ae40f6817909fe0aae3238bf882f3117c22c842905ce0a54290857502f23aac7058e5105563b8a2bace011c9239f41558e6c82f30b8417382b90aea38246ff8e1300de05e22bac5751cc2424c75f4575854e313a290cdd91bca375c6e88df300d605e215dc2e7052a197c17584510cb2117c1198343056e0aec6a484170a42141c27f8b9517320d247478e9d0812377227fc4ff1c3a38fc1478dd48a43196432e82e7052a117c22884170bda2f943e18b9f09ff494c14682911bb10d0e282857c8577114422f82eb04660b9c14a8659056e35245ef8b97082e4d4c5eb42298a824cc20f6c645068505e631a92c480c7002c1738e7100c605e4970820300ea07b415d8295001238c46f4804705d60b9c22f818d014a027c70681471db204f401a84ff1b4608cc1148d67172a27e4385811f0dca3b340aa84b508622e7227fc0af1db237a471881c1016a371c032932f09be3a4a15dc18f00c507b60318e31057639c20bcc0631c6239c40f68e9309fe05e415d8b3082f305e403141ed9ce20b9c29094a303d91486718828d05163bd497d8de889ff1e8c75742bb85163b220bcc2e71e01018e7188e7105ce082c03182971dea0a34598817903db38c420e8b09045608a427f40639c6235c41058e711d5e460c031887d0576148474981ed1bd215d477c8189168915d60048e31007a197c32e853109da142c0ee8eec857739c417582e11caa0aec77c8641204a14b46b68ef08a4300240e48e311ce2)) (q (ReplayFast.packedGroup 6 0x6f442a86f92851036e022831d0642036c45d88e3111e157c131883081b701140dc848d06360c8418284e109d6036c0d0861f037a0a2415b857d1b16209411087fe8afb09c432a86ff0e022d4c3f888b5259a229a0d0c48d0372036c022831b0512068415bc89b04c62022144c89504c6201a0d0c1b90caa0114182827103421bfc6c5882b0ffe529c42588108343011418d830503422d4ca5387d681b7011418e802d0caa0c6c182801f0062224c47088bf1186201417c82710512529c466816301b6225c065815310b50a2618d831d11860c8427084eb0c3e088446e41a1923e22dc9ce88fe81c7011418e831b06420c7c18280e3034222dc4e188ff10c2247c470820f0caa0be4138872d0dfe362c0dc882a83430684022831d06360c841828653056e0a2448188bb1246238c17e820f04e21cb437f86b3037220c2144c2b7034211bc022831d060a0a2444981b9100a522c6c94289856e0a24022831d063e07242be93f9103206e454d4819848e090c7de457d856e1fc43808d8b10a61fc43808d8b0ca6011418d857d037220222bec7f10e02362c3f68045060a09c45a9857c856f011418f885685130cd402241a181c60adc40b8045063a0c6c1908305114e269c48a88d311e62694107827105fa19543a186f11b2606e440c40e3856e007c016804501c600c4a538163063a0c6c19083050fae0a24481892311c625c44c282f904e2083c0d080d302a61bc46c48742851300c400f8163051222fc131885285130be432a8289119a243c4ad820f274d0a2617c865510be230c486820f0342034c0a986f105123dea42fc2f90caa09c442588c925b2054c069885b8de24e7c7bd484b84e20be432a820f0e861bc496c47d7808a0c74190831f1176225441c889311424b6437891a71b1615f60dc87fe856f138426c81c9056e3f5c43542b7909613ac02283210636138430f89ab063e0c8418d831d0b66491415b89b91232122447c82218bea0be416287d7044241ea15bc9a710aa245446988f305f2123410787d6808b011445781b909b21964273801f005a036c2be82b6808b072c0e682ef0372011207ec0fd04a9214e0dc8806808b007c013802d01b60112427c1cb039a51b4a3182ee909723e44d585b91361211e1ac8416905f123c9d4482384ce22ba2afc0a528ad08462af8210902f06f440b89b1126a06ec40f88f904ce099444282fd03920734a2b818d115e235c949891905861cd48f1481783761a7424091eb09ce136400f81cb005a03744fb480383022d8a3edc5d323551f3e34e848126411f3624b8a788f0b0a2c3c2923e8f8f19142a747bf8c324842386c6150c45199e1618d1286cb178497841d19e323c3c795811b1eed037e3868a048013037c17280090529037e1098235063a0cdc004894f053a19a41098dbb0a1607448db80df0942077c3df8e1706ca41c43e385e50b6615ac38d857b0d4a158c084847101ce030490894412696059488083d928ba199c57e47c78a160c7419b86690c8e15ec10584db28f11efe14e850b0cd23fca0efc25b068a095206fc009063a0cdc06f8ea51b09037e10982350012253c14e850b0b6615ac060831d0af6159409381df037a037a0efc1bd0cce298a004c21303a20c740048de724da0bba004c213046a07442b580030e360c74109800909a2077c12a87bf261606e43d547c58d7e52944bd87c38aa63d2a3dfd1d900130c740e8856b000646dc8e280530011074617386590cbe0a5c0e8883b0a1615ea0e8c1bd05ce0a5414b865f05d6197432c865b063a0cdc3df81d104b6095412985d90d491efe17382970b660a5432f86590cb60c7419b86a5242e4d142ec82b70f7e197c32e820325c2079c03147bf829219647078b1a8f6709dc04e865d10760d0c14b47ab8046006406e47a98c1a4d923d3c9e103511e8e0b094ac8eff11ec06692a68ecb194c23a872e82e70bd43f687f10de61c040b9819e8eab03b40b281a48e833b4c1e881650b0a47d239fc50723d91c662cc92868e27075434547078c2a183c03146cd88e2200a359c48b1c4519ee30285c50b8e188a318c2f5102e00fa313d1a70951188e24b86888c3b0f9c990461187ce1c42303c6930ce5180624984810d16075434645fb88ee054c3bf45c78b26163403140978142025c01a45c3a4ba47c22e0cc13212247ac2bb806283ab14b48f5856103a9157630389e2874f04fc150872b0dd205c2059c55d016604641d783e3074e1dca2c3c46b094915d691b87650da914f62d286410c4514d62878676801300243664533801236e2290c00928bd1456004944e8a270024a23451180124a5a27dc0090b8d13de004861089db00246d744df801239da25dc0090f9d1276004926688c7002429e443d8012469220ec00924d10f960048e1e820b002408242e980120ba21e0c0091b210d96004875486bf002425d434580121cfa1a1c00906c90b860048600857700248fb42b9801250b2155c00927b90a96004927884a70024935422b801248c2114c00907810756004922280c700242764035801200d202fc05f027a4cd403141d3892e181434440d581aa170a0e8c053272505e6028835680c700f496e400b8012074400582a502f2072403185330cbe118c32e845908a2117c15c81d3256a145c0ea8283045214c4276879309de13fc94e87a9248e) (q (ReplayFast.packedGroup 6 0x1a5c35c89428e430f9c1b4833b12fa4d4c4c691590d721c8407387650856370c828868513824c5c89f892521ce0a8c85d476586760c2c00684bd02ca06340d28f590dfe1bcc36a804321111c862e18ed307a206040c48685251a0a7448246b9867e0cf424687410eca039c37f8c2e88eb11d442586b912f91b960a486e1814e064235cc47510961ae42d985b90fc51ae618582f70ca6132c00a8011001a001c26491b11c1e1be43ee87e50fce0b1c16491a70d86055436a86e10dca1b9c39081710e920694111823f0d711f8e4c687a311f511d623a87e30ca60cfc19e81bb037a202c23e84490df6496449647e383460ce419d8487091a0f9c36c81bb037a24c44a183f323e24f0c88b868502fe05dc1a883d107ca02f223ac475037a24ba23ac339067e16dc23a840d0efa1f8c8d8484b86720cfc2db847524a21c9a420c0e70e8120fe23e89b2907b0c8c0f1825705c616a241dd4111a2920e68d387e9104520de35b8831a3ce201a23cc4790e7520ae24a90868fa30cf419f872e8f672f5c5cb935317bd17262a08235083a1d1c10b85c900c51e4e240945123d51ca618682f70c5e11bc19986350c764724a4047258912122c57447078882129c244848b160610cc57446b788da1cea122c6970489090621f87750fa104ce09991b483b7090403381da8d5f14a4322854c803f007c4154199803e06620e4c01f0391136600f84d889c3007c2704097803e025a2e3c01f0b8d1a0e00f870683ab007c0ea45c1803e170233dc01f0cf5021600f8084813b007c04e4521803e14822d5c01f0b55145600f85148a27007c2894511803e144227dc01f09f513de00f84f689cf007c27344df803e137a25dc01f0975127600f849c88c7007c231443d803e10f2175c01f05d50f9600f83e4820b007c08243c1803e0f022afc01f0abd0d7e00f835e85c3007c17042bb803e0aea15cc01f05710aae00f82aa8a03007c3c9422b803e08aa114c01f0451018e00f8062806b007c01a410fa62a19ca071c409008e043a00fc88501c6087c00f445b85be116c34644a388de128c6a644ff87e6125491d41e583ca041c12c44599bfa2b4a1a1c69d0cdd0b0609e80650d5d09a603280b10d6d07b6334808c836309f49ff403d8a0200f46bc828d2331043e09e810e83330654155926c826b0c342448bf681170c8ca1a865d129e47cc109825510760d0c2b587b310561e4404580c108b204d427f818903621b4453f408b864619744a780c11076197c8f9821304aa094c2868505068615ac32d94350f6607bc418858510561e44045813505e213fc0a48189057a17c40cc86d117050666185848d0d061fb43798198826b1b4459d408b8cb6087c11e808b167a2cec7148b2e811704340f68131026a09a439287290e1e0b0402e8e311aa605ac1c0808a906309f4155894e90570c8c109825503de19644a782ab032a4e0a412c0e702ca3b4a40fc4970c0a1a44195868a9033054c3184805892e201240bc60d25ed07b60f68e208aa70dec2a9480583022d1a3edc32327491c4e2a48dcc863f11fc18f46d988fe187236bc4830fb51a6623f93a08ceb141c36c42e985ba0ba22aec6970ab918061818df88abf196461244ed82ba51c2273c32709d9010e021918a883b1414a2442eb864e1072174c2eb05d1138624b87070d15136624b81c98642072213fc27f0b6107361f08b6083970fcca4741c98d2a1c4c36b41af88da2daa093c69100b5042e5aa8267162d03f6190869904b9036e33a84a4810b1a4c300401f915e139c27081c90396073400f808528da08cc2b5800301fa205c06d80450b360cd40d784d9024e042a26cc8191fc6090486a41af8372201207ec1cb039a196c19082ee810b007c45781cb126a08cc06d80850262515c4424085900a099440f40458cb20bba018c0cd0da1007e00f8935115e139c26c81af0cb215ec41d401f803e22ba016c32b05dd007e0228825003e072c0e4832304aa009e0938232803f0cbc0e6882b003e0b1c013855f11120a5c2ea888a803f072c9dc80fd0376007a013c55f0109007e00f8027006200b4953881108e2258a415c55f10ed2096330881690472b3c617481789ce13642bd946c902311ec95341af863a213a085c027005a06bc085480988ee054c1648630900f0bec27a40db821a011600f802d01ba072c022823301b501160e5823300891ffe17a847b03391fee30287f582f610aa15bc5b3056d1f5e9fe84b68f931a5c12e432985ee0b2447e878681fb0c1c184832901fa230a37cd2c306651aee17a84ea8bcf30bc9ac93f88afb10cc2c344eb891611c419992a70e9a1d4406091a70e9606ac25380e707b204e2194c30b060e210218fc48f096d0be623784a4856f0524a5642898356039c09c40fd8392072c19480fc84431224340420f9fda418c148902e8343229401f40e3808a157c06dc9351046207a022c1cd01b60a540718045063a06e4439886b04c61fea071c18f28ad036e022831b1232036c33080e3008a0c7418d832109ce138426c84eb0b36068430f85e71372235c0e487c90bea26aa0d0c0db01c601141828817041e22bc0d088f8841f011418e88d6834309c417e865309ce138426c84eb041e1d243f386bb1339036e022831f01b60c7441e8839107e083c17c831b108220dc18282710642219c32a855f0fea) (ReplayFast.packedGroup 6 0x1c0c0dc88150d6621f2089c24b10c203cc3f186110d22122c238833f067a052435b82d105aa0bd422487d112621c0c37d8797037206ac0cd84a70226205235bc14910c2122c238833f067a067437887450c5b0cec76140f38c5a03cc4d6462d8022049c4cc424b81e62184008847110d226644c886911dcd03ce430848b08e20ce419f862901e61f8c43484a505aa1e5c3d086f30ef61b140ce814904961bd449889770596103448985b327b5184600889988497218431480f308e21f8c434824b00221a544cc424b90c21f8c77340f390c2122c23880f312620bd4185887506664a9c42f874d0ea210dc8d3874b129206ac2538113102a029c27540f3890600440e489988023218423880150022003419f833d0caa1224a1988a70fda1bfc3cb84a70dde1844416862d0d6e4fe418c8c2f26f229140b285f10fee2644966891302e20c6c96a82bd0dd623c413786dd05f61d2435c824b01e51fde19f833d10c250cc3f686b7148a17c437f937902ca4fe424484710f2e129c61780e70b0a221235bc6ef10c20cfc19e94330f2e06d40dc88490d6e1fda316c6ef0c5a06d4422462d8c2221842448471067e0cf4a198797094e0f6432a935f0e621f9437f87ed27f230bc9bc8a450b0a039c0b285f110ba26543168990908b21842448471067e0cf4a198797094e195439887e5114e1bec43183030daa3b5c424462d8c5a46c2416c6110dde21842448471067e0cf4a198797094e0f6432a935f0dfe1fb43f181b5109a1cbe9fc8c2f26f229142c288b08c231bbc41681b50c2206e43974611867e0cf443094330fda12242f88a450cfe214418986108e5f1bbc34f872f10c20cfc19e88a70df650cc3cb864b0baa211435b8820908b23b496c895c905b1cbc19e833f10c211c424486550e621f9445386fb28661e5c4be89b306060cc2397c6ef10c21224238833f067a50cc3cb84a70caa1cc43f288a70df6529c397819f105a3b5c42a833d067e218423884890caa1cbc37794330f2e129c18c86b903722082416c84510c60c644164845836a1bba416c86108e21bbc244833f067a50cc3cb84a70caa1ae4416472f8dde529c430833f067a1224a1987ed05a20bec181867f120217c43ae90871329121e189848681ab0a3c41a80d48ddf22bc422885910c20cfc19e94330fda5204238865509124d7c186874f05ea0ccc31a88770dde1cba422c861091211c419f833d28661e5c25383d90dfe1fb442293f9185e4de45228585126222c607381650be22172457c1b3126e21842448471067e0cf4a198797094e229c37d946f023e2082413c433130d204e43088130866209a453c86108e20cfc19e865509121122450c67b17b6171a416c1b910591df671d891a8deb25dc478840f90c24b640a986f50efa103a44fc6090bfe018a2afc3f31955116e1fc8dca8573196c22d855f08ce158c8f5429384e20b14149429b8c2a1a0c15c85790535226e2bc86768f7b0ea42bb87bc912f18b43314873893621ca44ac7e9090d224e04f8e33012a00d2447c6050855222e1ed84a69113039c442c3d910bb115c6c344878d0219fc2c285f1090d213642e884c910724ec219892e91030624a47487f87f605dca47487d8bde236243dc48b08de0c2ca444877802a003419f833d06161d14425874d02e20a9c199485d886621723f1c991086625da397c33f067a1cbc3f1440f86720cfc235840e90eb0b1c164891325aa23c2439c6ad0d1521ae13288d890d30cfc19e848b26bd219e34f869112852196196922090c309044cf485f867e0cf4252885f0f2a0b543a2485f867e0cf406d82d726bd072624d81c890b70e648a84241837a090449b4855836a212215bc7df0de648dc15b91b0909f123c964424192ce09044a6884f07ba215242bd32702e1210e16f8084907f0cac04246118c1a210a2fdc5bb0bf5090612081b710b109061208611107d215619c833d1d3211ec744483f93760f9c41f898c909f06ec410484b867e0cf42248703035120fe246831909671d0407381ab0ab21c042f887f124ae0f9c243d333220111d617b9454848311d44d9884f0376121c120883f0d2e0c2c329833f067a11f43a2872f10161bc437f84b3104d20fe329833f067a11f43a2872f0de21bfc41092591c4617bc46542419366121c0dd884f0616194c19f833d048220cc23e87450e5e1bc437f84b3a8de04440d5424188ea26cc243884f06d2128441f82f70ca60cfc19e872f109609043f14487891a26ec0dd884f0616121c259861d0bde11343b2881504ca23423b2c60523e112ce259876527ca0b1c2f7885504ca208242ac8d1237223123b2c8270bde099446f44b38db217bc4098265119d121e34b81bb109e0c2c243898d12fa208413289ad11b24f943df82c71235121e25a84b3090e26341f991f10eca4f0c1d481890d061064287943090a7469c380874d0fe2515431a93e6909f06f449b484b8ca60cfc19e87450e5e1f743f68ecf0c5a2912405c2f70ca60cfc19e87450e9a1f74a2a863b1d9d1f8e18584cb09861fb437f874f148a06a499694548ecb440434291f08e431864215447588ea26ca35cc33f067a112438186fb0356044c0cf447586720cec23a847f0922263475593c31d52445c925817f02ee0d441d5803488eb11d439086b9037a24c235cc3e7067645640de893b125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3434367c0cd0da21ae62b582348c471ae452f459d9a5a1b3c52f86230dde1bd437583930b391bae9cb8aed0dd634da37ac1b50d9d1bbe61c826317dd188e69686cf14be1bbc0da86228ddf1b3c52f81b518722bb423783152916496468646eb891611bc18c948b0daa047c08894728d9f1b3c0df46e585ee3694a2a46dd834e2bb223cd25923ce11e2367ca5f0d721af45f78d2d0d8e372469b84791a191b1e72d87968d7b099c66946b99872099466946b785f6067a35ac64b0b16194231cc8932885167652f81b50b3a122c576459d88de2bb42538797060634cca1286f30fbe198c1938787114648dc2d98b9b02924f6c5d783110706059c0b484cb0b39188e23783931cb62bb43cb94088c2311bc25391e50f15081e1038647053917e618083268b534aa492c4575819a032c5ec44d989161b1c35944cf8a36167c261c5890f76130a266c65d241d0b063788e98800f001c1604269800e09a2265c0070ae9005e00380168993001c3d244c3800e133a25ec0072619118e00386bc8893001c35a4423a2d65144890440f896a44e2206c58518a10e4e1ef8d0c834f069c088811f27c50cfe13b8a2e8107078c04180e71b810cee24d833a867b1a44848833b8d1617f42314339a4820a5a193d38123ca15f217cc6030b810b5e99d8d8485ab1d343ca87dd06660b4617c863b28410aa618c8655234e1fa41548742857309dc2d4426d88fa1bc43ee88351621092e23d8319102221bca37400d8dfe1fb452293790be205940144007800e00344c681b31cd621ac410424181824a9a006c00d126d066e1f9849882271bc43ca87dd0daa3b5c25340f3864e18644394007800e2162006c007036a2162003c86108e2001c00688688087029409c400790c2122c238833f067a001c02186530606112439887d10df61f943cb91b10fc225f2008c5090b8d001e003800d8ca6010a003c86108e2122c008800d000e0b44181884b02ca265406ac3f3092e109a003c007067a0cfc430847109161cc43f2856b1622010e00689b2800f2184238848b067a0cfc39887e507fa00340038b111365001e430847109160cf419f84490df6067c06087d10f2e129c00683b912da001c49680d5062a232c8e1889d1b26010a06ac86108e2122c3e88797094e1ae4021c1b9101d001e19e833f10c211c424587310fca46c43e88797094e112437d819f077206743628703099a132c00384c3097a1324185887b0666202c06a4011801a2184245801108e20cfc19e89c50ca60c0c22487310fa21bec3f28797033e129c76b8972801b03cc02183f3090600340cd84970226188c38682b8822707542124015890647aa006c0111376090418580f30086044c125800d234e1d3458a82cb100a0052006c861091611c4125800d094e0f6407984970616010c25481ab02ca039c964868507a10056241836511c90036185804307fa21842388015001a001c3ca87970f42469c37986c50952067458a82cb10ae0552125c6911359090607980430906066c26c8936833700444dd41138906004417a82fb02261a541b289048227120c1b288e680872184238819b0482010c16a82f5022509060cd886108e20b5c1858113872621a2021c19b01e6218424581a308e2090419c833b04da0e4c19781bf081a029c12584a707b2010c20781650846212c74283a30c8a142408986830d0a4672207c86108e209040d1819b04da0e4c197840d037e029c20790770339103e430848b08e203cc0cd826d0726103412584a707b21bc48d381ab01ce3b4a021c0f310c2122c02186f1234e3b2c0d4404390c211c412081a3033609b41c9832f081a06fc053819d029213ac12081a3033609b41c9832f037e10340538deb00851036206801110c2255c4a2869108662542021c19b04da10340d1824107260cbc0df810d10c2122c008847109960ce40068007098612a442586ff234e1bcc3ca819f094e010c74f8e030c6a17e40c687d3276e3572021c04300a2029c1ab440d802221842188437130e1a444c04043801a12f419d8d631c4a0e3402143938022218443388830d2a044a136c86108e2122c25287970de606740a4819f0f421b14a0f816528ca066c07981a3048218440df86b70d2226b4136892f05962c5448888ef064e4b02136c861091611c4136885f126d09b60d18241037e043449b8861091611c425287970ef60cfc19c840d0c7216cc20786f3033a05243d086c50f361db400a800d000e0cec165817125461b3c1368393049624249ed88ea84971e5c3798795234e092a35bc011112218b605281908c23004434a81b9022220ca0cdc86108e2066c7738868833703cc430848b08e20ce419f833b067a18b422487d10e061bec3cb84a707b2447c0cd824b126e06e430886b705a2212c41281aa8d6f218424584710fa21e5c253833d067e112437d811f033d1846008881301fa20ca125c1a310c2090419784a9095606fc0b286e483370d54a28850f0ce1044e0088861104e2702079c8610676092c07987e30c221a44761819b0226092c43080f3091611c419f833d08921f443818797094e1adc18584a90d72059440a8191014e0294a4346b790c2122c23887d10f2e129c0cd824b01e61f8c3088691126206e440a86b906221df20cdc24b10c203cc3f186110d22122c238833f067a0b5417a84491262) (ReplayFast.packedGroup 6 0x29642748a2c83ef12840fb81be83f3289c9a98a6e83ef07e498b8495188222f402f84a112c239ac0bd849910ae10ac0fb844d08ba0fec1ec85c122020f3c51f9299020217b404b8e8d07461eec01c41f9917a017c0eec4a1296e0fb45238b3314ad05b65108a5726a6299a09ac44d291d02260ca92f480bf128418b8501026a06fc01ec1810856186ca4783fb07f23dfc14f8369034639ac1928185087a040401b80a102da370c01e81f91e6a017c2f4854f0a0a13bc11d81fd01120cb479d906b03ba40d2044d159202e415c3ab911e807b028414f83690322015c1d085490bd60224196803d20c90cb60b7806d085900f68368f3b206a00f48254089811243ba0b6c0a1064a4b7c965839e826b140418b84a1026a228c0df80e5a91e0fe421583690346039495f91cb0c3e4f4429488670202028402f40e5a91e0fe422e80e510ca0cb496f88670142004209ac4a1037e39ac28088a310ae0c5ca47844d0b8210ac30284a102da16140fb83df110631d468c81351a3507de42b948f089a17040b6842b0c0a0fec24a8c4103ed05b60d1948f08560da46e193d10d92219c08080370142017c33a8039072a1a1c04487c121964364839853b217102268ac9165211e14ec88f405f9e6a00dc24a87d300ae1a1c02f92cf0ece1dac95186d302da022409e8f3280bf405c847805f1ebd1a1e83290572082429479d41f786d24a642cd8a8b0bda085c74681f70ca200e4343839b03224ed411b4687a0b6453c3e090c48a03128428081811efe48542154501892a128445e86ab0d5a228ca47842b089a117423083f907f618543438eef0d0a0f5c7298731008a1a0c33b80bb0a0e14043e948bd8942228c21588bb0c0a1aa2451c4a102f606fa44dc5d111350c5e25094b707da0c5c451916f037e2b7c73588909147128418b86ab07da06fc0bd879d88561d7e3428dc2862f52dc25083ed062e06fc4b08e6b02f645bc238842b1b8617c494c875f06aa532a27ec2c309f90c5e25081bf02f63dfc18b464183fa064218bd4b709420fb40df864102f6223c7358471062e40640c7921f1ec2448421585f10c8a228c3af431782f6223c73594b708e21fd42f883170ebf1e7465e8265185519060bd8f7f029205ec735875f20b21fd4320864521e206448b691691dee4ac4860475f82f6223c735875f08e222f418bc431062e333c1328c36917b22f43cec48923ae1e7245ecc7302a633d245dc4951882523c215844d0c8218243988676862f122425387950fd219fc9f383169173060439048b7a1820a8c87848b594520d2451548b1874622be1cf850906b900b632d82130059229e185945a802344041cf801107451eee3dd89e48a431cc484a8520914b0fb4a5b916e8a47122c29148a3871245a244ed25d085d1f4e6e1842707da0fec3e948938e6208ea448c265110a10cc61947e38fc62b92442c2651885220e1ef8cc290fb28cc2198a2c90f70c343ca8e450f412106420855890ef11349b3487594d616fc511487393ae10cc4ed486f8a020e82299c2770c3614ca435cc330866310a434c3f923950e762a1839c862f0c5c6064867820a218e1fd948e90c314fc2a2806288530fe4214485f8862110242cc60d1ddd1e36a4793d10f1a497242bc609085521569e8948e8edf469c3f493790ede2912428c265186121360c0936a90970254a09484984ca311a422c3f923e120ce0bb948e905b0bc4741417782fe05da413c46d08d6341a412c265188920862bc85ea902b507c0b2879f0be2115c9e5858528ca039ca0748139a4e10c4680480fa856325a405cac308662b223fbc26515391f8e2df85b715591f861ed922e82ef05dc01a47d3812e0e823e8c233047614148af47bb8586279a1c9c4e50c46297c37a87a50e6611c425083932932129c3ca91a715da1acc61c47a58c46139492146f5836a188a272c59d0c461a8469684e50b3a188c52f869508e206d45f78d3715da1bd4a0c44e58b3a188c34a86a114be0cd42728213001206d43d28c7d15d634c456d86f1100e342a3d2c0090d3e1a5435087a508e252641c984a70f2a1e5c37987bb1a7e2a9c41b8ad88f77343c4038c808f4b2bb469b8c7f1a66377c65344e58c460cd42ce869f0d2a1a8452f81b509c91e6e219946489cb34b4a4c839308e22bb42538d0d0f2a1e5c8d387e90de61acc4038c3b187a302496684e518211db676d93c505391b76119823b0cd2374a35ec52704110e4e1c98d2c8c471db436e859d0cb2297c311883f1a6e3434186879b1a661dfc35e82c9058e31fc04e8ca68f3720fc69b84810d3a3a6437891a7036e2bb461780e716ea1af42e0859725fd1db63b68ac50c46297c36e859d0d7a3304109883f19b22dd43cd8d0519262bbc2ac8a4501ce1fb4379925b100e052462f829d046a0a542ef85cd05b6077a3cdcb75107e3364240869d098e170462f859703ce09640738c2f0dfe1bcc403476d836e1b721afd09106bd1b766968a5f0dba334c1c984711a6e122425387970de63a6468646dd94be188c66986dd1b921db236ec4710db91e1e09e877d82e2005e95180168ef71a4417c476d84ce2fba2fec5fd09751cc62bc857700c51c0e2ea8d8c8deb0c64a45459d8b3a34d2375c8a509d1167652f859d0dd606f435ec6bd17dd1bae2ce81bd0dd51bbe23e817314891bae3118a5f0426)) (q (ReplayFast.packedGroup 6 0xcdc16e81b526fa03f4271878d0a021eac24a879d0a8247ec7ba80dd07560f3a3cecefd0c9d1e369198232895b142c2564551806615423afc75f080a101c0c7901a8ebf44a40c78409201500ce30480328aa3192c8f8850708ba15442b2c52722010c5e0289496828700f40a185650e760c741098103262e253c93f81fd00aa08d42b58003179e0c5c1d0473b929e1eac943831d042612542c88c41262e21846e692f88e1b2c4457e46e3836a00f218bc6470c8a151429f829d062e47c22b2c565007a1a7c2efc0fd036a138e0aa84e28acb050c268c54b1b99081e26893548287128401e800b040e177c18e86e30aca073434f8b6d036a03f454084a70f2e0c74004849501ce084c119870d03224f0c0a193b48e1b2db40b2945d0e6a29fa371c2131cbe41c4056456587da4c5c18e82130aca4be2198c6ff234e1bcc3ef879506611ace53d84d928ee148a2f6c6450855177e01e80fd0d3e081c0da94b709c515960bf8ed289db2a5c1c18c0e89c711c453d84d916522cac23c8b22840f00f41038485063a0024109869f129e49fc00e93c11eea08d42a381e30ad615ec00184e305024732242c2130f220c74004800b0d3e253c2768547090a3612276d3c124fa0374177802b27322fea242c5650af5050e0ca8142840f00f434f85df0a8e081c24291b5095b45d411d4485840e00f425083ed0d3e03f404f84ed2505081e2ef85470c8a191c250803d00161a7c0da85ed2466516424a805906b20cd433a8207095a4b22103d459004a12140b18207032119d66e98232840f1254a2c818103123cf40bb82f9040e0eac1e384668bdb177c322842b0bda12841f681d10bbe151c323818924ea106a2f6c4a1007a0fb40e885df0c8a191c34f80fd0bda064422b805303fa00ac24a83d302c62a2c3a345ed830217a617c82008bbf00f40da85df2466082c93182328bbf4f0410585df031e06342f4860d1df917a61f9864d10ee175e2eb88468bbf00f419a820b012a063c0c685df04060a5413b85ae8bbf00f425083ed041606349e0800b0d3e03f42f4927d179e00ac10a82ef10b219342ef850b046917a62f484d104664bac1718a408bd3177c44f82170a01177e32685ed09ba0f422d7d28b085504460888f2f02363de22c9cf6b022a3f6a088c11502223c7a28ad1db0a963bf2280c23709db2a2c1e84499a86e166a21ecb2509b229ea209c5a725c90f1e22f85af05dd0c5e1fc85af1ca6018a182c3df18610be6322852b263a10aa0d3c725094e1e548d386b315c505561ef8b6a80bf097416d81d30c0a017a080c5930e19017e84888a105f100f602f803c81cb33742198cc8807b12840df8101062e055401e80e515be1402080c5df020105ee18183c68203055451f803d244e0c5c0808105a7de104c226844b2475040625081bf007a055418b81a725da11c428a8499020a2a2c08093d0820b0554441803d25da05ec24c84ed087a041418293d10b0a1ed467045158a0214542f441a78942069a2f4c5e91979177e2508e908a43333c2198ce4878f1fb41e387f08a2b10c433a947e86cb120c1b24317917a128401e86ab037e2194a0a86ad0a2a0c5a044c08907c9104e398875882ab017c0aa41ad8a520e8a0aac1ad094206fc01e84131cd60552209c1bf02f60fb4072948f0d5a1aaca0a842b089a0fe496f86150a410c5e0bd92ed087a381c76d85df093a19a46e286831b5505560d684a1037e00f40aa80e5037e05ec355875f0fe905560d684a1037e05ec0aa803d148652dc8b7905908821aac3d092bb08261b1418b8cd5116e22d489041dd8f5608da0d6c4a1007a069c0df817b25da055423881ad07da04043c68a68835b0554250803d034e06fc0bd92ed035a077476981018202025c43741ad82f6128445d86a8834f1fec0df419b84ca2c920aac4a1037e066c2508155037d06161868307157d05be222857c82ab39ac23881a705ea128439d81ad0d5606143cb87a10de61b14a3784ab110a0324165817b007a0a0c25080e507da52dc82d813d02de1ba43718155086614020d6c73b05ea00f495d81ad0f2e1e8437986c51d3222141658ca2835b1cec2508865007a06b443383d9296e1e7407248679122110239dc73b0f2e1bcc74c88508e771fec0c2c47104ca30c439d8c4681cb05ec0728277030a3a6c433486f835a14540c847178e2e193241dc1650f991f4e30c82be8f8311c40d347bd87e6120c2e986d7221648b23ddc44d07f219cc41091ea8eaf0f7c41d4193943e064a369c79511151a1e1ef84d88ceb32fc23c8ccc8bd332cc23c8cba83f307e452e442d94ca0e564428cdc864b120c1f984950c1e185434287310f7a07de1158676807b00f402fc4a1033606fa01ec4a103ee0e5402f803d037d064e43a8a58807b05ec01e80e480bf12840fb839503261aac02f943f085a0f6453285e90f3a50fc23884a503020c922f4c445091627342fd89d6885b017c0fb84a1287e1aac22088a3085a10aa0c9c6ad0d56064c0bd941509322194215844d07f20fec08086150c323bbc39880971ca619dc341850710dd0e5602f81f7072a290c280453ba6a629aa280c4a1114910b630c8324872b12840df81f709421aac02f8a4302f610ac3428619064a1104196c3d91b850c963cb87a10de61b1418b832525b22862192d2d9144613a450b4317947a) (ReplayFast.packedGroup 6 0xc6c94385970b220bbc1f98483045610641e2c18903950bbe012847105de126218dc31d042636142b58003078d0bbe0888025007a4a1c2c282ef10e621f43a083d90f050bbe1e2831a8503125401e811100120c7410980250d3e05b41f982811b0a15ac242800305de11449794485820e040c15d8009129e2ae493f939928e90a0618e8213129e1cec3d5848525f100b601e81110012084c9088d850c1e15ac001802d05022ae4119411d8006047493644dd9cae1e5a24cca6d14ba289c1498a3687db0c0c193431b93b650ac4e742f98416080c0c7829504ee0be20eec62b22f50446012811113e1050e028835c822300f408881b5066e0b743c68143007a04449be80ab066e177c16e8321253213740ee820084a7197c99e414389420fb4364803d0222128419b82df06420fb424a93190fd6497494c84dd093250dc12986bc82231b8c088853302221b8c2d682008223044401e81430402148c18d820b0a921fec0c084ec82ab4d5c0aa452389420fb40a1820103d600f418d820b271e148c2a886af0a9a1a7c0c08541151621722a8c5470a0a4a643528cd10ced148e18d80fd0c32153428281810a81050e37181430a4614ce03c85928a4708040a186e30b590be603a818d0b5d050e0a18111815604420d3cb850469055624a83d10fd6497424c41438222050c2a882f90415050e08893a30aa10446250879c81bb14ac3984025807a0374012873281bb0374073861f007a00940da853327ee055206ec03d004a4df40da853327ee050ca07845d089e0eac0888bcf01ba07f4291805507b2523ca1881a6822304440c6948e8bbf503c22e83ab291e4ccc2ef81768c3f00f40da8025066e0b743c6803d004a0cdc16d85330c3e06340c78095013e4ffc01a83ab281d187e299802502221254a07845d0756523c21280dd0bbf4a247ba45618bbe10aa26cc6330a9d05560aa84d88a6714cc01e81b50ac216b603886248ac300f40a180250a6615840da945907920cd493f94b7101915869be913f036a516419b82dd064249fc11b8561041206342d645618ac2149c2cd4593a472187a299c03d004a0cdc19085330a4e4df40da8143253213746db854d239602ac8f885c308560fcc1ec81a782ca069c2c94533807a00949be853283bb14bc1a281dd23f516b62158869291d14ce299814309ba472c90181430a6613748e59299004a00f4250852307da47c41d083f3254a0b7419b4533807a009492145239152048408c8f2e81d303ac074846287970f6476943b3851a4002044c49507960222012c03d004a0c74109814309423d041d98181099a01dc6c287310f7e1a921d9c03d004a0ecc2918f41063a084c0a184a10d4a0f1e022800904260c741e38495129e49fc00e8eef08490ece01e8025063a084c7a084a10286148c3528045250e0ecc2978009078e361424a86590cd61cc423385ad2665148e01e80250a463d0401680092422040c777801d01ba253a291c03d0e32009203bc1f100ed10f62dd8ae6834f11c438381a70f2a10cc8d3843c89db1254215842710aa0acc298846124bd069e0d384ec887b14cc9bc8afa839b0c442914025804a00f40da81cd07b206bc21e46338a5210aa19ac3a3073e142492641cd807a073424a84e300e206d40c680bd230e4642189c3df1a32477c2db8d06839b0cd427181cd004a05540738143007a06d41d1839f035e18cc0c083128c6714249268dc2866b00f419a81cd004a050c24a83a3073e467c99241cda96e009431986e3039a039c26cc1af0d650c4e53d84d90a462cac1898b1e839b00f434a8025039a009401e81b516da10f2319cb670c661b260c68ed28c672d9ca5b8143108e00942aa87f5108a1b8c0d78a7b0d921364319921d1655211e5b3884683eb22e40fa4847a96e00f44228025028615543fa869516da1b8c364863d1fa521167e081151e8d1fd67b181151fa91b2659384d914f914ce58184d91891009601e8533004a01c40da8625a4c6187e31282328a2b1cc403bc61b057d0096299803d004a0fcc2f581b507e6145403b948e8a2b2d9c28a45df87f2187a012c533007a050c2508845036a516401292330fea1b2403bc0770bbd1b2621586c904012116299803d028612840da9233004a51641f685150feb06040c8872102c61b743524515892a145403c82008a2b145405e852f040114ce25087f50a65105e93792fb0ced013e028804f082d01ce03993c28feb02ac3cec3ed09c514ce299879d0f6b0fcc2f5c181291d14ce271803d028612843fa87b516ce060419a948f041610ac226845f08c20fe49e885490c3214cc2f587090cee1a923fdc4951d5a186442285c684ff0fe413f47f589c61e743dac0ab16cd1e760a1879d0aa315440bf85de8f3b2d9c27145df841608042a191fa8aa310aca4792e727a115069d582bc8a7f0e7c1d18055036315241ae4183830606c228ad1fb0401138e24a83d1079e4ccc1d484e284ff184c13f42a5854a08d2271c52d24ed050e01e81430e66050c01e833705ba138c25084950a2a15042a8853f188214022a8c3ed0aa1150628a8143007a0cdc16e84a1036a138c848854b0a820fb42e085df246608dc2bb866d113e192a2efc7eb0b81145601e84e302860cdc16e864f24f61824280c7310469138e0a184e3007a4df428a85de89c712841f68143007a))) (q (q (ReplayFast.packedGroup 6 0x5c42f9872b0dd117a63f686ff1045172604c926e84fb09f40ac93c88b6311dc40c4021804206e466d42eb827a054413442ad829a1df20f4c67323d6142c1754021865e00820efc2db05c609ec0ef40219a22008466d405f81f600d2010c1b315e6017c01081e9055a084c5bc8d0519524ee4125440d8502055c9f042ad9a7623d45fa41e980be008439c847b1a7630fc58386dd19420ab436a40218042336a01fd22710ae1cc4a47844d295100865bc81b300be029401f81e90fb62bcc654848d08f60bd4010840d19060b0c31883250a45008624680211a7110362ea884b0502103414e458da34e13fe13481aa881b00ac19c41e9861a06cc5fa8af301a6123423d949d0de2469c9bc81ab02ca039c95b824b1951008601082c7081900fe0d9805f007e1ce45798c3f09fe32a436e824b0ffe030469681491dbe07a464144ffa72a1c0c64186dd0ffe4b640a48d210906174c916841907ea1cc20f4c82d0ede1d3201fc0a503661ce44cd8af3187e34e401f876d058e320c654820110ee07a413b8297052a17340ab866a89cf151c105433d8d220cf224ec4830cee139c10b8d4088b702942e4820a86bf02940f182008503084c140429b87d2029c1af83350c2a0a6a1afc3e9014e4ccc44e433982ae057401a432582ca41da17cc6910eb217542bb835f0c950a064258280855f0fcc27f42498976501202fccdb00be0abc69e847b03664f7c17c8af309c634ec19c8ca91a5a4f7c61f845b1a7209740e9824905b60c94641445b88f60b1c19493e5237a14cc4088c831a4215ac2d980c107e6058420d8215289620ca19ccd3b1c7634e41948c8304ee0ce414a4325a44e393c2e342f9a7be06cc3568af3187e34ec6969317195209246418b7904e302942f482f88493194c17a8271058620b49a9874d1a4220ec12442af8e7234f43db8bed11ea34ea02fccdb1a5a16c4157805f1a790416913810480bf125402f8325020219246908d3919520a4c641926108b61a2430786830e62489222dc58d093a171c341845a8c9300542bb8510864b017c23d8d39195213a43a786f3064a348496c824d1905085610a93ec8537183c14d873121290c9624a8325210d0abe69685b1055e34f465481b31b7e1a445fa8d390c070b1c5d045c59d3600d218dc60503a60c6c3248fb70ce116c666d85b1237234f22d8d31703661aac40292bb1a722bcc6908c8305924b6438e87d4867b4244301833d0ef60b6c2d892250b8a19c22d8c44d0aee1cc4336835f0b610abe5fa8d3d0bde0aba0e3c1c5038e1d0a39ccbf5055f30fc1308cda849f2be423a41d98fd2469c56d85e7049e0f42010c48d061617d4163855927ce039c3f787f304b21ce436281d900420aba119c2330cea490476d46dd90721bc201fc47b061a204406880c7007e18c436e874c916b12341d648a99aaa34fc37848a595522ec23b6c47b06120b245d888110c621d3406880c70dbb469c3f488a0849b1b74126876c914711eca3748a1a6f230bc522813d01e217d43be489d866a440244bc3e7073d225625a90f28dd717d4375489189be0f4243ec6691b421cc23e1d4690d7e1f0a43bc1eb0402080c0988529213208ca43ac13d099521be2dc82c90a6521a634b940c848b18141224867861a4efc9fc86e50dfe524a432c165109d2166066824a908f0c1450745dd88de3282273c5cb0bba139a406ca2b01962eaa3fdc2190069026e1308a8c804b009404d40838642020c39947f5a97e349227bc5790cd215dc27b922909cd1e0e10c878285330b8c14c47db84261f6a3ddcd5513f91e9e33a824d0539024e07d809302711ca625087b6878309b417b8e4b0552089458842ed87820bb404e462f85ee0c34244862f0e520b543a787e90fbe225ca40449989320b2a3cec69f27dd1e36528941917b913fe241943b002913ee27f84fa8eef0fe43bb414fa68e053c0a582688c230f7c30847859cc6018a3c1c32324e11cfe07a80f9006902a60f180a927451cee739811285df03fc177472f81fe007a089c30308da044a251cadb1de50f1e21884a283ab0c540d581a901ce05941e887eb03aa0f1a38cc16529551be667992d918e11b8e44a86f08d7b299c3c58a048d672bf43c58a8c8d5f0fa4769407d827201f415544ad855608ec25686748b8b1714031467b9aaa2eca335c2ab112518ce1ed8d008c4b3554502461f87be29a22efc0cd01a6282a20bc057082d16be1f987ba82db477c532402582da04340124033806615521afc69106bd0cf624d833c8b5b18f43c24185861606121c9c0090725164e10987908ad3190c39f4551821a3d022a0c495265114ce17a86f88a470c2c3d344bf860612fa18dc691063505561e881550a5a170a276c309061a0c2c54f44e386120c2c54e44cd82ca072a24cd1a12599121623882f501b511469bb874e885f1fb437f872e875b0c641d643c7892a22721d6c495234e1fa40d581a901ce05941e8925d0b0a3dbc217431b8ba219ea177c3e907a1017e348805e85030aac119422b87d2138a0b6cc1f0223098c5e1403da44e1764031402d875a15a2012c06904ce2e32004c03d02220c7419b802d023a08ac250849500121a940888213007a060403b831d099a1402004c03d022200b40c08009004a1a7c30692c902d908ae08887bf005b00f40168111001206d425082810d4a) (ReplayFast.packedGroup 6 0x2bf453d845b267608ca082c261151a026c98b810504e229ea088c48915fd026e004809a81f72b1c2458315198611b407d811119be23d40898bc3234e06ac0d480e702ca1abc65b83db09b9044666180fb08da0c542ea931706ca03bc64a8cc919c203dc65b8cd507b610c41a4948d07060a9c86f40fb8012044451f40f787d2055407d80f706720a7210bc7dd0fca469c36181a9064a48da008c76507d2117400840ef8d221b2a02bc66d0052085c245831500ae334c699898b08e20bd407782d11a6903be17a8d33062a03bc21984371a3a33dc96a80a70efa329a077c471062a122c25282cf04c21e5c69b8b75057a2fba02bc029042e122c3368057067e03bc23886b30eba10dc6a18d1704c20f6c5fe84dd89ba129a3aec48b01ba33ac67f8113234e2d8425480a502ca5102359c2f5062a1ac46a18d23086233f413083e9014e2ff45bd853f04651ac62458433086e349467882d50bbb469c0d584a9079f039c0b286ae81df0c54245847105ea12149eb941f094a0b3c11f80ef01e21e5c3d086f328de12ac020813d069e0b1c1508d430ca61d2219fc0290916337c66e8303064e332419f843701ba32da19fc30308de24cc18a829b8916507ca3284a5067e1e5a06ec3f3092a0fa4053839f06a220cc1d580f7079d015e10b80290cda0a6c06e83650bba348c130843117fa33f41f480a700ad17761b28433086e33c413083e9014e2f9402bc3a3073e14241ae805500ae3b7a06ec315091611c49eb941f094a03bc07887970de60984242946f09560b3c020813d069e0b1c5fe8b7b01ba35121a7c1710dd2112448b92bb136d0af637980dc8537085c014866d19ba0a6c219836519910a6e238848b094a1e543cb86f3198635545e1829b1072338214dc0dd16a9085e3818aed0e0600a433684a105361ab4563830915f62bf4238862f15fe46e455d82c709d214cc9f28d7d254e1d3c3a885b315c6030437987df0e960fcc91b8149057a10dc20d8ad1069e0d4456e86b3042e4fb441942bd88820ee456e429b8e0600a433683650bba0c242ed8afb15c611ac2198add05362bfc358942b0f621e5c55d85f10de609dc0c082bd28de0b749dc429b95f60d94571843308d64aec55d82c709d24a9c3a7875101821bcc3a580dd095611040a483db05362b422eec703158d176e04d8ac6899733242be8cdc805300a4605433f8de60932113c48b049615f20b4d42b26f230bc03282ac81a7157c378402980521c0c0698169044e0bae0dc8392844f0bac54e81b9188e2e3447a88470606122c23784a70f2a1e5c19f86f30fbe305436a8b11044e0aa2175c1b9153a284c622847109161e74225844f060a50942538b91283a1e520b4c0d3166a00a2069c0290e06034c17587ef0eba13b43d381691032198425086a90bb64c5c60a41698fde311c069870300520bac3f7875d0f4e13b441184a10cc21aa440c82f71c9650842ee85b30ad6192c328845b0be200e4950855926e2059c0b488710de2132a411c8190cc2002425086a90bb7176c61948199032305498b8c3890330e4c245877b02f612fc21884751cae1bfc25482a70cfe2cac61580a50417152c10547a78fde1c0c01480d305d61d7454f87a71d722a5a3d3c489072605eca408a990be24bb43d3475d952a505c610881918361d7460e83f31832327c0894819984205ec9fc8585148a17c42378c1d1cae1bfc3cb9379185e129c0b288888fdf00a406982eb18720e4c97686050f4f4ef415582328e57029410042eb8f4e034e01487030cda034c1758c44849711c4185848b0f2a1e5c8d386f304950046053801085d73ae454e8c1f1872122c17c84710baa381c98b82f5188e30cc6188c1510f6129c3f083d905d6309a125c4a90356092c25542eb814e22c2069c70300522a740698c4484970baca3740d3983e1cac61c9317171a30c460a8c4701a6092a395c5d50d221b2c61c40298e5606e41c980290f4f2e3447a8c308efb0b1c275472b8e56310a3bdc48b08de1374252472b8e0600a454e848b08de235460f830b05ee0b4616a8327234e12a40d5824d0de61bec3a787970fce0b4423a424d80ca21d40ce40298e06093454e8c45005206e4435836509ca110a014c1b900520e4c2458a11284e2e2a014c7f918860d940dc8471091612943cb86f30f2a469c004872b063250ac3cf8c2f26f217c403281650052303c46082ad170d1ce624591a726e212a40d592a70c62059c39c42ad85fe5274062819d00820ab2126cc390e062a74622836510d6093230dc18108a7186c215424d849a0d942458c2d094a1e543cb91a70de6235460f8c31188e0c2c9eb84a90ffe228c06880c7279635540038723171109361b2886b06ca30b495d848b094a1e843628c1f188613a460a40dd814a09343d382010416114c2e680dc8edb16cc3d3433f867e1e5a39cc04104d11cae50a942717211c7606680cb172d17662ec85c68e0706cc0da866d8cda0092345c8b720b11a261ef94248ce309845ff466d8012188a335cbe708622f4a324cc07285229ba2edc5db1bc64e1c328864b04f638da296c3231cf1007600e8019030d13867b1945306f23d5a10bc2dd042e1382229d26123d619c49d593910896114c2e68e530d1a1a2c29680628333196400f871b01f2066211cd4510471183e1f481548be704fc18c848d0cfe)) (q (ReplayFast.packedGroup 6 0x10dc1d38a4a820b055c0e68161009e167414e85b3036a056c082848b25da11c4a4f87e50e96129c1d394b6820b04144ee415b839a013c0038157140e10dc0ad83a713fd0736027800702ae290c2a9859c809f05540b081570942013c0e6848b02b60a742d98dfd074e1d5ca1241cd809e05540b0800702ae06d40ad829d0b66073421b83a708b107366fe8b00809f05540b0800702ae097c19b815b053a11c4104859d07e60e9c24a80e100e64d0401a804f089e0f5c0738611086e0f840e68bb48c2311c45e58bd517524964188948a84bf05540038157036a2a3c21b815b074e2a120aac00702ae055412f8d29086216742a98d0284bf10cc21b859d0aa633ca0aac157000e097c30a848b0c22167497683a702a918562ce83310aa74bb41d343318cd610cc19843a7812e03849a0433789ba055a12fc00701ef06d42a9400784be06d4141847101ee0ff40b08337091612943cb86f3052a09dc30a8829141228d41d384ad06220314067941f28ca059c00392bc8c2b0a0c0b0829504ee11c424584a50f2e1f7c1fe86bd08e227ec3fe831101f50cde4ee89cb020b23d44ea40f784be11c411e8337091612943cb86f3074e03dc4148a0914b612b4067814d02920a5413b8a350622507c134946481ef122c3ef83030c2a03dc082461594064dfc5034337836a276412fc25f04f2055c0da83370c92122c30a942716351af61e5949e8c2b122c23784a50f2e058414a827705c60c7430a831128ca039c78446158de6185436a4649836a29fc12f81610c4a0a742d98dfc8c4b06d4546433788e229c42458675284e122c25287970de649645de425f866e122ca1381571e0209e419b848b0c4a19d418e815708e212943cb86f30b3a0b8c13b8bb701de0c4432494650102039c12f46b384ee07cc14a4675a84e2f1a312c337091611c425287970fbe09e40ab853d0c4a3c04238831128ca039c14f831d05c63c2212fcf0504bd189618e848b08e212943cb87df0f2a509c245858704ee39e414a829b0cb607ca2c3cbad26fe2ed229ed4270a272efc9bf8bc489bb09dc780433782ae16740da8a71063a0cdc0c6818f052a0b8c13b827b1cbe137412b9285085509e61978278879716cc14e43838d8a19d20d7cb7308662e020c3d30b0a560e8a0abc53d0cb206d40ab818702c206240f985870706144c1e581af15021c1c3ca87970fd21bcc3598625284a1d621c1cb6f08662dda0c3c1b5035e14f40ab819126ba061c1b285870aa612840df831d02fe05941c183d90d7a1df42c291f516fd1af68fe930b266614bc88043838e0e0e0c3ca876f1699154e53b843314f9061e0da81868a7b12840ab8279063a1caa26ec553261509e625081b5037d061e14a82db04f2061a0f9c27702fa1af419c4157836a12840ab81cf037d055e3ae832b05d61e0c0ab815d031217bc2cc92110a264d8c26e825905c607cc42a853d052d1e0e19581910b3248448fe877d9db6095a0c3c187052a4fac03d93388ebb09dc0be865b0d7a1afe19c935c8b0f2a0435f85870f2a1e5c3f486f30d661894a138759963a4b3458546b38d662c62395c6a5066d1afe4f6942716251af60cb8782836b06cc0da46b3a85227ca0dac1b51cd6188a343c7bb147519d65868b0b09d22c62336cbbf08662f12312c9f5259a279a30ac0cd101917664ef94191525158678285538a6210aa2a1cc01176650ac5fe422d95fe2aeca158afa8103165430a80808123024411644eb9bb61e5a257d4690f861afc2a984ae89cf1a443ac437786ee454226ec7fb25f112b617f847103390fb62a1854900c508262f185cf09bd079e0f3854304110e9e36a949d14110d162b0842685d712843d6409387d2024a131c03f05d600a401f800917de098c0dc8a5e81df300c077942b176d0a6e6038345180903de47a8d5514d603dc52d400980520e9c01f829b07da12b40dc8008895b06e423686870c4a29a422dc76f0de10fb6014829b08da0e9c343803f0ff206e41d4c0090d7a473c31240df81be1bcc3ef8d55162228221d3c03f00521c0c0dc800913b2098c546434587da2faa14dc03f03720a6a19fc433086233f2198c43717990a6e14d802908e2002452882f98916388c37f86f30f190a6e01f80290e0606e414d42d19bfa509c24487250b6e2c0a15ecafb08662b8a14dc00913aa098c54342719bfa2bec2db8ae282ab0554219843119d90556684843719d1041652a8a53064e293a07dc303053503de8f3857c81e30c0c19840ef97d210cc601409b816a00d202bc5d90d9500fe02b80290e0600fc6698aed0612122c686846d013634d432982f704c22fbc08991a71072395c0d584a91a6e1d3c11f8165111a1f543a182a1194d026e2ea82f504c22fbc17c8d370dba067c0608674807f015c014870301f60c2404d848b007e03bc1c980f1262e2dac5a48b7d05ea194c0898e57234e1d3c0d584a90faa08fc95740f1a5da489c052845b0e5612b4273857b068a01e41d4940e81df1c0c0148057007e03ec238809b09160c2417a921304c219c45ee8b170ca6044c05291a71072085c27581ab09523004650942101e208fc0b287cd297e16d4034c3a70e8500fe07d92ed0baa01a41c98e07007e05fc0bb82ab042901a604d8365104e1754077830900d2098407b8be518022f4421882ce8137098404d8a8d020a) (q (ReplayFast.packedGroup 6 0x1a24683406988e2013c245803d00d203c406781b919c2334c6618d550de21bcc8d387e90f2e4de49fc84a702ca161419640f188e2122ca0c94250de21bcc1ef80f104be334a078c79d089a112c68d8c9f1a19033e5348a3f14a2297c3ce8d55089a112c726406985fe11c40278069086603946a281b9063a001c53282b928324e2c6564069809e122ca13806914ca06e466e406988e2033c0dc8ce1063250ac03440cf891611c425287970de61e548d3942714d220740b44069891611c425287970de60bfca32941f00ca0ab40348940818b0c8c041404f807a0414027830b018a348c68e92bb194a180c68340c9861611c424584a527ae507c3d080e702ca1b146918b7109d24adc65240c5809e0c2c01e8105091603142198279067e34cc68b8d550bba1bc2062c30b05fe11c4082848b094a4f5ca0f87970f42019437986c5293a520c6aa80cf018a053406482cb1a2d032633c834f1a19013e01e81050916013c07880c9284d041619586910baa36a4273844b0d1a3edc32840f181e206e466440f1839e28f2027c48b007a013ca138eb10193073c072404f807a3ac401e804f0372122c265803d009e0324074c1b919a5032623887970de6520c0a6949d019e35543ca91a7009e06e4245823d25763244495831109fe06a2027c4710916013c3798797094e15f452f881f02d9013e0e78686807b00f43128105019200f40278471047a0a0c07880f7140a2f94185832f0606122c250817b064e10c45fe8c0117a229142f880e8820b00f40788bef065e1ca207bc30b0606194c24584a527ae507c3cb86f30806092c12640f1807a013c50281b9178503265ff803d807a03240da80ef91ea2b72064c03d036a2bf2034c655080500f6077806908e2013c5338d250372122c25287970de6527406794830f2a469c11e814d007a03dc06480f081ef122c25287a10d8a1e548d393d70952039c0b28d4316fa13a495b8cae807b122c25287970de6527417f8795007a088c6a38d3f055232ba078cce7127a03da01ec48b094a1e5c3799483029234d4913860503f616542c784bb007a4d6c32640ef80d211c424584a50f2e1f7c18086650de620d2034c069036a2bf403481b515c606d4027806911ea10c44ec8ad715da2b44053922705de0fa413840eb87b2121a074c0a70e7a085c9f44069809e03a4075815500d234942188a671a6a351c67f80ff01dd01a607480eb00d2332469381e504d901a6082848b097e03c4218828305fe082467b8cd31a6e029c185826d09520ccc617821700ca01a2104c0ff11ea073466184a902ca1abc40983c1193507961e08209194901a632982ff23622c442da822500d1055602781b914ce06e4082c8f514a103ae250939701d61edc69a40eba72e128447a87b71a1903a6074943f01d603fc6a18433086e34ac67980ef1a3d03ae07588f509421a9439982ff01fe041418586b11a2d041656f852101df0fa43a040eb85fe122c69983271a3903a6a1f80c983720baa061c76f0b39013e086859d02aa0794082848b08e203bc2528795021a013c314823d039a030c3b78c068187122c25287970fbe1bcc3ca91a70ca646c458883030daa28bc27c80c9018609bc0748bb9175a0c643cf93cb185e4de42da80eb099103a624584a50f2e1e54188941f28ca100c3a1816701d208420aac0ef021a0a6c027410583ca122ca1380ef83ca043425080ef02aa0b4419881050b3a1ccc38983130d490cde0da84a10d4a1ccc0df4313a4221a0c2c08e6285a303bc0f2848b284a0b4469284331a850b461898dfc81df03bc086829b17fe300423c8bdc8537167407e872884e30e7c1d1850909bd03be0f280ef272e04342ce81e5091650941ec847128321bc491392ed04e20eb46a34271891650941ec94190de6043430b856b085e398c4098861074e0e8a077c47128321bcc245942504e2043407742718f8204342ce825f87b210bc670420984ee14b20f2c1b5151a06d457e847128321bec3f381b50f162b720e6c60d109903bea05859c809f07342459427009d020e0f18fe4809f11c40e6848b094a1e5c3ef86f3009e300c91b91b102920f2a027c471039a122c25287970fbe001c027829b057250ac2c380ee809f013c0e68471091612943ca91a70f2e1f7c2ce92ed000e0c74041831128ca039c2cc81e526c650bc17185c481f7122c25287970ca60c0c193840301f5020e24580830b0e32ba0e6c1b5151a09c457e404f88e2013c24584a50f2e1f7c0e682670a7a19d20e6c471091612943cb87df0f82144c33a404f836a013c244815b05d60b44582415b85d62a4a027c471094a1e5c37987df009e056ca138a8e82b7509c9bf8a90809f2b9c6c98a88800f001c027815782c2178414e404f809e055c0ad8a430aa6297a0adc04f036a2724238848b094a28143cb86f31aaa27aa07bd37904d230ba027c04f02ae03dc245815b25da08240e6942507c20e9c67e420982ae013c0ad92ed086610dc1d38cf0839b0e9c198415b9a6610cc68e41058f8219b207bc0f7009f04142459427009e001c32c86b308e2073c2a1404f820a122ca1381050916001c32c86b3009e0e0c3d0410596ea4bb40ab8007036a11c49098625020a11043cb86f3284e12242ec86950b324fda082c3e1074e2b42027c4710949001e027800702ae1674976810514d6) (ReplayFast.packedGroup 6 0x7ce2458797094e0f6421788a9194d073e0038b9f0916001c0b784a5094e0f6463a8c7911ea3554130843319121bcc0148c7f190e10bc40f8c8a838b01941f18773036b1b6c37387ca82fb204c6588b7f015235120b7c2f508e2001c3ca8797234e1bcc254819d02af05940a4862d166d05360408007029a2aac57192d901b610c4379874f151a055c4168a7b15762b440548afa829b02040a6816f15c6020496c935301b61bcc57e874f105a2bec4bf869106362ada0b7c14d02de05ee2ed8a9c82df11c457192d901b61bcc3a78797105a12943668af115022afc3d48b0282c74b645c9415b9aaa12b465f815318b503a60748b9e82af098454e414d800e2aaa0a2c163032a0512098ca0b07be2f82095c471000e282c5f08ba51062129a082cd1b1802187ca1240e99aaa31d206dd2d90de61e5c219816f0bf503260038b9e810306cc37a8e6b0e0501de1418262800f0a0c13180071d72001c082808100ee036c06480e9036a2bf447a8ad8810303a40da8afb01b6032404080e9036a11c455d84e90e9e1bcc3ef88350e19036e064808108e20cbc07481b515222a3c317815a8193020400392d506ca4dcc22185e109060cbc0b084a103e5020607481b50102043406440818102036c2ce4081800e0d9407481b509422b1c39980810d4903a60038eb901d103d63ee87e5234e1b0c0e240e9800e0a0c0ab80e901ea4b5409582f507fa073c69a412b88e20bd4185848b050605841fe829d0b662fc4331812b02621f7207ac0e902ae03d4141800707fa053417a817b03f61d3c379817d1a6905ee0748283000e053417a830b09160ff42388bff02f612a40d5812b0616122c0b6824d05aa22ca0a6c157000e05340dc81610942120c2f0844326e607ce0f986aa83f72dec2748b4883e70cac20d84190a1a11541fa84bb0d1e4d2c2bf40e982ae03a40a6415781ea0a0c003814d07fa0d9403b815705ea2c5c5be81cf825605f6237830b091609b4098c16d0c4d04ae0b086fb0fce0f2ca104077a5da058413b832302fa06044268077053a064430985e30262026409582e900c600d412d8567017d055e1418007029a06e41b2847109160ff45e18cdf0602055c3ee87e5234e1b0c64a8311038b06a40b6d1a70ca606ac0e3824c82af1e2c66140f5800e05340dc8161014a05b40ab80f519a607cc0e2819102ca12a48d3826c838b07143a691a7039d07ce185848b02f6073e6f584a881eb09dc0f18e3302fa3dd401a80f504321e420b6c14d014a001c245816106ca03140c8816502da0c2c25491a70e9a05ec13681c5995e13a46a1417ba34e1d3417a817b05aa2ff20bdcc0309d22eda0b6c14d0372001c1b284a10d5a122c2388bc319be0c0475a85b30bc6173c33187dd234e06a49bc83111932125c124414d800e3ae408240818b020202082c1b5094204140df80db000e1604040859c820b036c19b408181023ad42f185cf0f09036e0ab80068107203c671404f82ca053201ec76f0f29001e0da8007151a00f40278105007a013c0e2800701e22f0c6008bb305ea013c01e85d5047a05a437880da809f013c0038bfd08662f92027c48b007a11c425287970de6013c2ea808301b712ac0a4829c810700f402781c5020a122c23884a50f2a001c0418bb317e62f049b881b90d3e038452f85751f1d020e01e804f038a04142458471094a1e54003808317922e9c1888814810706e43ce869f01c211342258fa9193e177c5f0404f891611c425287970de6013c255814926ba1f04003823d010622645d682271769020e3e087a10d8a13a45f388b30495013e003804f178206e42728732809f001c027848b08e212943ca854304ee0c8c0418e791639013e003803d039e2f0a003c1b5009e00f4003810501b605b40bd85d515fe2b745688d550de229ec3f481e58a961c5a0bdc43115c505b60da810515ba05566aa86f315fe1e5c36640db809e06d4563803d01e2001a064cac703722762003c1b5009e0af40da804f08e200f432c80070d6608b2003c007036a013c0648abb25762bb2064c1b515f60c1c1638ba115b9001e0da804f08e200f4064880b15c206e418e81cf10e6001c0aa941901061bc43f48afb259a2aea064c04f08e200f406480db02aa1224a1384a50f2e1bcc6aa81b502da06e4560416d864606d44e880070e66020c2724155836a2bfa06dc03d009e06d4238822d019306d40e78ac680d31e5c201824a809f01a4027803d047a03240e280db194a05b469340db838a08f406d843102aa05b40bd41c58cb207cc490417b8baa326c6518d5516921bc42a587e91b5a19320b6c65508e20c2c17981690de21d34a4e948328aa088c0a488ab04de1d2416c87f30e02291415384a882d311c43e0830b0e72071415441558baa204c5bf87131c0e0d7440d40db8baa11c424584a50f2a1e5c37994831aaa0524455829905b62b6c68d40c980d21f04179804f091600f432c80db0192348c6938a5710a610dc37584a919e232940b280a703e6064206dc069009e00f432c80db086635140aa86b3195905564d487c108e20c2c11e87390de2355468b40db88e20c2c179848b050612949eb80db283e1e543cb80e702ca01943f486f3293a088c0a6865510f634fc3a185f3195905366a28b7f058e4adc65840f18d3e1cca034c48b00d233240dc8a57019f))))) (q (q (q (ReplayFast.packedGroup 6 0x253a06fc5ff0eed032610f80c881af035c10a40cf86120b3a061c48d10a502a63498792810319740874007810203240e780a9000e2a3424580cf02fe1e5c37980df24b2030a067c0c917b9030e4038ba28153032405480c30102120c0e481cf01e2122c0678007283603ac5cd40f1800e2a0c5438a93106e272a064c0c30192122c0e780f1020a50a4a1283df0de2469c2ce81cb02ca06040d483111945041607881cf0b3a0ea452840f1839e02a406180c90906072424580f1284a0f7c082941b1a1903c6534941b14bd03bea30816a8193020406481cf0152030c04094a70906276457d94290de207243f48aff259a2aec3da8aec819303bc57e40c3818603245f240eb94be20dc5ec40cf826204aa064c0cf018603ac06180c881d7036c5fe40cf818602a406780fd17dd033e06180cf01923004235831909164b640e286f10de605948d387e90f2e06ac33f8221094e039c2f8858507b221745f740cf81022a34061c0c301d60204571848b019d03ae06181cf14ad030e07580f10916030c09d815526a6036c6a14155800e509c2198c86827703ac00380c301e2122c0e78155144a17e451140c381d6073c05481f70152073c07580f1027607e4235941926a61bc40618d4683f311ac00394190de2167407e876f191504ee07581cf015204ec0fbc0fd0b3904ee00381cf01d603c451081f925b21bc43b78a5e81e3001c04080eb155602049a98afc81d703c40758081000e04ec0fb80db0916477ca1241f781b62bea09dcc87155610cc09d40f181d6073c07880db14c903c60038a2081d711ac0e781f701d603c40fd83df05f20c120fdc48b284903ae0e780a903ee11ac04094190de21fa457680fd15fe4c5c2448abb01d650920fbc0a90102001c4ec8a2114be03f4534845b25b103c607880a883e711ac0a981be80c30184117873680c3018484f41cf837202a20e2c48b127d01e603c8186837f122c27584a4836b2b6c987419f99960d2465c419d8ae2337a0bfc46d094e0f7c5024011892e3104008417d87b6217a0bdc2c30a45056e66680db19c5049e6738ccf26a63192074cc5d18ca318c18c879a8153049c05480e70102056c07f8ac70916307c18a81ab0dfe1bcc074417586320c5461041678302370a093c081094206fc05480e702ce03fc245830b03561bfc8d3874d02f61bcc23893e301921b9496c945b02ea2f945fe84830de612ac0a4847128de174c093841907de2f7460083b1286505ee3798d5504c230c20bac671171d05be0ba827c82cf02a404080ff02f5058e9fc85851079056e5e18ac7091628fc44194248153020425080a9037d055606d853a828f1bc43ee860081cb4f8c123947a81a731dc21b8c66808711c4255946f029203040218139011e02640c6803504fa0fdc0a382db05c64be2054c0d3091602a407284711786330c6aa86f30f2e129c1ed8cb7029b037466940e99786355466140d582fe523a069c081158e02a60728007029a122c23880a9173e034c6008bdd17de201406e8bb317a220b41ed875a81a711c42458bdd17de03742af86d317a102a6072814d01520c2c069816f04c230c461c8ba1100a0b0c60a40d384c2311c6188d550de2157c61c40a9829a0c2c24580e901ca0434003823d05ea02a45cf88ad17ba2fbc0698c01100a2ecc161882d0a4620443a6816701a21632069c007173e08f40ce8bb30302058a054c30b02de034c06a81550152056c4028d0d033e34ca0adcca701ba326a054ceb102fa06d4054880516e905561b4843702b63ac40aa88051959056e25081c481ab0bd4185848b0586148c5d0816501aa3432069c16f047a073c06981f303024adc0fb80dd02b507de21b931716f507ce68688a91a6d034e6588ca3194e034c33d41cf86160b0c0ce8ba11a3505be238848b000e31d40b78c7f094e0f6c06e8c6c838b367c0dacca311ea32ba0becceb11ea33fa0adcceb1a0222a464d41559a6610dc67b414d810205ec0728081000e2aac5468add11ea355457e86f309061d3c4168a7b157602940f18791288638bc12c821b1f6e07da074c155029a11c4185848b094a507c3cb81650de612ac0ad80e882ab039423881550616122c252941f0f2e1e840b286f30d8a03a4416817d1766058e95b8b1681d3001c07441558102001c5558a8d15ba05546aa86f30e9e20b455d880515d9056e0a4819102fa029458b414d810205ea072c14d199205340ad81b50862330c5e18cd301ca32dc47a822b0c1e0c6c66f415b829a02040ad8cc908e2001c0b186f30f2e2b1c24584a707b2334c072842f281633820adc14d08e202040038ac7091612943cb86f3036a056c5df41b5829a11c40408ac7091612943cb86f3000e058e0ad816282d30bd4185848b25b21bc436e91a702d212a40d5826b00ca06d4391419f85922e820cec2f5105a05a43a6417d85ea11c4185848b090a12943ca87970de606740cf82850516088c7158742829b05342458471039e05f45ee8be525b21bc437991a70f2e12a43f0816517de1abc5e8417d829a11c40e7830b02fa341c1308ba116e230cc161835f194905f623881cf09164b6437886f3234e1e5c13084a9094a0594218817d184e1abc61c417d861611c40e7826125b21bcc3a7882d09161e5c25386f1234e12a408684a5086206ac0e283d901b607cc0be859907a1) (ReplayFast.packedGroup 6 0x13c05384a10906135c35591eb0aee144404180eb01ba317a075c30b0d760b1c0f38b2c81b7322c049cc610dd6314a045c003009e029c06d80c71992013c003803f0942120c35591eb0ce615e42e583e901fe2242041c213014e0c8c3ed801f03e204bc19a8256800706e40d98afb000e00fc9ef8007007e06cc041800315962b340458ab3259a396c3f6408b83661f6c53a4003800e00fc0d980eb01062a8c25080030332505c5668ab3259a1fc43a584d70afa2b0a041c007007e4f7c04980eb000e00fc0d98471010603c4013c213013a009c0454093800e00fc9ef82f501d6001c01f81b3009e029c238872f01f6035c0498a73109604ec14040fb9562126455040f181e213a455f862f157903c63a6874f0fd2396c0bf92cd157903ae0d98ac7007e001c9ef80eb01b6001c01f81b30426013c053847101e203ec191816f07d2053e07f813904aa07bc15540fb85f606144378b0509322af2078cae90c5e2b9a075c007007e4f7c003803f059206cc02780a708e2024e1f480ff0e5e04e40c28240807f06e401f8cdd007e024c0ab80fb029e013c1f4803f014e03ac68b82f5062a122c2388d430ca6044c8d386bb01e206ac8d8823f050e1d0a075c0fb029e0c54027803f000e03ac656882d0e9e34cc37980dd25b2348a075c0eb1a4607140b287211a65024e01f809302af01dc6434093800e013c05380fb029e0c5435d82c307d2035c01f8471019204346a28cad0dba05a4a378d23018205bc049803506a20e7a0a7c03f188503ee01f80fa81e70bec3cb8d9d0f4100fe0dc807702ae053c014803f062a013c23880f318be037462e843328ca0f3ca0f40f3862a013c053800709421aec16381c9086606fc63f80dd01e631320dfc1bf18f1072617a831502e906fe06e80eb189d055e0a781b301a1053e0dc8157029d05d623881bf064a507a0abc04f01b6029c063817481e31f743f291a70d8606ac24f86b6818f0c2c063403f83721284355803f01e200a403b8c6108e20bd4645848b0c5e033c0728c8901860f640ea8c7e81e300fc078815701b6013c0bac14d1991055e02780a7018d00fe0a7803f02ab06cc555414f81b6013c0d98ae301ba2bb2063c2c90d75020e557862f1561013e003804f27be031c67e81b9018e020c03b8c6c8107020c063810d029e32dc041831505f6122c0638471114e0b243a88523196a1d2c0b280e7094e0f647698cf6829f0bec2458471118e305c18588a705921d3c29192a7196a1bcc0a740838106031e027800727be031a069cc6109d2314a063c1b901a6031c66e8155018e321c0ab8c431a860724095415782aa122c063804f08e2001c0ba843102ae32b44168751039229220bac15506160bd424580c7009e001c0f98485058632b40abc0eb1a45055606380fb83662bea063c0c701a70a0c01f40c7886e06cc06380d301f631842388437091612943cb87df02e903ee238848b094a1e8436282f528aa0c2c16480fb1911034e5638afd09c6055455540c7886e031c069815718c210dc06380d302ae013c06d8471086e122c25287990d82307c64a8cc9062a0b14a0f8cd3093605941f992c90c7e073a0abc471091612943d086c505ea515427482c918a5034e06381b302ae1e8436280d3158d055e21b844107b62b72069c4e91575031e02780c701a6318400380db01d63322069c471086e122c25287a10d8a1e5c3798795234e0bd4a2a84a909560b240ab40c783662aac027800701b603ac571404f8372013c680804f19fa013c0698007036611c465b8ad105ea1264317830d193633fc0cc80c681a706e40278d01009e33f402791d701a601dc063ccb718da031c67540d3809e020e0d98ad0809f06e40418d450106034c0d9843708e2338457f93d709160c2ca0f80e7009e1212041c1b9010506d624484710461052e24484710369020e0698083000e06cc244847119ba2bec17a814b0392129a0a5c79510f639cc656408381a610dc2448007036611c4a1584a50f2a1e5c3d087df0d8a052c04181df063239cc07d8cae83bf2b1c3178afc829711c42448007036612943d086c50f2e1bcc3ca91a7285608f408681df063239cc9bc8c2f122e32540a58ca7044e314c1b28ca483bf2b1c1168bb103322aaa069c1b901a5073e2418419082e10520bad1bf19bd034e0698d4501a603e421b84410f2e1e8437986c503663384238800702ea51bc25580c102923b7c64540d381a606cc0e4847115f633740728c4283930f6c68b40d3891211c40868437036612943ca87970de6073c078941f28ca01dc0a580d318c1052e3f491a70caa11c417d86b7268e071c0588041029607220e7c489094a1e843628ac702ea03461318aaa818f1bac23882f5091219541648bb1254e18c42918cb50e9a031c068814b00ca4c8c0e3801681a700a423880e5019e0f6c03b80d283932284134417f9cb62c12041c1b3086e46fc0418ce7114e2c12041c007036611c45d880831ce62b2a0bac4ed28b5020e5d8808282ab516c8d9940082770ce49f0405f81ae017a098c3fb106504ae23786530616122c17893e3094e08fc3cb87a10e5a1f7c3628ecf050e5152087c4a707b21d02075c48303d213dc24e40038cb60cac0758e171b0a1cfc2b5857903be000c8db4105a75e08e207cc6331a35024607c809081e30c2c0ba40eb81b2)) (q (ReplayFast.packedGroup 6 0x122c01482ed0082010c07c8d471a020f1c6454043800e000c176848b019204340b48e731912044c63a40418916001c6838d270e76349201fc0070e5e00a600393df047a0bd42458471021a00a401f80f9136e092c253403f81fe08f417a848b08e2043432a803f021e0c2c17a8068807f343467b8ca710f605f2014c48b194a341c6788d2710f6222a00ec00f0012001c07f93df01ae11c400e80a707d204e4060946f0de2469c3f484a902ca1b8415d8091004f0f442c293f916fd0076003800301fe4f7c109823d091611c408680831d72007401f80d10fda1d3c25387d507b203e421793f918fe16140ec808a803b010c68c83db19fd003e004801d0052003c68c8d0726a601dc63a400f800e00740078041014e000c02f830b091611c402780650ca6044c0138217002246c465083af0e8a0ffc68e40659a8e004469a405f86160bd40ba404f8cf2009a020c04119d63464683935308621dec63a404180ee0102014c009001e0074001804f01ba34340018009003a003c02780dd014e0da41fe830b05ea122c2388c39005234d4329937701ea044c37f91b119421aec25481ab016608fc3a28743028216841f882a10e3d00a606e80a706160bd42458d350ca64ddc08986ff0d7600a40d5404f9d72013c07c804118ea0bd42458d0d102e1f34651816502f5010618582f509160f6c67f8c6d184e194c9bb8040809f013c6188c751a32219c3a6855f1a19013e1ed8cff18da309c22888668083044c37f874f03561f54014c23f009e1d0a007c01d000e035c18582f5091611c408693e3094e1e543cb87a1234e1bcc3ef86c5095251bc25587d500ca04f406080410162003c074823f01d6194c09591b102da071c3a185b508c60a8413a400f8006122c23884a70f2e1bcc25581490f2a469c254816506163ae401f8191014a023c04c803502de003c644401d8006001c19e80c7003a009e1858003021a032401482f5014e05d4105802700ee2dfc36e805f0956341c0a98c7480bf0f64185848b08e21b74a3784ab01820ec409c80e703561bfca19840116e1009e0138c46805301dc07c8471004e033c01483db0862341a014ccf102d231b2013c02902d230ca00ec007000648b42bb80c707b202fc19e801d014e030c0af815900be06241e8929f00f900760038003245a15dc2bc85d307b20cf40d180f9039e0fdc1fa925d00be018c073809902be15640c880270be200743269099272a4d0a063c003000e0cf42458471021a129c3ca8797018e469c37984a928de12ac0b280c102921b8476f848b08e2129c3cb86f3095651bc0208795234e12a409e93e305ea03c40728813191607cc69340f191aa09a2075c1491a4a054c76f8c8881d31e5c37984ab005203440a98c3481a31e5c37984ab0f2a469c25487df06160bd4245847101e646c4068840902d90346185847101e603da05fc30b0916000c003922d0dae1ef42bc857702920564053889f09564ef437882ab234e0a22021c0070426000c245847127c6129c07387950f2e469c37984a928de12ac0b280c1029206443708099026e034405f804281a3117422785d72909031e001922d0ba61e543cb91a70de612a425581650292106c0c886e10b91030e2e98483083610641a883f700be4972004c1b300122b1a041c2130ba6016c241922d034e073c43e859727a10026004808308e2029c07f83e902720304a3786fb0fce1bcc3a78007042606cc0618afd0d723282061c0070e5e2aec4168aab081a29ea041c00700124f7c0d98111000e00240d98083042611c425387970de64ee4a37400983662b1c0d9800901862b8c9a980d0818700240d98003007e3ae43a780c3105a2aaa061caed102e2aea045c6f10fba34bc255404f850a0a1c707400983662bf400381b300060cf408880070366013c001833d01160fa4061800902a9030e2768ae315fe2bb437192d8811711c4041808b094e1104244872508622b52045c7970de6001c255814908e251bc0608ae325b23b7c0aa404f83662bf4001800703660cf42e98483009e022c37887e915fe079453d408b87d2029c238946f095603040a48139083610641a883f700bd013e00381b300060cf427684711d721ef40aa9499009e129c041cadd07b62b42027c0070ba60bd43ca87970f421bcc36284ab066605241458285051e009c1068e3d0e8500fe39a8006804f174c0d3841a80130024576401f996e337c1e38cc8801f1e8407986c5105a2d2a001c471000e013c053803f0006003c1f493df01fe04e40dc80c107a2161466e946f0de21fa49fc8d44801f06e4003803f27be003c00f802719c2001c01f801f009e0fa407f83d10b0a003c0138003010647d43f681651cb61abc66b40278006001c01f804f014e11c418580c70d760b1c013840d1691020e966848b192e3244649876f0225009e62a862f18ad007e0078003000e00fc109804f014e0c8c3ed8027003e020c0b7808b07b2053a045c48b08e2129c0da879718ca471c6734083824e020c62e84330295020e23884a302b5007e23880c7167a18bc59d400f800e00fc9ef8007007e084c02780a70942022c04186ab003e030c93092a5081a0fa407f83d1249a003a061c0db0005007e041808b0006122c003803f08e21f6c0cc801f01ce03a417a830b27ae06ac06181ae8107022c0038003007e) (q (ReplayFast.packedGroup 6 0x3d2006c00d13b206dc02f400d80be06f4006805f147e0bc40078a69091a010453282c90a4606842d88a5f02ca17c44278a568083017c0878a670d3a043c5338a3f001a017c0208a3114be016ca5e8a570cce02662d993d480b7043c533800d001e29a451f8a5f091a0c2c0b2818903521b5c37f93c714ad01060878a670082016c52b404180be043c5338481001e29a400692d90de2469c9bc8c2f02ca039c008809913e100462e0889b09b6182c00f8010801f003402f849314be003c53288690c0a00940208a6726a6421c52b404180be1a5c12e82db0902037c08091ea801f297c51f830b001a017c4378a670d2646e400a800e801b01044f88021001a29a40888a650dd628c413b80c314ce0bd415c829726ba284c2f081490dba3af452b400d80be06f451f800d00be00840de811309021a4c41f91eb0b9a297c012810180be1a4c08087308227010402f8113001b003453341138902181a088c02100be131c0618a66821f003451f405780ae0912079d227048a1814327864b0a0e171a061c00d008328fc0de805e801b0104185800d0cc2017c9a9886f14ae29940798a6909264bbc518882d0e9e0adc2ce404188fa0c0c010810f00420c2c00686610dfe1d3c06181a9008229a40888a5e80831bfc1858661001a1d3c06181a902ca1fb419781050bd219fc0208a130be24dac518411182ca46e4518888f0081030e2468a690b3a46e451880c30081003623e830300be003453486970d36299451f8329004204443a782cb146209dc64e8a5e8223017c0068a690d2e299423e869b147e0ca40108303021f1bcc3ef86d50cca08bc72b8a04801b198402f800d0d4604160798a5726a6008451f8105140a27c401283c1057228c2082c10508ea093c3a688391425041618c848d1cae1fb437f85e90cfe4de450982a705da28c2079c0f300bd003633c8a6700be1a9c532800d14ae03ce0758a5e801b0c0c9a9938100421f743ef87e9001a4c1451840f1837a330a074ca4701b7309c1328cb681a7514411d40b187ce03a2041c0b10105032617382948187489c02b81d28127081c95640438732014498440218042034c555402181e600840498c7e802b0fcc2408659091e210c00a82af08ce158c34190868043030c51080f318c203c407980210186010c2f78c8a808719e406d4021818628840798c6100421bfc3798e9918e900860648c7f01e631840108b9f020a322c9bc816510ae019464480eb008631e2082c0f318c2030c5108c7f06160324434888f0eaa302a010c0c3144203cc1338c608007000c01040ff800647ba07dc003087103e6001843a81ef000c21f40f580063442079c003037a320a05fc0bf235503ae18c848d056e1fb437f8a45035217c443240938006320c2478c610126321c34e86971912322c0218c7908fe0fcc64f8146808711f417a88f701862884377826502e64fe428d80eb18a6392c2fb91b1162216f402140d3800606dc64140938186000c6308c830126322c3498c891442099c5cf8b3701a60374078c2651815034e0018c610616320c62980d3058e1d3c63f93e5056e31e2049c09318c203ac51040db98c2322c6438a2101b603ae132826718162e7c6828b3681d3123425940dd81ba164c71983e481bb321406e81e304763fcc282809f0409039605a8125179d0376642859303c6084c07f80b5179e08d47f98505040903662828ff281af120434e84b681a3197432f8062819f06ec067854b13e1033e06785450d2e187419d844d06421d9466940cf8a8a033c2a5819a819f1a5c06780d080cb120403240d1865641a2067c5fd280d03260018c82818f14144f740c3800606ec64140c1800606ec01040bf84a613ea059c32b0b320f94a17402d8d0a00b434140b181622a942db8aae816316e421e40a7814e077431591050c6a4632053c5b30f1e18ac8be863b220d026695b8024812301a466e408f88ae169a045c8450232048479240838fc62c0203ec003061d01de1638c5680d3099c5fe40658d3a170202fc00314c1013e32c86b28087156c261404189d2299201fca31192a3a6465140078b320cac44340038006001a01ec267151900a64128a66804f3a6461840078726001a00fc52b057d00760668bbc80230b84327400f94ae0a4c51840098c0a193a001c1b9000e004407f93df0006003c00484a1003e1aa4670801d07d21d04669401d800e084c014801d199a331c65d810516d1007e003801101fe035c0078027014e0fa409c80d919a605dc769401d891611c436384a68007007c0038003002203fc9ef800f0012122c23880290106129c67087950f2e157c72d8cd68023003c001801d007a010401f80430022334a021c077024d01060038003001e0cf4670803f807a003c004803f0de2332496c807718c100fe3b78cd2807b007400fc00f0299007600780090916007401380770052007a013c027001e000c003833d19c1007e00f8c60804f0024007848b08e200a4253803d004d00a666183db196d009e0078cd2803b000c004800f003a122c0148c1f1986338418a8027234e06a40b287cd19a500a60018009001e00742458cc3004e157c669402788e21e54253811307b632ea00ec7bd19a5003e004800f003a001c00180ff27be11c401480a707d204e4060820b28de1bc43f48026805300fc003800327be) (ReplayFast.packedGroup 6 0x16ec5bd40b9817249920cdc19b16a9071e3768788838b4acc07b41b98a2e18dc0dc41bf81fe102a0ddc63d0a2e06e607b934f033106560cb8195012d06de028805e836701440d98356836b06d40db912902ae45b20dbc15f02aa44d20dad1552236054c8a541b388fe4b4a0d7d13b02a645ea0d5c3690a6d03ee1b480fa81ef0da407b41a186d20d320ccc36906c502161c38084830b0e24042417f870a02120bec3dd010905ee21a808482eb0e040424173871a02120b7c37d010905b61bd808482d30de4042416386ea02120afc3730109056e1b8808482b30dbc042415786da02120aac36b010904c61c88084825b0e2c04240d3a75e034a00ac693002902ce00d80b281fb00ac09840438a12010a079c11b0ced03462638002819f03442d540878c4608a42ce4009800606ec001886901fa009419e80fd0006002406787c905ba21a434b8025010a069c096400980061f2416f869701e6125c302808700121b2c226845d07e6104a067c0030d2e1814067864e82a70dfc04240f380061a5c079414f89ca47ac2ce414d8bfe10a20a5c3e70fd618720a4c5290f8d051e23f800282831244001413b82323c82089c1131e2d04e6798811f1e2104de5a88153165d04be04284250aae12ba04cc09902571f141d28084824f02142aa87c4824b0ee4733411b8902000a089c12102363e2a020c3a300820212082c0111f120ed47c540e9895e0212065c349010b021465b80a3837a000a042c08501820cbc074408581820214133800c810b2f440888ad101460414086832f0c46000c195808510d233f406581130e9e049c37982b71d320492089c00b09d2044a093c00310d233f43a786f30fbe3a64092872719e10496195808519dd032e001886919fa032c3a786f30fbe049416991b10df1032e0658020824b000c4348cfd06160cbc3df8c9b189613a43bf874f056e33ba051c0a31a0104160518003020a06ec5264113813a326a065c003105a229c0654105801a4f7c5e840cb99fa157464d40a381b6099c5e880a319fe032c060832f004203a416b82328197036c08281110196326c5688265184e34145b040cba6a6028c001882d01961d3a082c0a3020a044456941058146036c1328c29020a326c6828b64820b028c0608003065e0b0c41685b10c461d344178cf281b7030400640a380060304197811101b633ac568810519e2000c06080a2822306dc001410f8c96104c3274105800633f40828c9b0bea291431187f1091e0fcc380937902ca109a082ccfd0006043c3a6810502222ec465b4111821e1bc40888a1b14724d740a487fe822303b42ac85f10c4606044274105984e000c08786f1001604440828e990d663162082c29f020a286a088ccfd0006043c3a68111176228e2088c003021e1bc4403410f891a0c648d387e926f219fc0b285f1109e188a082cc9b00161aca065ccf719e20adc67f40a381b633f440484770dd6326c32c80cb0de251bc051811d08ca040450d871b14190406066800e819733f43758c9b107234fc0658a0c81b719e40db81bb15a2036c00640ff889a52e207ac48f0fad03c638e8a1c80fb0d54a28807c8147028c2b940db801e34040868e990de2469c9bc8165065e188c8e0885700c9032e19780da80fb17441a1405f86b21c541ab405b8426001a02bc0210196350c2df8d228007000c03e800c8083010402d805700be3d62065c5b90b763492051c21f0196028a00ec0cb003903ae1aa94510a69020633991eb0102208206fc1eb0a01030e5e7864081330e7c2aa405f80b60dd47b4405b8082015c1c583731eb5015e1c7838d06ed0106270945307220dec8a34011a1c243d41db8f8c801f03d407581bb1a1a003407a8cc3001e345c0088d1b0082017c01086eb194609940c08277186227a45b540119a2e03d402f802119864aec651805b060e0b1c68393e51a3220fc428400f81ea003402f8021244e003c68d869700ad003e07a805f0042003c0088ca3098e346423e82f504ce2f740db8add26e2392c378876d0cc5017e141805f01e203d202fc02101ea06ec686805f1a2e03d4006826518622dac04c8d1b065606dc0428add1a320c2c43740999a2e0cbc07a8bb10e9a1d3c3f486f325b2341c02d81b702c62b7202fc00f0586328c008c0f50aba346c0db8add0022008426380eb039a34646618c31037609940824011830203d4247860d2592341c40181b715ba157468d92d90de2469c61780f5036e2b745b581e3186203b406f400f81ea003c010805f1a32120434e80eb1986343406181bb1a0e003404c8ca30302099c0088bdc80bf03d40de800f004203d466180ff0aba328c02f80991a0d03fe6618d1b001e008418682fd06661d3c3ef8d4d1a0e03d415b8d0c801f03ac0078cc281d706f407a409981ea13f433380991a31003e07a84c71a32003c006826704ca2f7461881b7049e2b7202fc05f1985037e0dd800c80bf017c56e8d0d01ea06ec00680c31a3203ac68d886910a1030ea5e81890dad017e0db80f480b7330c6518d1700b6008418380f510de017c07f8d1b114a010202fc30710de346407a81b715ba1bac68d80151a19016e6518cc31a2e0b1c18380f5001e016c2218d190a6616cc3d1862280b7345c00780f50082330c17a82c71f061d3c07a86eb1a36188c15b80fe808306dc56e400f8376)))) (q (q (ReplayFast.packedGroup 6 0x113422f845d092a05140608357024a064c0da41258f6a160c033816b021a0ecc010407b8006125403d84b6821b45c4894817f22d9040e0868102803f1554025801e824346248b28169231d024e8c4916502ae450a042c093010a103c0c2917e810b04c4042913c8127024c7b5401f8226007c2a6411f881247e208cd0e90086436a089c5550096155a086c17302a63d4a083c4df2201030e2c19154810f155402589ee80ff481c29c406782fa003a025c0a3021a152406180870a12141428380672282465c853804b27121c143a981071fbe0f2403f9161232607fc40090d2820f01fc8b081ff21a6149432b40678186021c00185490a12044c083811f0a8e021c08680030a0a141c33785490a1207fc08c810900ce52cc166870522ca1d4c0ed8361053e0a8c8b3905709aa062c34c80fc823304648654109a11e055c8504107823e030c04385490a0a003c1dd81090e0a1ee409083c9024a07fc0998f87020e3eba092c549010e030c28481130005042608494b302b63ee47c281331e7d048604385491fa23ee40ad94b31e5e1c140ff9247020a3ef208fc10d010e14242839143210a0a340618547000600841f5841d001a024431d840e821b152406180870a121414871910d20fa52cc38287b9021a07fc7a48085220504368588107221e0f2408f40c3810e030c87c85470a0e030c04380030a1244b48bc916f2976101431d8d2281fb0a7402b4087800612d409080030a0e141406185090a92151c04380fd014a0032072c7470041021e092869b021a039409a8699010d04d60078135019644a43a38056826b003c6648d2305ea099474c8c330de603743a782cb1949049608680e5024a003c09a80e1019a3e7c7d08f91080a1fd209ac00f22d6448406587f4824b106c0c780fc8207040c894412180061414283854701e6323a08fd0ef216241f41668fc682270454089411982ae42fa08ac11502da021488f41159ebe055c7aa41139ed6103c087c15b22b1042e25a80028213423ca599160820f156c121851f0b11041603783d481fb03f48908f4d02da4452081cf65010a45b207ec0fd1eae055c7b040fd810a056c8a240e58d2619ba061c5490173003c0be80da814f12d4095408b873e06c4020407f9ee245840ad914080230044092810480f7060409a4079813e01c6085800c80b74d040124053808212d40e7805302da05bc8bf40539ebe457409891588077156c25e40078336001c02d810a800f001c01d810300a6043403f8622800f01e40038003092201c4029807b021a188a03dc5ff074621842c8919c800f01e401d80710006014c310848f020601fc0d6889700f64ec41a281770312001c0898351053a05ac0e483410516406a03fc0a101fa025a03dc621091e06b444b834500aa05da03cc00307ce014a01dc00300a604341f3803b031a3b4c31140718006014c038807b07ce01e203dc19b0206000c0298071021a0634311849107ce05dc8f8889726660f341fc835309bd01e60c6803a80e30434215862280b301c40204007800601e41ec803b00b215440cd80b50232043408481fd000e11fc086810e80b301e41ec803b0232043402c8003022211fc0cd8007020e040c15d810e80f3014c1ec807900f6028408c810d03362dc4045807f07c9022e7e1818f1f62101c2048fbf062e3f1203dc00300a6043401d808b022501e6001811f02420f64029810d00f600ec03c808b1e363c540538b71026e3c4c0c48af502720e8c20486471e39029e0888119000d022e93f8055112d001e085819b0426001c061407b80a60284086819b00f64d0404b807f81fa188a03dc00301ca014c05083d9017100ee0cd807f0216084c12a832b04b2161401d813b0222022c09b811500f629cc05391f516b104ee79181191e8504de1518b488173043405c407b833608f4314803b00a601ec9fa80f70f021d4c09b81191e86353c7ab4137833608f47918d4f1e51045609d8f3880f7063403d818680ff01fc29783d080ff000c0868f05261604540e8403b821a01fc0e8800300a600ec0c38115803202e201dc07f0116028c0cd823d27ea04540908fbb1f9a21b43ec8fb5007606247d94099810a04c47ca40939eda05fc7aa405380a6028c085894f0335014e00180a3022204340d380e70aa2038493f87ab2466014c91c80070132030c2588093021f02fc3114093821a04440d38003014602645b880e7246603843d59239000e030c93f805300aa12d404993d30b660344010810f0cce2d22087cb4f026e032c80740c3814e29d459f8b5922222d5a053cb7f169229ec3758b7a8127000c04c84b50146043407081cd0222069c91987ab24720f241e1927f00a612442a880b50126081c00586231b7a119c1fc82db014e108406140a7852a043c73f80a716f5073608881a7021a03843d59239046902660d3810d022203843d5923924fe01540e6812b0006124411a809901ae024a0e6c04d1c81069e08681a7009a1eac05641a78006028c08681cd034e188c25a858b0aaa150435a850725c5069e00181a7039a045425a81cf9ed63db40b48f5e839b028c001810b0336043424881cd024e04ac06b80931b09073602a80b8834f028c0e6810b0336069c0e78fcb02b63f3a0e7c08502da3f220e6c0a31e5a042c0cd81a71e4e055c79441a78426069a0e4c02116e2) (ReplayFast.packedGroup 6 0x15a02dc09f012a028c06092ed00b6019a045c15902ae45fa033c035054a0162031d11f023a01760b4913c80b7025404f92ed006a065c0c780c900220204055805f02b6063405180c101a605341d5846707f2016414e850b0bca1cc4215853104050166070805a809f3ea47c7863d1f550046060800d031e02ac04f805f02b6003c0528029002208ec05b8bce802302ac01480a502f205f402780cb02d6002c070802f01de004402e8bad01461c2c5df9205058e03e2027c04f019a3e42027c14b179d01068918157228d00fe09d816902fe445200cc03f26b600fc00c802d0052013c02c8529276203cc0204059809e0444060802d0052034c21584252666063407f83f90d4e03cc02591010b86041c7d694590115013e01f802d01a603a4027842507f2179414e404f81d201062b4829c807f00b40ae818f031222bc0a6401981a600640c0861b291e10ac226845d08be118401f818f073e142406784d91ade080419c821d262100fe30d818126b64eec2a7402d878a040c1f9802901be04d4287803f06a2010441581cb0a5206040bb802d276101061f98040807f0fcc0418040805300fc01480a3018215ac046804f02c2514402580a702564a3c662819f021a332a01fc0c1007e0032025c083009611742b2404f811a058408880c101a6016406c835b01aa109c2128505018e15fc0c6811b073e02146da804e807f02340b081110182034c075811b010a00fc033805901b20d6c06a8427084a14142bf818d029214fc027c94f0e1202f201fc04f001e03ac074803f06163a643bf82670de20b2445a8b7f0042018c600404f825e141407580e9011a00fc01480a3001e03f40278394825f03ac074808d007e00a406c928f001603f4007410d8ebe108a07ec30b1d321dfc3788d4526e232b2075c08d02c200a406380d928a204ac0c780fd0219036602c8040818f141406c857b0ac64402031c57906ca034c08d80850cd2381c1ae857700520a5c13d829d00c6063c0c4839d01d50106a47818d0081020e0698113084900fe0468161005200fc22e805928a2020c0c6812b018e4402041c08d02c20164a288029029a04ac0c7808280b30fe422e808d02c200a4069910106b604bc0c680590156055403d412f87460fb419a403f807e0444069812f23e2523c1ad818d073e14343418afe825f220404681610052034ca288083031a04ac282812e81075144088803f00520534086808301d22bfa041c29d010505861e280de811b00a4069808d028e0fcc081866920724bcc0b082e5052902360f6808d0236021201fc111014600fc563404f82ce09fc26f403f8cf200a408880a3018215ac069804f0cc20bdc353808508d2160465087e50fce1b0c362800d14f61fdc06e8afb059600fa027c0c1001a0c34014811115fa003c57d877f0fee0b1c1648abb009e0082014c0db0ad600a408086d08053034c06b80a319be036c06980d7018200a41338bff0426034c06b811115fa00246a380db02e60bd437884f5001d05ce8d387e9193e2b6c61785e708ba039c12883d282b70fcc09a410d821a06bc09681752269055628284d881d7046c075812b029b044c215414b81c202de05b8234828b3324065800e827704ec890911702c644ba09dc13b228a05648b4413b82aa05d48a84003836e000a09cc1bf000504de0d98002826b4d3400141338296000a07fc0ff0005017e02f800280fb01f40014129a7b2000a058c0b10005005600a800281af035c001406580ca000a093c8970005049644a8002824320fc001411d881e000a054c0a90005040e18f800281eb1b6400140e98e22000a06fd4ad0005034e247800281771a4c00140b58d42000a047c69d0005021625b8002810312c4001407b8dfa000a03cc3a101d1018630e800280a7014c001404b8aaa012c2a640598a1a050a026c23b0a1a3fca01bc00b003f0f9c001400b8302000c00c9317003e06f400584b101822d9c3da803700b2047438d804d0b06015e02b812080b304a403893410c710136191811d0e36084c04040378006006425880c116ce060422981bd092a009408e803727a647ac39885a5011d00de0c0800300324c5c00f87b5037a030401280d316ce02140c7935d00ae06040018019262e007c3da80d301822d9c042818f26ba160c0904019830201649d68019000612540c0804d0c1a1f3c0a687b5006e1f44030401980b2006400d86be80c3193473f823a806f06040018059009a09cc30680f50f9e18a401b87b501820a7c03c819102560574323858100c201ec0818011014e40a40b54079800601640de80c100f1029e033800c80f7160400687b300ce03ba030c061005e1eca026c0590302000c22987b5037a0304053809f009a01ec05a86a700e208ec44981ed04fd02d60c086190fa648440fa40a78302007c02c818104e604aa02cc181014e4ef43068dc31da6021c02c40a7800617ac07f80b504ee02ec6fa935d2946063c053864728f902ee0c0801f09ba010205ac0030bd603fc3da80c1024a1a7405a80ad06ae049a05ac181000617ac09283fb006a0fe40de80c1026a02d405d8133046e037c28a413583023b4a099c02507ca4ada092c5eb089a1ed422f845d092a051400183fb07f206f40608181024a200c3068191015a4c7c9fd864d1cfe0a9401241258302007c3da85830bd6)) (q (ReplayFast.packedGroup 6 0x18a486780f7051e102408b4037827a01b401b8d570ec61d9c90280f701f60b1c43c8151089100d631e851701ee1e043ba92470f5e0664036903f09e214e2017cffb1fd23ff403681bb02d1005e000818d000a523c1fc844d0396063c051800b10061f4c1cb802902724d745f186770d4d000600d818d01820044002948f07f2118422f842b0be2072c021886300a2063c08880750ac23cdc15a80ad26de00d414f8619262e08640578af7053a00e400b863d0a2e03dc3c092470332000403680410b5a40cc279802e80833f9c94d8fee802f005c8138ff70c760a3455688411919005e00b9031214601b409e863b0389005e145801720ce00ee31d840918f500e601c905d203a427400bc06d027a005a01cc0391fea408c14692d08073145c01b902f20c6011c94d403780da011200dc013000a063400881cb0086063c00d80372156400c82290e721f6158409e806d0a2e0a7c01d4037831a004400288630036025c05780130396010c1a3818f006e04648569005208e158409e806d20f20a7c00bd3230382011c00b4037831a004400288630036025c009948f07f2118422f842b0396063c01b90a91ffe158479b82b520ea4c5c10c8af7053a43b431b8409052231ea01bc18d0022001400d83970026072c0c78517006e158414f8317028613bc01c90f72092401c6ab806d267d00e628b81b900da00bc7f54037a06e01b40dc8317215d006e0098005031a00440e580430016158485590a902d242b2009c18d000a072c0218013003600dc01c815f02d204948844039806e006c292806f0026063400281cb031e06643b3920501f600e4292806f03321da43d7814309de06aa01cc043200a102418b9104806f006c292806f00260634002803303321d9c3b592050dda03dc31d863d083e072c021831720cd00ce002818f0005006e002818f0006006c0098005031a072c021818f072e00a4019905320aa18f428c84f100fe03da019c1cb008601ac1518033202604f40e2863b062e456a019c63d2656071c07b401b8026063400281cb00a20d1c0c78fff2086046428c801b072e00a487584f1005e0c5c876402f881218dc03f80fa803746bc83a80e321d9004e0608011000a06340c7801321ce0144069801b015a01cc02191af20a240448a892b122a9006e42d905121024042009c00500a200440c6818f00de14940e58043002641740178397033200a43b4801b20bd00be82e90450396028c00591af02c6083c14e90590682042c32840138a4a01bc009836705461dac37681e0802700140c681cb0086149403790fb00260e5c0cc80290ed243f400dc7af09e206aa009c04321f6058c878810b22050016008818d00720104009810b00360014019803702b24194151802f21f500de0c680390036001401b82a320a100de01c90e68067001400d80130216010401c818d031e218c04b80af0066414415190e68067070c037852503321d8c01982a320c900ce8019045009204f422440058026042c00280392195006e009810b000a00e48658013021600e40c690650082063c0ad801b0016003c0658ca4805f00cc215401b80d6070c0098041007206340c7839b10c6025c057801b2006404480e852503324ba4995401b80921e1a009c18d1b8600a4002803900220634060803700f6002c00d80a7179e00bc0094037831a00dc2f68138806f149c008818d00961364050948f08563b4c2698139089a117c34280890b35004e3458b42800b00440c680051fba3b4c008818d006e1582002c18f031a00442b081830016025c057829f008200e4002902120c2454c0368056800b06340088561031e060c0058097032a0a7c03a80410072056c05180c10856523c98b85f11e6e14c415a82b30c260fbc22f8013000a439c801806d0a3a011609e803ba5720662009c21900e24ecc02281c90b06418a002c219015e01d4002806d00e24ecc02281c90185001614f8057202214740cc87630ece47a438792a302e2004c002813f1fea140c9b481a108e601648118411232a1de428585a30076407a02ccff50b660a3414e81d7043e03840788f7c80af012409e81710dd24a8c2248767098a07040cc9088808300e4008818d031e437c826900d027a015c02c85610016445c020806d226605c428e92a30ece0662020c05900223f740204059831a004401c90df00ae063c806904d027a42dc035817125461d9c082911680af413414f82a30ac242da020c6c9023a00e601c807b031a00e4a47844d0856004405180d3073600a4042864526a2010445c80f30d4d010601c839b031a10aca47844d01a60214322845d07f24a148804039831a10ac00880330072042c01fc041025a00fa020c04102be054c88c4039831a523c22680d3010a008e031808b02fe457200dc01b004602b2008c095013e02ac0088059006a015c08580390c9e182400580c100b6019407093411df9016e05580c10022027c08580570072193c2f88009031e017c0ad8111014600340078063028a032c5718d270dde349202cc18d10c500e60c680570022042c055809f031e017c2158643053a07fc314809300720164807904f023a42e4204828f05610166084828d0041015e055818d029a015c02d80110216027c04a818d01460304a4788630b5e016401a4057831e02ac04f805f02b6016c2c180110216) (q (ReplayFast.packedGroup 6 0xc95340098002028c56380090b0a0bd4008874f0de60032008c007000213a401b8aba80130024002867d0fda1bcc02f400d80b6003a004c30d000b000457f4003800e000416482c7000601d455d80c50041000e000811114f50006000800301460014004830b00aa001c004800d0176008c038805700f600ac908800f17fe20440898031058e18e4022400d8bde008a004c00d017200f402480bb0026016403e8f9e800b001401e807b0091001602a86a700b20052001c001003e000c07480a3006a00ec0124003800e01cc051801f00060064185800500da0b24010400580ae2f72001c00f19be01f401840018146001c0018009003e000466f8029001e018c37d87e72702332400280728013015400380030002068c051800902f601cc007800b0022332402e802d00b217ba008c00f19be332464a8c1f00c60c4402886f1234e13340d2400980aa028c05c80030002068c007847b0086337c03186f10dee469c36f87710012307c028831500de00e40d2844700e605941de814d068e061400880691fb100260328cde8007028c0048001002a003c021810b00060104085801d002e1d8400d401782163ea2001c00700aa042c32c817b006a33241f980830006013a00ac0550236005c00980f3006a012c0028d73005d002600080350236018405a801f01d200ec67040018012000400a8078801301cc00080090bde004c6c240098002009c003830b00ce11f419480212576001c0078c15058e01b2002c0550059000602a832f008e1a9c03591a700024de4617816501ce04cc002400180aa014c19780470d4e0024039801f01fe04cc000887f024e035401f804c80130154003832f1a4e01ac8d386a7061602e4002817b02ca45bc0d4818d088a01cc00491030bf6002c66a807680a7015419780470d4e03d403983f30002020c029406b8de2017e035800e808f001c32c8047058e0b24007806b0de2008403f805f013a32c203fc76f0069011e185806d001d006602a80010032011a02ac629000d004604c81851f49000e1f981471056523c008805500050136030801f009a4fca003c111000d01f6007819d1785005608d80bb00c2005201bc03701b501c6060807080f7040406d407981821e92018c03101b501d63fb80da80e703042ce406f9c46036a036c77f01b501ae74c80da80d303049194063a4b2036a02dc4f501b501660608b6680af099c06d405181da036a021c0cd01b500f606080e08073048c06d402784ca036a004c01f0035001e06080db00c60cbc02b80070216007c002818d0312188c2a880390086006a003c0c1065e00240a080d7007a009c02d800f16fe036c19780071a7e0b02013c03d00ce003c028805f01b6003c246826500b2235401380310dde1bec2b6856f0a361f9c261859f2361019e41280da80b7050406d80d7007a003c028821301ba1b3c02d4065801e036c018856b1b09016e06d8d4710b232ba028c0db007a099c06d8c0117de116c74c403d94f6134406d800f04ca2a7474c86f30e9e1bdc3b88a7b007a03340be806515c6014406583bf00b5019675c8129004203744168aba80b30c3434087ed277e395c010405781b6018c57d80571a8a09946218059001e03f46828b7a80b301a406d40578182018c197805900ae350a02cc0db00c60cbc00780310ad60162031c0a301823374007806319c20026004862280c7036c56386790632123402e811b01a2023c0108061100e1c640024051811e046c030807d00a1017606d8cdf19c20174563405f9092036a02ec5a901b600c492c893319c22b1c2b6856f0de21bec24683190fd21f9c340867f099e46c202dc0db1d321bec3f386f30e9e29ec57e80dd23622aec2d9882d01c9016606d88851b0a024202bc121085901460308005031a006a00cc0a3003100ae01580b2803b046c8f5400d8182007400640499f5200140c68f1f02da3e6a01bca7b007a32143fb4015817600540048037000202a403c4047803e0e8a022ccaf0ae22eca021d2191ae61942020c18d000900960608025001900fe02a809a80770c64058402985ea00ea002c0c1008200fc00280288083030401f8041031e03fc09b4041807e0d2c0408001029d00fe01f80411ed645fc0b79158808300fc0e7813102da457201fc01b018200a40e592188053028c31140259802099c670402381820092008c011021600a4085802280770c0c66f4039828e02fa01bc113010e36ca014c02922b100d605180338182188a014c08b005100be000812a8053017489c401b822a44e40878f6a802f05040424013821600a406084e4802300fc09d400381a605dc2108197212d00060c7818d002200140e5842b291e218c22f846107f2004c00d80010066025c00190892176216c80885611e6e0ad4023829f262e086494d8af722a9000e0088005031a072c0198863012e000400d8013291e0fe4230845f008610ac0c780030ac23cdc15a829f262e086457b829d002e422c7f8908d0c7a047a00bc0172026456c145803a802f18f42d69015051a2ce2001d0bd1ff241bc31e923f241203da000c005031e000c0c7818d000a00440e580430026006c000802f002e523c1fc88630856028c1cb8097005204e40578035219240ec86384f100da145c0cc87690f5e06aa01ac035218640f401b84b9098214748669285251a) (ReplayFast.packedGroup 2 0x88800101462b1c05180330002001c00188b9001e2aec0218307058e2042001c0010146001c0048003003e00142fa803300162aea001c0070002028c00480050bea00cc2f88003260e2aca001c05501460004019802d15c600141868003000e028c0028009006617d42f8800100864c1c55a400388ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34705 : (runProg 6 (evenMask 217) (s34705,get4 s34705 0) p34705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h82 h92 h94 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R Z7240 u92 92),(R u1 Z3 1)⟩,⟨(R (R (R Z1036 u82 82) u88 88) u92 92),(R Z4804 u102 102),(R (R (R Z1036 u82 82) u88 88) u92 92),(R (R (R Z1036 u82 82) u88 88) u92 92)⟩,⟨Z2140,(R (R Z5505 u56 56) u120 120),Z2140,Z2140⟩,⟨Z3029,(R Z6252 u92 92),Z3029,Z3029⟩⟩,⟨⟨Z154,(R (R Z4280 u20 20) u102 102),(R Z7523 u82 82),Z154⟩,⟨Z1304,(R Z5207 u20 20),Z1304,Z1304⟩,⟨(R u109 Z2358 109),(R Z5642 u43 43),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),(R (R Z6532 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4463,(R (R Z7716 u92 92) u108 108),(R u103 Z341 103)⟩,⟨(R u29 Z1509 29),Z5310,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R (R Z5785 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,Z6678,Z3465,Z3465⟩⟩,⟨⟨(R u76 Z548 76),Z4663,(R Z7825 u108 108),(R u76 Z548 76)⟩,⟨Z1830,(R Z5416 u20 20),Z1830,Z1830⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6027 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3725,(R (R Z6952 u82 82) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4035 u56 56) u120 120),(R Z7274 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1096 24),(R (R Z4834 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2231,Z5541,Z2231,Z2231⟩,⟨Z3048,(R Z6364 u82 82),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z182 76),Z4342,(R (R (R Z7551 u64 64) u82 82) u108 108),(R u76 Z182 76)⟩,⟨Z1363,Z5235,Z1363,Z1363⟩,⟨Z2435,(R Z5675 u102 102),Z2435,Z2435⟩,⟨Z3306,(R Z6566 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u24 Z372 24),Z4508,(R Z7741 u108 108),(R u24 Z372 24)⟩,⟨(R u93 Z1583 93),(R Z5330 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3524,Z6732,Z3524,Z3524⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4696 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5440,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2901 49),Z6078,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3764,Z7013,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4206,(R Z7331 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),(R Z4859 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2297 45),Z5578,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3079,(R Z6394 u82 82),Z3079,Z3079⟩⟩,⟨⟨Z247,Z4373,(R Z7605 u108 108),Z247⟩,⟨(R Z1411 u92 92),(R Z5259 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z5719 u43 43) u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,(R (R Z6598 u64 64) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z421 1),Z4549,(R Z7762 u64 64),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5353 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3586,(R Z6809 u99 99),Z3586,Z3586⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4727,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1950,(R Z5458 u43 43),Z1950,Z1950⟩,⟨Z2968,Z6138,Z2968,Z2968⟩,⟨Z3833,(R Z7120 u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R Z7379 u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1203 24),(R (R Z4894 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2324 109),(R (R Z5604 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6444,Z3158,Z3158⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4414,(R Z7692 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1492 93),(R Z5292 u43 43),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R (R Z5749 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3412,(R Z6644 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4600 u43 43) u102 102),(R (R Z7790 u64 64) u99 99),(R u76 Z501 76)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R (R Z5378 u20 20) u56 56) u120 120),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u113 Z2708 113),(R Z5994 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,(R Z6856 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z960 u20 20),(R Z4784 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2048,(R Z5480 u102 102),Z2048,Z2048⟩,⟨Z2991,(R Z6200 u99 99),Z2991,Z2991⟩,⟨Z3875,Z7168,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R (R Z7247 u64 64) u92 92),(R u1 Z8 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4811,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2152,(R Z5515 u43 43),Z2152,Z2152⟩,⟨Z3033,(R Z6260 u99 99),Z3033,Z3033⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4302 u20 20),(R (R (R Z7532 u82 82) u99 99) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1316,Z5215,Z1316,Z1316⟩,⟨(R u45 Z2385 45),(R (R Z5648 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,Z6538,Z3258,Z3258⟩⟩,⟨⟨(R u103 Z346 103),Z4475,(R (R Z7722 u64 64) u92 92),(R u103 Z346 103)⟩,⟨(R u29 Z1555 29),(R Z5314 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z5799 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,Z6694,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4676 u43 43),(R (R Z7831 u64 64) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1834,(R Z5422 u102 102),Z1834,Z1834⟩,⟨(R (R Z2810 u39 39) u56 56),Z6035,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3732,(R Z6982 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4041,Z7285,(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),Z4839,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2238 u108 108),Z5549,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,(R (R Z6374 u82 82) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z186,Z4351,(R (R Z7579 u92 92) u99 99),Z186⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5698 u56 56) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3314 u120 120),(R (R Z6574 u99 99) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z383,Z4516,Z7745,Z383⟩,⟨(R u93 Z1593 93),(R Z5338 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z5850,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3550,(R Z6739 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4709 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5444,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),Z6086,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3793,(R (R Z7021 u64 64) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4219 u102 102),(R Z7350 u92 92),(R u1 Z44 1)⟩,⟨Z1160,Z4865,Z1160,Z1160⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5585,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3099 u108 108),(R Z6408 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4386 u102 102),(R Z7613 u108 108),(R u14 Z258 14)⟩,⟨Z1426,Z5265,Z1426,Z1426⟩,⟨(R u49 Z2500 49),(R (R Z5734 u56 56) u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3351,(R Z6604 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z459,(R Z4567 u43 43),(R Z7771 u99 99),Z459⟩,⟨Z1723,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1723,Z1723⟩,⟨Z2670,Z5954,Z2670,Z2670⟩,⟨Z3596,(R (R Z6838 u64 64) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4768 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2013 103),Z5463,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2976,Z6150,Z2976,Z2976⟩,⟨Z3847,(R Z7128 u99 99),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,Z7390,(R u1 Z101 1)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z4900 u56 56) u120 120),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2329,Z5610,Z2329,Z2329⟩,⟨Z3195,(R Z6496 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z302,Z4430,(R (R Z7699 u92 92) u99 99),Z302⟩,⟨(R u93 Z1496 93),Z5297,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R Z5754 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3424,(R (R Z6652 u64 64) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z529,(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z7797 u108 108),Z529⟩,⟨Z1818,(R (R Z5385 u20 20) u102 102),Z1818,Z1818⟩,⟨Z2731,Z6000,Z2731,Z2731⟩,⟨Z3649,(R Z6863 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z970,(R Z4789 u20 20),Z970,Z970⟩,⟨(R u103 Z2063 103),Z5492,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2995,Z6212,Z2995,Z2995⟩,⟨Z3880,Z7175,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4022,(R (R Z7258 u99 99) u108 108),(R u1 Z14 1)⟩,⟨Z1065,(R Z4820 u43 43),Z1065,Z1065⟩,⟨Z2159,(R Z5526 u43 43),Z2159,Z2159⟩,⟨Z3038,Z6284,Z3038,Z3038⟩⟩,⟨⟨Z173,(R Z4311 u20 20),(R (R Z7539 u82 82) u108 108),Z173⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5654 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3291,Z6546,Z3291,Z3291⟩⟩,⟨⟨(R u24 Z356 24),Z4487,(R Z7730 u92 92),(R u24 Z356 24)⟩,⟨(R u29 Z1565 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2575,Z2575⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4683 u43 43),Z7844,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1838,Z5430,Z1838,Z1838⟩,⟨(R u103 Z2829 103),Z6050,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3741,Z6993,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R Z7314 u82 82),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z4845 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2253,(R (R (R Z5555 u56 56) u102 102) u120 120),Z2253,Z2253⟩,⟨Z3060,(R Z6380 u82 82),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4356 u56 56) u120 120),(R (R Z7587 u64 64) u92 92),(R u1 Z195 1)⟩,⟨Z1386,Z5246,Z1386,Z1386⟩,⟨(R u80 Z2476 80),(R (R Z5704 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3318,(R Z6582 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z390 80),(R Z4531 u43 43),(R Z7749 u108 108),(R u80 Z390 80)⟩,⟨(R u24 Z1617 24),(R Z5342 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2616 113),(R Z5856 u43 43),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,Z6756,Z3561,Z3561⟩⟩,⟨⟨Z776,(R (R Z4714 u56 56) u120 120),Z776,Z776⟩,⟨Z1928,Z5449,Z1928,Z1928⟩,⟨Z2942,(R Z6100 u64 64),Z2942,Z2942⟩,⟨Z3800,(R Z7042 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4231 u43 43),(R (R Z7363 u99 99) u108 108),(R u65 Z65 65)⟩,⟨Z1192,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1192,Z1192⟩,⟨(R u109 Z2316 109),Z5593,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6424 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4399 u43 43),Z7625,(R u14 Z265 14)⟩,⟨(R u29 Z1468 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R Z5738 u43 43),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z6614,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z477 14),Z4579,(R (R Z7776 u99 99) u108 108),(R u14 Z477 14)⟩,⟨Z1753,(R Z5366 u20 20),Z1753,Z1753⟩,⟨(R Z2677 u120 120),(R Z5974 u82 82),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3618,Z6842,Z3618,Z3618⟩⟩,⟨⟨(R Z905 u20 20),Z4773,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5469 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2983,Z6172,Z2983,Z2983⟩,⟨Z3856,(R (R Z7144 u64 64) u99 99),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4257 u20 20),(R Z7493 u82 82),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z5193 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5615,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3206 u94 94),(R Z6512 u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z317,(R Z4447 u43 43),(R (R Z7705 u92 92) u108 108),Z317⟩,⟨(R u29 Z1501 29),(R Z5302 u43 43),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,Z6660,Z3451,Z3451⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),(R Z4618 u102 102),Z7805,(R (R Z536 u12 12) u43 43)⟩,⟨Z1822,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1822,Z1822⟩,⟨Z2754,Z6008,Z2754,Z2754⟩,⟨Z3675,(R Z6877 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z980,(R (R (R Z4795 u20 20) u56 56) u120 120),Z980,Z980⟩,⟨(R Z2107 u43 43),(R Z5497 u43 43),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2999,Z6224,Z2999,Z2999⟩,⟨Z3885,(R (R Z7206 u82 82) u99 99),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R Z7265 u108 108),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4827,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2185 u108 108),(R Z5533 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z6352 u82 82),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z178 76),Z4321,(R Z7544 u82 82),(R u76 Z178 76)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5229 u43 43),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2421 109),Z5662,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3297,Z6554,Z3297,Z3297⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4498 u56 56) u120 120),(R Z7735 u99 99),(R u24 Z363 24)⟩,⟨(R u29 Z1569 29),(R Z5324 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,Z6723,Z3505,Z3505⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4691 u43 43),(R Z7848 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1860,Z5436,Z1860,Z1860⟩,⟨(R u103 Z2833 103),(R Z6066 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3760,(R (R Z7002 u99 99) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R Z7323 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z1146 u82 82) u94 94),Z4849,(R (R Z1146 u82 82) u94 94),(R (R Z1146 u82 82) u94 94)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R (R Z5573 u43 43) u56 56) u120 120),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3067,(R Z6388 u82 82),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z227 65),Z4364,(R Z7596 u64 64),(R u65 Z227 65)⟩,⟨(R Z1407 u92 92),Z5253,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2490 49),Z5714,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R Z6590 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4540 u56 56) u120 120),(R (R Z7753 u64 64) u108 108),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2652 u20 20),(R (R Z5863 u56 56) u120 120),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3575,Z6771,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4718 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1940,Z5453,Z1940,Z1940⟩,⟨Z2959,Z6118,Z2959,Z2959⟩,⟨Z3818,(R (R Z7094 u64 64) u82 82),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4239 u56 56) u120 120),(R Z7370 u108 108),(R Z87 u82 82)⟩,⟨(R Z1197 u88 88),Z4886,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2320 109),Z5598,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6432,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z285,(R (R Z4407 u56 56) u120 120),(R Z7631 u64 64),Z285⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5279 u43 43) u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2510 113),(R Z5742 u43 43),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,(R Z6632 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z489 76),Z4588,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u76 Z489 76)⟩,⟨(R Z1761 u102 102),(R Z5372 u20 20),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2681,(R Z5988 u92 92),Z2681,Z2681⟩,⟨Z3633,(R (R Z6849 u99 99) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R Z4780 u56 56) u120 120),Z936,Z936⟩,⟨Z2030,(R (R Z5475 u43 43) u102 102),Z2030,Z2030⟩,⟨Z2987,(R Z6192 u92 92),Z2987,Z2987⟩,⟨Z3866,(R Z7152 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4269 u20 20),(R (R Z7516 u82 82) u92 92),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5203 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2337 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z6522 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z332,(R (R Z4454 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),Z332⟩,⟨(R u29 Z1505 29),Z5306,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R Z5776 u43 43),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,Z6668,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z544 76),(R Z4652 u43 43),(R Z7816 u64 64),(R u76 Z544 76)⟩,⟨Z1826,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1826,Z1826⟩,⟨Z2778,Z6018,Z2778,Z2778⟩,⟨Z3707,(R Z6900 u64 64),Z3707,Z3707⟩⟩,⟨⟨Z985,Z4800,Z985,Z985⟩,⟨(R u109 Z2121 109),Z5501,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u43 43),(R Z6238 u82 82),(R Z3020 u43 43),(R Z3020 u43 43)⟩,⟨Z3984,(R Z7218 u99 99),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R (R Z7241 u92 92) u108 108),(R u1 Z4 1)⟩,⟨(R (R (R Z1037 u82 82) u88 88) u92 92),Z4806,(R (R (R Z1037 u82 82) u88 88) u92 92),(R (R (R Z1037 u82 82) u88 88) u92 92)⟩,⟨Z2146,Z5506,Z2146,Z2146⟩,⟨Z3030,Z6255,Z3030,Z3030⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z4296 u20 20),(R (R Z7524 u82 82) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨(R u109 Z2361 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R Z6534 u99 99),Z3237,Z3237⟩⟩,⟨⟨(R u103 Z342 103),Z4466,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u103 Z342 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5311,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2532 49),Z5786,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,Z6680,Z3467,Z3467⟩⟩,⟨⟨Z554,Z4668,(R (R Z7826 u64 64) u108 108),Z554⟩,⟨Z1831,(R Z5417 u20 20),Z1831,Z1831⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6028 u64 64),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3726,(R Z6957 u82 82),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4036 u56 56) u120 120),(R Z7275 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),Z4835,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2234,Z5544,Z2234,Z2234⟩,⟨Z3049,(R (R Z6366 u82 82) u99 99),Z3049,Z3049⟩⟩,⟨⟨Z183,(R Z4345 u43 43),(R Z7554 u82 82),Z183⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨(R Z2456 u64 64),(R (R (R Z5676 u56 56) u102 102) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3309,(R Z6568 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R Z375 u16 16),Z4510,Z7742,(R Z375 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5331 u20 20) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,Z6735,Z3545,Z3545⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨(R (R Z1869 u99 99) u108 108),Z5441,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2916,Z6080,Z2916,Z2916⟩,⟨Z3765,(R Z7015 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4207,(R (R Z7344 u92 92) u99 99),(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),Z4861,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2299 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3080,(R Z6396 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u14 Z249 14),Z4374,Z7606,(R u14 Z249 14)⟩,⟨Z1414,Z5261,Z1414,Z1414⟩,⟨(R u49 Z2497 49),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R (R Z6599 u64 64) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z440 65),Z4551,(R Z7767 u64 64),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5354 u20 20) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R (R Z5869 u56 56) u120 120),Z2664,Z2664⟩,⟨Z3589,Z6810,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2007 103),(R (R Z5460 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2970,(R Z6142 u108 108),Z2970,Z2970⟩,⟨Z3842,(R (R Z7121 u92 92) u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4247,(R Z7380 u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z1204 24),Z4896,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2325 109),Z5605,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z6446 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4418,(R (R Z7696 u64 64) u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1493 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z5750,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R Z6648 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z510 u78 78),(R Z4602 u102 102),(R (R Z7793 u64 64) u99 99),(R Z510 u78 78)⟩,⟨(R Z1788 u39 39),(R Z5379 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R Z5995 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3644,Z6857,Z3644,Z3644⟩⟩,⟨⟨Z967,(R Z4785 u20 20),Z967,Z967⟩,⟨(R (R Z2053 u39 39) u56 56),Z5489,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2992,(R Z6206 u108 108),Z2992,Z2992⟩,⟨Z3876,(R Z7169 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4007,Z7249,(R u1 Z9 1)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u92 92),Z4812,(R (R (R Z1041 u82 82) u88 88) u92 92),(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨Z2156,(R (R Z5517 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3034,(R Z6268 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4306 u20 20),(R (R Z7533 u82 82) u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R u45 Z2386 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,Z6540,Z3260,Z3260⟩⟩,⟨⟨Z347,Z4476,(R Z7725 u92 92),Z347⟩,⟨(R u29 Z1556 29),(R Z5315 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z5802 u43 43) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3493,(R Z6708 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4677 u43 43) u56 56) u120 120),Z7835,(R u76 Z593 76)⟩,⟨Z1835,(R Z5425 u43 43),Z1835,Z1835⟩,⟨(R Z2813 u39 39),Z6038,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3733,(R Z6984 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4042,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z1108 24),(R Z4840 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5550,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3054,(R (R Z6375 u82 82) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z187 76),Z4352,(R (R Z7581 u92 92) u108 108),(R u76 Z187 76)⟩,⟨Z1380,(R (R Z5243 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R Z2461 u16 16) u64 64),Z5700,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3315 u120 120),(R (R Z6576 u99 99) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4517 u102 102),Z7746,(R u80 Z384 80)⟩,⟨(R u93 Z1594 93),(R Z5339 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),Z5852,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3553,Z6740,Z3553,Z3553⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4710 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5445 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),Z6090,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3794,(R Z7026 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4220 u102 102),(R (R Z7352 u64 64) u92 92),(R u1 Z45 1)⟩,⟨Z1164,Z4866,Z1164,Z1164⟩,⟨(R u109 Z2313 109),Z5588,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6410,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4387 u102 102),(R (R Z7617 u64 64) u108 108),(R u14 Z261 14)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5266,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u49 Z2502 49),Z5735,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3352,Z6606,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z465 14),(R Z4568 u43 43),(R Z7773 u99 99),(R u14 Z465 14)⟩,⟨Z1735,(R Z5361 u20 20),Z1735,Z1735⟩,⟨Z2674,Z5958,Z2674,Z2674⟩,⟨Z3613,(R Z6839 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2019 103),(R Z5464 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2978,Z6154,Z2978,Z2978⟩,⟨Z3852,(R Z7130 u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4254 u20 20),(R Z7391 u64 64),(R u1 Z102 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4901,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u45 Z2330 45),(R Z5611 u43 43),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,(R (R Z6498 u92 92) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z305,Z4431,(R (R Z7700 u92 92) u99 99),Z305⟩,⟨(R u93 Z1497 93),(R Z5298 u43 43),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3425,Z6654,Z3425,Z3425⟩⟩,⟨⟨(R Z533 u12 12),(R Z4612 u102 102),(R Z7798 u108 108),(R Z533 u12 12)⟩,⟨Z1819,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1819,Z1819⟩,⟨Z2734,(R Z6002 u108 108),Z2734,Z2734⟩,⟨Z3651,(R (R Z6868 u64 64) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z971,(R (R Z4790 u20 20) u102 102),Z971,Z971⟩,⟨(R u103 Z2065 103),Z5493,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2996,Z6214,Z2996,Z2996⟩,⟨Z3881,(R Z7177 u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R Z7259 u99 99),(R u1 Z15 1)⟩,⟨(R u93 Z1070 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2182,Z5527,Z2182,Z2182⟩,⟨Z3041,Z6288,Z3041,Z3041⟩⟩,⟨⟨Z174,Z4314,(R Z7540 u82 82),Z174⟩,⟨Z1330,Z5221,Z1330,Z1330⟩,⟨(R u109 Z2411 109),(R Z5657 u43 43),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,Z6548,Z3293,Z3293⟩⟩,⟨⟨Z357,(R Z4491 u43 43),(R (R Z7731 u64 64) u92 92),Z357⟩,⟨(R u29 Z1566 29),(R Z5320 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R Z5808 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4684 u43 43),(R Z7845 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1842,Z5432,Z1842,Z1842⟩,⟨(R u103 Z2830 103),(R Z6058 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3756,(R Z6994 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4047,(R Z7317 u82 82),(R u65 Z32 65)⟩,⟨(R (R (R Z1142 u82 82) u88 88) u94 94),Z4846,(R (R (R Z1142 u82 82) u88 88) u94 94),(R (R (R Z1142 u82 82) u88 88) u94 94)⟩,⟨Z2254,(R (R Z5568 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3061,(R Z6382 u82 82),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z207 1),Z4357,(R Z7588 u99 99),(R u1 Z207 1)⟩,⟨Z1401,Z5247,Z1401,Z1401⟩,⟨(R u80 Z2477 80),(R Z5708 u102 102),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3319,(R Z6584 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z392,(R (R Z4537 u56 56) u120 120),(R Z7750 u108 108),Z392⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5343 u20 20) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2628,(R (R (R Z5857 u43 43) u56 56) u120 120),Z2628,Z2628⟩,⟨Z3566,(R Z6763 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4715 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1934,(R (R Z5450 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2946,Z6102,Z2946,Z2946⟩,⟨Z3810,Z7045,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u43 43),(R Z7364 u99 99),(R u65 Z66 65)⟩,⟨Z1193,(R Z4873 u102 102),Z1193,Z1193⟩,⟨(R u109 Z2317 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6426,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z4402,(R Z7626 u64 64),(R u14 Z267 14)⟩,⟨(R u29 Z1469 29),Z5275,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z5739 u43 43) u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z6618,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z478 14),Z4580,(R (R Z7778 u99 99) u108 108),(R u14 Z478 14)⟩,⟨Z1754,(R Z5368 u20 20),Z1754,Z1754⟩,⟨Z2678,(R Z5976 u82 82),Z2678,Z2678⟩,⟨Z3619,Z6845,Z3619,Z3619⟩⟩,⟨⟨(R Z906 u20 20),Z4774,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2027 103),Z5470,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2984,(R Z6178 u82 82),Z2984,Z2984⟩,⟨Z3857,(R Z7145 u108 108),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4258 u20 20),(R (R Z7500 u64 64) u82 82),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),(R Z5196 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2334 45),Z5616,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3207 u94 94),(R Z6514 u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z323 u39 39),Z4450,(R Z7706 u92 92),(R Z323 u39 39)⟩,⟨(R u29 Z1502 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z5772,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6662,Z3452,Z3452⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),(R Z4619 u102 102),Z7809,(R (R Z537 u12 12) u43 43)⟩,⟨Z1823,(R Z5402 u20 20),Z1823,Z1823⟩,⟨(R Z2757 u56 56),Z6010,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3689,(R Z6882 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z981,(R Z4796 u20 20),Z981,Z981⟩,⟨(R u109 Z2110 109),(R Z5498 u43 43),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3000,Z6228,Z3000,Z3000⟩,⟨Z3886,(R Z7207 u82 82),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,Z7269,(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4828,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2186 u108 108),Z5535,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3045,(R (R Z6358 u82 82) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z179,Z4322,(R (R Z7545 u64 64) u82 82),Z179⟩,⟨(R (R Z1358 u82 82) u94 94),Z5230,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5668 u56 56) u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3300,Z6558,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4499 u56 56) u120 120),(R Z7738 u99 99),(R u24 Z365 24)⟩,⟨(R u93 Z1580 93),(R Z5325 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,(R Z6724 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4693 u56 56) u120 120),Z7849,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1863,(R Z5437 u43 43),Z1863,Z1863⟩,⟨(R Z2835 u120 120),Z6070,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3761,(R (R Z7008 u64 64) u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R Z7325 u108 108),(R u1 Z37 1)⟩,⟨(R (R (R Z1147 u82 82) u88 88) u94 94),(R Z4850 u102 102),(R (R (R Z1147 u82 82) u88 88) u94 94),(R (R (R Z1147 u82 82) u88 88) u94 94)⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z5574 u43 43),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3068,(R Z6390 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),Z4366,(R (R Z7598 u99 99) u108 108),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2491 49),Z5715,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,(R Z6592 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z406,Z4543,Z7756,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5350 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2653 u20 20) u56 56),(R (R Z5864 u56 56) u120 120),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3581,(R Z6778 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4719 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1943,Z5454,Z1943,Z1943⟩,⟨Z2962,(R Z6126 u92 92),Z2962,Z2962⟩,⟨Z3821,Z7099,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4240 u56 56) u120 120),(R Z7376 u64 64),Z88⟩,⟨(R Z1198 u88 88),Z4887,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2321 109),(R Z5599 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6434,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4408 u56 56) u120 120),(R (R Z7688 u92 92) u99 99),(R Z294 u78 78)⟩,⟨(R u93 Z1489 93),(R Z5280 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R Z6634 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z495,(R Z4594 u102 102),(R Z7784 u99 99),Z495⟩,⟨Z1762,(R (R Z5373 u20 20) u102 102),Z1762,Z1762⟩,⟨(R u49 Z2682 49),Z5990,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R Z6850 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R Z957 u20 20),Z4781,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2041,(R Z5476 u102 102),Z2041,Z2041⟩,⟨Z2988,Z6194,Z2988,Z2988⟩,⟨Z3868,(R (R Z7157 u64 64) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4270 u20 20),(R (R Z7520 u82 82) u92 92),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5635,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3232 u64 64),(R Z6524 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4455 u56 56) u120 120),(R (R Z7712 u92 92) u108 108),(R u103 Z333 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5307 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2528 49),(R Z5777 u43 43),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,(R Z6672 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z545 76),Z4656,(R Z7820 u108 108),(R u76 Z545 76)⟩,⟨Z1827,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1827,Z1827⟩,⟨(R (R Z2781 u102 102) u120 120),Z6020,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3708,(R Z6903 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z986,Z4801,Z986,Z986⟩,⟨(R u109 Z2122 109),Z5502,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u43 43),(R Z6240 u82 82),(R Z3023 u43 43),(R Z3023 u43 43)⟩,⟨(R Z3986 u20 20),(R Z7220 u108 108),(R Z3986 u20 20),(R Z3986 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R Z7242 u92 92),(R u1 Z5 1)⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R Z4809 u56 56) u120 120),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z2150,Z5507,Z2150,Z2150⟩,⟨Z3031,Z6256,Z3031,Z3031⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z4298 u20 20) u56 56) u120 120),(R (R Z7530 u64 64) u82 82),(R Z163 u12 12)⟩,⟨Z1310,Z5212,Z1310,Z1310⟩,⟨(R (R Z2381 u78 78) u102 102),Z5645,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3242,(R Z6535 u99 99),Z3242,Z3242⟩⟩,⟨⟨(R u103 Z344 103),Z4467,(R Z7720 u92 92),(R u103 Z344 103)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R Z5797 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z6682,Z3488,Z3488⟩⟩,⟨⟨Z557,Z4670,(R (R Z7829 u64 64) u108 108),Z557⟩,⟨Z1832,Z5418,Z1832,Z1832⟩,⟨Z2787,Z6030,Z2787,Z2787⟩,⟨Z3729,(R (R Z6958 u64 64) u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4038,(R (R Z7277 u64 64) u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),Z4836,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5545 u43 43),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3050,(R (R Z6367 u82 82) u99 99),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z184 76),Z4349,(R Z7559 u82 82),(R u76 Z184 76)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5689 u56 56) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3311 u120 120),(R Z6570 u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z380,Z4511,Z7743,Z380⟩,⟨(R u93 Z1591 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3546,(R Z6737 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4702,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1870 u108 108),Z5442,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2921 113),Z6082,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3767,(R Z7016 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R (R Z7346 u92 92) u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1157 24),(R Z4862 u43 43),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u45 Z2302 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3083,(R (R Z6398 u64 64) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u14 Z255 14),Z4375,(R Z7611 u64 64),(R u14 Z255 14)⟩,⟨Z1417,(R Z5262 u43 43),Z1417,Z1417⟩,⟨(R u49 Z2498 49),(R Z5722 u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R (R Z6600 u64 64) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z441 65),Z4563,(R (R Z7769 u99 99) u108 108),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5357 u20 20) u43 43),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R (R Z5870 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3591,(R (R Z6830 u92 92) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4731,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2011 103),Z5461,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2973,Z6146,Z2973,Z2973⟩,⟨Z3843,(R Z7125 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4248,(R (R Z7382 u64 64) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1209 24),(R (R Z4898 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2326 109),Z5607,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z6448 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4423,(R (R Z7697 u92 92) u99 99),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1494 93),Z5295,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z5751,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R (R Z6650 u64 64) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z512,(R Z4604 u102 102),(R (R Z7795 u64 64) u99 99),Z512⟩,⟨(R Z1789 u43 43),(R Z5380 u20 20),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2714 113),(R Z5996 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3645,Z6860,Z3645,Z3645⟩⟩,⟨⟨Z968,(R Z4786 u20 20),Z968,Z968⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5490 u56 56) u120 120),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2993,(R Z6208 u108 108),Z2993,Z2993⟩,⟨Z3878,(R Z7172 u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4009,(R Z7250 u108 108),(R u1 Z11 1)⟩,⟨Z1042,Z4816,Z1042,Z1042⟩,⟨Z2157,Z5521,Z2157,Z2157⟩,⟨Z3035,Z6272,Z3035,Z3035⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4308 u20 20),(R (R Z7536 u82 82) u99 99),(R (R Z167 u12 12) u20 20)⟩,⟨Z1322,(R (R Z5218 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2398 45),Z5651,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,(R Z6542 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z353,(R Z4478 u102 102),(R (R Z7726 u64 64) u92 92),Z353⟩,⟨(R u29 Z1557 29),(R Z5316 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z5803 u43 43) u56 56) u102 102) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,(R Z6712 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4679 u43 43) u56 56) u120 120),Z7840,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1836,(R (R Z5427 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u103 Z2827 103),(R Z6046 u82 82),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3735,(R Z6987 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4043,(R Z7312 u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z1110 24),Z4842,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5552 u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3055,(R (R Z6376 u82 82) u108 108),Z3055,Z3055⟩⟩,⟨⟨Z190,(R (R Z4353 u56 56) u120 120),(R Z7582 u92 92),Z190⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨(R u80 Z2470 80),(R (R Z5702 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3316 u120 120),(R Z6578 u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z386,(R Z4519 u102 102),(R Z7747 u64 64),Z386⟩,⟨(R u93 Z1595 93),(R Z5340 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3555,(R Z6741 u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4711 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 Z1917 109),Z5447,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),Z6094,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3797,Z7029,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4227,(R Z7355 u108 108),(R u65 Z62 65)⟩,⟨Z1187,Z4867,Z1187,Z1187⟩,⟨(R u109 Z2314 109),Z5591,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6414 u99 99),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z262 14),Z4394,Z7619,(R u14 Z262 14)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5267,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u49 Z2504 49),Z5736,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3353,Z6608,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4575 u56 56) u120 120),(R Z7774 u99 99),(R u14 Z466 14)⟩,⟨Z1736,(R Z5362 u20 20),Z1736,Z1736⟩,⟨(R Z2675 u120 120),Z5962,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3614,Z6840,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4771,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5466,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2979,Z6156,Z2979,Z2979⟩,⟨Z3854,(R Z7137 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4255 u20 20),(R Z7396 u64 64),(R u1 Z103 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4902,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u45 Z2331 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3201,(R (R Z6500 u92 92) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z308,(R Z4435 u102 102),(R (R Z7702 u92 92) u99 99),Z308⟩,⟨(R u93 Z1498 93),(R (R (R Z5299 u43 43) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R Z5758 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z6656,Z3427,Z3427⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),(R Z4615 u102 102),(R Z7800 u108 108),(R (R Z534 u12 12) u43 43)⟩,⟨Z1820,(R (R Z5388 u20 20) u102 102),Z1820,Z1820⟩,⟨Z2742,(R Z6004 u108 108),Z2742,Z2742⟩,⟨Z3656,(R Z6873 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z972,(R Z4792 u20 20),Z972,Z972⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5494 u43 43),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2997,Z6216,Z2997,Z2997⟩,⟨Z3882,(R Z7181 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u43 43),(R Z7262 u99 99),(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),Z4825,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2183 u108 108),(R (R Z5528 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,(R Z6292 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z175 76),Z4318,(R Z7542 u82 82),(R u76 Z175 76)⟩,⟨(R (R (R Z1354 u82 82) u92 92) u94 94),Z5224,(R (R (R Z1354 u82 82) u92 92) u94 94),(R (R (R Z1354 u82 82) u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5659 u56 56) u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3294,Z6550,Z3294,Z3294⟩⟩,⟨⟨(R u24 Z359 24),Z4494,(R Z7733 u99 99),(R u24 Z359 24)⟩,⟨(R u29 Z1567 29),(R Z5322 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),(R Z5809 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,Z6718,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4687 u43 43),Z7846,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1856,Z5433,Z1856,Z1856⟩,⟨Z2831,Z6062,Z2831,Z2831⟩,⟨Z3758,Z6995,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4048,(R (R Z7319 u64 64) u82 82),(R u65 Z34 65)⟩,⟨(R (R (R Z1143 u82 82) u88 88) u94 94),Z4847,(R (R (R Z1143 u82 82) u88 88) u94 94),(R (R (R Z1143 u82 82) u88 88) u94 94)⟩,⟨Z2256,Z5570,Z2256,Z2256⟩,⟨Z3062,(R Z6384 u82 82),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z221 65),Z4358,Z7589,(R u65 Z221 65)⟩,⟨Z1404,(R Z5249 u102 102),Z1404,Z1404⟩,⟨(R u80 Z2481 80),Z5710,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3320,(R Z6586 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4538 u56 56) u120 120),(R Z7751 u108 108),(R u80 Z394 80)⟩,⟨(R u80 Z1642 80),(R Z5347 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R (R Z5858 u43 43) u56 56) u120 120),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3572,Z6766,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4716 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1936,Z5451,Z1936,Z1936⟩,⟨Z2952,Z6106,Z2952,Z2952⟩,⟨Z3811,Z7060,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R Z7365 u99 99),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),(R Z4874 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2318 109),Z5596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6428,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z270,(R (R Z4405 u56 56) u120 120),(R Z7629 u64 64),Z270⟩,⟨(R u29 Z1472 29),Z5276,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),(R Z5740 u43 43),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z6628 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z483 u12 12),Z4584,(R (R Z7779 u99 99) u108 108),(R Z483 u12 12)⟩,⟨(R Z1759 u102 102),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2679 u120 120),Z5978,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3620,(R Z6847 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z907 u20 20),(R Z4775 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5471,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2985,(R Z6180 u82 82),Z2985,Z2985⟩,⟨Z3860,Z7146,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4262 u20 20),(R (R (R Z7513 u82 82) u92 92) u99 99),(R u65 Z117 65)⟩,⟨Z1278,(R Z5197 u20 20),Z1278,Z1278⟩,⟨(R u45 Z2335 45),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u94 94),(R Z6516 u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z329,Z4452,(R Z7707 u92 92),Z329⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5304,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2525 49),Z5773,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z6664,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z541 76),(R Z4620 u102 102),Z7810,(R u76 Z541 76)⟩,⟨Z1824,(R (R (R (R Z5404 u20 20) u43 43) u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2758 u56 56),Z6012,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3691,(R Z6883 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z983,(R Z4798 u20 20),Z983,Z983⟩,⟨(R u109 Z2115 109),(R (R Z5499 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3006,(R Z6230 u64 64),Z3006,Z3006⟩,⟨Z3982,(R (R Z7208 u82 82) u108 108),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4033 u56 56) u120 120),(R Z7272 u108 108),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R Z4829 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2187,(R Z5536 u43 43),Z2187,Z2187⟩,⟨Z3046,(R (R Z6360 u82 82) u92 92),Z3046,Z3046⟩⟩,⟨⟨Z180,(R Z4335 u102 102),(R (R Z7546 u82 82) u108 108),Z180⟩,⟨(R (R (R Z1359 u82 82) u92 92) u94 94),(R (R Z5231 u56 56) u120 120),(R (R (R Z1359 u82 82) u92 92) u94 94),(R (R (R Z1359 u82 82) u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5669,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3302,Z6560,Z3302,Z3302⟩⟩,⟨⟨Z366,(R (R Z4500 u56 56) u120 120),(R Z7739 u99 99),Z366⟩,⟨(R u93 Z1581 93),(R Z5326 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,Z6728,Z3517,Z3517⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4694 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5438,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2893,(R Z6074 u108 108),Z2893,Z2893⟩,⟨Z3762,(R Z7009 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4198,Z7326,(R u1 Z38 1)⟩,⟨Z1148,Z4852,Z1148,Z1148⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5576 u43 43),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3072,(R Z6391 u82 82),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z233 65),Z4368,(R Z7599 u99 99),(R u65 Z233 65)⟩,⟨(R Z1409 u92 92),Z5256,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2493 49),Z5716,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,(R Z6594 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z408 1),Z4545,(R Z7758 u64 64),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5351 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z5865 u56 56) u120 120),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3582,(R Z6798 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4720 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1946,(R Z5455 u102 102),Z1946,Z1946⟩,⟨Z2963,Z6130,Z2963,Z2963⟩,⟨Z3823,(R Z7106 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4243,(R Z7377 u108 108),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),Z4888,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2322 109),Z5601,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6440,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4410,(R Z7689 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1490 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z6636 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z499 76),(R Z4595 u102 102),(R (R Z7786 u64 64) u99 99),(R u76 Z499 76)⟩,⟨(R Z1763 u102 102),(R Z5375 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2687 49),Z5991,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3639,(R Z6853 u99 99),Z3639,Z3639⟩⟩,⟨⟨(R Z958 u20 20),Z4782,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2043,(R (R (R Z5477 u56 56) u102 102) u120 120),Z2043,Z2043⟩,⟨Z2989,Z6196,Z2989,Z2989⟩,⟨Z3873,Z7165,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4274 u20 20),(R (R (R Z7521 u64 64) u82 82) u92 92),(R Z139 u99 99)⟩,⟨(R u93 Z1292 93),(R Z5205 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5638 u43 43),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3233 u64 64),(R Z6528 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4456 u56 56) u120 120),(R (R Z7713 u92 92) u108 108),Z334⟩,⟨(R u29 Z1507 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R (R Z5783 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z6674,Z3460,Z3460⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4659 u56 56) u120 120),(R Z7821 u108 108),(R u76 Z546 76)⟩,⟨Z1828,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2782 u120 120),Z6022,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3710,(R Z6910 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z988,Z4802,Z988,Z988⟩,⟨Z2136,(R (R Z5503 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3026,Z6242,Z3026,Z3026⟩,⟨Z3989,Z7221,Z3989,Z3989⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R Z7245 u92 92),(R u1 Z7 1)⟩,⟨(R (R Z1039 u82 82) u92 92),Z4810,(R (R Z1039 u82 82) u92 92),(R (R Z1039 u82 82) u92 92)⟩,⟨Z2151,Z5508,Z2151,Z2151⟩,⟨Z3032,(R Z6258 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z4300 u20 20) u56 56) u120 120),(R (R Z7531 u82 82) u99 99),(R Z164 u20 20)⟩,⟨Z1311,(R Z5213 u102 102),Z1311,Z1311⟩,⟨Z2382,(R (R Z5647 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3244,(R Z6536 u99 99),Z3244,Z3244⟩⟩,⟨⟨(R u103 Z345 103),Z4474,(R Z7721 u92 92),(R u103 Z345 103)⟩,⟨(R u29 Z1554 29),(R Z5313 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R Z6688 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z564,Z4671,(R Z7830 u108 108),Z564⟩,⟨Z1833,Z5419,Z1833,Z1833⟩,⟨Z2805,Z6034,Z2805,Z2805⟩,⟨Z3730,(R Z6970 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4039,Z7280,(R u65 Z26 65)⟩,⟨Z1105,Z4837,Z1105,Z1105⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5547 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3051,(R (R Z6368 u82 82) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z185 76),Z4350,(R (R Z7560 u64 64) u82 82),(R u76 Z185 76)⟩,⟨Z1370,(R Z5241 u43 43),Z1370,Z1370⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5694 u43 43) u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3312 u120 120),(R Z6572 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4512,Z7744,(R u80 Z381 80)⟩,⟨(R u93 Z1592 93),(R Z5337 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z6738,Z3547,Z3547⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4706,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1894 u39 39),Z5443,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2927 113),Z6084,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3769,(R Z7017 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,(R Z7347 u92 92),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R (R Z4864 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2303 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3089,(R (R Z6400 u64 64) u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u14 Z256 14),Z4381,(R Z7612 u108 108),(R u14 Z256 14)⟩,⟨Z1420,(R (R Z5264 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u49 Z2499 49),(R Z5723 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3341,(R Z6602 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z455,Z4564,(R Z7770 u99 99),Z455⟩,⟨Z1712,(R Z5358 u20 20),Z1712,Z1712⟩,⟨Z2669,(R (R Z5871 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3595,(R Z6831 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2012 103),Z5462,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2975,Z6148,Z2975,Z2975⟩,⟨Z3845,(R (R Z7127 u64 64) u92 92),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4250,Z7385,(R u1 Z100 1)⟩,⟨(R u24 Z1215 24),(R (R Z4899 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2328 109),(R Z5608 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6494 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z300,Z4427,(R (R (R Z7698 u92 92) u99 99) u108 108),Z300⟩,⟨(R u93 Z1495 93),Z5296,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z5752,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,(R (R Z6651 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z524,(R (R (R Z4607 u56 56) u102 102) u120 120),(R (R Z7796 u64 64) u99 99),Z524⟩,⟨(R (R Z1791 u39 39) u43 43),(R (R Z5383 u20 20) u102 102),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u113 Z2719 113),Z5998,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3647,(R Z6862 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z969,(R Z4787 u20 20),Z969,Z969⟩,⟨(R u103 Z2061 103),Z5491,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2994,Z6210,Z2994,Z2994⟩,⟨Z3879,(R Z7174 u82 82),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4015 u102 102),(R Z7256 u64 64),(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),(R Z4817 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2158,Z5525,Z2158,Z2158⟩,⟨Z3037,Z6274,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z172 76),(R Z4310 u20 20),(R (R (R Z7538 u64 64) u82 82) u99 99),(R u76 Z172 76)⟩,⟨Z1323,Z5219,Z1323,Z1323⟩,⟨(R u109 Z2409 109),Z5653,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R Z6544 u108 108),Z3263,Z3263⟩⟩,⟨⟨Z354,Z4486,(R (R Z7729 u64 64) u92 92),Z354⟩,⟨(R u29 Z1564 29),(R Z5317 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R (R Z5806 u43 43) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,Z6713,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4680 u43 43) u56 56) u120 120),(R Z7841 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨Z2828,(R Z6048 u82 82),Z2828,Z2828⟩,⟨Z3739,(R (R Z6991 u64 64) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4044,(R (R Z7313 u82 82) u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),(R Z4843 u43 43),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2241 u99 99),(R (R Z5553 u43 43) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3056,(R Z6378 u82 82),Z3056,Z3056⟩⟩,⟨⟨Z194,(R (R Z4354 u56 56) u120 120),(R Z7585 u92 92),Z194⟩,⟨Z1382,Z5245,Z1382,Z1382⟩,⟨(R u80 Z2471 80),(R (R Z5703 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,(R Z6580 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z388 80),Z4527,(R Z7748 u108 108),(R u80 Z388 80)⟩,⟨Z1606,(R Z5341 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z5854 u43 43),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3560,(R Z6747 u64 64),Z3560,Z3560⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4712 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1927,(R Z5448 u43 43),Z1927,Z1927⟩,⟨(R u113 Z2939 113),(R Z6098 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3799,(R Z7033 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4228,(R Z7361 u64 64),(R u65 Z63 65)⟩,⟨Z1191,(R Z4869 u102 102),Z1191,Z1191⟩,⟨(R u109 Z2315 109),(R Z5592 u43 43),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6418,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z264 14),Z4395,Z7620,(R u14 Z264 14)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5271 u43 43),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u49 Z2505 49),Z5737,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,Z6610,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4576 u56 56) u120 120),(R (R Z7775 u64 64) u99 99),(R u14 Z476 14)⟩,⟨Z1752,(R (R Z5364 u20 20) u102 102),Z1752,Z1752⟩,⟨(R Z2676 u120 120),Z5966,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3615,(R Z6841 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z904 u20 20),Z4772,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5467 u43 43),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2982,(R Z6166 u64 64),Z2982,Z2982⟩,⟨Z3855,(R (R Z7138 u99 99) u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4256 u20 20),(R (R Z7492 u82 82) u99 99),(R u1 Z104 1)⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨(R u45 Z2332 45),Z5614,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R (R Z6508 u92 92) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z314,Z4443,(R (R (R Z7704 u64 64) u92 92) u99 99),Z314⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5300 u43 43),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2522,(R Z5759 u102 102),Z2522,Z2522⟩,⟨Z3430,Z6658,Z3430,Z3430⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),(R Z4616 u102 102),(R (R Z7802 u64 64) u108 108),(R (R Z535 u12 12) u43 43)⟩,⟨Z1821,(R (R Z5397 u20 20) u43 43),Z1821,Z1821⟩,⟨Z2751,Z6006,Z2751,Z2751⟩,⟨Z3661,Z6876,Z3661,Z3661⟩⟩,⟨⟨Z979,(R (R Z4793 u20 20) u43 43),Z979,Z979⟩,⟨Z2083,(R (R (R Z5495 u43 43) u56 56) u120 120),Z2083,Z2083⟩,⟨Z2998,Z6218,Z2998,Z2998⟩,⟨Z3883,Z7185,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u43 43),(R (R Z7264 u64 64) u99 99),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z4826,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2184 u108 108),Z5532,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R Z6350 u82 82),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z176 76),Z4319,(R Z7543 u82 82),(R u76 Z176 76)⟩,⟨(R (R (R Z1355 u82 82) u92 92) u94 94),Z5228,(R (R (R Z1355 u82 82) u92 92) u94 94),(R (R (R Z1355 u82 82) u92 92) u94 94)⟩,⟨(R u109 Z2420 109),Z5661,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3296,Z6552,Z3296,Z3296⟩⟩,⟨⟨Z360,(R (R Z4497 u56 56) u120 120),(R (R Z7734 u99 99) u108 108),Z360⟩,⟨(R u29 Z1568 29),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z5811 u56 56) u102 102) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,(R Z6720 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4688 u43 43),(R Z7847 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1857,(R Z5434 u102 102),Z1857,Z1857⟩,⟨(R u103 Z2832 103),Z6064,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3759,(R Z7000 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4190 u20 20),(R Z7321 u92 92),Z35⟩,⟨(R (R Z1145 u88 88) u94 94),Z4848,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2259,Z5571,Z2259,Z2259⟩,⟨Z3066,(R Z6386 u82 82),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z226 65),Z4362,(R Z7590 u108 108),(R u65 Z226 65)⟩,⟨Z1406,(R Z5252 u43 43),Z1406,Z1406⟩,⟨(R Z2482 u108 108),(R (R Z5713 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3321,(R Z6588 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4539 u56 56) u120 120),(R Z7752 u108 108),(R u80 Z397 80)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z5348 u20 20) u56 56) u120 120),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z5859 u43 43) u56 56) u120 120),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3574,(R Z6770 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4717 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1937,Z5452,Z1937,Z1937⟩,⟨Z2958,(R Z6114 u82 82),Z2958,Z2958⟩,⟨Z3813,(R Z7087 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4238 u56 56) u120 120),(R (R Z7369 u64 64) u99 99),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),(R (R Z4885 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2319 109),Z5597,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6430,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z276,(R (R Z4406 u56 56) u120 120),Z7630,Z276⟩,⟨(R u29 Z1476 29),(R Z5278 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2509 113),(R Z5741 u43 43),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z6630 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z488 76),Z4587,(R (R Z7780 u99 99) u108 108),(R u76 Z488 76)⟩,⟨(R Z1760 u102 102),(R Z5370 u20 20),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2680 u120 120),(R Z5986 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3632,(R Z6848 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z908,Z4777,Z908,Z908⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5474 u102 102),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2986,Z6184,Z2986,Z2986⟩,⟨Z3861,(R Z7151 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4266 u20 20),(R (R Z7514 u82 82) u92 92),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5201 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5622 u102 102),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3209 u94 94),(R Z6518 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4453 u56 56) u120 120),(R Z7709 u92 92),(R u103 Z330 103)⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z5775 u43 43) u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,Z6666,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z542 76),(R Z4651 u43 43),(R Z7811 u64 64),(R u76 Z542 76)⟩,⟨Z1825,(R (R Z5405 u20 20) u43 43),Z1825,Z1825⟩,⟨Z2769,Z6014,Z2769,Z2769⟩,⟨Z3706,Z6893,Z3706,Z3706⟩⟩,⟨⟨Z984,Z4799,Z984,Z984⟩,⟨(R u109 Z2116 109),Z5500,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R Z6232 u64 64),Z3012,Z3012⟩,⟨Z3983,(R Z7209 u82 82),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4034 u56 56) u120 120),(R Z7273 u108 108),(R u65 Z22 65)⟩,⟨Z1095,Z4831,Z1095,Z1095⟩,⟨(R Z2188 u108 108),(R (R Z5538 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3047,(R Z6362 u82 82),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z181 76),(R Z4336 u102 102),(R (R Z7547 u82 82) u108 108),(R u76 Z181 76)⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R u109 Z2424 109),(R (R Z5674 u43 43) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3303,Z6563,Z3303,Z3303⟩⟩,⟨⟨(R u24 Z369 24),Z4506,(R (R Z7740 u64 64) u99 99),(R u24 Z369 24)⟩,⟨(R u93 Z1582 93),(R Z5328 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),(R Z5841 u43 43),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3522,(R Z6730 u64 64),Z3522,Z3522⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4695 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5439 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u49 Z2895 49),(R Z6076 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3763,Z7011,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4202,Z7327,(R u1 Z39 1)⟩,⟨(R u24 Z1151 24),(R (R Z4855 u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z5577 u56 56) u120 120),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3075 u64 64),(R Z6392 u82 82),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z244,Z4370,(R (R Z7604 u64 64) u99 99),Z244⟩,⟨(R Z1410 u92 92),Z5257,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2494 49),(R Z5718 u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3328,(R Z6596 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z420 1),Z4548,Z7761,(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z5866,Z2662,Z2662⟩,⟨Z3585,(R (R Z6805 u64 64) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4724,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1947,Z5457,Z1947,Z1947⟩,⟨Z2965,(R Z6134 u99 99),Z2965,Z2965⟩,⟨Z3830,(R Z7118 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4244,(R Z7378 u108 108),(R u1 Z90 1)⟩,⟨Z1200,(R (R (R Z4890 u43 43) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2323 109),(R Z5602 u43 43),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6442,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z296 u102 102),Z4411,(R (R Z7690 u92 92) u108 108),(R Z296 u102 102)⟩,⟨(R u93 Z1491 93),(R Z5282 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R Z6638 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z500 76),(R Z4596 u102 102),(R Z7789 u99 99),(R u76 Z500 76)⟩,⟨(R (R Z1786 u39 39) u43 43),(R (R Z5376 u20 20) u43 43),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨(R u49 Z2688 49),Z5992,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3641,(R (R Z6855 u64 64) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z959 u20 20),Z4783,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2045,(R Z5479 u102 102),Z2045,Z2045⟩,⟨Z2990,(R Z6198 u99 99),Z2990,Z2990⟩,⟨Z3874,(R Z7166 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4278 u20 20) u102 102),(R (R Z7522 u82 82) u99 99),Z141⟩,⟨(R u93 Z1293 93),(R Z5206 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5639 u43 43) u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R (R Z6530 u64 64) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4462,(R (R Z7715 u92 92) u108 108),(R u103 Z336 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5309 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),(R (R Z5784 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z6676,Z3462,Z3462⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4660 u56 56) u120 120),(R (R Z7822 u64 64) u108 108),(R u76 Z547 76)⟩,⟨Z1829,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1829,Z1829⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6026 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3715,(R Z6951 u82 82),Z3715,Z3715⟩⟩,⟨⟨Z1025,Z4803,Z1025,Z1025⟩,⟨Z2139,(R (R Z5504 u56 56) u120 120),Z2139,Z2139⟩,⟨Z3028,Z6244,Z3028,Z3028⟩,⟨Z3990,(R (R Z7239 u92 92) u99 99),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34705 ok34705)
