import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s32309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 1135039058432458864) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 9298167919530025418806) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 6789077440436839301140) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1134986279256702992) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 1130494775867523092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076637231) (lf 972867685371478052) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9346855575561) (lf 1008889885857701912) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1080947480969461784) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352199) (lf 1130537660177088582) (lf 14564352199) (lf 14564352199)) (node (lf 7986815065) (lf 108863999754296) (lf 7986815065) (lf 7986815065))) (node (node (lf 13745439023113) (lf 954863182198366262) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 900815588220796974) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 8560262102494514708488) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 17181818990) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 6641602564839673528336) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 7969822183543728963604) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778629) (lf 810727101253836816) (lf 10268778629) (lf 10268778629)) (node (lf 96218744414351) (lf 9297933715856727310360) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 137999715532836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 1153051257985663012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 7822230229749414133804) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 1130537662458789992) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037532) (lf 9076870042139403075640) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 48932092846089) (lf 1008913531800387648) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056363) (lf 9298113871936450363438) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 7379508356586416799760) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 1135019264605536332) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712109) (lf 135249863294996) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3020038157) (lf 1008895936393117712) (lf 3020038157) (lf 3020038157)) (node (lf 62125695672337) (lf 7822230218754297856024) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 1130538757541249062) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 864786790463569966) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 900814488709169196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627771322520) (lf 8781316786604770230280) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 210014640652350) (lf 8560262135479863541828) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850651272) (lf 1135017070347386952) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 7822284257551779889168) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 91269531746326) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891447050372) (lf 819738699561877528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 1130537659237564472) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 15838576688) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893331) (lf 918833290969448500) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 8855247898978539700270) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 101164197019656) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 129756868477016) (lf 3219847) (lf 3219847))) (node (node (lf 794689) (lf 131948912164931) (lf 794689) (lf 794689)) (node (lf 1564847) (lf 7822284278442500816950) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 7969741115451901263886) (lf 15906676933) (lf 15906676933)) (lf 3408183)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 9002749779680795328532) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189316623) (lf 8855446040869469945872) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052438445024641036) (lf 1130512368053829652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110620845065368920025317422) (lf 8707691955289546227748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175854089) (lf 1080971123154092056) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447573) (lf 9298113859841822457880) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564253847) (lf 16846225512) (lf 14564253847) (lf 14564253847)) (node (lf 7852597305) (lf 129754720993336) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410071) (lf 1135007169977540662) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 9298059828740921819182) (lf 516139) (lf 516139)) (node (lf 1585320401457348696) (lf 1153052355618258952) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277079) (lf 9003056061838852423768) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 7822194185559232315408) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461640) (lf 1153022669609173012) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13490069641) (lf 819734301515366416) (lf 13490069641) (lf 13490069641)) (node (lf 1071952929991475342) (lf 7379481339386699038744) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 1130534359360454692) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662138928) (lf 972868784883105830) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 954857684640227372) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 1130537662727225452) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719085) (lf 1153056756886061112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507029) (lf 1135012667535679552) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1062926485121531916) (lf 1876163) (lf 1876163)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 8855247882485865283600) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745221) (lf 9298167931624653324364) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 9002983966861419020308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167751181) (lf 1080943082922860560) (lf 5167751181) (lf 5167751181)) (node (lf 11216124826914795126800) (lf 7084369463003828371480) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327135158341) (lf 2056240) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 8781623047872106397734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 95662746656814) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 6789077433839769534472) (lf 778323) (lf 778323)) (node (lf 141304224686305) (lf 1153056757691367492) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1279072875734794252) (lf 954875284275494988) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564735) (lf 954862082686828596) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 135249326424076) (lf 7047258149) (lf 7047258149)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 900799095546380304) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 1130494775330652172) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368016167116) (lf 101165136543766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863536651) (lf 878307490654584856) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638579221) (lf 900803493592891416) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 16845930564) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 2097200) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282175639) (lf 1008905283517022260) (lf 12282175639) (lf 12282175639)) (node (lf 3825639449) (lf 819750794927980590) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 17181638744) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 7527172402059630149686) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 140747018207246) (lf 15369543845) (lf 15369543845)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822338327135587500096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143287027277828) (lf 3506559) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 6715389545532692463640) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1130538756333289492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 127554355527716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 783720904101576748) (lf 3288473613) (lf 3288473613)) (node (lf 134702859460757) (lf 7084333445201925619756) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577519767) (lf 16846340214) (lf 16577519767) (lf 16577519767)) (node (lf 1693418338862825528) (lf 17181376568) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825410069) (lf 918839882200670272) (lf 3825410069) (lf 3825410069)) (node (lf 1548467) (lf 8855355985369596788782) (lf 1548467) (lf 1548467)) (node (lf 140752589652184) (lf 8559955859918876213260) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440925) (lf 9076897081329353392216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 6641611572038928285712) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 108861583835156) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 878307490117713936) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 8264925054926368129048) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339913230) (lf 137999849750566) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303419347177) (lf 7969822193439333613606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3556974613) (lf 1008913530458210348) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855654) (lf 9297978762848117375020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 140754334679156) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653501) (lf 9076689904751377694788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094446217) (lf 109956397858883) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 7379562419573154644020) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 7527091316375616405520) (lf 11745468587) (lf 11745468587)) (node (lf 12101532535098123534404) (lf 1135030259721961550) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 110016824881924623630434348) (lf 9003074038853966594068) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 95117487743109) (lf 1135014318145765392) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 7822239225953552613400) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 138005084799024) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1153052357631524902) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813060) (lf 1008901980485607470) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8781388844198808289288) (lf 1810643) (lf 1810643)) (node (lf 141304157569248) (lf 130855172161606) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1556630) (lf 1080976073842098252) (lf 1556630) (lf 1556630)) (node (lf 4228309039) (lf 8855392017465150701620) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 9003056020057410568204) (lf 7852564549) (lf 7852564549)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 918813494055895056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 1130533258238197772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298226494919463764140) (lf 127553416003606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387275) (lf 918841536568459288) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 9298059816646293913624) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 1130534361507938372) (lf 134705007206549) (lf 134705007206549)) (node (lf 974963) (lf 140753326932016) (lf 974963) (lf 974963))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 9297978763947629002798) (lf 101717107974297) (lf 101717107974297)) (node (lf 761933) (lf 8560181037701221892104) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 135255500439656) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1135023665269669972) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 8855337975369133785142) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 118756785979406) (lf 7047274567) (lf 7047274567)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8264825971336519286800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 954868679756595264) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 1098959680723877908) (lf 7047258185) (lf 7047258185))) (node (node (lf 13490004103) (lf 878285499884830736) (lf 13490004103) (lf 13490004103)) (node (lf 91277957880799342247591950) (lf 774702704026288152) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 1130512368188047382) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 135250937036836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 878301994438541356) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 8855220876281263800364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254024700054) (lf 1130538760896692312) (lf 135254024700054) (lf 135254024700054)) (node (lf 2072827) (lf 9076770962947600744504) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846101) (lf 954868679756505152) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1080959575597367342) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 90169349013516) (lf 942181) (lf 942181)) (node (lf 3178785) (lf 1153055660864077932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 8855220860888101011472) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 9298167929425630068808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 79170072240144) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 7084360455804573614104) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 16845684774) (lf 5704933395) (lf 5704933395)) (node (lf 140753663541480) (lf 8560181054193896308774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5704687637) (lf 1135014320024813612) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 7822284272944942678060) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 6789068426640514777096) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345000124) (lf 130855037943876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 1008916280780783688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1024061) (lf 8265006135112823734324) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 1153029266142167052) (lf 1925283) (lf 1925283)) (lf 3375405))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 9297978747454954586128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130504670667014152) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 1153055654958497812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774698310208405636) (lf 878297595049787416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 7379562404179991855128) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 16845832248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 13153894448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252030384833749010) (lf 1135002771931029550) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 35737953558581) (lf 7084360467899201519662) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 8560262136579375169606) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 532505) (lf 116553870327875) (lf 532505) (lf 532505)) (node (lf 12953575599) (lf 9298239976024551850036) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 81373390077966) (lf 16443580645) (lf 16443580645)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 9298077826646756917264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 1130504671069667342) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 17181098006) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 954852741401444376) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 8855355973274968883224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 16845946950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259766) (lf 140753863868464) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237127) (lf 900827140072210486) (lf 1237127) (lf 1237127)) (node (lf 106115288703129) (lf 7822284274044454305838) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 130851011411976) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 135255768875116) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 1080987068958376032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441906360) (lf 1008906378532208694) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 134149948997646) (lf 7449927719) (lf 7449927719)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1135039055815114819) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 82473304375316) (lf 16577798375) (lf 16577798375))) (node (node (lf 40133852209159) (lf 3506557) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941189349415) (lf 8265096187314162008080) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 137998641790996) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1098968476816900132) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 1008913529116033048) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025331) (lf 1134990677303214104) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577667283) (lf 1130538759688732742) (lf 16577667283) (lf 16577667283)) (node (lf 7986815033) (lf 1153030368606601272) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301653) (lf 1008906383028650038) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 7822320302841473335342) (lf 499763) (lf 499763)) (node (lf 794719) (lf 8781623031379431981064) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 135256305746036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 7084324422609508073488) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 8855392024062220468288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145189) (lf 8707691946493453205524) (lf 16175145189) (lf 16175145189))) (node (node (lf 13490004101) (lf 810737552788455440) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 6641611576436974796824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 1130504672546062372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695729) (lf 1153052357497307172) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8264952087519248678956) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972287513) (lf 1130538761970434152) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711436585662906428) (lf 1153052358839484472) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84628054252196339615170568) (lf 1080969474624847936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004373065187498) (lf 8855446057362144362542) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892581) (lf 9395634188) (lf 1892581) (lf 1892581)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 127555698213028) (lf 7527082309176361648144) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333745223) (lf 8265096220299510841420) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722662989) (lf 17181081620) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5167521805) (lf 1008885487811190800) (lf 5167521805) (lf 5167521805)) (node (lf 62126769446929) (lf 8264952076524132401176) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 140754334040102) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 134151559610406) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235077) (lf 900815593925050414) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 8265042159511796252716) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 9002677715489687502856) (lf 778333) (lf 778333)) (node (lf 210014640521278) (lf 8707836088069808390212) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 172045) (lf 112155421147203) (lf 172045) (lf 172045)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 8265006115321614434320) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 140754333794312) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057627309) (lf 10066722838) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401540) (lf 878301993096364056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929043885775664726162) (lf 8855301930079440338968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 1130538758749208632) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 15972810800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615582834835) (lf 918841538447507508) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 7084369475098456277038) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 7969822176946659196936) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935))) (node (node (lf 6510092305) (lf 131954482479182) (lf 6510092305) (lf 6510092305)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1153012773601722382) (lf 15906676901) (lf 15906676901)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8855337980866691924032) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1153011674492731412) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 9298167898639304491024) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153036) (lf 16845537300) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192090799) (lf 107763145932836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473615) (lf 1134996726496591896) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 8855446045267516456984) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667223) (lf 16846258284) (lf 16577667223) (lf 16577667223)) (node (lf 7852466233) (lf 130854232637496) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 1135014320695902262) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 918829986730311726) (lf 417835) (lf 417835)) (node (lf 141302345474265) (lf 1153055654153191432) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 9076843038133824847960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8264916043329066860560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 107762072190996) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 864770297587589136) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664260750) (lf 7527055291976643887128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 1130537657895387172) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192107241) (lf 1098969576328527910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 954870334929666092) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 7527091331768779194412) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 1130537662861443182) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719069) (lf 108864805060676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094462601) (lf 918844280247222339) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 8264961099116549947444) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 1071933684510490636) (lf 1876131) (lf 1876131)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 9297969740255699828752) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9298239989218691383372) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162339885) (lf 9076770943156391444500) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 81000834017446539126980612) (lf 1080971122617221136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 7379517368183718068248) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327135158293) (lf 138003205521456) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9076770953051996094502) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 107214061289518) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7010591510958326464662) (lf 9298077842039919706156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 7305586267904576503816) (lf 778315) (lf 778315)) (node (lf 141304224686273) (lf 118760544075846) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12819030159) (lf 1008918473160097859) (lf 12819030159) (lf 12819030159)) (node (lf 4362592311) (lf 1008905279020580916) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 17181016076) (lf 7852630117) (lf 7852630117)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 7822320286348798918672) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 1130504670935449612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9298240007368016167084) (lf 8560117995003019984918) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863536647) (lf 900803493190197272) (lf 43433863536647) (lf 43433863536647)) (node (lf 64325255864371) (lf 7822320290746845429784) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 1130522266879852612) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 1062968266563715120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253527) (lf 1008913530995081268) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 7822239238048180518958) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 8560172030501967134728) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 900819986267308086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 7526956208386795044880) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 8265060184905422045248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 828743699055116308) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810471) (lf 7084324427007554584600) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 140754333892628) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 129753378816036) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473609) (lf 810742501865848876) (lf 3288473609) (lf 3288473609)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254427451590) (lf 2097403) (lf 135254427451590) (lf 135254427451590)) (node (lf 1693418338862694456) (lf 8560262128882793775160) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972893717) (lf 105564055650368) (lf 5972893717) (lf 5972893717)) (node (lf 1548459) (lf 9298077843139431333934) (lf 1548459) (lf 1548459)) (node (lf 17181712604) (lf 8707529812508821061644) (lf 17181712604) (lf 17181712604)) (node (lf 3473693) (lf 9076897090125446414440) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 7084333429808762830864) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 8855392028460266979400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 9002902902068126203924) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 900827137522073616) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 8855220865286147522584) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644899552838074382) (lf 1130504672680280102) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731837160) (lf 9076626837863919976486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704458261) (lf 1080958479508570156) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 140754334695542) (lf 15101272265) (lf 15101272265)) (node (lf 139104664527037) (lf 118760409858116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280490633) (lf 109964249645128) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107765) (lf 7527136372163099492404) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 819734302253563920) (lf 11611234443) (lf 11611234443)) (node (lf 12101460469257547055112) (lf 9298167936022699835476) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104396091627) (lf 9003083046053221351444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 8264961083723387158552) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 138005219033136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1153055656166457382) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9298113870836938735660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (node (lf 141304157569216) (lf 134153707094086) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1556622) (lf 1135019267223158860) (lf 1556622) (lf 1556622)) (node (lf 516151) (lf 9298113875234985246772) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 7822338300747308433424) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 1130534357749841932) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007367613317292) (lf 129752439291926) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9731956871) (lf 89620398850072) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 918817892102406168) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1130537660042870852) (lf 134704470204565) (lf 134704470204565)) (node (lf 974903) (lf 1099009158747635760) (lf 974903) (lf 974903))) (node (node (lf 1237139) (lf 864791194952532022) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 7379562416274619760686) (lf 12953526455) (lf 12953526455)) (node (lf 1024093) (lf 118756383326216) (lf 1024093) (lf 1024093)) (node (lf 3211529) (lf 17181769832) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1135023662652096579) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 9298059833138968330294) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 8855121781696298680336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 1008911876090347584) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161865) (lf 140747420860436) (lf 7584161865) (lf 7584161865))) (node (node (lf 84122371432581) (lf 774708755769425936) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 7822194189957278826520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 16845553686) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 17181212708) (lf 1974385) (lf 1974385))) (node (node (lf 9731948684) (lf 864785697394393132) (lf 9731948684) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 6715425585324827770924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 140754334449752) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 9003056044246666379320) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 954870336271843392) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 1135002771931119662) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 7969732107153134878732) (lf 827459) (lf 827459)) (node (lf 3211553) (lf 9076897093423981297774) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 9297942718657935556624) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 9298239987019668127816) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 129752305074196) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 954842291477176336) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 7379508360984463310872) (lf 62125695688721) (lf 62125695688721)) (node (lf 1745107) (lf 1130522264866586662) (lf 1745107) (lf 1745107)) (node (lf 140753663525096) (lf 118758396592166) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980840614172431630340) (lf 819750800632234030) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 81372987424776) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513899808129212) (lf 134153572876356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972861642219094152) (lf 1080973869248479299) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 8855301945472603127860) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 108861046964236) (lf 1990851) (lf 1990851)) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 7379562399781945344016) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1130511267736879112) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1153056754470141972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918813498284261508) (lf 810737553325326360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 1130522266074546232) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 13288128560) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256632912558071889926) (lf 819754099167117364) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813337) (lf 7527082325669036064814) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 9127198728) (lf 2056395) (lf 2056395)) (node (lf 1157563658807279808) (lf 9076870049835984470086) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 794649) (lf 123151745400899) (lf 794649) (lf 794649)) (node (lf 1581247) (lf 7379562420672666271798) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 82472901722126) (lf 15638241477) (lf 15638241477)) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 954842291477528592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 16845488142) (lf 7181279307) (lf 7181279307)) (node (lf 7584210991) (lf 1153052356557783062) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 954846689523949592) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 9298077831044803428376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 1130522267014070342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 140753998102576) (lf 7986913385) (lf 7986913385))) (node (node (lf 1499287) (lf 918841538581725238) (lf 1499287) (lf 1499287)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 17181802604) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927598900822020) (lf 1135030262339436640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 17181032462) (lf 7986798663) (lf 7986798663)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1135039060579942512) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 900825483825446976) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 90169885884436) (lf 15638257863) (lf 15638257863))) (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060971) (lf 8855391997673941401616) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 1130504671472320532) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 140748494602276) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854093) (lf 1080953530968047640) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 8265096191712208519192) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564352151) (lf 140754334302278) (lf 14564352151) (lf 14564352151)) (node (lf 7986683961) (lf 118759604551736) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346069) (lf 1008906378532118582) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 8265042160611307880494) (lf 499755) (lf 499755)) (node (lf 778319) (lf 9003083039456151584776) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 17181868148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 7527046280379342618640) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 8781478922788425629716) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268844169) (lf 878300893047848976) (lf 10268844169) (lf 10268844169)) (node (lf 855780147877691534) (lf 6715398552731947221016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 16845668388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171752) (lf 1153055656032239652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 94568939372588) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 9297969755648862617644) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 140754334580840) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585126035516) (lf 9076897063737167347768) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84122774184073) (lf 1080969471201927232) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 972854491231944716) (lf 1925349) (lf 1925349)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 127554490237064) (lf 7822230214356251344912) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166964745) (lf 8855392030659290234956) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 8707836061681529323540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215908654132681342992) (lf 8855247886883911794712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327403610195) (lf 138001057775664) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 900827139535339566) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 918828887218683948) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 9076464691784659927048) (lf 761939) (lf 761939)) (node (lf 210014103650366) (lf 8781623064364780814404) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 761877) (lf 112163272900684) (lf 761877) (lf 761877)) (node (lf 16980091053) (lf 8265060178308352278580) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 130851279847436) (lf 7852597349) (lf 7852597349)) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964941) (lf 8855301925681393827856) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 1130484879725854732) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 1071939182068629526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298023787849274884120) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 140754334187576) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 16375513136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893331) (lf 954862087988478004) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 7379517380278345973806) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 7305793433487435923464) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 134154915053656) (lf 3416479) (lf 3416479))) (node (node (lf 1297089473536000016) (lf 138546787237955) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 4362592305) (lf 8855301946572114755638) (lf 4362592305) (lf 4362592305)) (node (lf 16443547845) (lf 9529851918) (lf 16443547845) (lf 16443547845)) (lf 3178809)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 6715299469142098378768) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 9298059838636526469184) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 6789149498030877360148) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143286557491204) (lf 3441023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123601455) (lf 9298239956233342550032) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939107644646129676) (lf 1130522263658627092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058031) (lf 108862657576996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 1134990677303123992) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 9298167903037351002136) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577618119) (lf 16846274670) (lf 16577618119) (lf 16577618119)) (node (lf 7047159865) (lf 134152767569976) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346057) (lf 900827140743299136) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371881738282) (lf 7822338317239982850094) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 140752589652184) (lf 1153056753664835592) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375389) (lf 1153049062452035672) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 8855211853688846254096) (lf 12416508069) (lf 12416508069)) (node (lf 56630151028807) (lf 1008916274136858696) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976939) (lf 9002893894868871446548) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 864780748316999696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 783709903281045528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920480632667160590) (lf 1130538757407031332) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419363565) (lf 140748628820006) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 945853788350218387) (lf 1008900885470511148) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65425170161703) (lf 7822239236948668891180) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 1130538762373087342) (lf 15101272277) (lf 15101272277)) (node (lf 141304224719037) (lf 7969885260326791331908) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 119307280507017) (lf 918844288233209928) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389140541) (lf 8855256909476329340980) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1098955282677366796) (lf 1925351) (lf 1925351)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 7084369458605781860368) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1135023662652096590) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 9003056024455457079316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 1134996725959720976) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124835161333661712) (lf 7527091320773662916632) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 138004279394352) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679253) (lf 1153051258119880742) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230218758660702340) (lf 954858784151855150) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 1008900880974069804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 82472499068936) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 127556637229126) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12751913102) (lf 1008918479804039244) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 1080962874132250676) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 8560262104693537964044) (lf 7315693637) (lf 7315693637)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8265042144118633463824) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 1130511268005314572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8855504637150434525356) (lf 107762206408726) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448974183116652550) (lf 900827138058944536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 8265042148516679974936) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1130531062973005892) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 1071975465952673840) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893319) (lf 1080962877555081268) (lf 10268893319) (lf 10268893319)) (node (lf 11511056563710617616408) (lf 8264961095818015064110) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761941) (lf 108860778528776) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1080980466318344259) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 7822320307239519846454) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 107761669537806) (lf 7449944167) (lf 7449944167)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 684626313432203280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 8855355995265201438784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 9932505108) (lf 1908841) (lf 1908841))) (node (node (lf 9731907719) (lf 734170311808974864) (lf 9731907719) (lf 9731907719)) (node (lf 61026049777679) (lf 7379472332187444281368) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 137998776008726) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436268718) (lf 130852890460196) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 79724190736521) (lf 878300894926897196) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118761350283414) (lf 1130531064315183192) (lf 118761350283414) (lf 118761350283414)) (node (lf 1693418338057388088) (lf 8781623057767711047736) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759285257) (lf 105558351306816) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 954858784151945262) (lf 2056381) (lf 2056381)) (node (lf 17181712600) (lf 9002677717688710758412) (lf 17181712600) (lf 17181712600)) (node (lf 3490077) (lf 1153055660595642472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 7527055287578597376016) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106338197510) (lf 9298113886230101524552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 9076689878363098628116) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 918841536031588368) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 9297942723055982067736) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1130511269750145062) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 107763280150566) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801155093) (lf 1080971124496269356) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 7527136367765052981292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 76974940848136) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131228) (lf 127556503011396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007061) (lf 954873077803057219) (lf 119309428007061) (lf 119309428007061)) (node (lf 499757) (lf 864790089736650804) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 8264961079325340647440) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098123517960) (lf 9298239993616737894484) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132507057873101) (lf 9076870022348193775636) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717969971) (lf 8855256894083166552088) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 1130511270958104632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 12348489776) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256632912558071889926) (lf 1080959579020197934) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 8855446056262632734764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 7305658325498614562824) (lf 2056413) (lf 2056413)) (node (lf 141304157438144) (lf 135253218738246) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12751913102) (lf 1135019264605519939) (lf 12751913102) (lf 12751913102)) (node (lf 516143) (lf 8855446060660679245876) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1153051256375050252) (lf 6778560549) (lf 6778560549)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 8265060158517142978576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296242312) (lf 1130537656284774412) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 83568118751256) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 7822338305145354944536) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1130538759554515012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 1108016358136594480) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 864791188510081078) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 7527136368864564609070) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 130857722298476) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 8265060179407863906358) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 129751902421006) (lf 7986864231) (lf 7986864231)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 9297843639466133225488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 1080969471202017344) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 7305739396888977145876) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731907717) (lf 878296495001272336) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 8264916047727113371672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097464516) (lf 1130531059885998102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 8707836070477622345764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948680) (lf 900814494413422636) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424645268) (lf 7084360466799689891884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1130533264412213352) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 9076843020541638803512) (lf 2056427) (lf 2056427))) (node (node (lf 5972893705) (lf 1008911880586788928) (lf 5972893705) (lf 5972893705)) (node (lf 1466539) (lf 8265096203806836424750) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 8707601870102859120652) (lf 827427) (lf 827427)) (node (lf 3244321) (lf 1153055660998295662) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 6715425569931664982032) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964805) (lf 1008918473160114252) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 130851816718356) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 7527082313574408159256) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1130531060959739942) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 127554489745446) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 819750794189783086) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307448473) (lf 7969660047360073564168) (lf 119311307448473) (lf 119311307448473)) (node (lf 9335178535360133824700) (lf 135253084520516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667668) (lf 1080973874818842696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 9076689873965052117004) (lf 1990819) (lf 1990819)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 7527136352371890192400) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906183) (lf 1130512367248523272) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823917) (lf 90170020102166) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046280383705464964) (lf 878300893584719896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 864774696573861912) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 1130531062167699512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 14496235568) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252030384833748998) (lf 864790095440904244) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 3825655861) (lf 810743595673223214) (lf 3825655861) (lf 3825655861)) (node (lf 137453719142602) (lf 1098953083654111240) (lf 137453719142602) (lf 137453719142602)) (node (lf 3187075) (lf 1153056757825585222) (lf 3187075) (lf 3187075))) (node (node (lf 532497) (lf 123158389325902) (lf 532497) (lf 532497)) (node (lf 12819292335) (lf 7527136373262611120182) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1008885487811280912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1130485979774369812) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 91270471270436) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783705509597364358) (lf 954870333587488792) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 954846689524039704) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1130531063107223622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913369) (lf 107764488110136) (lf 7986913369) (lf 7986913369))) (node (node (lf 1253401) (lf 100066497511478) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8855301942174068244526) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 135249057988616) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 134156391448686) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 1135030259721961539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8855392018564662329398) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 8781623034677966864398) (lf 7986798631) (lf 7986798631)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 6346364587667236257808) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 7822320312737077985344) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8707601874500905631764) (lf 15638257831) (lf 15638257831))) (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34637904994343) (lf 9298113855443775946768) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285601153092) (lf 1130511268542185492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 101166076067876) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 1080947480969371672) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447589) (lf 8855392002071987912728) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577667271) (lf 16846094424) (lf 16577667271) (lf 16577667271)) (node (lf 7852597337) (lf 127555697705016) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910025) (lf 1008913531129298998) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 8855337970971087274030) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 9076870015751124008968) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 17181884534) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 774698305979777040) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 8855446067257749012544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145161) (lf 9002839851673342902292) (lf 16175145161) (lf 16175145161))) (node (node (lf 110511187435657) (lf 819744752043212816) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260774) (lf 7084333434206809341976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 1130533259848810532) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662171696) (lf 11140464678) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 107213927071788) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 7084369473998944649260) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 1130534364192292972) (lf 6510288969) (lf 6510288969)) (node (lf 14020088509751603462204) (lf 1153055657374416952) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462613) (lf 1135012670153392192) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1044912086343614476) (lf 1990885) (lf 1990885)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 8264952072126085890064) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259986953) (lf 8855446073854818779212) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 8781623037976501747732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020005381) (lf 1080953530431176720) (lf 3020005381) (lf 3020005381)) (node (lf 11216124835161333678124) (lf 9297969744653746339864) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972369429) (lf 138001863180336) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 95668451000366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 7822338316140471222316) (lf 135802505322647) (lf 135802505322647)) (node (lf 761931) (lf 6124994647185017716744) (lf 761931) (lf 761931)) (node (lf 1720439936224313406) (lf 9076770969544670511172) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 761869) (lf 954875276826345539) (lf 761869) (lf 761869)) (node (lf 1135012671898681516) (lf 8855355988668131672116) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047258181) (lf 134149814779916) (lf 7047258181) (lf 7047258181)) (lf 3522863))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 9298023783451228373008) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1130493675819008012) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 140747555078166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863553039) (lf 864774695835664408) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 7527172385566955733016) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510599237781) (lf 1130512371275055172) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 16509747248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893319) (lf 954870335466537012) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 7527091332868290822190) (lf 4362543157) (lf 4362543157)) (node (lf 794717) (lf 107761266884616) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 138551552344142) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 9298023804341949300790) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 972855590743572494) (lf 16443547813) (lf 16443547813)) (lf 3309881)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 7084234350616960499728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 918839882334961728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 91269397528596) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205143287027277830) (lf 3473791) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026184060943) (lf 6420241640352802766872) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 1130537656821645332) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436268774) (lf 118758262374436) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025301) (lf 9298239960631389061144) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161600663) (lf 16846323828) (lf 14161600663) (lf 14161600663)) (node (lf 1693418338862825560) (lf 135252279214136) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1677893641) (lf 918839888039215168) (lf 1677893641) (lf 1677893641)) (node (lf 1564861) (lf 8265060175009817395246) (lf 1564861) (lf 1564861)) (node (lf 15101296856) (lf 78074720927756) (lf 15101296856) (lf 15101296856)) (node (lf 3391773) (lf 9003083083436616695896) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 9297933711458680799248) (lf 11208532105) (lf 11208532105)) (node (lf 43435608825863) (lf 1080973869248528456) (lf 43435608825863) (lf 43435608825863)) (node (lf 13355938164705535279146) (lf 1153029266679037972) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1138699) (lf 864770297789153296) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7822203197156533583896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 140754334023716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419363561) (lf 101166210285606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 1130538762775740532) (lf 14564368585) (lf 14564368585)) (node (lf 141304224653533) (lf 8560181070686570725444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119309428007063) (lf 109962102161480) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 9297978767246163886132) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 140746883989516) (lf 1990887) (lf 1990887)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 7181033515) (lf 7379517363785671557136) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 1080987063388209230) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 1153049057888632852) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 819738700300075032) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 138004682096688) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679221) (lf 9076870032243798425638) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087049461892) (lf 1008901984982138926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 1135001672419491884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154291384394) (lf 90169080578056) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141303419248833) (lf 129755660517446) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1228942) (lf 1080976068271767619) (lf 1228942) (lf 1228942)) (node (lf 532543) (lf 8265096207105371308084) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 8707836057283482812428) (lf 7315693605) (lf 7315693605)) (lf 3260721))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 9298059812248247402512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 16845471756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368015970476) (lf 108861718052886) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731956875) (lf 918817891968114712) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 8855337958876459368472) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1130533261996294212) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1099008059235991600) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 1135006073083625524) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 8855256906177794457646) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 7969885227341442498568) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 134155988795496) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 1080980471888609364) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 8265042165009354391606) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 108861181181966) (lf 7986815079) (lf 7986815079)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 7822104113566684741648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111747322053) (lf 9298077853035035983936) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584161895) (lf 1062930883168043028) (lf 7584161895) (lf 7584161895))) (node (node (lf 10268778631) (lf 684626312694005776) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 7527046284777389129752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1130511268676403222) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 134151425392676) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724123619464) (lf 819749701120606252) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254427451542) (lf 1130537661385048152) (lf 135254427451542) (lf 135254427451542)) (node (lf 1693417238545760312) (lf 9002983986652628320312) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945329673) (lf 954868685058244672) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 1008901980485697582) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1153002877862707212) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1153056760107286632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 8264925050528321617936) (lf 15637733513) (lf 15637733513)) (node (lf 15503794375) (lf 8855446071655795523656) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 89619861979152) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 6715425574329711493144) (lf 35737416622097) (lf 35737416622097)) (node (lf 7718215763) (lf 1130512369261789222) (lf 7718215763) (lf 7718215763)) (node (lf 140753663541484) (lf 108862791794726) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3556941829) (lf 1135001675037114412) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407757334) (lf 864785691690139692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 78074452492296) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 129755526299716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007049) (lf 954873085252239432) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 7822284277342989189172) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 8781532961585907662860) (lf 1925315) (lf 1925315)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 8855256889685120040976) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 9298240000213807661152) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 1153052356423565332) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 783715955561054232) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 9297978751853001097240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 1130512370469748792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1062950674377408560) (lf 7852433461) (lf 7852433461))) (node (node (lf 1252013892092182534) (lf 1080971124630487086) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 91268592222216) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 17181491270) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 204817) (lf 1135019269370642508) (lf 204817) (lf 204817)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1153055654421626892) (lf 15906709733) (lf 15906709733)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 8855355968876922372112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1130494775464869902) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 134150485868566) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 107212584894488) (lf 11745239183) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 8265060162915189489688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 140754334285892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 140753461166128) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 900819985864613942) (lf 12282159239) (lf 12282159239)) (node (lf 12953526453) (lf 864786791201767470) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 134156257230956) (lf 3260681) (lf 3260681))) (node (node (lf 10773348927599370608674) (lf 1080987066810892384) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922744) (lf 8855355989767643299894) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 6420241635954756255760) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1135012667535769664) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145191) (lf 101165002326036) (lf 16175145191) (lf 16175145191))) (node (node (lf 110510650499205) (lf 783715955024183312) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943849737030778894) (lf 8855211858086892765208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 1130537656955863062) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 9003074047650059616292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731932296) (lf 900827139401121836) (lf 9731932296) (lf 9731932296)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130534363923857512) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 1153049060304551992) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 1008911876090257472) (lf 5973155865) (lf 5973155865)) (node (lf 2056371) (lf 8855392014166615818286) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 9002749775282748817420) (lf 843843) (lf 843843)) (node (lf 3277089) (lf 1153056760509939822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 7084360451406527102992) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 1080976068271784012) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722712141) (lf 134150351650836) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167489035) (lf 954870333050617872) (lf 5167489035) (lf 5167489035)) (node (lf 62126769446957) (lf 810731501045317656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1990867) (lf 1130537658029604902) (lf 1990867) (lf 1990867)) (node (lf 7986913395) (lf 129753513033766) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 9298023798844391161900) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622395033) (lf 8559955857719852957704) (lf 123709622395033) (lf 123709622395033)) (node (lf 210014640652382) (lf 17181474884) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667656) (lf 1135017065582231619) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980123837) (lf 7822320306140008218676) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 118756651761676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506477))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 864770298527350800) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125705) (lf 16845438984) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091597) (lf 7305658333195195957270) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891648401546) (lf 819744752580083736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 7822284261949826400280) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1130534360702631992) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 15570108464) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252030384766599174) (lf 878307492533633076) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35737953558553) (lf 8264952088618760306734) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 140746615554056) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139))) (node (node (lf 794641) (lf 131952334995534) (lf 794641) (lf 794641)) (node (lf 1564855) (lf 864791189248278582) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1080943082922950672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1130493676355878932) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 11006246948) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 1008895936929988632) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 1008889885857792024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 1130534361642156102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 1153029269094957112) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677910037) (lf 100060793167926) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992472) (lf 9298023799943902789678) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 17180983304) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 135255903092846) (lf 3244301) (lf 3244301))) (node (node (lf 12148121765) (lf 1135030264486920288) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 8855446061760190873654) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1153052356020912142) (lf 6912794663) (lf 6912794663)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc06d43038d5a17842328467014602a418186690e5e405c11982390b1e428a6f9d099021637cc6f887071bf1428e39886ad2146429c85d5099a1323b7a85dc27501b602cc1528694a02f405c82a50b983e2094c01550b39f5e42a61be8146a1470fb43ac50958c021a3a7c8c32504353c661ec83f09e2700742df44318bfe0ff42184eb99d721c243838f189d733c943868f908dfb182c34744e58dfe1bf47894303a176178418186ad09ca3ae430090911dca1bf476e4eb989ca428c76f44e589ca16bc84a4d5980a20522272d0a3216642a42f084031ba2139485e8d5889cb100c2f08dd109ca17ac84a4dd183de18342df44e58606178424c848f092a428c85d90a9216642e484084e49ab337446b8806b1ab1374602e805f1d7113966ba84e51ede3af437e8f5f1b9a14147384dcd83d2061c19780870436364634b877089cb100c0168031005e36446e8812709ca1bf40a484270a6e373285fc08b20eb1dc43aec75d20e942e6684855ca153199c35690a90cce1ab485c8752a17b182c84a50b9877a0fc424c86ad217142ee85186ad202e42543008f70a173429c85bc23904e9292e85b8a4b0da2291285bc6d30dae2a1a85ac08b0f4621dc3b950b38c024252851c3030d5a405c85190948f9b21a43e650b18c3a0864857c697109142b643a87c8a157424c04588750ee142a67e08694a14f094434a50a3893216cc33384030d5a428c3a98695077a3f04128827500a603ec07c81d1005604a41d18d0f214b1bec68850a38c1a199c35686951f82428612882a4a13f33841778c8ea13b134c84dc87f105321c441450999dca1bec7735097880611940238426a12b1ab434746c58b7e1c6c362855ca1270ff483ac80308650c0e2ef86ad0e5219a4181849920ea19aa848c4630c51423e1b08ad6a11b22243f441fd83ce409c0fe508b879a0faa437c87f0e261d9e3b3886ea1130fec208508790ea200a842c1e703f1420e0ee81d715c542060888dc0a0ff0764532507d80de02b283dc10d0226368a700c18f030e066c7005079854a1a4a270c6010c510c0e83c86ad0bbe1ca433586690e521ab43a8858b0ea60ef42ef84e1093e156c34a900f1f823ffc128830289c3177c24986c30dca1b9c270855d07363eba361c71b0d8541e635685df0e5219a43a890778aee163a181c6e706060e8a83ac753077a1a548078fc11ffe0944373830d04e91b0e361855ca0e70bbc2e4803b03f541c63718738a0df04940a4506d83a20f8434a506b88f2158c244506982d6075206fc0df0022038a7e9c3df1fa51b7e2bd8417093d1b6e36f86db0b7d419e1db864d0e4941962b0851d0b113ee62b786451f71418e0eb81dd15c11cee2bf873a87f319e47c041518e321ce439d86c10bbe16fa0a5c14b002605421fbc3f9071e0fda830c05108451d8600687610ebd417e31b8480a0bb3ed441c478b90e21e2a82dc5db084141662e481f89d670b841d14eb19d621c047594ecb8e1a1c0c765505780a2053282ad0551e0a3c1c3808f0ea0ab41547af87051ee1415638687031ecd414e25d855ca0a3178424a8428a09f094413a485b90ea216a826c5e900a610923ffc8370ffd412e43b87a2a093181482347ab824a013c189814c8ec71d8c3d55047880a10e2820c40520813f2e100802a90433f2c41050458c621a3a821c81d10f141063098438a07f07bc1154143827e050c015503d8b6a1b9a81dc251055540e62bd84f6a06f07bc309822a8eff21a43bf5035877e0fd240ec88910391e1642e878490af21a442b50338d821b923eec577093d1db63b687dca06315e41e1902f8e321cea816c8770ff91da63b48820a05721f43dd50299f6e20ea813c7ff106e1ea2812c3bd1fe9408e3ec88710f2140860b581bea03f1ff443b884aa03b1b4c1d98722a03718c43355007a00e1a9a80cc7d910e221fa80bc6090d1d221e44388890fa9405612882a6a027180c31450118b461be2807c5af0b6a1a3a806c5a30b4a1a3a7e1c5851f85402e3b58882a013182437c5007910e222443050059fbe191c44086a710cb1da44324fdf876a3f7a801cfb510f140062c286790e7d3ffe1de83f09fdb0ec47f64ffd877a3fee1be83f09f5b0de47d64ff983e207cc1d14ff7825200aa7fac25104f53fce3d688750ff53fc623f855c9fdf1c641e286670e791dbe3b787df06653fb62b986d30e453f661e58fd88f1f21f43c74feb8eca0faa7f4c1ff078209d27f3c0fb03a504ae09581d08faf21f43eb4fe5880e10242ae4fe385a20bea7f0c07d08713f7e2b986470e493f7612883c107451d967db87f48a8f0edc32386a710c2218c3b78765103a21ec39285430a8d3f6e0ec81dd14213f6616883329faf0dd40df4fd58ae61c8a7e9c16903a13f463d0869790ea1eb234ac6950b5a1a5a3fbc76d0fed1f1e3b687c69f9f19ec37987409f9b19e42c286f30e7d21063ae88410b413f2e433888e9f931d147e3c29b1f8b223c3e2c8670f893f0e33c87449f830f643a94fbf853621843e0c8890f813ef6092802a9f7712ec27c4fb98d4e1c944318fb790fa21ea7dac889110d3ece1c8834c9f63221c447876f0ed221e441087250a8f151c2574faf86ee3eb61dd83f09f570f0413b4fa9910e22243f9476b8ed61e527d3cdc31b461a7c6e24fa5815607027d1c2b90cfa1aa27d0c47d0939) (ReplayFast.packedGroup 6 0x3a548aac6af1d35454e1448218a2a3017c1fe81a10e0a1c2c0478e9b1d323a5c3bd86c10fe220348a48e7d229a10cc2fb8e95229f1abc10f8694a29b0ff4804914b9d2a17dc219514987fa17fc21951478bfe45161fe9074a24f3a34747805f1d3244fc40188750ee2449a8a1c5ff03d20ff480485b50d2210cc140880b226e08628a0c04920dd44fe1fe90fc9b4f0f7c6d3513d801e007c2f284e9084d44ee8168804a27313b4187814ca26f20dc3da5135887e0fec30e869b0d3a3a5488c913383d2086c8828219063e3a641408609201216d434851318b6a1a62897c5050ab9001e8438848800b01ec73e807d1d1a17fc03a8ddd00020014003912d851244ae10c9119a2321eda894c0351d16118c747843b224a449e0ce808ea24b044c73f512385160862890c5b50dc9447e1fd85d1099a104a88ec223043e11b423991159cfe353c21d845908c63a3474783fd00be068488a8e950bee044c88dd075011d44663f8880d0865445e179813aa22b353c74781a100be39fc1518ddd0212023c3bd87f1101a353c02f83fd1d1e10cc2fd8e990df21b04889c70b1d2d444603f9040a21f14c4886c4bb0a2d442e36085e50b7d44262678412a20f17942749096a20b0cbc87b51038e1a1c1c743830f1d2d4406019802f1b3143fe1fe843302ae20268758808a1fb17ec21950fb909e02341a9c8370ef10d461a8839706a543e6020811521b901860308156801b0184058800ca0e7079c83950f783d243c287ac1e90512086407687b10f0321a43c050f383d208646c8808ca1e317cc033821aa1df07a409181830646086c876c15b0f6643ae42e8788863b01e421c4319863a0e4418c50e98aea163a870c16b0a2d2c965928bbd076e2c72592c3ad074e0ea459246ed824a051a374c5750a72163a339c6ed0b4e1ba2337c6730b4a19ba802c5790f7b1d242c9446590ce1ef2181c6d30dae3092071c7530b29028e126829a81330264181846508ce02ac0519063077e0eec07190e1200a436a870c6bb0d7217843188671082e126437690e081c70eec1df83ef01c540160eb90048a8f19e4160854690f70a6c43d887d0f8543363188690a00b077c57f8b0d153a19e416090049fef02cc06c47a38d821b9a051c09908ca119c2ca80a30e9a0fbc1dd80e3a0aa371c36085e50dcd028e04c830308ca028c05580e3071e0e442c785750af242f40e883c70bca17a4837831881c70c0c232845b08ce028c05480ab087608e407141f9871e074a04cc30308ca116c2338099014602a405587a31fee08e487481f8a14715e43a94da786360dfa0fcc43b01c7038c2bb90a281c7100c85180e30aea42f482885c10bca07e408890cc83f307e46d350e99fee0dcc2c78551217a169c2d190e78df2144a7fbd0cb0806428c2aa8577217a038c2d585a30bd2426482a824321ce07441a4822b05423fda873c3df07c208aa872c3dd06953fde07c8ff70745437e2d185a50d21435e40b887d103d1eee86f87ba9b8f371c7b78f5f0e163c1a840c5f10be63ada6e3cdc71eca1c247824dc78e1a1c1c78647a388ca119c05590d71b8d07e608890811b3236ec6e185f103ce0ff435182690c3a212c424887710ea1e8c40181f9000210ca6e3d06307b60fd47d783f106e6439408890811b7e1c1c3808dc71b92179436086e720121ca43a58fa721b543968318edf1dba433438085e51dce1b0437390090e521d2c31c90daa1c704940a64da79b4e36943838daca1c3433408890811b7e1c1c6e35099a132363c0888de4a1af02ac86b83db20c5435e18180a30152435a86ec0b301b9436638c8754a1af0364861c0b303a5423636086ea8c733b84771869d1dbd0c0e2328467014602a405583030c720ef486183db07ea3ebc1f8823906e642340eb81df0d36435c13a827f0c6a09442f08ab10576438486e8668a1af2b0c86c90d704ee105c128814b160a2ac409c82bb1c2943863338750a1bb1ca4866508d877a0f6c1fa90dd21b209d4125825121b61d2c0eb81df15622c345618ad307aa0ee47f682d1071a423443c50df90fa222a86ec6b521b7075c0ef8b0aa1b3126486bd01703a543560f790d38c2208aa861c63908ca028c0549077077a430c2c750d187b240ea866cee51dbe1c1c76e50c3880615d4861463988ca100c05180a9015618e4866838f0726428c2ba8577217a074c82885e9202e09e2867c67d1f7143362328639014602a4201858f0aea15dc861d0bd20a217a486146398156418a181c465014602ac18185a50c72418c85190bd880642f231cc3030c6218e41de82770472432e1ed83f0a17b15d42bb842886070c0c23285950156418c85dc3bd1be70f6c1fa43038132028c05483031be60ef485d839907e208e485e50c991261fbe1c687f90fdd431e19990c5911a1f8e43887e2a17b0ef413f840321720e841cc90c30922125c095c12b0ab942ee6f983bd06061194233827704720ef41f883d90d32182482a4df388ca02ac6f990a2a14f168c3484df38606119422d84670806026405180a90156154485390bb0852169c2d185e50b5617a486183c1217a37ca861c27704fe094c06d4df3a0aa0dfc1ef8df303a205c401590b9016609e285ed0bd0486430637c83490a2942f61bf833f0a2942ee2bb9062a14f15d483150a38b1e418e0ef9062a133042c0818da2a02f)) (q (ReplayFast.packedGroup 6 0x1bb68bb8e5d046e39f48ae86eca25b3a3489b9179225a39728bdc6ff1d2d44b66cc8e8707fa08dc73e806b0dda11a423386251d1e3a2c38587051d2e3a6c74c912d0ff621d44019148a25b00e42088413090a130c8718e928ddb36643768a11034a45ea376ce7f013a02948968ddd03963a1c73f83e915b23ebc376917b83863812896c5ff00d607a41fe912ca2f345dc74640918c0602428bbc0691d0e0ff411b8e7d22eb07a42ff83232232086a89bd1371d1945c637f8e98a26f08dc89b91711cb945ce10c82cb215b42b43d651719cfa17fc03581e91d0e39fc8ae84691d1e1c143858e991d2e1b0488a916b04320c7c145916da0123a5288ac5ff00d644528aece8722ba06b474787050e163a6474b86030d8205bc37c515d9d0e39fc1f48e7d14222b6408a8ddd05122aa41ec83f1227f0e4c15251379cfa17fc0358e8707fa103e191840ea24b21d43c34197a24a065a894c32304351cae201804d0e55449e2538688868313ac27683411d15447618784ed0dd543f689f872d1f2307a47c850cd8c5a193a85fc30f029542ae07f80fca11b048c0ad5075897a1572399c3fd065e43f48b5872da26e202a395c4990849166e24b916e8a1b176c8b6445d8a1a157222cc5ff07fa0c7c207d11922d50c462688e96832f3a440cb83108683174474b41978b3a165c395872d08ba3a3c0cb83411d321cb422e8e8f046a1c14743434585020c7c11543418b2e1cac396845d1d1e16741a081979cfa01740cb4341a11a1cac396845d1d1e0684047859f0ee621dc3fe81ef0b821cac3968605080a329431484591d1600d42e88e970d8216fc31a840f0df20d041a283a2881f17042cd87330dce1b941e084c30cde120c207472d8b2e3a3402f90750e591f9e8228e948e5b3a3439585c10e5a42ac73e87e71d16100c02f85c11cfe42fc045802d220212648948424a17f16742cb8779106e1ed410c828105163a5435590cc8fcf017c01a87e7011542ae84681ef1d1e3a3402f808122391cb602f859b0b2e458c85f472b9d26173474584030e5a1814395472d8e5a3a3283ac6032156449a396c05f1d26173474585cb1d2e17043968e8f0fce067404747e78b36165c83a472d8806118c274914b084e381402684f183863662188ce9106221f9c22e8e8f0e5a3a648ae8e87046a39f40f4805d0bfa065e0cb8779106e1ed410c84f10502181473f828b219a3a528b0c1e900ba3e462fe8f90a2bb1174747872d01231c1474c408f811e0004048472d88ba3a3c302840522ba39f402e81970ee621dc3fe91611d0e13bc396516d88b218a28aed08d22da016c8ae516d88ba3a3c0cb877310ee1ff48b0c6050bae1c2c74d8e970d62438c31484c308b23a2c8a6c3fb006a104a278c6ab09e11f9e74887e7062144760d0808f0ef61fc4406914d045644742cf8628a29b181c1fe84330bee3a543558631043e1a4a8a5c40322c11f9e746805f0fce3a1c11a8e7d03d217fc8a5916b04320c7c8a39163224e180c74d86b1228613c28a3c05f228e022a8a5c05f222b0ff488c47e780be4544747916301161dec3f8880d0fce452473e47e780be4544747916301161de441b87d10fce1dec3f8880d0ee621dc3fe83fd0bae07bc3039115063e0d8411582811cfe0b14165825b0d3642447458411090619b4318914aa22b181c8b183fd0bae167c8488e8b082610442618483222a3a6437f8e971d361ca4890d1210cd14456303859f1cfe458c88a818b0a16397288ac3fd0bae4244745841309863a6c8718e970dae45b2871c6c10e521b922cfc6b11d350c467488e93229a117474783111cfa017488a8e87032e1dcc43b87fd0b3e412422c8e8b07f600d42098411223e133c27784c3090a3a5c7028e991b320c3c19780491cba069c87144f19d2a0a2c73f44ef87f613c20cbc405194a023c0458197005a00d48808e051d1611642ed8427084a12ec277916f892215722cfc05d03d21dcc3bc8877106e1ff43da821b0b3e17f474c904908b23a2c278c0350826447c26784f11d2e0c3c702511588ba3a3c02e81a1011e1de441b87b500ba1c1474d8e99222a0c8c8aec5111cb944560f4821b042a17e41408e950d5e1a52188c311211b08d474343119d260c4473f845d1d1e06843028081208e11643128e8b006a02443b9877910ee20dc3e887fd07f6445212bc25707451cb6745872b88b210e2278c0350826447c2618e970bb24232188c31f08ba3a3c0d081ef0c0a1014382870b1d363a6474b834906820d142ec86c11cba16fc02d808f0ee221d43c3815b0d8232940918e0509e214342ae863b07460c4439686e689e313c439586e4a29f07a42fe832f04351176302840508ba10e28a6ce911d1a4574748805f22c6022c3bc88370f6a453418f916b1cfa45bc2fb8e95229e3a6a8b7c05f1d2242ae8b190aaa2db0fa41b6516180a245828b5c1e90bfe086a8a6c05f22c6022c3bd87f1101a0ff487e914d1d3144561f4860703de39fc115828105960b1434d86490c5244542088e8aa2d3130c27584131d15453674d914d22ce17dc74a86af201d459e1fe8432a2c700b401a803122c54596047808b030200b401a91639c0a3a2c27584030bb645862318426a2bf13ac837515d9d1a3a3c8a88e8722ba08d473e515d9d1e3a3402f819d228e023a8adc8370f6a08648acc28b22af) (ReplayFast.packedGroup 6 0x1eb443a87c9058e096c06c45999d0e39fc1f4869b22b213c60f4917289df17fc03590ef1c0a0b5e27991128017002c746428d8bb60b5a115d00d1d29002e748822b0bb23a5c0058e870a1645c2115c119032e353c00581ad1cfa3a1c73f85ff00d607a41fe800508763a441158ddd051208643db87ad0fe221d440687c9051a13bc314836d8c023a54188c4a708690a3607f8105015a01046cc422b8232065c6a7800b035a39f47438e7f000a10ec7488ca504560494021914306221eb443a87c9051a18a42d885b3005602e489784e71d36162c2a0431180d61e02115c119032e353c00581ad1cfa3a1c73f806b000a10ec7488e050a163a641928f910f5a21d43e487e5045603fc146862907d206442d7860106da3a5437f82e505163a6c74b86e705961ca434f8e92845702b402084f082bf02b4044c11509e1002e08c81971a9e39f47438e7f0bfe01ac1fe800508763a4472e832309fe1ebc3d687b310ee21d442e87fd0f061f943c4822b0b82176c2ec85d71d163a5c74980891c0a450c07f83111bba43d4005815e862304546cc818907d200e4242836d0dae1052044c5d91d2e176c7458183062200f4044422b823239f40358e871cfe397427f87b310ba1e243d688750f921edc3f8880d032e353c2ff83fd000a10ec748822b06a243bc21a8e050366010c8a180ff0b32377414484a709de138474a45998646001421d8e91051a18a42d885b30c02062474a815b051604848bc8aa48457046473e806b1d0e39fc72e84ff0f5a21d43e4800508763a44301862904563774144850d821613be34d83e9059508ae72e8e870232065c6a7800508763a4473e8e7f00d613fc3d688750f92180c314828d228608aa146c69b01fe04546cc83e905960b34145826b1f823a52115c1191cfa01ac7438e5d0bfe43bc70241978102090208cce9102323a3c115805f0a1904660028e91088a1432006cddd1cfe3a4430381ef1d0e0ff4002843b010211048b1810903163a2c04384030bb642443b988770ebe1df43c18197084e416c8a5804d090638146cc8119024602c400680cb117609ac09c8e93114219548858318845739fc7488e870456142c74c828d068b17648bd428d9d223a1c00282371a9e1104745828d032a381416bc4eb22950a362018e91000a10ec30382371a9e458c314869b03de3a1c277842720b601342418d99021e021c3b9877910ee20dc42a877d0fa61f441f482cb068a1bfc34d8e9b0d621abc7498e950c5a09ac32786510592032c16685990b3a0ee414682851faa002c1b3887905ae165e44487e9071913be2778e868a1b08dc6a74327864e001421d8e910882458c0c58e8b0806176c2778427229601347028d990246043c0ad80870f1221743bb44ef89d245ea115ce7f1d2208dc72e8e910c0e07bc74380050876353c220916303163a2c20185db21221a6c08980870ee61de43b88877106e21d43c187d10f0e065c213914b009a3664277831f04560a042cf912d059113be72e8e0502463a1c6a7818b02b5065e26184eb09d2381474b80898246445a002ce91032e001428680791bba01cc6a7807d1cba01fc73e80571cfe4594747818d02120224047832f0ee61de474c8877106e1ff43da91510b2e17e42778e951d1645541a051659cfe04248b28779106e1ed48a885fd2237141c74c450d80fa01cc03f8d4f00ae01e46ee8e7d1d0e39740c58323011239fa1a0c6050a1902260f481090512023c6c88214800b065c7488089047e00120abc341212e3a2a002ce91032e353c0ab8e7d1d1a17fc88d80051cfd45a61e0831a800b01d46ee8057021245443d688750ee2001404551539d2a18b4749515183d2454a88dcd4f1cba061c0ab8e8d1cfa17fc1fe80570866200c43a87711cfe353c207c113011d0c462ed85d906223a2a0abc23501133a3404480711cfa17fc743806f1cba0ff402b840e81133a1c74680571a9e45dc0448e8f0342055c73e91751cba01d46ee81071d1a17fc6a783fd00ae446a0abcd4f00ee37740838e8d1a9e45dc0448e8f22a23a1a044ce8700ae022403d80751cfa37748b1819b0bfe4602044d1631d0e015c72e8157011239f20abc18b22fd02267438e5d0316458c1fe8057001e006c03b8ddd020e02243b9815710ee1ff40a4834122d1055e702812300ae1dc443a878702ad45de0b69176a30343cc1448e7ea2eb0ff48ba5177a2ee3a328bfc08d1b2213fa8bbc1bf00ae3a1c72e817d1a9e458c0468779106e1ed427f8e7d00ee073a27fc32322d5065e74881971a9e118427f5143836618d602180ac89ff13fc0cb8d4f1d2208fc74686351d0e0ff407f82371cfa39fc0f4806b0bfe45dc05686210c4e43f474c8433101620dc3da916b04320c7c14591431d2945f636086f8a2ef01040888d988c6b3a348bb816b1cb913fe0cb8d4f1d2218d4230c4050c0a118421c44fb89f6154427f50fd80d643f28bcc0f1005545761de82748c6b065c6a78e91047e18d289bc17f1c0944b61358e92900f100c21346359d1a201c31a4fc18d563a4a403c2371cfa3a1c03581891cba067c74791150f033e442858e988c6b3a3431a912c8ddb1e0440346358b823a1c11b8e7d1cfe1bb4310862708d2119c05580a91d1e3a2c44c88950b9a17443828e931d2e3a6c74c87290d8216fc31886351d2a0a2c5048fc1054d))) (q (q (ReplayFast.packedGroup 6 0x5563998e990246000c2f8800b220e1b0474585c7007a055418f916d082707a43f441558006171c3998e990be20ff487b81550f5e44d443b8e930ffa177c74d84130986438a1a0ce051d1e000c1a0840e8fd30a2c35090b08d7b42bc30e4341801639fc74781e9000617c41fe91071d16171c01e8433100a202c43b883710861ff442784130c3a130c3518e9b1d260d042ef87290d7a1b923f3c4ef0fcb08cc00547d1817203f2277c4ef0b391e0e3868e8e89df3a1c0018e8d00161e0c21f8e8b220e13ba3c1c7831cba1f4474347d3802203f23e8c0030f0f142c16b475d8c3a1d744244185830a18720aac155224a21223c1ce050246000c74685f121fd1e0643e88268efb0fec2e391088b3b16747474779824e1572315c1e9052a08621a0c00307f6171c20885a10c3a120c315869b0c7e3a4c2ef83408eef0fec209421b83d2086a328c1e90be644a22cfc69b0ea50d2603d81ef0692434a005c00b1cfd02462ef90e28017167c6a7800b0006185412280030b96024474686510c261d7e001870722fa3a5a328c651000516762ce80028123000c22783fd0be2017c219819d0121194619e85cb8e023a622cfc003001616763868e868b3307a489144ef8e123a5a271c6fb1d2d115e2f991508873171c2f686a10c39002e0058e8e884f043c045440f9d2e142c37d8e9886db000c2f8916685af1c0c74c418580061a6c35186a10fce3a4a005c00b1cba142400186150492002c72e8d4f1d1a017c00184470be20ff40d781850866200c43a8771031e3814089808b005a00d48af8e8a830b017c16b400b9a9e061c6a7805b0006002c21d818508ae3a2c1fd85c7006a02343b9877b10ee1fc43fe88510822120c88d800308ae3a2c2e3843b0bde187437d869b0d461a8474d8e971d263a541a2c5df0c620d063948668830b002c21d8d4f00b6000c74683fd0be20612005cd4f00061854122800b00b60b5e00183fd0be2111c0c2c4330123000c223880310ea1dc420740578d461872005d1111d190016091818502b5000e748800b0c0a1014002843b000602446a740039d22002c3028405000a10ec0018344801b364404340038006003402e8e9100161014002843b194a0cbc74c82d71d1e112c0c68e8b0bb60d0434d8e7f00ae003c03c8427084a37742bd810905121174248848f1b324404749808704d61de416488370fa10c9e21d90468007000c73f419789c61572001ce9100161814202800508760c9c74c81971d1e000c1a2cfe11cb9000e00681e900ba17f410d87b310ba1e243d688750ee2000a0cbc00d03d201741938e990bfa086c00585091cba061c74891630f5a21d43b8800d00ba065a193c00b001a01740f485111cba0b5c747805700f2377414482150f5a1ecc43a885d0ee21e24006805d0007002c0c6805700f2377408480870006056a16bc50700150036748800b0c0a1014002843b001a39f2115c06721dd060e202809180e610e202bc00b000a10ec8248e90801b01fc21c400b801a353c005823f1d21002e746800b001a353c0388e7d0bfe01b46ee806f1cba015c1fe8e911d0e13fc3db87f1101a060c747836d0121060e00580711cfa01bc72e800f003e3a34002843b1d2210f474585db09de109a048c00b001a353c0378e5d1d0e39fc0368ddd1d2202447458095012e441c1468e971c0a0c6417981830216282a048c00b001a353c0388e7d00de39747438e8d0bfe01b46ee805707fa3a4427f87b70fe220340488e99086a129c74a8345000a10ec74891550c51024600580571d1a00346a7806f1cba01c473e84ff0f6e1fc442f806d1bba0a242ff8e910122175c3118e930456129c316869f0d110246005800d1a9e015c746806f1cba01c473e84ff0f6e1fc442f87af10ee210c0368ddd051217fc0f4801d003e0ff4002843b1d2218a404886bd0d823a5c2e885a11d361abc358915281231a6c2df862b224e455a006c00b00ae3a340028e91088a11047478e8b22c60a34702800d0bd6181c30086031cfa3a5474c81e91cfe0a2c08c82191cba1eb403a88751bba1dc408482d6801b002c02b80051d1a111474784411d163a4421d85db0c52003473f82351cfa17fc00f800f084e137c212857b227a3a5c0488e9a832f044c043409183d21a6c2418ca50d5e1ac474a8e93051618b42e582190f5e21dc42a864f04d645bc6cc400d9d0e001474684451d1e002c02b8e7f032e01ec03b8e5d064e003474c400b9d1a0014748800b01223a3c222823f1a9d0246748823f0121143613585cd090a4332048ce7f000a3a446a7805f0882458c745828d1c0a02442f586070c0239f474a81e9051608643d688750ee2044c16bc18f010d046602f818102460462048cd4f1cfe044c73f8d4f1d22001421d84411d16176c11a8e7d0bfe07a4314828d1c0a458c02f818f0121057e85682c882330cbc876916a8123021c8ad877880173a340058e91000a3a3c21e8e8b0bb610ec20184451a9e011c2138e8705ae3a1c7478e9101223a1c08c8e7d1d1e001421e8e8b1d22176c21d8e7f0bfe01ac0f4862902be377414482190f5a21d43e4850c82bf001421d8e8f087a3a2c70284451a9e011c0af800508763a44747843d1d16176c314869b1d0e046473e84451a9e011c73f85ff00d602941f48599022236648ab80b30bfe01ac0f4828b0432) (ReplayFast.packedGroup 6 0x20be2ba84f6905b15dc24e48278ba21dda40dc6af0c51206689d916688af018c22b48178be60862409c5c70c391fc6396861888631fc4218480b8bc20222401d00d09c11ff63a783f68ff32ba40ec8c048fe3203440482188fdb01ac8a447eb8c2243023f4c05b1b991f9e02e90f2882717cc20940578b86015a3f2cecb1d61143634f850c89ff01ac27f44e58df613923efc1e720b11f6638c90708f6f176c84841f783ce07da0fdc1e703f510561fd84148f5b0d647ec421d83d2087210ac1e9042908660f48218842f07a410b479f87c23f9a21ac3fd0869055e22481568f2f1fe43cb472b907e1caa3cec83f10791e5641f881a8ef71fc43bd4789906e202a3c3c86710311e0e43388128efb21c43ec462f90fa18ba364c87d0d910e3643e838c8ebf21f440b473391121cca39ec8890fbd1cee42e879e8e7321a43ce462f90a618ba2d0c8470b411cde42285a08a9f20c42a747359066153a399c82d0a9d1cae41a854e8d9320bc2a7438d8fd60e32340c52d21d11866035916a863b101418e443180d610c22e5c40720bd167638c873a89e7100c83044ef87b23ffa271c40320a11206201905a88bf1c6c364425983e20962219c4070901083e0f6820e8847100c2114429880610a2212c7190e71108638c873688231c6439a42e383e60b8a1b6c7190e790d161dc8fd48113100c212407f88061082005c07f206d001e201904c800b15fc7f7400380063a34002806b1cfa002c0448233000d0c9e25d8512800f001c743427f82c200aa001c0890006142474741858d361a3a001c08900061c042888e988113002c0c280711cba02240348e8d0c26411c00183451d0e002c72e808900d23a3422f878281130d14005818500e200140448613064d09e613c839304fd0d16005823303090b5e22d9046830b397473e82d700ce001400185f303d2002c1b6843b08b63a2c2e383451cfe104c8788e950f6e182c3f88184868b397473e82d700ce00141a28e8f063e0cbc74c860f0ebd103e307904686db019c00283451d1e002c03990470006183c2e543458016019c00280030a0e06dc74c83450df63a5c0bf836d1c090d160058067000a141c74c832f036e000c87b87b310ba1e240ad812102463814021913909c50b5e0018e870f06397473e8e870006019c002850705ad0226044859c82af00f43be40898016001400181570a0e3a642f783451d2a022473e84131cfd0d1622f80730683182c823408988be01cc82040058016000c74680050112110c21f8e8f1d16441c2074089800a3a34005800306823a1c1a28e8f0e021c1c74c8e9704660cfc36080891cf90d1673f800506823a1c3f38e0502ae000c74685f107fa002c2198e990df63a6c74b91071d1600f42778e7d0826424c74a88750ff6212420880570c3a120c749869b068913be1a086808867142c0024341800a001e001870d0f0e3a3a002c0051cba001c89b4061872e0e3c6d340079cfe002c0218e5d000a05f47468003194a001c21d8443087e186430d8e8f1d16100c88384eb1d2e425c21185410e121bec2d185a50bc2120c2bb8e871d323a4c11985031cfa157424884ef1b31001e72e8e8d0006001c73e87331d320d042e085c50b8e018474b8e8b1d1e13cc36091030dd50d0674680030e663a642f883fd0866202c41b884f0fd1001e005800706810db627690be800f000c74685f10e1a3a3c1b6800702ae000c384870300ae3a5c74c8e9b1d2613b4048436d86da3a32340c7e51d0d193e2f0872a88b31e541c6883f0fd90c46172814c82af002c00185c50b8e3a5c8838e8a800b3a340058003000a3a3c221870d0e021c1c7438e991d2e08cc3608e7d08b20222002c0051d1a002c0018ca503660184188843b087e186c7458403220e13ac84b90611d2e15042d185a50bc2120c0ab85770e121bec7498e5d1d0e3a64281855d092236641198e7d1cfe13be00185f107fa09ac08884ef0f5e1edc3d688770fe221d442a880d0f92193c21a82c90d020a0434c8e9489df000c87b831f10050c4600280611d1a0c4473e84ef1d0e1f9c72e87331d321ff443a88491cfe1fa600185f10826187474a869b0c1244cc3f488098fe21eda3fec0030be2424a3f3c00b0366010c00181252272103a277c0030be20ff43818e990a16397488c86508623002c188834184663a1a188c00500c2000c74685f10e121c0c74b8e991d3613b41b6880b106e213c0488e9300ae39fa0abc04320dd055623f84a280c3002c00185c10b8e055a002c0031d1a381427787e71cfa018422187010e0e3a6474b86c10112000c22185f107fa0c7c19f8e5d000a202421940898006402474a8e7f03d217c41fe828b225501863f38e7d09de3a340018e8f02aa10ec21f8e8b0c3639fc001800b220e3a5c74d86fb1d3238142858e5d0246018418f834080c3000c2f888030f6e1eb43d987f110ea217440687c90f121ff47028123001606dc00185f100c203fc16583e306fe209c74a831101123772188c3fd0621209e88390090b4e1b1c84b831b0a5a0f0c3aa40618016011c0db80ad00da01846ee480383d208643fec28105163a543aec609226240221a0d0ed21ed055674787e71cfa381474683411cba000c2f883fd0e6639fc74c81551d2e17142098e950c121fa43f887b722661a6c3ae47e9800617c40c2c8510309)) (q (ReplayFast.packedGroup 6 0x9d4337400d80ba00342cc4a1f943e28e451182b514c928e615882b91459287e50f922d147140f681e866aa45b0afc51950ef8bae43bc336522b9fa21662270c5d709c10ab602782aca4531dcc043522781922a7a912c06b0825411635686092089488e3059044a443017c8b34dd18c62374219ec33d0df1487e2158514a43b0c7c30c521b8b5a19c290cc7cd0599216642c87ff2111485e82587caa42b01742cc508d80b6060484652138152189c237521181520912429c8530fbd483e3a3832b052d1f662be83c30fb1196e10f8375048d195632a865b0b7d483638e86370ab9482e0f881ef054948260b981790055481e2c185670d91481625d852f09ed0ab618982aca407100c203849ca403158c8d451ff8dba1b842df51f1849a039c8f851fd87be47ee0bd81d0a3f316bc2d186eaa3ef0f7c0b481cca3eb05ac0e751f382d607428f8c2b323df0f543438fc8a3db0f7c0bb81cca3d70f6c3ac51e983be22b28f3cf351aea11047a651e58b4616b433886b4a3c702f48f0c0e50235477e3198432a09b0ea415891de85fb0b44826888705f90ab62f3820e85530ab41cc82a8a3bf093413851dd8cbe12728edc21f06a14766377834c97530d9c1b08ba8a3af15e48b251d58d0e0a6a8e9c6d30dae30d28e1c579238547463438fc70e8d473e1ec82a6a39b1b6417d51cb898204b28e4c3bf0e9a0fd28e3c2b5049a19248e2c0c904e146b63a883f69f6319e47d88fc28f8f0a6c3e384ae8f2f0ed481b86d90f2e22148d651c38e9a40ba8e0c56f0e4946fe37982d121921d0a895c2b522550fce1dd83f2a37b1d3c2c951bb90de0d128dcc71320fa1d0a805d1ad201607228dbc21f054d46d6168835d05f146ce3a583f68ac3158428f8588a3630de41fb504d8b0641328d7c24d056a09c28d6c64d0ade1c9a8d5cfb51f85419e2b79066a35311e424551a7879e469633c91a38b0a401a439c54909ad1db63b68872a3430f3c1f546578cba195c2df519f879e1d0a8cec3d707e9466e1bb83f6a207401c353854b2206218a8ccc37307e1465e168835d22b146560ff82db0629464e7da91918b0641428c7c6f30e25463605281b8a24b0f14892518581a246128c5c1ff062946263038628a30f19ec3a25185819a00aa8c1c1ff048146062f088069fd73fac391517f85a245ee36c91589fb315ac3898fd90e451d961f587650e4945e633c9006a2ef155c25151759f82121a8b9c0d5023d45c623c8486a2df0b448acc3b322b145b629a8594a24b15e4892516b8de61d0c83e8710897b12f409651658a6a163a892c7492249458e3a48594a2b721e480e515985f61df443f8722a2af0ee42b9863d0e4945560ff914b22a71ca413b514b83fe0c5a8a4c3bd20bd451625d85148fb715cc3ed513b8a6a164289cc0a5023944de052811ea26b11e425751338ade1914898c3b90e4944b603b802aa25719ec80351298da21b4c5df512785060cc2892c661205d3f862ba8fe0a247220c3ce8588a2370d8c37990510da244662929090a22f198c889c0d504f5442e2b5901ca2130c3c3395007a00e1d12881c75f091544061df905ea1ff0f847ff4821904212a287bc58521eb11e487150f38c7a122a3edc2d107661b6409c82fb0fb61df43b5887f03921c9c05e863d04f543c63438744a12f425c25450ef8b5a18a280cd01905f543b64458fb72039438e3a28821095d434e18d839d04ed430605e81c8a17f1bcc368858507a61d0c8018344a16315ac3688722a15f1b441a2509790421d1a849c6f31f3d4246389907d8ece2232838c79511211cae3958890a0c320a4269505f87b20fd282dcfb520a141662c2905187a641363798742a0830b442cb5037875e15a4064901f827207227ffc0f703a53fbe2ba85909fcf0df41fb4fe18a5a1642411c0f705551f1e3e388229fb31d9c43f4117814a045a7eac60f03053f063ca88829f7b21fc3b387169d9710cc2ae4eb191021e1c2454e9b84ea09543344e5f89f213d46aac0511015352e10f82a49a8f19346ea40699cbe352c03580691a8d352e72f8d5500ce352a72fc05b00ba017c72f4e99a28a023274bc5d510d13a5602c8109010d3a4e03a8fbc9d2317fc10c4e8f90d2043c85a483781660382086c077106d023e086808e9d1b01e41a04e8b8096047a413c4d1104d3a1e34d86949cff1da439a4e7d8b2e1f5417d4d918bd23642188c5d50621397602684229c0b17244344ddd8bd2014c21445cb816a172a6e6c0350119369e2da85a50dd536662e485ed0d42214c4344d9180a6201a6a7c5010ab904ee09d81fa994b13ac27945998bf2166245dc35506fd2226178888880fb01f482448a18baa4222444c5d303f50d3e16c834e894b181418e413b894a04ea43ec1ad20f921de1eb8fae90eb422480f861c90e301b408a81ad015921a601b82672109219e01e82ef03f5217e03383230435217606a84a082cb0594096485587b23eba429d04b10961872428c8010ec607ea423c06b0bfe1662422c063051217cc278481b8c02206a421c04504f120fe2ea9085204e1dda3d3c3bd07e20e6413d4785a1921d02230c07308c112963c287a6862300fc3bb81fb09860c42250c4a10aa6129241ec5ff00d6421c8b348378546183481f419789ce065a41ac12d005520ce2d68668906313d40a644118af21042328c0670ca1) (q (ReplayFast.packedGroup 6 0x30029b0c3b323814d7e0f681ef04854d762d28698a6b71a5477b5359a52a0aec613532b82724caa9abc20101ae09e23c2c78517464d5633c8b968f0b19ec3c253538082036a7fdc3db1ff54d461688fed269a21e29a7c3bd07e94d363798292a6971d8c84246d586ce0da457046cf8d9e1b542d0534982721b5c17d53478c0a16fa14ec6cb05394d161b08baaa5eb0f7c97a53438d8247e437c534187b640d299fc2ed04dd352e6a5839d24b54cf616f925aa6770e4c1f8438b87160b9c137503d8bbe40f294ed29d11014ce630a86baa66f19ec791429d83ea0be214cc29d07120a6299ac5dd04f1473609c91cca667416c7f6517b8ae604e48bd53318b461b9a997cfcd18354cb62ec86e6a657408c17d51598ae64562994c023002a036a993d3050eb14c961ec9034a6470f3c7e150919842306c5f1852520b21bcc8484271a05609c295ac37b25694c860078148a63f006400780dca63b009400b80d8a5670814959531b87861b8c2be836ca5974c6c94d92caa6374a6c5f153198c9a311a21bc43708e540e620b9038a62f177c33550e583e207bc15342578e3a095a150c2a121c94c5625d852f0af6105c27a53138b5a19aa0bbc17702e200aa95ac2d92569416e43c858520b54a0e38d9282a62301240258318a0a715ec829530f801e03f2080cd5b1bca04046d144f9897613f427c852f0c9d4c36260855ca61721e485853078de63f623e3c3d501ce1a1c2c284790f8d49ae16c926aa50f4a1c9838b7aa3a316148e8530980860522982c57f26094c1e15b82b316754c1632f836c86570f543e0832aa60705ec96d530181564bfe31382468e7b222c972429387a23ed439e82930b2d4bf6303903e9fef01347fb51d587aa039c8ea52fb8cf60f547e39186a5f315b497c429b87aa19ec14d52f98266149426e52f78af61272968d2d104dd4bd60bd81d49f5b0f6c7d652f3a1e2313a978c58518354bbe2a4878109ad4bb62608514a2070aec1ea867b22054bae3ac902ea1c7161487152d183ea4b42182c39d060a09da974c67b1de94b9e7da92e587a23f3a971c5b10b6e1a3a970c01700520522370c3c10dc2199421052df8de63ca28d5c3d323554b7621f8d6ca5b70b641a5432986520a7a442c8850e4d49269248274a5b3074403a81d2a4fb49f413a52c587aa4b1296bc6e5062d4b5630f85be85230c8414852d3808202b2968c12f06294b3e30186f8837b14c40de47858d0e313a354c3450e121aa2148c3d1064a0a443c252cda59a1d1a962c6870b0a4b147e28746a59b1a1c60d52cb86c62b82964c3db1f5d4356124824300e24352963c0430631197618582748417197410552c58d0e039c14e52c382f2073a960c39d06354afe1d6872285270a4c3a052bd8b0a1d0a95dc16b03794ae60ff8278a56f198c13c51558786455213ec0bd04f94ad610f9254a567050418a459d8cbe1672878c58521e14ac6036807503754abe0d781d0a55b051416d9290a51b07cc94652ab890a3bf2954c663202d4a9e38e825507450cae195829684ff059c13f529182c212f2149c38b05260cc27eec2db1fb903ee07d92909fb31b442928fd8a54b419c7e0926ca547074c059927aa543054c19a529f8dca0c62932c62724c94a76061878723514a6e1b5836115a549d62bd9274a533105c250526d8ade19349365297a412074294ac2b705862e8a949c39d07260c5a948c0f9005527e64fb89f90b7d4a3e3238b48a51b0b6c015528b817202cc24f5289809a11d2943c2b7057a2c5a942c1ff04894a0e16e83a2a503100c202846aa4cf499c18d527f87463fe412a85bea4e70f04939527d84a603f293dc1d103a601d407e5279809a10a293bc3911fb949d620b849ca4e709dc938c301074549be1858278a4db03148d4526b87be0e8a232c46520990abe1f082aea1a70f040ff90d2a4d3155c24e51c18c8a4702933c39d04f94996055881884170f04105926384a209da345c68b0d1a16fa895c3d5225545ae1e9916a866f10fc19b523b8be648ea930c5790b1d461e1ea918694730adc51c51f18b0a47c28a5c3c1229520fe01f883ea2a3018c8a848a1807e2282921c60924853a460358e90904f00f44134f1787b6074a344c4a70d3e17dc147862d0d113ae675c86fb0e061c0478b44958bc612528e1c3bf2385497e1ed91f2a4bb14ec2c851798b0645e292dc21f21c90cae7da87410656165a92cc399071e09da92bc2b9211540d63a590349a970f746a5525582d20f7c1a54391873a0e440ff8276a25b0a9c15580b32259494e1d690b09d33199c2ce481983fe092224ac04b04e6083a1c3c48f092a157219bc0350be23a642f880350b8e149440c8776866b0cdc1c38334902f017440b4311a05a412c18851218bbe448289ed13d208d1af635e8218a4a30df412050898baa4222927c0d50cd1493605681b7048510c60358430a11300fc844524b807e175484252498cc6036a789c01f1e2542268449027210910c62ff843090cf17544335247827204cc50552458b8e4222921c6310d5a1a42920d0290e4948fe2c787508277174c17a813a8fd317f43f44a2194420324521523d9fa2421285ac5d5007e42d4842523b8b861872898c573226148e67029237a42e0b2291ac19b010d48ce34f815f8516057c2cc523181ea1a4a917c6a11379252e253894aa45b) (ReplayFast.packedGroup 6 0x33d288ac4390e0634b2743c5e30bce3a1c2f98709197d3a1e02b87091a51171638e85c5285a50bc743828119b2445465a942b102618240c2511599f2445474852438f121fb2743d42f248633547438812a85f17c42f98cb6a4871c7402b942f0c121a4434d881319de490c67b542f8e063442a16c71d0e3607b420185e90b7e1824a12542b8e063302a12d42528531c343808ce2a84b509466d8ce3220e1bec67054258e125094a13c7031a31509688387031a5d17162e28cd719fe10e4384870d19ce34048838cfa8b8b34342f886a1087218742e28ce919b21c3468391071a1d10c6145843098c333f4676844118c1508e2e385c519e550862ff91511fa2492aa00c3bf28011af603586bca83f09a4842541d803210ca6cdc2691b35506e90b82cca83317947dd4a77a8322a343268a76a83319243238a78a82f180430682448d7b17cc35e541587b607420fec5d503f943ee01a85f121f6204aa07d40f1ead42b6035828b0b3242b4163540f9ed210aca07415f80d6057a213c06d015900be0178426a82701740454859890a00e442c850ca8233c0421e8efca81f3cfc21e8f56a81b0bc479d540b80063c3417a8e1ea81343fc3495227a44e2be2a03c57b09e907f60fe8414a80b000c7c282f11e214c8600d9320a807035413c5027a04e105294bc3db252d50063a684249f7715d42968fbaa7ff15cc2c49029068921be43792bea7fb0afc1f5459d877e1d2c2ce53f386b20faa948c58724bb1d6474c50c9849a43248c3433780be0cda8dfc3ab27e5058e1ba8162a25b04fc94850f187aa43c2872c57524b93bb601980029d93439489642fd87a60bf2754c3d3237d37f61e98b629bcf4ff40704de19d5237846fe828b1bcd3aa67648eed1d514ff60108148a7e70ed49f953fb841201520b2c13d02c94fa62ed93e8a4f317942144105820204240828d34a4cf184c2df4d81893249e26b7d267084535a67968d691ade36029fcc3c306d94fde1cb838f062d4fd60938148a7cf07b49f353f387722cfa9f8ce39038637029f7c5270a5228429f6c44d1e654fae330931aa1cf10242dd85b121cd4f6e14593daa7d301344034f59881216ec2d88f418df21462796cf2d1e8211047ac53e783e209da6b7c43f1add3cb6223844d1e594f966c884a0a6234c4486e4165898205929f1c2b716294f8613482671b854f7e003807f09e6179418c53dd8b8e48929edc5f909e14f662ed8806a4cf014c933430587820c129ebc3490a254dfe1bd814526fd4f260f693c8a7ab4f5444f82b111354f5615e82b712214f4e069802aa7a316ac2dc867082cb0b6c0b2521b8b46486a9e7c1e103be296a93fc3c124fd4aae9558f08a79b0e5c09653cb815204729e4c1ef04814f1e7a58f5f088e35ca9e2c5e100fd49e62f09278a4e30e5c1c7831a80ab050402a4835836206ac41a4307860e49c29e1c1df14994f060d281d0a77f161c0f0906303b6283a933c3c1009a014493353bd87220dec8a5407782d614dc28a407580ea01dc96d53bb946a0ac451253b980e60472764c28f05123b22776c2951dd94b5e2d785a30dc93a060f681f30b7a16ac96b4da59b4a09b474053b58a524ed29dbc5270a3e301a9dac51f15bd4ece1b08a0ca7630d8c52653af8036003c0a747bba35e1eec8c353ada30e400c8e051598da645629d5c2d1270d4e6633993631df1219e8138866a6e3179c3735363a6c64dc45eb53638da64e62171c37306ee0b8a363d36317ad0d0e1a186c6a0f741ec69a81111ab54ea60ee899ca74f07744d053a58db204e46a1530f80224c3a9d1c1ab03a14e860ee8bb88d8f04a4363538586f6081405082408d8f1b1c171515b8b0a039c9c246a983ba1aa483193370d52456a80fc3b1203d4e4e86b9134a03f15b480f5359871e47ca354c6a9207b0efc6f946a9a07a4cf40ee903d18361aa49cf90630ae60dd41bd8be3177243b47e6515b96f64d649c943b38766456a979c3eb25e61fca354d03d0d524cf60ee8c288d531aa49d1933787c247ca354c1dd207a4cf45bd935927422f8c34a93370cf64b94445888f1f6e2194354533d9fa64e8a0b1c163267943d62c2867921e94e8e81e9062a74340f49cfc1dd184d40f685d903ca7374b9483e871485333f1414c503d9fce40f2138c27110c540f61ed903d27360fce1bb83f2a737075c561503d85ca4e6c9cf93a10c8e0b04369903ca743075c54e539f83ae2c329cec16d00da06fa9cdc1d71fce2c2a979cfb525e54e663688bcea07b3be481e8ef0a72f0a5475646d587c61b529cac3a705f54e4e34a87851ded4e465e5835917f14e3e5af835916d94e361d68724a717174c84243b38766056280cd01927051b1630786c4a6bb168c9ae538986fa46ca9c3c24d075e0e329c2c68722694e0e1d98726a633406c31890a6a51f4a3c6248b570c92315a947d3190c8a4a3a98cd31916a93a661e28e988dab1b541b58ac2a70315f4610537f8a7a3e929bec3c507454dee10f837524a94de60d681d0a6ef179437552d58c464b529bac021003603f29b9c35b06654dc636b8c52a6df0f448205345a6de4d145dc536f86ce0d745f1536d85a20be29b5c3e10b6616e434790e4a6d335fc7218ec71f0e3d5c08c8e78a6cf16cc2dc868ea6cb19d439f519987ae46620aecbf902b30b449a6400982ba00240ac536386b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1664218cd0d19f23a3463d402f869a1c6c38c87f10fca00bc664847b109e0d4c218805d0fca00bc6648849210e166440b828119e2182c3f68ce68c171c74a19447ba84601742cc85f304360c7c40b82810fce187434d860b0df618bc01a83fb102e0aec141805d0b3217cc10d81e928261dcc1a9902d248a11ec8a6462f8e3633d48048cf08c171a54695447b8d9a1cdc23d862f0e790c3638d87190fe100be664805d0b3234343f2911500ba0d3438d87190c12182c3b8802f1a2220f43f386fb061a25e424a937118e925e638d871926e234a2186c5e90e3a1c6418681ff1a5231d424c8670907b1f941a6860b107a21223b8c83d0ee1182e88a86090c161c6c38c8d030df634043f8c30d26e11f9e351923a886300d421847e5869a08ec68444318226504a1a6c34d0002091a1a6c34d0c3e10c2310cba917b60d745d844318456344a1a6c1ed0bba320464c86210fca1c7438d91150b7e33e41cd839f19d200d422087f1069a10c41cf839b069a43f43f3862712af1bcc4bc47e78456330a218c3a10736334c66085ff0fce189c97182a71a5a0a2c218867912ad1f9e314897906c61f9c699828b0d5e34b23f8cce908821c6c1ca839b0e321be4285816f063e1fc465d81a111da189c1038cc28fe31fc43f64c998002317a640c71d0e3610149a34c778e12343a631c5e90e361c646314c698e321bec6658ce109d24b5a310c62119aa44546348cdd0c3e31661158ce48c430004123800118b231dc66b844119660e841cd81ed0bba3314640861f0c4218041538cdf051610c4644c679170d32066628cb30e3a0e8438d839b0b7e32041538cdf051610c44a286790c4e255a640d2e30d5e339263bc71d0e3607b42028c6919ba17749a34c69800218541234c6389d21b925cfc44d1b9920c6223844d19cd1f961cf839b069600042ac824702ae1f943028518904f33dc2208c628fcb07b41cf839b0696000412385dd02ae1c7438d85bf0ab2101428c422b872a0e6c38c820787e21d4a0abc71b259d00061178239000210ec7438157040e3f54115445b88b6341a115c22b0ab21452115c43b0a0e1f946c885070fca13ac883942f19b21c2465f8c8f0456327a3f2d42f073e0e6c1a587e5087e325c65a8cd50e361c6438486f919e6168c372822b09da321a3f2d42f073e0e6c1a5871b0e32335c65b8c990456322438486f91a02168c328c4ed0dc9116e2248ce8840f3a1c11c845a82af055c284823902ae1444743820702ae08e428894291d0d055e7438001047219440ab8cf88ca3142c22d45c599f210fc674445b9a221c0c66c4207a84e336a0abc4431a0d000611c822f047a50b434b800119ba32f46668157193a116c67e8509040d116e000823d285a08bc41e8cbc840f08f411782390002333422d8405285a1a5c66e8cbd02ae327438e83a10ab60e6c2aa81ed28720a9c68f85f90516085c10383250d8a348a103cd1f19da345466685550ab2178c2f38d1d1a4213d4266869f0d6a2e7a0abc71d00ce217c19185990bd6085437e8d1e800350b434b8239045e1c743288001040e17cc64d806710be441410c859919be338c1409424800308bc11c942d0ca21714425902d000217ac2f98157285d00061178239285a194400082070fca144484386970b320864140871d22ce33ea3f2d42d0d2e166484382390fca337ca1c87ed19ad1f96a1686970b32421c7c88d2d28721fb46814207845e32e20abc22f080a011438e871b0aaa15640f691150b7e32d42f38207197e209c64081a5024a142441840018fca14443f28001045e08e4a1686510b8a212c816871d18d201ac0ab8c77051633eea128cfe98ef01aca1a839507360fc41f4942b033e142c67d415787420e6c1538609222a339c28585c70eee33ec2618157223e322468081a50f5531a61178239286a1f94000942d0ca2171442687cd109640b4022871d07420e6c0f68cb700ca31dc9518281054e182488a8cb5248a120c1f4818505960b1c088825b21f231a2951ccb700ca31dca1a839507360fc41f4943d28762b6405492a3141d50ee1cd80ab014a296c951c111254631a2a15cb7301562a9a3f2c22f04721f94a1a943b285550f6037817d033e064465d8c81287a263405680ef241150f6297906ea87701ac3818d02a86b335c0358cb2a86332e40358cf88fcb08bc11c87e528611c86365863d0e411f9628494350fc950e61cd82390a12101411e871d0e360e542aa81ed0c161a3c2df85e30d760fc4a1bc58f21b150d628494351996338aa1ac509064a1c3468c5431845e50b434b9431042e32e2a18c22f047250b4328871d050250c4660828b1a5a50ce3058698a86308e42848ccb8e061c0466d46518d2e19446584c95998a1c0c6694651998a194464a870319a61c342858ccaa85b08e411e87190ff650b46668cc50e1233442f3870319a61c346659107198e40cc2e384c30eee13b401e8c82a85b08bc11c88490b8a3a1aa12c6090d31445638e871b03da100c2f485be9d0f08f468446fd85021a6222dc405197a337438e83a10ab61c6c1cd8555073e07b42f4845b0d8a16fc691834d0c160c941538d1f05162d922e2c71d0ab615540f685c5080a1bf42f486c528491bf638e8e87196633542f984391026337c34d86fc9d0f101438e855b0e3615540f68e870d8a16fc30591150e06) (ReplayFast.packedGroup 6 0x5c4138cc312ce052418d4827880633dc0008caf007e17441ca839f081213f466682e5062e209c21d88510e11209e413852d19a9209e2028d05080633dc21f8827047e349266ac8ed03b626e2666c029002e051a661c001195e00a400b82e505ea05346494831880633dc204846b09ea346c26689eb106210142048cc2998f077c44c4cc38a2a05bc87349b7a0ba16224bcc405080625e2452c40708064772235c8a5136e189c23549b78b1e0b1c2ba89b70af2270436883b90abe22942ca874f0e46330c43c89b321fe3ed48788944914b229464cc5790e323f92484cec1094e377a452c2c7080a100c45289bd1212232c054846c9213229416389bd080a100c23688a5058e26f40eb80ab1211229683b88a513ce19e42028403198e11b42db85b10d1e16a400b80250cd2275c7ba8f39090a371405480da914b163c2028403198e11b42ca846b015216dc2d485770cd215d42dd802526a61d4c37280ab047e08f497087a706323264898888111061e1c3b58ccd116a22fc44e9037114933360eb88f711e249b446a4cc798d211ae663846b199749840714cc788d60b1c2ca8749250226344e08cc30b1e43fc2ba89b3128a26dc878900324a5330e16388b303ba263265acc9913a2193449a4c998c8a191c491446b858e16dc2d484050b76100c23585950e9a1d3c4e089bd0b1e15d42bb89b70dca26b433486d10c8a3dda471c8dd11c6243c47e82d122f531e638c875298ef099c65a8e9698bb0f64850480d89061052163cc99080a0b1c661843d08923d32163ccc7193220342028017004a31dc21e823d00063b6c63c82c724963a5c12d80d91b750b1e21d880d1932331c63b843d047a000c2028edb080608dc75b85b10b521e943e68629281e317434d86b11ea23d3c1458269058d31e611f80a508061014a08819f11d20fdc63c874f0a4e240a63bc40508063cac2028403281e100c63b86b11e6e1abc79c869b101a3b64663823d046e000c75a82692159331e64c8cc71986100c202880d047e50441f48ed8998f326421e8405198e0fa476d4cc79932112421e880d080a3d3411f8f00998710142018f2b08863cd264cc40319323cca660c23f07ed32ce1df83bb265932662018cb3193210ec2d885a90c5232cc6608f610806326420286b1281d3306659880d0806326411b8ebb0bfe01ac11f8f05047a000c76e843b003e00941348cbd19761e843d28df10d2e1f3410c828107d231a434d90ab059932f6134924a997709a4a104c9d84da32724f1c4a713c532de3d281d92431217e2fc885e996b485c1624cb3880a3d2a64fc2671b9d3276242892299333ccc21f8f5e992f3cb4222844f08963cba645c43d088635aa406c80d191507f601f81fc92e327d436b89709923134417a8966991b11246b84c8b9ae610142018f3308823d2a643c3e103a531f62bb920298f310142018f2b08923d3463bc43b18d316c42d4862898bb10142018f2b08923d3428d940f087616a440d480d901a10142018c5c98c7113496e4c5d9ace10f46b6480d8896203262dc3c103fe4b047f44c5985b20f048c54c2f9f6a43c25d4c57322ea44c25cfc3e103a1277687889dc92f3029c23648678a522422427c4050806484a424c6d127fd20f62c58fe4906314a447e480d880a100c2228f2a8fe33c4c07e47ed89a210523f3c04125111f9601e85d510ce1052192c5a30b5a19b210bc3250516085a30ec5c90c391eae1db86470aca1c923bdc26b24651dce2e982f107d2506c0fb47718b9e507a39ec3f707e20efc3a8470d8c62429c3344709807e1dda383c57928011b36696870319bd1b162aa94368c5f0174919460b8df61c1c68885071a0d17a638e90948a5f1c741d0839b0d1e1a5430682a489db183434c433d8e36184419e447b87360742209c6870cf630ba1a6cc5f088233a2018cc8b197234346648031031e044c00643379062317421f8c5a843b418c9df8a1903b2298a047cc5f088e33e2046c5c51a11022e0f486bf065e1684404821c805f0a3c58c4001800233e40f6802f0116179c11682311a1231dc66c408b8e3a1c6c202926680af14bc27a40018002317c01782311a1200bc02b91150c22022c384870d0e0634646318d2e811700bc02b91150c2208b46348ce280af111c2f8805f005e08b423d8057198a3354670808d040a07fc04584131025022e01a884b109e40b41a992450116120c07f810f021231ac86e8c7880af11ec017822d00ae0cdc0478d17069a062c64f87030a1634ba1a6c44700be43ec34d822b1a61023e02f871b0e32179c0468313011e2e7c3b9902d0dca130c1a6408f866e06540c58c8d18fa142c3818c90811b1c6c38c937080af11ec679805702fa06840ca818b19d6321c64b84ed0f55015e23d8cf3198e111c2f8805f244220343c4877b109e02340478057006231b46778c870626125223dc02f045a11ec3848cd488f700bc116844700be00d423d884f06a6022c3848113198911ee2f888130e12104e34d8c58805f00bc65c430d8e3a1a62017c00118be1f9401787b5061a111c921434d8b8e11348a6430d8fca0d340f6830d0826100c2f4871d0ab6155467c8d0f0d8a4292209c34d061a00bc34b88490fca508c209844d19d1104e2f9861d0d3601746648cf908261f9c68692231a1500be02e87e5005e10ec2238cc908ae)) (q (ReplayFast.packedGroup 6 0x127c24e839507360cdc1f883f50d620e6c202840303a64abc08a846f19a9238e38c85b70b5219c44718d0b002e009406e80010806000c6748c9d18dd238e2db87190b5219c468588e31372248c4e2c001000609a466449b981fe000437e84050806000c6868ce919f23324253848504d231ec6378115069a317c02f90b491c7279c4e2864d124d22ce2db87190b5219c45028d0a866f16dc2d4846b13721d3c3a6858b066e19ac63e8a051a163f9219bccaf0dfa101423589b90b161d343a78403004a3f941cd822b06ae5054957927b202a08d419d8377046614b429988e3066e22ca657c3bd08d626e42c5874d0e9e16dc2d48c9101aa19a441e89ff874227fa4dcd0bb0b2615e42d486fd0aee16dc33886b7195d25c61a68cf89167075c459484da006419a37ec6fd06f221349718c7d0d5a23c62bb8592909b25c442692e30dfa0de43a785b70b62005c01288f119be26e40704cdfa5c61bf41bc874f0b6e16a467390bb0ce123c64b88cdf116a009400b80db25c61bf41bc874f08d60fdc83d81b703ae23c266fd2e30dfa0de44b8874f0b6e16c44dc86fd06f2337c2ba884d12e216dc2d48017004a03843388ce725c61bf41bc874f0b5216ec1fb86bb047e1b9483d88d1113a22fc064864d19d71b446e94ce7a5c61bf41bc874f023e0fdc672c23f0d75337e97186fd06f246f44b849b9a2921a62426d2e30dfa0de44b8874f0b6e16c41df884c92e31bf41bc89b912e2324c29a846a937325c44dc4c919fca0e541d0800104e926e637e837903ba11ac0ec853511311bf666f8c9124be16dc2d8869907b6337c37e92e30b6e16a499289b90d5a4d3c33849b9804a005c06d902503b626e266fc6fd0b6e16c400b802503c2337c34c80f7023604744fa80e099bf337c0ed88e899c303dc97a4cdf8b6216dc34c8cdd81ee44e266dc017004a0382328c6510629335e79f8f57088235fa666c40508063b7c76c843f1db5330e0ed81e111d1213682f86988dfb100c0ef81e10dfa12840ed81df12e2324498e889910270ef47fd46fda5c61a6c2db85b1080a100c35686ab1e7e3d5c7748f7313f217c4409884d0f9a1bf41654cb58b8e00fc43a49718b6e16c487f8698904f209c4b849cd8b6e16a44e6866c995f16dc2d4866b0aee3dec502ccb5140a24e432489d6992722c40eb88e89923077c0f088b098c30b0435349ff800209da4fcc40508063cfc7ab843f1ee527d662e823309dd0cde19b8c6093d700041d0839504ed27762db85a9080e100c98e849f094227362bf866a9373226448788f111ee4a9446a49a1875a47024b5c405080625ac8f3843f130f111c6b3496b880a100c7958c631e99254e21d8541058d23f62b2856313ad102620184090af613f21bcc8fd06f22682498c4791d6123f647e892b880a05ac8fe8f5888430f143308420914b15fc45249038506165a462d26f0f4d0de62dd85a90b6216dc49589f912060d5c4628953259225ac1d88379126226e41b9898705a20bec97387d4926300a400b90a89257240c964896b06e6261c168837d126224ac4818357259225ac1bc874b22b227fa498c90306ae23144a992c912d60ec41bc8029002e24c4126837d06e6051c4c382d107a226e473e49c984ce07224dcc40308121b2c36986d713fe27344f54903937227fc8d985bb0b5216c42db89f9137227fc1df88c512a64b244b583790052005c348867b1ff6240c0a383691c4926e6964896b0ae623144a9901d10f23ed44ee48c5918a4b244b583790b5200a400b85bb137227fc37386d31cb23f9c0a349b9918a44024bcc66124c5231696489b92592261c1ec85b10b761be4379897906fa240c0eb88c501ee3c5a4bcc3f1077e25e24dcc3d90b52005c1b9821f07e213bc1c9820f054e090c357873c86f30de4481813112d6240c0ec92c9134123f60ec890286f30de44b5837b025e26e40b5918c86f323f409783791342146c09c89eb06ce101c20489c90e3215f42ae49cd8afa13f24e4c9ff05ca16a42dd840308121b9c36989c910de157c2b584fd13d527267e986f3130d26e646288fd274d266e3ac86a892f327fc2d485bb12d61b9c369835d1e4923f61bc853113d604e47d6896a89f70eb47f54379858e26e44cd8979118a04bc2d485bb08064e9c1bc896b027227ac27d88fd0dcd266e16389b9025e3e924b3c0a7038123f620184090afa13da1c8c3912295209e3688826835306a441885750afa15ec2aa8407032e16dc2d48017004a266c47e81c3125603843388dd512ce076c46a864d121d259e4ff864d126123f64cd8017004a24ac47e80e103b6259c6cb499b939a076c4784831906206a2495c92b1206076485d89a0925707840ed90bb11d120c64188029002e052472148fd9262005c01289cd01c203246cb48318b6e16a400b80251336070c41884d111fa24ac0ed89eb0af215dc33889f5139203846a348318386005c20180251b7203842bb857f1062076c64888fc9337266c09990bb11d20784481857919231b44487499b91fa076485d899a92cf032446a4851935a032448f483193d604cc48141a983523f92413c6d312cd06a61cf8395000220c4413885103520004657840319ee102464984fd192106a61cd81a903a1214618d81b5062d209e41384c30052005c2018cf709a205246494827906200041ca839f0052) (ReplayFast.packedGroup 6 0x32642c985750dca052441883190d3a3c9a0d4c1a9066e0b8c23584690dfa1ae4235883d0736074c3a4846b0b1611a437e85b70b52101c20181150d6a32443ee867083530b8c0d4801f19321d4a19bc33705c51a7634e801f06d60da44af469d803e23a41b388dc866f3264202840308de0cdc0d4c1a908d510262aa8592866f11ac00f8017004a20f41ca87530d62047c4ff8c7d01c106a62d485bb0a72326437281a91f090b8e1bc82c79986007e00f833706f2160c163401f85c6007c37e80f721a10b1e359869d066e0de416388910f3a16248fe840890b30ee40e442e3866e0de435982e290a3160c8c3484f9bd24e5c77b482787b24052359c3db1ffa007a34ec3370ace0de22fbc9b723211026202851b21cd0b8e0ed8cc681bb0f54864405f8da64ffa00fc01f00be213c06e83371fce1d4406e8259877e3fea02fc05f13ba007c06e84050806189c055846e81bb037419b8379198e0cdc0ed837881bb007c06e80f72795037602f801f0d3a17dc2db802504b20cdc1bc8405058e222c7db83db0052005c2dd840301523ebc23781470e7a0b8c1d183a5077e32cc06e84090aca209c391469d909e007a163c1db11ee43c446c40dd83b6243a00fc0dd003e0b1c634896a858f017c00f89dd00be007c16385c3822a3c5a163c4070806127c4e684a0803f0374163833700be101c201801f25ee497c2a0401f8c7a037402f85f70b86007c24d8fe4803f007c06e82c70a360cdc1bc805f0b3a101c201849f0abe160c2c4883b1f6e44c40ed80a5121d007e06e833706f2017c2ce8017080e100c01280d9093e12842bd863d003e234445f8583226240a4832401f858e007c00b80250b8602b484c80fd07b24de22e1c405080625ac3588cd681bb0cdc92f8cd480bf100c06e86b31e6e10147a7869d0b8616c42dd805f047e0dcc6bb86f90882255c7bc405f880603743598f3710a2000c01f85d5080a3d3c34e8017004a216411b8d771dc2110402f8e8f01c2370a42cc0dd0d66100c79b88510006175437e8f75080a3d3c75f806b10b23b8414585990f5e412c4348dc321f237d4154894a90b30904428c6fd01ba1acc7ba84051e9e100c79b869d0b8616a400b820f047608c411e8ee107763afc6bb828b08823c644a246b38b6e16a4338866d23660cdc2db85a90cda16c42dd8671077e1a74358919d0df2170c35982c70bee10140148017080e08fc1be823506ee254c0a3857d225e4da2359c017004a03844288dca8d3b16dc2d4869d116619b234ec0dd0b861bf420284031e9e3dd479b8f6b087e22cc9178ee081bb219c34e863d0dfa0374351863881bb219c2e186fd0c7a2274359885912d61a741f185a9080a005c201802513a224d466689b904d6000c107822f263642044f7840d1e723cac75a8db500d60a2c06e80ff09e11ace3a586b2913b219c4598a0490cf18f42e1833706f21bf443386b70e9623f464e82c70a36227449c85830b1220e441d8fb51f6e414480e891910ee245244ec33706f2219c31e86fd0d6e1d2c2e18c9d058e146c47e889d13ae160c2c4883910763ed47db9051203a25ec43b8962913b16a42e188670c7a1bf435b864d0e960cdc1bc8c9d058e146c47e85830b1220e47da91911316005c0128877041e038400180c904d2368a433c5c318d11a762e188b30dfa3db42018f350d3a3b7a42cc91f135a19244de469d940a18f42d480170d3e27444de8935081a09a44f780032636083a2e1c5b70b52101400b8403004a10ec4d9866d10ce11bc44e8003045e02a406e88d50d3a170c79a8dc110b23b7a34ec6fd1b8a3b8c13589228b87170c00b802501ba101434e89d1126a232c0628dbb1b4648946d048d58dfa10142018f4f1eea3cdc7b58ebf27ba3b8244ec86713661bf444e88d51eda270449a8679124d27061348ede91ab22744d986fd11aa26e477149238dfa100c79c8017004a248c24280a901ba37124dcc2690d4624d246ac89d080a100c433846f13661a7449a826d04d2368c76d90f913c6379244ec8670b6e16a44d9866d1ed61bf47ba843b002e009477080e11b32370a433c9b3066e0de444e8403080a11b411e80030b6e16a4336843b0dfa005c01280ab015203744dc88671f4e2354471c26d04ce3b8244ec8e308d226cc44e48b58c9244aa44ec017004a03742db85a90cda1bf483d88b5113a232c0648fa693731bf42018f331ec23b747b188591b7d235629488d49367189c45948598b9a2162471c46919b6047a459c6fd0b6e16a435c86b50e9619c22fbc8e3066e0de445989b9058e0e541cd85550e32101c201849d0c7a337c48f89c113660edc2b2872510f23ed487889451ffe1bf419b8379116626e4163839b072a15542018407093a337c38c89b31382159431e891f076e1c9443c8fb521e225141d085f70555337e94086b107e922ce2aa87190b6e16a43359203116532be1ea868701ce438a64ec9ad123e19344e049e78736074a4dcc51b0aaa1c6419b83790dfa1014203840311c6127431e8d0d19f226e463d84a713ce249c2c18565076e49042c449b9880a33e438c85b70b521554201840711c61274335849f0bee04541a689b88bef101467c86fd1a1a17dc2018ce90002000c38c85b70b521554203849d0cd61a6c24183950b6216ec01287f120be1ac4684808d196926e620184070aaa))) (q (q (ReplayFast.packedGroup 6 0xa8c1f890ff22860c549bc807100020e8438d8395015a088c10f80410df2188413a8ca319c6331463582670ca10a8e00b86152222023411581ef0e3a1c6c15582a30d6a178411185be855744441cd8615011a441c664822b0d3600041d082ab18f61ab40858cd90006343c218877288b7011c21144398bde17b46964379985e21e21aac5b706990c4609281a500860c421a6c02f0002081c30a8242867b3f5428a42079a120cf4103433f802e4f2496a42078e32344c017839507360cfc3118206867f005c000871d0e364f242df860704810cf6684802f1a2600041ca839b073e0fc419e83170b761b1219ec0171a2600bc684833d07360e541f8871d0e3631e435892d500020e841ca82770862244a19ec39b072a0fc438d871905ca4cb419f8c79002e0b9419e81b300861c7438d861f0c4616fc0138146867f0e6c1ca83f10d890cf6000833d194632ac1798c7e867b427c17882f519090c362eb81b78d6219aa0c2c001049100c60008ca0805f33240188d130e3a1c640db833d069a00bc2f0864f0cd61a6c356823318de000468680031a120de465c402f869a0e6c017806f00da0752017c0311a12344c01881b7067a0d3423d823306aa011c000924d197200bc1cd85c903a603fc88380470e3a156c2aa811509460cfc04484230b4613ac21c87a50f9a0c341408185059110e643481f718ea0bd4632402f87420e6c35a82a71a1200bc22d811508710d561aa871b0aaa1c642ac858f0d8a0dcc3a886b52012144a1aacd09046632e41198047067a0e841cd8355054a0d04017c6b508b610c4686802f18f50d561d0839b1d1a1ad415383550872116e3518d0a86ab0e6c08a835488730cfc58c828b1a190d360db80311a2600041a6843908b6000c684808f093a212c82587df0066317a24ecd0b19f21a8c2f8861c88b710e419e871d0e321784327866b0ce21ab4684801708f61a6c000871b011e24745a08655048a17ac111861d1626212c343904b1c0a31ca21cc0010862193c001826718dd0d36018834c88632714685434da22210c219fc001069a0cfc653434d84d2099c638433d80020e841ca82750c9e27fa0dbc0311a120d3468980010e3a1c640018ce9007e175419e8d0d0bda1a8424e81b7087232d44258483205a412c338870903f6177c26191d31a1d06de0008003067a343424e86a119d2175401f839b073e171422d844d0a0e317c03981b7093e38140fd8c6f05ca010405680ff022a08cc63d8cb9108a14241f188ba893f000400185d5007e1c7438d87190f521ffc3058d0f0bbe1b9433884c3101912763508001000633a401f83a1072a096c13a87df0f4a412c3e6884b0872171422d844d18be010403981b7046602b465c80ff05160b2219ecce90002000c38e87190d5a127462f844d093e096c3379319262e120c1408d0f11421fec34b88170679127e22686ad0002000c01f871d0e3242243ef84830f421c3433486970502177c40b8d0f067b1bec19e449d893e1c741cd87190d2a12742d5920b203619a4746825b09061714844449f80020e842ad83950aaa1c6424f922c893b1274297801700820e7c2ac8115016620d4056449d80da14ba218c00104890d569d180ac869b33a46858355069a17bc2f9833d9a220cf465c4355806234221a6c5cd0aaa156c24e800107420e5413b86a3069a10fc2268003138a317c01f87df0f421e9434b885706aa121463790f918f645441198cb886ab271486682330862454465c434d8002000c35185cd007e09a44294031846a00c219fc26b18cd00c6689871d07420e6c018833f0c0a3a343579078867f0d5400083a1072a0e6c2aa8719067e0a9c13b8cc91a1a00040018cb91a1609a4145869f163224441a6435587420e6c28382a719920e7c1cd850906aa11ec65c869d0bd2344234ec509193517a60f385e91a1919de01987e88bd317f4033832f04362024145893d1276320437885c10c46168433b8b6e88f70004001434d8c4632020abc269246500c66898157002e33e4000871d07421c6c1ca839b047e17a435786b10c3e188c15382770b7e317c01889af123a250c343847b199d00c61a6828d006117a611f8cf90bd21a741a6828d0062317a34ec3a107360a9c2098d0c82af055c2ac85128827104c6448b8088f7000465482691a4d0cfe358923e82af055c19f847a8ca31bcc5944379851604441bc45bb80021c6c1ca8719073e1764328932c8b6f444438d85590fd6144a2d8c04300de069405645a9a3a644a45e1446b897614b427a4407802e09ec13b80b31f9510161dc80c92015100e1ce839306290de61339238869f005c06793d2866f380469c817f1a910b8e00b85e31ba10b1e7b08dbf090a3cca00fc3df02d20dc41a7401792560b1c00b801f03ba324a163c017003e22c40ec8898835303dc1f0903a80530f844114025936e461a00bc01f03520cdc16383791932005c2d881a90b5218a44fc801f0ea5005e17181a908d6005c2018029004a20f2201c01f066f26340ec88ec80531d24235858b0dfa03fc2db85a9080e100c41e839b072a0e8400081d3022a09d424f86710d6a08dc37e840518de342c6648d0d28621dec65c4025880a100c4b84017802e00940148337114a449407043378b5216ec2c985750dca20c47c24029823e1bf435c823f047a16a401480170b76) (ReplayFast.packedGroup 6 0x6dc37886db05e6382c1348e1a85e70bcc134818f1aa50bce0c78d5e836f07b477c8ea5036e396212ec10f07e906de13486cc821f07c40f9825d0745023e34e86d3021d00367fc808f036e003412ec3ef2791003604c83bb001a009c00a814707ee0d5c1d283730d5619c435e825d12161b6c46f85730e4e0b4443f877d239a3f8447c425d8b7216ac45981310b5616f437380150046394470b825d04ce0bca338c5ab0b7a1b9c0138015028e16e4011896f122623c433880e112c23eec0648ceb12c91aae0138015028e16e42d581ed00461b14355891311e219c4070896101923672362c1ed0b5616f437386db1d491aae2d585bd0dce07b40988e091c0e09749e8400d83de07b40068244838b03dc152400d87ee0d5c1dd83a50b5616f437383730d8a07140ed85b90b5607bc0f68d8b1df23e647528ed30066003433586ab1f391b164b488ff113227ec4c181310ae60b4480c41c583b61b6a0dbcff9011e0eec1d281b7047e0712177c1db11b507167fc83bb011e0e940db83ef05de0d5c2dc85b30b56005401380a506e642cc0e2891311b6076c4b48f1711e2045433889610d7603244b694091f4d07162d585bd0dce3fe41d285b903da1af40e286c50db6097409886711c0d1b160f68ea48d7b24dc36689170ae60b443699018838b16e42d580150046071436d82f51c36099c12e867105e703846c9425d83b623c444c41c58b5616f43738ff9074a3b942d585bd0dce07bc0f8825d04ce375c08a82a51cb20bb4098890b11be235c0e283d10fde2212177c5ab002a009c2de81ed00460364451889b06fa42cc44a86e710e204c46ca8e0904ce38620dbc01500460fdc17980d9119a44c4441876b0ae6226c45185b90b5616f40f6935f036e4cb435e887105dd1af67448ed704ce36ca179c3f70b7216ac00a802703da0bcc9af80a5036e051c7448ed71c461b3413385c31b650bce179935e85df3bbc74f82ef13910bce1fb85b90b5616f40db932d014a16cc2d58015004e07b40a382f30d7a1b1446d846903b618a43fe896885e707b40c888db05de0bcc74f46c583da391435e819f11b51af67118e5105e2381a04cc1ef03da4942047c08f1dc2005401180ff01b216e42d5801d0cd61b1483d87f11db221d49af80990d7921d62dc85ab10e91fc69e884830b7216ac335869b0fe221d60db8cc08fe307b400185d5006e07bc75380ff002a007476f85f310ea232c9af46c581fe16e42d985ab03de07c42de802321321b1415387f08d8b1ab46d7408f9ff20eec4528015004603fc06c85b90b56007408888bf0cd64f4434d8483213241ec45d86ad0d560fdc6e086c50502023c465c43b0d7b0df4056408f83de36842f981ed000617242d98cb50d7a36d40478dba8d8b03fc36248bb83de04446d081f1054e371414581df129d229600a802301fe036445d88a5117f04446e148bb8b7216ac459c66b27a222c62bb91bc914b16ac2de86e7002a008c07f80d91b523bbc06086f0914307c40f983bd074522764b686d3140122664b486d313f521c646686d3114521a633383c527cd219e1ed8853877e3fe2425c13911b521260ed81d9133921164228193033a067c69c4845908a358c0c88d3c908b066c0c78e20907b0ef400a81f103da008c92493e6906b43c4418cfa92115208e0ec89a6902f0764456480d803a008c0e781d107c203f23f5c1d703ba23923efc95d13464d844c7477b857a0b0c499477385a20d648bd4709814a4f221afc35f06b60d64472435f91b60d7c4ae46fd92de191c4b646f192261b4c49b46db91b61b4c48546cd922604c446946c5803a008c07e46b3920a191c485469d92de1b5c4f8410f8da22592082c2d126e5040608081051a6e043c6c7468b8de6295232bca77144a28b43228a2e8cab147c4244439991635921d0c001074227fc13a86ad0871194600c800f01b518ce1ed91c88bdb006400785ec8c4315ac364461d8912153426a460b814e047a2fac3e101ee07322f8c2b1211517be05e90f28bdb09fc07981ce8bd7176481945e98dae135a2e6c4c102e6145a2e2d4150b763c5a171c251054a3fd417182748b7f074c00b81d0843700cc02e923d0435016602c81072469032e13580ca8b7702cc02480168b6f1b8c27c931a82a31824817863102a1085e2fa82168a5f01346c0842909db17941b644eb8c6602d42194017802e3a4a24fc017252d127600b927e88f7005c9464177802e05da13fc01704fd03ee00b80fa8873005c764439f802e37421aac0170cad0d3600b868a8623005c9044143802e050a16bc0170ca90aae00b91fe8547005c8c24223802e42e2103c0170db5054600b8150830b005c2df402b802e00aa047c07305ad02362759056805f00bc1a640719fb62b640eb8a5a805f06141aa839b26f201c4111802f040e0d541cd81d10546142c64a89e708721b34350808d109611ec825808f1b3231ac8398c6500860c448af8c6c811f0104438408d800218746518703195901c61118d13005e081c1aa808f0c2a44440469107199208ac34d839507360fc486c8071055603fc08a8c6f000233640018d0f04ce1dca155c047073621f40e84071808e01c415186b52302193c29d811b01590a8e38e84ec811f081c888808e8447088c0c2c2070c2a00bc0c242239a2600bc1aa820700020e541cd839f00e2)) (q (ReplayFast.packedGroup 6 0x44c443c8fb510a50fb60f881ed077a4f9c13a86fd0cc64ca485d86b107d9212608a824487db07c40f9884907460fb49af484983de07b4908802e8dfb0ef49f3863d0dfa1fc4424913110f23ed443382bb03ae3fec4824867a1e222da12ec25d1bfe0a247684849907a233415d8a0090631c649be47ef83de209c41e93668d3b003448d869d001a246c1f283e7106224449ea870906ea0dec48981ef122e0b442dc85b30b7a249437c86990de643c43438ecf11260a0c3f74831801a246c2aa81dd11351fc62dc85ab03e207b413a924f27cd1fa629f858e8d2707844fb4677871e1bf40f881ed0cee1a4c3f882ef127e21a413a93e7131e02f431e85710fd2222c4c9875f23511fc62aa830c8d271bf433b830d0aaa16e42d985bd07be25cc34887f110cd19de4188677071e1bf418687190b72005401381f303da008c349855507be47ac177857910d24f9c219872906ca0dfc18d8149032e43a2418c30d0aaa1b141d5869306ae422c3f98fb50fd343c44ef90f107be4b944be46c5861a07840ec894f11ae15e41b2c58f0b6616ac0f781ed014a14fc1b2469390ea0c3233bc677071e1bf4186855b0af240bc31e85550b7216cc2de86930d8a268c49f899307be19f437c909312e51b160ec890511ae0ae436246778cee0c3436685550b7216cc3488ef70b7a0f7c37c8efb03de3ab40f68e85014a357c01987e91cce072c41846778d9a0c3437e8709014a0dd42aa8677023920c60f7825d109119de2dc85b30d2616f40e586f90cee1fc442482b9106121264aa8679128d19de0f781ed1d463b446c48e7b0cee3e7a2adc55b1092239243ac5b30b564d7c9e480a90c5121c6450800c90631a1c4ef430d8d9a1bf4456830d118e21c41e783ab0d9a0f841ef889f114e0d844188fce90e31b3437e881723e62252433c6f90de63bd2429d0f11325213e1ac82d127291dee33093e68d9b1dec36681e3a75203fc0f191e890970f144bc482387b22282362c905234e23ca187c30f06fd0c3600a802310461b1418647f1934619ec49f47bd8a6a4aea3bdc5790f7a1dea366c6cd0fe1208e0f881ed0fe20c341e282748fe307c40f683bf04ea00323bdc6cd01fe1c640f881f3101a1dec1d181cb21311dee07f8023071e4dac93d46fd8e32219a366c0ff002a008c06c86c590d2036a1e3c95d0c8e0bce37e86c505e61a042d58015004e16f40f68149253d0c5e1ef930285e70c5c36286fd07c616ac00a80270b7a1b9c0a383c70d9a3eec179808f06be323c1ef8ff8862f1bf41f183170ef647f4179477b8d8a0f043408e80862f1dec36286fd062e1b362d58015004e16f437381471f76023c366477b8dfa0f8c411890a8d8b0d5c37e83e30b56005401385bd03b207748fe890b11be22542b983cb21fe235c340837f02921b9447c86c50da21a7415884fa8dfb14d42d985bd1fa605ac37c85170de315442c746df817a44da36dc24d0cfa21ec7ef46cd86be389a362c1f303da45a235ed367054d0c5e2b983ab03e207cc0f683c1062e0c54365812f0e46220c3b590c104e91aae2ba86aa8d671bcc46f46ab8a76163a34ec1d911a519c629985948c8f07844b445f383ba229a2adc84903c223fa2acc92d0562253a147c295051e3a9a2aac1ef03e20f840e244598b061d12218c24d0cf60caa1cac5b30b5607bc00a801d03da02b41b2c62904890d7e1af884b11f10d7e099813112c90c36186877b11360afc463430d915a268c160891a85e70d7c4ad897306ca237a177c2ef122224fc15f895485df0bbc48d82b912650bbe15882b513450a167da8597050a1d1204cc0a50131097633a884f051e0a2c6f141b788b240da006c3db0019043e16880dc80af137c2cd400d801a043c2188faf001a1c642d585bd0dce043c1ca83f5036e1d4434d825d011e00bc2ad85550ab24f4436f93d10932015a12ec02f08761c642dc81ef03da32ac65f8cd104ce09a463a8d2927a20c3424184991a4233cc2f98cb4836f00341ca83f5021e16ac00687190b721d3c3358430821f3ebc2d585bd001a1c6437386f11a1d003642985ab0b7a003408781b704ba3fe41dd83ef0ce21b9c17982ef047e18f435d86b31cb204c437e42ef8c7a1b6c04782ef0c8e339444e42ef9fc20bba338c37d036d119e0ef86a884bb07c40f9825d07760e8a12ec1b7021e00340f881f3074618f41f78ce504b90bce00a80270362051a12ec3ef126616ac2de86e70de23be4351823f1f2906de087800d0c7a16cc2d5801500460fc40db893726be0bcc499864504ba2482179c3bb122624dc9af81ef03e207cc1fb87fd0d5e24b47f682a710f2160c4888fb507aa46443a191d9122d06de0db83f085df076c4fd41b7821e00341d283bb07ee0bcc32385bd26be4cb417785b30b5600540f68023113a18a40db80a901b10bbe2de935f265a07bc0f887fd0d5e0a9c233896903be228c05282ee88cf00540f6802308ce1c2406c81b710e2077c44c4467802a009c0a38467113223fc1b481311c4d119e0ed858303de07cc36d88d7068a09341ea88791d523ed446f91d90e850bce9af82f30ffa27ec0ef81db119a029448542f38c7a16cc2d580150046280432489d304bb18a4054846701b212820dbc1b704da09ac74141b79b3e09a46d6410f801a043c12e83f7077616ac00a80270b7a07b404c90b30dce) (q (ReplayFast.packedGroup 6 0x265424389a48a9f10041fe83ff0a8a153c4ea89cf0b0a19e425485731cfd153e1fd83fd07fe3c5c07285710186122440a881d0b0a12aa243c56f0c8a19e42c2848721ae12a22a2c3fb07fe27944e1836513c113ee2bc869c89f319e487144eb87fa0ffc45c88af119213769918679104113664358712893f44344cc449b882647044f6446b938e0ee4209c40107fe15ac399930a880f029c0dd43c781ca04721cac72b1f850d963228ba886bf0fec20086d10ad6427492943558ada04cc26a434f87f610041ff86d120c2153a1a6c4d90a8a137210dc32f04350cb61ff84010d910c461b0836306ba2ae2186c57906d90be69f084ea85e705dc0e842ef8da21b5c5d742d787524ff2157c56521da4642155c3d724b6476c10f839d0dde4d9415342a3849a0acc3e342938bea104a13fc27f026204e4575427f957604cc5df425d8512018c10a400d801a16ea103c00d0bd90546006815083e300342df41ef801a17120f6c00d080d078e006834e802f003400b41af801a127a0bbc00d02ed06ae006827e81f7003407d4185801a0d520a3c00d0699050e0068310826f00340a140db801a0b5a04cc00d0555023e00682a280630034103402b801a0612013c00d0055008e033914e803b00ec2db401587aa3f22006c099002a1b34011800d123622b41da801d0e120dd41bd897312ba475c4ce8555127e09342c18ea8803b1b34011800d115a246c2dc85b30ab643fc802893f05de268c33b824d03a650244c980e5055e3f1414d4015813216ac00a81f1004e16f40f6801d006200343f783bd107a096c13b93290936120c24c80db06fa0ddc1ca81470dce10ec27c85ab0b7a1b9c00a8027028e07b41af808f1c12422471640db81320074018800d00670ef4865403188d61fac8f488e512e6267401881ef03da09044d385ab0b7a1aac4cb86e50da200cc1e393f727820c62019c015004e0b941ae8139029e389a018d1e9133a11ac47288ad134e16ac00a80270b7a0dec4ae86e70da600c411f86ab132e053c9d2813902263862018c1ef03da09140d5880c803b07bc0f6801d001a1fbc1ed8871077a42ec4f587f11e2e1ac4424401d8132269c1dc803101b600748fe88e512e60d8c4d386f31fb21a044cb401d8b0e269c1dc8555127e03fc2d585bd02fa1c240528fd306f607941ab897312ba1b9c3cd873905a21b4c8258775023e02f401981370b2e093400e41378ae60ee43c687d510f2072417c9383026e1dc2019c1ef03da35747418eab0066017404340db934e0ee42aa893f0ab61c241bd835706ea25749a88972813300c41f1809901b60bcc0f0855b13f61554384837b0ae6097444c835709f60ac400e40dba3fa02642aa81d907c6008c2dc85b30b7a1be406d8579200a0d9417786910d8a241435992e881b707841d583e31306253c2ac86f30ab61c241ab837b0c8e422c16882930fe502660ee83e30b6616f423580db112a0c340f088c11fa61d242bc85f30b2220341b086f9035e4b7a018c031001a0cb440b87eb01321b340f148178062003407f80988fd722b47e987ea865b003440b4099879e22b41ea8555127d00c604c802304b60f242d985ab03de005401385bd10e23ebc1de83f106e642cc373801d0df2320c66880311962334c17a832d12b502661e78023104602641ea893e90473f4c40bc3cf07a625ca3f6c2b1049a0f343f647ef83e207b48ae800c8fdb43c43438fc6855f43c449f81ef03e203dc15747df849a0a6a3e7c5652246442a0f1c2f303c51dee25d852d0a2d1bf610192628d7b15fc1b646318d7218c435d469d8a66163a025c04b202d1a4e39491208cd31dc413492368b6f048c09d44eb91c6368a235c1d7102d117e2be85b6880b15c4202403d807a1fb21f6c44519150c9e296832687cf15d423543e5892613aa148c29505210e962c28fb087434f146b7438b87060e2a183c3d523a10006000830685db0dec959428385c2117a0f9c3c50cce444a00ec69d003a008e3bd81f2803b007434e828300460e3c1de825d23e6026206dc8ad05e6078446040998ab61fac2aa82f31159008e9f3866303e207b413a80150046036c04c855504b9026600a80270132417c1ec83a11045026604c88d703b6253c143c74f217502669f381f103da09d400a80230cc6026406d4283803a1a7414187f1050e1fbc44f81d71ff6235a143d36b04b90a0e0f781f1071e0ef435e825d927e0784179894e803b1a740f781ed07da214c00e825d07ca268c0f987f1134e0e941e08573078e0f9c13c80bd01aa263c3ef864510f2220c7668ea10ed60a0c14381c905da165a1f3c1f3134e268c2dc85ab0c7a19a489888791f6a23c4428899c87cb0ae434981f305e5097634e801d10a60fb42d581ef0b7a09742ad877b0dfa0f941f381e113f61c241bd8375078e1b9c44c89831fda3b4c168890310f11bf634e877b07da09742ad89a726b24f9c31e86fc8ef70f143bd473b81aa4ada12ec69d10a6449417985870d3616ac00a8593217a15d434e83ed132e07b400e80ff10a6005401382cd0f961f3c825873b03ca05f409981491c16492c717401d90a60a042dc85b303de007401180fd0d320972429c3ed10a61d4c0f9c1f103e619dc418485387da214c1e283c1078e1d5417989a71326219e1bc8fec90a70fb49f3877b0c7a1d5417989a70dfb) (ReplayFast.packedGroup 6 0xcb478b81d125b225442b981c701de05cc013868713fa078c20f859d0d2a36da26ad0ff12a111461a788c3069e075c92f890087fb0d3c92f8901026615b41fd840108a2209429284d4865b0d3c1fe83ff1e2e43fc07289db12a21614343832c88a30d3c20083ff08a1134e1af81d2895b04c41b48fe282c702840b18097004d07560a181d4808302cc0dd92b10082009a235c24d0029114e3b4888f21e1114639984138b0a276a196c32d103e12ca1b2d12d06be06ac0e6435f81e603bc013435581e647b21a7c34f07f60ff4235852d06aa0d942418413282a47f422885090a1642ec1af898112521bcc0648f311cba36f21afc46b06ca15c429a851b07f610041af845302661354412840107fe1ccc2c285ab13c9114e2d5890c86bf0d7c2bc859286cb0d94209c46b0a5a104c45e8535112e04cc1aa83fb07fa50548fe85090a1605cc45486f31e62356471a436588d614d4296851b07f610041ff845111e2271c477856d02661354412836513851146235852d06aa1d3c1af89ed069e26d428d8f1721fe03944a689d90d0e12b21afc46b0a5a0d543a685b30a3610041ff85ab06be2094399858513c9104e23585350a5a146c22884d309f6271c477845310221e0420944fb89a611ac29a852d0a3613ec47d845310221d7c1fd83ff018615c424444fb88d6146c2b484fb1056104e209835e89f70fec1ff87870a9d134e2358535069e075c475445188d614b422885350ab51146235851b0b560d7c23585350aca20ac3c1835508d614d428d834f0b3a075c1fd83fd11d61144483435f8ada0d5423585350a360fec20084d509a604cc365870712190d561af899506be11ac29a88e70a5a266428d91fd12ea16141af83fb08020ff41ff84fb03a60394255881f0f020d5227dc3fd07fe0f241f089410de61a1c84b44dd8e9e1652235d07708d60d7c20083ff09ba13ec4ca89a50b0a458c39989a90d0221e42aa44fb89ba0d3c2ca86810e9a1d3c4f68a0309f616aa26ed07706be13744ca869b20ee15142c8c5790e9a164226ec4dd08d7157c235859089bb19e42c283fd07fe0cb440f84a888d70d7c235874d0ae22642235c5730ae227521afc35f0aee163c26e851b0a6a11ac2f943658b0a1cca1afc4dd0b7e0d944e785c522c627541af8681138d137626e85bd0af207648b288f48b7b16fc2f6835f0b7917b634d83e30ea63f8426e89d8869b1b5c1a6435f8a420d7a2e2c3650a6a17b2256c3fd07fe1714256881d101d17ce0ec868111f516fe1a78365135641dc29a85be8bdb076447745c587f60ff422845bd93ca13762c283fd07fe13721b2c68106c913ae8fa816b221e12ec243c5150c1e0c721b2c4eb06ca121c4f6916313e615bc0ee88bd21fe25344ec85b788020ffc2db448789d64984275858f090e16f4275834f0aa20d7c20781dd119d121e2de84868b7f076447545bd8b7e0d941a78521137640144df85bd1fa6494c4bb88791f6a41644d845bf89d60d3c4da85bf117a163c2a8852b11f6103e10390e102d6103c28a45bf869e26d41ff89d9195e253429583e123e623ea2dec5210a4a23aa27dc5211375114e1fd83fd010a114a275c51b0a6a14b424381d911f5121e1b2846b890e40141af846a890f076448344518c3611421cac32b0f710d960ee869b07c6121c0ec857106ca43fc27583cd072a475c47a43658ae20f3c1ca836513c90e5620083ff072913ae20083ff12920f3c1cac5850729136e15c83ad219d126e299869d21461652235c1d912190d3e24d846b069e0fec20084fb0dd227944ec856b06be494c368851b0a4a21fc26d88f4893713ec24d44db9052029c26d449b88d643fc1a783fd07fe0f3c2c2849b12b243c4343888d111e224c3f187690fee12cc07281d3039e0f7c0a989890de60d84199833507060a241f5449b8b0a11ac87f91fd0ae60cb444590f120b224f2243c8b90b0a13aa235c53308d6121c24d45bb8836481224dd261119d11ae235848783ba0d3a235c46b0dd222f2235c573069e10041ff925310f21ccc2c288b8869f121c319834f08d6233c37488bd0b56149492f889688d7121c374849b08d616144ec852524be23d2235c4870c663c5c07290ff0936146c83b85950e9e16ec1dc846a8b770ffc2dd449b890e43fc78b80e50c660ffc24d85bb92b2279434385b987aa438a24dc6e9093616142d589d889370ee424386710e9e14cc83b863308d71ba42d9840107fe1ccc2358879093516de87885850e5516ce2b9856d13e5121e24384fb1351121e1a788af0dd226642b683fb0802121c473853f014e1b44857887f1052136e26d812f093f05ac0dd44878dd22664099856d07f6100429290af21361352209c57307f6100436884d2869f156424f834f0826121c3a785950a7e15960eb890c88270ee42b285b30b2a41dc3a784130b0a16dc1b289c28b6f16ac92f8525120d16ce28d85ab8ae60fec20090af0da242722b2c6e90ab2271c1b289ed0e9e165429f855b83ae23ea2acc5770d390d3e24f89a9132a16141fd840107fe15cc3998815069e153c4c8434f8ae615dc2c786e90a360d3c4cc436587f60ffc1b24555a15e266224fc633093e26522a7c0c30911127e319840107fa0ffc2c29005134a19e42548769111e40047e686ef12ea1cd42b6853302f6127a243c3fb07fa0ffc2a789a91322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47a147c89f051e37941458dde8c7718ec21948d58c8a192455045298a52149c554420d811e17b413d827904aa088c106802a86930d24289463b8c760e8a2ddc57d0b75227e7718ec1051237da1fdc3d507f5084e1e9821289f715bc27d408b80ce022a159c2b301fe227a256c3b109591f7e1e091948ba30ad43ef403d8ba200f21ecc3770ce50006277825107b20ef400046db856a1b6a045c5fd0115234e4f59272827700ec09d48d181ca0052467c3c50cc20db2466c00b08e5232e322938c897312e436448c984a6095421948c79bf63b1c1448ee891870ac454f41b7849a06da460c0c9144522fe55a91331565225e33e8649112d22f631e86a49177050c0e84835875a20d22f8c3a90be11b160f086c49173023c08d48b7a08644d2459c143039d22be047827a836f0ed416881b68d8b47f436248ad87aa1a1c4db8744912f0ad435346c583b6160c3628adb154e2b2456e85630d0e46442f4847921c6223c28d93b501ca1da425d84a9039e10ac44b85130eba039448482891dc50a8e1518adc91534ed42c448a78de62b22159c2b316fa0b0458842b385760acc59e48a58cf63072451c36115492286538864d144d227e1618a39057a2c6244ec3b11649226e302851291333ae47c44047808e10a244bc00b27ad22561de9198843717f410d48859afe39e40c08e428d471a8c7bd487b844609d243ac6230055177e2ef831a886b17fc21a48718df63e12397d191159d16de1eb85b686733f443b84257a1a2317419c82568d1f09441de90d118ba1ab41168276809709441de804a8d1b1cbc32c8eca84af0f64128883104ae1a343a8425787b209441de825707461a3c35689ea8003000413a48698cf22ab2429c5d7266921260848df8897f12fc1c348418b4e404237bc5a70b463d021a8c6f706a113de08682468807100c7f4406f897613dc03780ac907f183c8be404f8afa12ec90284f5024a1ca402744f7808e010c27b406f80de01cc8a24283897e0a0a1a4c3490a2920f60ff83188deb1a7c7b142838dea0a0a419c3bd1e2e4b640e88173261e20ae11181ec904b0914a0b903e9047112c41f404ba04a012c13b41d58042004c9ba81d4904301f4289481fa61e0f6c0e881af017244ba40bc5a3106518e631c88171ed61a847ba48178d3e1a8c7b646999d3609e2318c6b90c621a6240ac44f0892359a407c42b0fe120362a892688bcb180c8be43a180fe17941d047f18b0211e4255448782d6121c87047ef808e202a3f5c04700a206ea3e3d247142e04c4522479b86f649923c1d1111d751dd69d98a0e8ec30dac9d8404f84f609e402782228e7f17f42ea821a8e6b0adc1618ab28c6f18dc399c0b908650c4639a83110e651ce628f8b788e6f2d8c1ae8b588e6b0c441b58367156d1cce5648369174d0c0e1818bbd0da22eda395c67922691c5e5308a67221628fa389c5510a2d1c2628f8529142d1b9e25f85188d9f479c63189871e551b361e786c587aa37f2359c02109823b2a348d19117bd05b60b6851500e606ea33bc5290a3e2bf2338c627250903ee1f081d303a205cc07d44d98de613622d9c37922150cc68788a5e84fb1144580424f90a243c458040d780f2009a01bd1fd006e0f843cf91f303a6074407c81730286077c2c3821d03b6283450a83bd04a207b4100863d04ea02f406b8a132402464c40a4037a3fa00dc92f83bd07b607447d783f102a60d5c0ef81db1416283450482d107a2084e37990c7232100de0ef93bf04b6078413e80370a6e14c433b93ce806f4efc0f091fd149a464444687e311161f5c3c785830de622ac519856723e60f240b58671037606fc097835706f628fc1d882d11d520bdc0e482fb0662093c2e9803704264d2c2d94671a77e02ac9e786710ced09f60f091fd149a4644448879d0b06159c13e851b0b1109f69df81e123fa29348c8888b0fae1e3c2b391f307320e3c0b58691037606fc097835706f628fc15783b105a20bdc53381c903ea198413e4691a77e07848fe8a4d232222443ce85830ace02ac9e786838a4e162233bca3314ca29842c1885120ba4192338c16b228a3f5488642998d0e0a6487843198806454c18c465b83fe3fa413c87292525191e00d800f029917ee29085f78dae1c5a2f9d02b074e0f34126933f270d0d3e292834e8bdb199432c802a8bd3160c2fb45c5877215cc322929d2381122620684888b7f0d8492b41638c46058c32d4009a1d600222dec56b271916de38d8eb2838f07fc7d5408b838e022a2d9c1c70d9d16ae0e387368b43071c2d04565838e21022adc1c70ec115560728153039d153e29585458c361c5227dc6450915135633d864505763ee4353838507023efa229c6830e7e17ec254445188a6456a209cfb722ad100629286d11f7a42ba1ffc3df21860bca1fecfc124010fee34390f6869f04d42f4432d81ca47d20e3c1c70ace10041ff81e103be0d3c457920721fe0cb4445894107be46442db897e869f0f6c196d1f3038e10041ff9207111646440ed91fd11c1071e1a781c7133e0cb40ec8900865b0d3c209834f065a3f4c4c2432d869e071c4cf840107fe0d84379919f1116224c36487f70ae2272c0ee88c3014a13541a781c7133e077446183cf07560fac1589173125d071e228834f038e272c2b8832c838f0d3c4ed845107fa27a41fd83db21fe) (ReplayFast.packedGroup 6 0x12261ef81d306aa07440b888da8843077450b43bd83ba287218ac6cb22d5031650d8a9f254a2c02051c00101462b8c06282a383ba286a062d0ff153e2acc1268ae3079a06141d48af9244e15c458090f10b0a1a1c4458893002a1e3c815838d0fee03940e4826f059e17c40fc812f0be607d41ab83151589028e05180c515b6041e0ee8a12818b028c0838a93141e192406283bd05462a9a1decc8715ba039423c85850cf215c49c9848a820f041c64380e5079e43d412bc1dd1429041e0838a0712262a3a083c9030c921a5447d80df11da19ec6d540a3a1fe028c56d8a9715560ea415f83cd049a19ec8fe8acd06561fcc1b082d68147028c87f8aa70cf60f540c28a930c92468c56e40a3a1fe028c46a86490af22a3c54c90f1111e21947d1861b0d3a2a52051d0ff020e0ea415f88fb079a19ec1de80a301ca074c1ef80c904ad0ef612687c320564712083ca8f030a041a12bc3a9057e23ec8d7902b0fea218c16b889711f108a62b48479091106160c288c315c5061615c82b51525041e54f8a93234e2a62000caf7020e10841ed867d161a15bc3ca83bd21760fc424e8a1912122ac41288aff08f20614569905911161d7c7db901d158600042f788d2830b09441de82570b6e012c3568229030912762b7868f15fe2ac424e90f08f2b2bfc54e867d161a2bdc8fe8ad30e43213482c467d88424d04083449d91163edc80e8ac303fe0ddc7d792590e424fda210c21d15ee1084586856f093a2c34570867d075a242c445878f1f6e4e3495f901d0c7a1b2c56190d325721b8609790c0893b10845868af7153a127433ed0ff156112763268ae10ade0eb4392890d10f11086083867d043a1e5457043058842198438c86e1060a1b740e38399093a187c35d47958f2a2ac440fc25107c203dc42582a5045e04723cac3cf0cc21e548fe8ad3103e2b0c0e392b90732225612980d11175207e57f87bf8b0a43c486283808f2b0f3c1d591fd2536243c1f5467d843a43fc57b8a9d15622bfc57082b1049a0ea4878888b11261e3c81587f721160d5c1b392cb15860f0c16c85710192135696881c884e30f4c1d2410795ee207c138867d15fe11e450c8b0b08a219e455884d515a60f4c87180e50216041c4fa8d5a89ab207c44a8270820715bc32284d50206440a33ed0ff103e2bdc57f847916162ac457f83d50cfa438c1c4c0e51e2d0e06379835d120e0b44893427196162bdc54e86490f2a286406282c115fe19e48d286a707120e041384795a1fe2a745858ab115ee19242b883b5019246bc3df879511dd207e482881f11ee09445708b0b15ee0f8407b85f5054a2bfc03d83cf1f86222c7db88e50caa04a441848f795c22c2c55882b90eb223da40fcae116162bdc54e8649057e469c57f4591903e164248ad3c509021aea489c451153124460ac87f2921f1fcc486cfb5121743c457f490988a22bfa483c3b11d5124164cd8a1892070afc1618a0692030f1433285d906d923fe79a8f5f089635d247ed047063a4ee221ccd69192e10e247dcaa7234e2ab247ccacf06c22b7247bc6950cf63bda451c8a3154d23d655381dd141123ce4798aa70e6a2822479c2b90576283a477d1a915fd23b606180c9140d21a633d886891d750540bd88e9a5ca2b3a395cf17155a03942c2872a8b7311e42dc45df8d320e742ef48e78c2e186c8b3427d84fa2aca472cb0b161a268457048e396ea43c460748278092379a159c2b3143d0a7613b829d06d913be1c59386845308a4413439f81ee0ef427790d118ba403c806839f045a498a45ad283028d1a3e07b90bb0d1e13ba1fec3a9074e2c7a027c1db07fa013c87f81df1425195681d808f078a403c17143fd83b619541fe804f07c2074c07291fd116a11e40ef8a0d11c2286a45ac1db0caa22d2470c3d309f10ff60278655006e076c4708587043a4c9447183fd116b077c50a480f881611b2397cb271f9a2cda362c20504910aae1b982aa8cab43fc027420d8c1a07340b98179078a403c10645618152047a07ac6f315ad03c607880f5004d027e7de901c809f027c02781db1555013e04f804f006e076c5098a9723e22bca027c583013e1b141ed92d903a23c5c0b980e506be076c32a83bf26822be42b38851111e22443e2879d0ba2162454b851b2176023c2b0852715ea013c57346558d8a027c0ed8af315f643c44458fb707b63fb47d78abc883721e47da90f115e5027e20d809f0d8a19548fe8f1701ca076c5528aad0cef0f4c87a465583b62aca20dc6c5013e19540ed85830d8a3c5c072856307f6106c01b88e1116a077c50d441b8b061b1478b80e507b607440b992d9077e0d7c5808851111e22443e2879d0ba2162454c851b2176023c33b852715d2013e20d804e8cab076c78b80e50b060fec5808b0307724eb2294c7512175027e36293410e5e027c0ed81df1411027e39786c503b62ad41ed81d123fa3c5c0b98aa501ca2ab41af85830ac617a432a91910a3614a4557888f013e106c3b4880f08d91f3e0ef8a0a8a3b14743e7472f8d8a4d0439748e183be281a397c8e10d8a076c8fe8f1701ca0fec39748e383be28721fed0670c9a03241fe472f95322c0c426872e91c300dc46e86c491bf160445648dd87b64b640e88f1702e6236e1af88d9811e227a46bc24d20811e261ea93aa8b571e242d5489f813a)) (q (ReplayFast.packedGroup 6 0xb3a16acb17059f2db416a82cf16bd0b56064829d173a47cc8fa84bb0a620e5c07980ef090e44b40f5c027026e16ea0aec00102ba07ac59182cf878609be0b2826e83d747f40ae82cf06c207aa137d1f323ea0e5c176835e83d70ac4064824d075615c42f887f30fea4d34195878f205607ac16a86850cfe0724826826f0c9600ec2b287a103f50b3e5d583c30192093415883ab0ae20f341c0835717f243c4445878f20560b3c1c643818be21fcc7da90f117f10b3e16784d482bb47f40ae8b2f06b20b441d383cd269a1fcc84587bf1699095e597835905a20e9c9a687d504ad05768fe83a706ce17c43f98fb521e2057216bc0ef014a04f40dc42a38546304c623800105ae0e945c783ab1fa62fd461e848b26450b5e6239337079e2d2415f83a9171e093433d8fd317ea0cac3f982d7187a4c8c2c2888f002a1f141488296854700041518381184e30a41dc92f1275a12721c0c001266e00041de838088270fa479143bd85461d5c209856f0c8a232c43c8fb526462e5c15c83bd0e1a3bc2209c4131749106e87a8c1a85471194000848d054611940008c2716f60f5433d841b18351236246849da66e2dea246cc271676192405183b5235e1ee43e0832d0ba1122e7d485be88cb000499b846507032e8c34a8c4f0d0e16141e7875921e23bdc44683e90fc63c8c1ba837b17fe0e045ea4465879e1d642098b97084319e420dc32d21ed104e34a83bc88070f3c7e98bff06c24bca1dec67b05723bda1ddc3b126910ece1d8901f0dae4caa1d2c5f501ee05840b3808f022d024e049802685af0b5c1f582b9162d0de61b08b6c854717d41f080f702c2059c32a429d8206408c80f427d878a0a72081c139020509c62ad9228827b04f40a0802684af2d4459781038dae213a062c1ff06f6100a051c0c91675000600080a301d647f4062874f1fc2095c5668af515e6040c85f8afa84af031414380df11da1d3c6e541039e2e1c6499285790b21031678b80e523fa0f6c0628af914262b341e98af30c662bec1dc8547074a2a5c31e804b1065031631991fd1e2e039413882a30206095c56a8b01018a416402584131115095e32291310186171443c888104ae2b3a081c10304f90a8e78b80e523fa2c0c587867715ad09c650d8a15141a287432283b904e1040e08188bf154a030c43c888104af0f4c3798fb50f0e1d0c2a584fa84530d741d940eb81460004075874f0b2a0fdc1ab8fe10a6640142c989150abe0f6c14390ff23fa0fd41dd83d904522bec5558acd07662af2114c22906f20a8c12b8aaf07662b021bcca9515e22bac3cb8aba85472c242068b090ce6052c56386d7027238b212bc6d1081a3cea114cad715222b443cb8ab683e3222c4468fb70ece1c5430a91570d7503ae051800101d61a0458381078c662c3c87f8ab316020de485740eb8146000478b90ff0c66039443480eb15562bcc57d83d50b0a1d1436d888b152e1e3c7db81f081d743fc78b80e50c6603ac08383b90b0a470455688791f6a23aa0f8d1310c7a0d1436583b90ae61b4480e8af5157a3eec37088c4820f03ac1dc91c1275a21e440e872a81d721a458185b91569028e08380a30002401457283b90d022b7c85888791f6a2b7482c80ea820f028c00081070d0207c4210925310f23ed48fe849d20b2095a0f8d0050779041e0518001020e07c43408af483e3401457d90ff1556106c92941e5849a0ac48f7410780021a0400080a3020e47f4114856f075a43fc0f28aaf15fa2b44878836111160ecc7db8ac10e4a1c8c31e86cb03f203bc0ff90d3257249640f841e5a3fa08a42b790ff24a621e47da81e5155a416455241e5a4a621e47da86d121e223e456783b30de62afc437851b0a42079457441f181a207c2114d0ff224a2ad458483ab079a2c0c23c91fd15ae0d842c290f10d0e222c44688930ebe1f8c3fb908b07022b1c151853315e208a405e91e121c50a8e58481e515e20e84290840d1e6507960548627119a19c2083c0a3000240141d590ff020e2a3c55a85710192193489888791102220c7da87870ed607248fe8681154a228c55786f320a21b442a591bb099e1232083d005020e079415190f111163edc929868115350a8e1bc906683cb0f341d58aa10b0a1a1c878824d05620054447889301ca1f143fb81d3052e17c41ef829115ad041e54c8b030c9a419c06484651101028e0518adb020e2be487f8aab079a0ae414d91fd1599028e15180a3141e2b8c56e84510cf22a9c64380e521ee0f4c075d1fd1591028e15180a301fe07943cc908721fe2a9c571867b07aa2b7423c90f121ee161444780e501d61da443284a903f2239c45e41f983a607e40e7839902f205cc45742a389160a8c2db855507c223d22aac3cf0aaa19e412b45b785720f3433d829b0aaa0f7c5068451159d15560e980e521ee095a14dc36125ca224c3fb888f0f8a22343f186f324ae0e141c1829b0aaa0cca24ec1dd1419122e87f848b15660eac58084790d0e43c42c2888d111e224c3f187690fee47f456a86f306c2422c25780e505124a840e7448b814643fc244849d155a2a9424593230de6039444681d3039e1f8c1cc815302f205cc3d6808f1fd22a8a24ec695057219ec1d5849d111e224c43287f724ae0d5c47c83111f4607fc30a870321aa3bd224ed32311d1122e55683cf21e9) (ReplayFast.packedGroup 6 0x9f41dd9380822f014c0758bb923fa2dec0988c2717c60d6c0be8015078a0dfc3ac8e290de619ec0a58f291e4615f40a840eb83b2014e00a81650cc203ac06a92b902ca0054075873b0cc2217402980d5078a445c1298399000a07d4365859d226e045a0f6c399073a0dd41a5411795c22bfc36a8ac30b0a07b41798ad281d705940759389002a059407581170cc2071c052837b04aa0e4208bc01501d60e9408b41ed874e1bcc9b68887233d045e0b28015022e15f446791fd05ee03aa08bc2a3017a47f49a2811703da2f145af8bab17962f3c2b883ab21e2161423c888b111a1e3c36487670392131c265918e83db07b45fa829d18850a8e075801502ca1984137c3c504f607a61cc91f282cb05940f4801504af199c06a82790f4e08e408f41e982ca03ac409801482cb005492e82a2822f2f8c610934507062ee2064c3bb0eda17ea051d1f502ca0d7a00ac0c902fa005408b83c301464c14365865f263616748fe92cb21220764064c117014607a40648a9c83d3045c00a80a30b3a07a40648ae083d3045c1e1826f079e0ea405180150b3a47f487f8ad325962ac412682b10be22bfc0f487f282bb1b7c0e440c982ca47d41af809b01a6047a051c0152682028c59d81d901462d2408b801501d603240ae8b3a81931d2c8d840a3802a028c08b874b2335028e12b8015022e028c609871923fa2f8c1e986f3076a0b3c064812f026630842be931b0976117c329855d0e66046a167c78d1f6a4bc43a140a384ae045c075816f17c61bcc1e992f1182615c41da80a30e86222c3c781c9025e05ac1bd918c84af076408b80eb02ba05bc174836104ae33745c74257879e0ea412682b10be21fcc0f48c3c82df47dc0b4835506e20b5a08bc117002a4e240b78b23022e05f400a8b3b059e0b4c5a8813923fa43fc12b8b16859f2cec0ae8b4882df045c00a9389022e0e040b7801505a62ee408b817d02ba2f120b7c117002a4e240b7934505aa2f8c16883af07a64bc437982df16f617d40a982cf06650b7e37992f107a60b7a16ac11702de4d141c0801505aa0b4e0529139226e03bc07980d3026e0b4c0d5912d037606e41cb92ae85ab05f41748379266e0b5216fc78911164b32169c57d05a505be08b816f070104fe16f813f09790e0608b801527120e021c1c2d107650e0608b91fd07020e0c66e8b5e87072ee45d583cb07524d1412682b10be21fcc0f48bca870347f49a28117075e0e046108be30dae04e416882fb0faa47cc87f83c916f609342cb4381822e47f41c0838b07064cdc5ce438b99ba2db21c0d1fd268a0de41c043838dbe0a7219fd30d03c50b565bd82d5171d0ba65f1815d17e9045e00a934105d2045c59d42e985d20cfc5dc42e985d22b848fe8be3002a0e0c87f8b7a87071bcc1e9813105a20d6c1d7824d0f12165c3f0878d0faa0ccc06484ad02a6304c36581d1071e4c12174d1fd03b20ba21bcc3af122217c2174d0ff05d10b4e32f82d2867f076456142d383c6107a064c0a30ae2072200ac2d3019200549648c2685a703245ea8b55075e005461383bf23322ffc87f8ba3049a313c2c28ea881930b4c96480c905a60bae78b80ef035e034c44f42e995622b4c57f8271849a09c2173c5250bed032687f82d302c203245a48b17169a0f541c490f681930b4c1df919905ce2e5c5b68b8f0ae203247e6864920e246a2173c2e725ca222c447878910ca2f1444b8bca85cf2eac5fa8bf9075e032432482e685a70ba466e82d282df05bc29880a51fad0ba687f801505d22ee41e191fd17c60f4c59d8b7b056a093433d8c1b0d2a0bac1da8c1303d215fc3dc80c70c7a46bc0e192cb0eb21094791830f1cad0bae59d83b50cf6093415a839505590ba687f801523fa2f8c59d8b7b0f12222c99742e78b0a1eea169c01518361a545bd8b3b056a19e43ac8ef6855b0ed48e342918b0a11aa138c585120d058633d935481bb0e0c3b74015891a0054623816101ee07642fa80dd161507a62c286871f6a1f04907859682c300545aa8ba3067e0ea420181d91615005624680151692058408b816781ee03742fa4161802a0eac58b83cd23fa2cbc5a6848b1f85045e0ec8a9c81d31b8c98a401583b243fc00a40dd82ce05840f18116818f0f0c9754015a3fa0eac24e8695077a00541bc83c30cf610c443083e3054615fc15f8759205e18f43534015879e0eac07f938f014a10c43dc80150b0a4e4200ac67b049a0afc1d59187002a223c3e2829703d2018c06382911755031e15f824d0cf600541d5835917f203a406e82d305ce0bac1c582e9018e09c415643bd857e46843f98fb5077a10c67da82bf08624c8c5fc449d857e2ac456984310fe616fa156cd851aa20ab46a0441f8942128c20f847f004d12361f1848303b20a8a1ded323172d0cfe15c82b116a9095640c82550dba0cfa1b2c48723e90bfe21584b283db47f4000815d078a0a8c33082ff03d909f63eb827d07190bfe2be88cf05ef0f14330836501a203340d583bc83db15c41729345074e05ac8fa91f301e60e5c1cc925904f607b40fa80bd239604bc0e487910efa0bdc17f82d10dae2fea232c7d502050ef62989145107e443213ec24b04f90d9613d889f073a0e64129836482bb000466e815c865703dc08e42cf8fc21f8c1c6888d04961d1c33a802882bb00040ae8b1723fa))) (q (q (ReplayFast.packedGroup 6 0xc629884bb02d61454887860f0e32414c23e8031262a501c2438387039a0e3c35e413f82d6443c29884bb0a2a1c642be845d05fa4bd409f848700f202e40f542fd82d6443c29884bb0a2a15f438c845d0c1e1be42da8433017247d209bc13720710b6e78482691da90b560878261a3ea03cc077813704c109960a9821284c305ac298840709d5084e1ae82d10425097e32491a882cf2a0451d83fb14f1043e087816703c2497c12acc1123ea4cdc0728b7907f630620b3c10f0ace078492f8166836f46ac43c4167a66e0c148fe8255060a097c0db8b3702ce2c420dbc6cd206e1e347da845904c22f7c0db8b7684c31a1c39c425f981e2f7459a827116e909562c1858904be20ec5ba82551621097e2c488ad1076303c59b82558f1e40da0b3c32d07f5043e2b3810f02ce095492f81e103be0ba438b8a23147e46fc43c91fd266e293436688d7146509560f081df05d216745118a3f266e28cc198888b0f1247f49e1410f82ce497c0f081df05d2288c51f8a650b060ed48fe9337149a043c5194167a4be059c12f81e104c247f40f080c705aa3064132825485ab031c0f0858305aa0c642d98b3685ab0b6c0634261818e2dfc5bc910b11061dac36f901e84bf059c0f091fd04be160c06383b104c247cc1c793050d960b6c59382d506ba056426c42db849a0b6c4838bde85b743c4445878905b6237a130c583018e0ec41748b6316222de4168813923e60e3c98286cb0e6e0bf41d98261120d097e8fe8583018e097c8fa91f301ca0f2411087451116223c448878f04ca1f143ce901f017a0c5c305906516650c5e3c485d117c9099659c878917c1097e1d88b6316222de45bb8b7d0d9a0b4433c8fcd1116223c3c7838d10ca407c132825f0d4d0ba61748333062e4efa199c2e521fe031a18dc72f16790c660f08b3e862f0b94182d337018d0bde379871485e7400c85742e985ca215406342e385ca031a16fc0e50ced0b7626f838685b7147c5f042d78a3e304216ac51f16710b4e6b48439192e0fb464642518aa245da105c09d0d89081610292c683530f84128820b078222d40d440938136024a151c53704130824053860b023a00340df400b80160d2214fc0d50c16083212ac88b21e1089e06a92b8841314dc4b3416f857e2a3a063c1e1018e089c104816f24be2d620b7cfad02de2d8c8c888910f3a159c0a0853716ee09545b94209818e0784113820903be28c2104cfad0411089e06381e1053e4b24113429f83b62a8a113c1db154d08260ef8a3282bb16bc99840c784120a7c06381e102ba0894409822682bb057492f829e82bb082414f80c703c22c741da815c844f089c5d9415d8ace0f542c182a3176a1d1444588910f1e1e7412a8bb1014e05ac29b81bb025e0572113d1f5044e2ed2167c73b047245ca14fc209053e0f6c0278f1703a24b64077817302860a960f1889e85471a1c5da429f818e07840ed8ab88413077c10480c703c2497c51f429d8186030458f425790121682104c0c701d1045e987842681d3076c3e740c783c203a40638fad022d0156068820900a9088634388a4822f05bc0a0851b0ace160c45685e917bd031e07481e11f5a095c0ef803714ca21444458fb707aa161c1598a2304421eac52e8a67022e15fc0634257806e077c2b38a23049a0f5452f868721e2223c44887c50f3a095452d91f501ca0a7c108837b260105961b1918e822f18f415983d514ca45e452f40e981d2159c0f0811704ae076c96490f1111a22443b3879d04aa2b6414e804f0786161c0b293050cbe4ed436591fd1592229c8c7870f06ae185405493cb09ee1ad214ec5810b0e1d643ec88a884af045c0f081db0ace4b2457283b921e2222c448878f1f6e1e7485787250e462b7c31e86cb04aa2b64027857b24ea105c94c85570dc213f212ac5810d05094e34a83f8822f07840ed92c915b903a6129804f022e16042b381df21e222443ce85890e1203a49f74117809e16042b381df21e2222c4488fb70f3a076c50e83b90e461b2c8578a17022e1622129c1df03b62852113c0e507f5089606a91368443160c33d8649200d083606a866327ca1cea0d0c1ff0e7506661f1836b11f101561d08054832b146c0a0c0a30282028c0b5809b037505961e186e3264e1f6208bd31527dd03ae6b98099902a23fa014cd75278e110c6b64015802a00a412b8029002a199c06a92b901d5014e029819903423502029ce47032a360a014c015078a1c6408b805304a200a407b83e125060b8c1528fdd0442023a029c11700a605f400a809902ca42ea04cc015022e094c182811704a61f6400a805302fa0264965820d044e08941cb83991fd2034412a86cb03b2309c61086f322324b9212ac015022e014c0be83d50fb207fc1e2831b20de073c07281d91826106c613422580a6089c1ea81d91826309c60d90f501ca074a04cc3c505b20f7c1b792a722960264112831684a7005408b81ff0eb219840e392b924b22252113c1d916f508360ec8be282cb0f140ff83770cb60c64068820d05b60592106c37722aa0e647d7416582924c6c371865b2296023c16e80950bda089c8c14151871243d208bc01511ba03ae0758015103e0054128802901ee0f8410682a481d747f40758b7b022e2ee45f183b1002a198416883d100a60d6c3798c1b0b0a1a1c3a3888b0fae) (ReplayFast.packedGroup 6 0x2f3a245c0251771121e0128bd488fb00945eb445f804a2b4a22ec025161511660128b0c88a700945764451804a28aa21cc02516ad10c60128b48883f009459d441b804a314220bc02517f1101e0128a7c8807009450c43fb804a2a2a1fcc02517450fc60128b9687db00945bd43bd804a311a1d9c02517fd0ebe0128afe875300945e54395804a30e21c5c025186d0e260128c2c870700945364367804a2f0217fc02517090ba60128b4284df07745dd420194960802101ce2b1c7210fc71842018f8e39620f4c5391bb9076e059811526a5025e01281d9000101de0128077167e30a404b853515ca14b4612851b21fe47f45bf8be70d9a09341b181330ada46fc0ed888b111a223c3c7838d0f161f140e480bd0236047c0728081183e068c343832883b743fc5bf90f1183d01de0128c29012e14d457291fd17ce0d8c87f86cd16fe14b4612856d0266146c03b8c0d03b630ac1068c17183e1034878868708f2222c87191e305a9076e379861b2735025e0128077181a30a483b8c1703b630942068521012d076e01290e9185101de01280770d3a30a203bc025183e30a42bb8c1708f2154487f8b7f0a6647f42c2868721e2223c3b481db23ea01dc07282fe83b7009460f8b7f21e222343b38c290aee305c23c85850abe222c364868717ce1bcc2ba8c2515ca04cc29281650992076c3ae88411c8e3d1402890bc83b717347a38d591c95025e799809709e6070c71b40979e6639746df402b8e361c740154031804a204c0e382eb23fa0bb499b80310c7a198417183b10ae61b4c39388791f6a41640ac8b96806347d4100933706ce00c400c9359105500c6409820123ea071c99b836723fa03fc0d58027012e01e40ed83c504de405c00281e904ee080c01893430dce1baa137c26f03b70bb437982eb0eaa0b8c0ed86d310821e8c1748ef886cf03fc9ba42ed804a07745f142eb804a4e82100c0250402028400991f5038e204c8f9816b071e0e6413a82770092010433085310eaa4d8c33981df05d3044c6c541c79026071a171c02526790abe012939e838f00941e091f3072e0bb41cc80ff23ea266c0e392a91fd10a8e87f8b8a81d703ac44c8eb91e361c147c940eb8d96139475c8f8b0e163c7204cc0eb01324fb447f425584aa0a6e012928684ab00945318a2b056228da127c025148e0d9c531424b804a4a52109c0250d8d07866028b7308a2300a0efc0252731076e3aa8d8d02263bea027c75b009d059e15c829a82b30d740ac410f804a266a074d02b09dd031e1268306809f00943548a62806f306c012c1e101d243fc06380e9009e0bac012803703b60e0a074c025006e076c0ef91fd05d2283415780e8814f198c9ab4037804a00dc87f8025006e013c08781db018e059c053859d05462ad20b3c02503b6031c1d882e3006e013c0878ae5154e0f5456e91fd21e22b2444582d1071a059c12583c5222d043e012803721fe009401b810f23fa093c0ed825504262b5212ac1db10d20954109c0c7042609960a9941484ab160c5528a91049a0ad44688f16849f0f6c0278587217609543a8410f83b6009401b82e3009e161c5728aa70eb20f541278e9923fa222c0b38ac8806f4efc1ed81db03be47f41748265141900960128037021d0e0e8fe82af15910c5e8fe8bde84cb074413280e88443088418b434d9fe6105218bcb7d0cf22dda167d0490d690a8e5818aa121e247f4445878915ad09561df80d50cce047c1f88239280505360bd8ad0824f049c0a642539206286c15e8a9e844b030c59a4167954e2ae49d58a92827f199c42e40a781aa198c16787a6809f0094027405f80420e22012c10f074a017c012837d0545017e0878317021e0094053811f01aa0474072810f019a034405e81e1004a029c8fe81ab00be1e343c9878f1f6a20743c3883b11c61a4409f87f120d6146c215880e80bf0ec42b3901f03920e540978166804b043c1d2805f04aa043c1d2802500bf204c0874025844a043c29383170b06017c29385830ace094c0f0838323fa2f940128b62844b043c1d2810f1026089412ac1e10ace160c5b98c05115a09849db4225821e0e9412a81e1021e089492f826123ea160c072838a84ab043c11283a5021e0c5c0f085672682160c16b93b70b1220e441d8fb50f02238c12a813906990e2e1c583950a3a031a1cacb7918320fec608438b983e2dfc1fd8c16869b10341a6438986f604f43ef428587aa0a121c1c5630a4e17a21c0c69f1dd10b9e1b482e686f30d9c1bc434b8d3623ca1a4c56b22fd04fe2b1813e83d70e9c0f540998a360262199c0c716bd0cc638c868c865b0f0441e43198b0a114a16bc53109d5094e2b381e104a6043c1d28b750b0630548c388910f3a303c09f826105ad094e0f083191856307c08783a50b0e1d5c1294319a522043a18bc3a5018d0c1617c800285fb313480e8bc884d70bf46d2826b1b350bf674e8c9f1dd50b563af87810c3907ae1e593f282cf14f40dd413f8b02162209bc779029d043e92f81df026e043c16a813f0ace0ba444e816b221e1bbc29884bb0a2a10ac2c191f501ca47cc99b83c902ce1d0c445888f1f6e1da439288a109621a1c3f88a34827f043c09f8137821e0b548fa81370a6212ec0b585150af6121c03c80fd082e4a2a09bc531097605ac28a83e120d2121c03c80f9026d)) (q (ReplayFast.packedGroup 6 0x23c5998649076a46ba156d2e517b50a662c281b7019219ec1ea805311162234447902b0fc61da489a80e503a60e6415686f3166604147f48bb0852705e40b981b720ee078c282802f0aba11fc44f814283e705ac0d7c39f035e06dc0e780e503a20f7c1e480c9053243d4991858511264bec3fb838507d607cc1b08be883e706dc06481d107920f7c1cf8299035e073c1cc869b052641b402988f103e61d4a14cc16717d507ce07293230b0a0a6444981e525f61fdc1c283eb1cca07cc1918b28873f06bc0db81cf01ca07441e483990d360a4c02980c9180a161487a846b18060e7c59941af836e073c07281d107920e6402980c90d360ae40d78c0521ea300c1cfc8f103e61d4a183d0f518050ba63788364836f1a6c18382ff036e0ba41d28453073e0e260ec84ca836f0c1c17f81b719c2147a0dbc015072a0e240db8fde860f00541ca869b060e0e24878888b1f6e3f7c29482e8860f132c15c80150d361d5c33d828126b50bf60648053060e43c44458fb705f90c1e064830702ce2fa2183c0c909b6059c5f942fd981a44cc60141ed879a059a0d7c2b9056a2cca029d25f1e2e03bc029809d035d014e87f869b0d2a014c30d861507b63ebc78b80ef0c6603240d782fd0d0216a40f642fd8a661f9c08f41ed8ce6052c33d827f1ca5014e78b80ef01e650540b981af11b2497c1ed8faf0d02052c78b80ef035e027487f869b0d2a03241ea867b23fa0394319941505fa1bbc285874120ee22344478001060e1d9c3e280530e2217440f68b4e85fb19ec0a5867307ba1bcc20082b50ba211ac77987c30a8616141778fb705f910065488b2d16362cc41b4840087bb19cc77a8d871caa3e6c15a818f03da2a82183c3d521ea43c4445888f1f6e1f142e88b47215e2d2a170c04d023d032634084af21fe0a8c78b80e505c20c1c064800107ba108433c858523fa2d9c45b90ae895f43fc1518f1701ca0b8418380c900020f7421091fd16d510862108677171910862c2911a87bb0324183800105c243fc5ca852507b90c1e06490ff08420c1c2a284af02662ab22a2c421060e032487f813323fa2a92257c42105c20bcc7e64421a0ee0a8c87f869b0d2a50545ca867923fa142c5b586f31efd0c1e83b851b05c2032487f8307155a0f7685786d110fe47f43b3816516d10c1e33c82e10ad641dc28d82a31e2e039485786d110f221fc40e882909ae15342a484ae85c30a8c3198f1701ca50540a980c921fe1a6c5d08ab5173604cc34a86790a4a47f45b883630cee3f343798b93111a15dc83b878b0ece1a74285850903461c545c484471eb50a8e15190ff05c21a045bc42e181920a8c0ec90ff0d022aba151c0c921fe0a8c8fe82e100022a942bb90770d3a146c554861b06c21bcc38a886b1f6a3f3455642e183b20a8a16cc3cf09f10a8e8fe80c921fe2a9c34d8b630546073c0728b770cee3f345ba888d20ee1d9c24d851b16e60d8c3798544854743fc5b180c9154e054c15180770d9a0b6428d80dd86c6037216cd0ff20ee2dd403b913310f23ed47e18b76854743fc5b1869b0af21bcc2c7850b0d2a08847bf424fa4be126a064c0c90aee4592064c0c921fe497c8fa824f16e903267e990ff01922da423c925f23ea1b3407284f8819343fc15182d924be2ddc29a814116ba0d64168917b173615e43f48b810c36032216cc3d308410a8e87f8261172a43fc1308fd316d60f4c29a91f520ee039487a8b8c849f039487f83cf05464c8c33c888b0fae093c5c987190af2438c23b91fd0aba2d9c25d81d9171a000429a814102062d6a127d1fd21fe2d9c0ec80010a6a09840a08b8d0ee62d6a10fc6d10ad621ba06ec6f307a61b440b28fd901ba21aa0f6c6d30da22c820e3c5a32625058e32b91c30a7a11443248562828f35e40c38e7481d303a40a3836105da16020a3c21d01d2051c0ee824e828f03a40a382d906ae0fa48fb9255256a0394108857f0532101a0a3c1dd01d3173426c80e90b12051c2a581c707da107c8f88036828f173499b84d881d3152c08785cd09b20d5c07480f987ba087c0b4937b1a9607b417080f9236e058c0a340e98b9a13642a583070916043c01883ed07aa152c20f829b0182093407487c323aa00da183c1c723ee007c95a841f01ca1bbc1f6829b049a0c1c01b45e9a0c6152a2e6c17d0b8b47f42c345bb8bb6178435d45b981a24fea2dbc573045116d606a84a11b22500a2d9c0d50cc61282243caef0e92114a137c48704de2f642d98633177516ce24381d9158a09bc8eb8bd884df09bc562848723fa2eb45e686810b0a446c5e8426f8b66292492f826e8b67121c7e98bad21fe2d841e891f50a6a03945e690770d0e43dc5e34025804a1e120b0c02502c1005601280148003009400045a1804a1a2a2c8c025251d162601293448b0f00949654583804a2a722c0c02514a915fe0128a368adf00945584567804a2e922b1c0251511157e0128c568aab0094624454b804a298a2a3c025187914f60128a748a7300945b64531804a2eaa293c02517e9147e0128bee8a3b00945f14515804a300227ec025186113ee0128a8289ef009462144ef804a2c12275c025184113960128c5289b3009457044d5804a30a2267c0251825132e0128c08898f009461344bd804a2c8a259c025178912c60128a46893b0094561448d804a) (q (ReplayFast.packedGroup 6 0x28420decfed10f23ed48fe83f120b214e20a8c53110ce105a074d1fd00ab160407481510a960eac2d08299233e087444987f7037a01542df93370afd06f62a582990b42467c4458fb71fda494c25884fb028a05ac0de40e983aa16040a8854b0b420a648cf821d11162234449837b1f6e1f8c3fb84b11fda07ac3d683fb01d20ae415f81530d3615fc228875907c23a640e6840705be14f20eac15106ea08720a8d2c9096205442b9901d10f23ed414c90510b0207942bf829902f60aaa0a8c1d502a246cc1fd41d5a59212c40a883db206a0fec2b9901d0da621fc3be83730b0212b41be840282a305448fe858082a30a6401283db0de60f4c3a1888b111a1f5c7db876724be101c201867906c6153c1c1815109f604cc2928285231e075434a86d709620ddc78a8f211c4a142c99081490fa607320a8d25f0806054436584ad068a12c437183fa850b0d8c2928855231e1b5c2584151880e0f4c98a81510a79084e1be873c83cb43c420341df8bee09ba0d7c573070906a601280a3043a1c7c3aa81af035207fc39d800103b200dc0e283ed1df61d743438ef6835f009405181df0e3e1d542c381e50dde06bc1e9821309b2107c01b8fd920b213ac445888d1f6e1d9c1a2913120ce1b2c31e84cf262a132c29593390e29084e2b986ef07d61d943f9863d1f6a1d0433a86b683cb0fd428e41df81461c7c3aa8efb038a1bcc1fa41c58de614720d7c3ad076e107a051c025035e015405180e9000216740ee84d88283077427540e98146015401281dd04b20bb43799337018d028e02a81c505c5015607482a10eaa03a415083fb035e116401281df266e09842b3841b0b0a13548fa81410146039429b809b03ca10e414f805483bf03a415084d507f614540d7845908fa084c1d382d1266e159c13084e508360eec2c281df050a1f52150c0e9038b06bc92f845881d306bc01280e9002a4e2420140e9802a16040d78403004a152c1e580e90b420eac14c919f11261fdc1f581c5266e09520e2c0150a9616042d083ab01d20f2c14c919f11161f5c33081c509620b44081827d0afa13ea0e2c661002a152c2c085a101d20f2c9de801527d613ec14c86cb237214843cd8382835f07140d7801502fa087214cc585080d09c68788036817702ec1d140f781521584313811d0d721aec07b80f3092a2092132c0f3258506be0e2817d035d071601281c50e9614541e986f3083616143a1888d0fc64b24132847c838b40f428a817d233611f41ed852921760fec21c8df308360fdc1c982710ace03dc30581c4804b009414c90db05250a668fe83b3004a1174150835b05a20a6409891588543009422e82a104de0abc1498015036d0abe86d8025804a0a4c157810e804b4cdc1fc8025056e0dec13742b7853247f42db83b2855f0df4012c025266e0fe2012c281004a0abc15b82810d2a005421084c70eae104a210c01523590ade14982b724be131a157d25f0bd20a042108015055d17a61408024855f0abc149439d86d209ba150c1d9098d0a6e1ce82a081cf0f848f985e8818f00dc1f680e70062107c14d80c68c3b027474542498492462412042e1813a0b82305c233023917ee0a581971fdd17de36986d718a9082629f82088beb15e400a45f38bf218aa2f7c5d503f5089606082248bdb3b540c88e148bbf04c413744ed80fe4f1427645cd83b2075c5338a6101ba29322cbd2d3108516265378a4f01ba29aa2b1c61f10e9157e339814b0401153611f82371d5d151677e8f01088235821a1c52d064e0d0c8a2448d82661232294c1d708b1136e5208a6b221629ba257c3b1049a03042cb878d203d122634d810e88d70f0413c85df04e910863ab935a88030dbc62c43f583b2117a132c265020900a601493c7089e11147a6438b82ce0e2a1eecd3d1a7e1c046a243cd8d021a7440343bd82ce2bba1d2d10700090e7e2bc890083d307a400343858c8a24c489943558aa6164a195c5530b1d0c8e389916485fb149406e424f849e0bf49648c14849f09bc17e8c15077a0c8c3a68c4b0da6093c0008369026215cc8b791fd17ed0c8e13782fd182a093c00083bd026218cc6258323052643fc2c98c3f0d2a2e442ba8687188a052c36c86731ca50c8e127830783ae000217ec097049f0ef429a824f05d10ab629f8cca853300542af42938ac60a4c54682990c66299214cc2fd0ac60a4c8eb8a8c85270ab41498a65060e2a1492988791f6a0c8c50d8fd30532295a191c29320fd0c1e2b190e505fb076450d42ad85261c7c3a94293852609bc369925f14360da4098857323fa45bc52b429385262a1492f8a1b282a054c43b852501ba295a14cd05914fd0a4e340856282c30a4c1ed80150d36058407b82990ea21cf41fa8233227d0a6619581618d3600543a8869b02c10a4e00a869b0eae43fc0b0c1610d2a3e020f9c4d50572159a0dbc3db0ea20fca0d7c4d503b211620bcc53505d1059e0f981b7019205e41e681af02d60a4c0b38aca852707640bc41f382f206dc7e980530ff206dc1ef81d301ca3f4c064858503ca12240ec8a9482f306bc0db805301920f540bc83df02e2074c60280e5060e0f7c0e9835f06aa0a920bcc1b700a606bc0f98ad902f206dc0298c0501920f542bc857705f905e60bc8173036e014c6028bdb02a603241498c03055a222c14c902b017a) (ReplayFast.packedGroup 6 0xb2119c56905a905be0c2816e845b42f41e6422384a62b8a101c2730cd907e60068844836704e474686b882930af49f1413f813a0254013412983822114000404782520294023408f811e0d7c08d4047802a1a0400a827f027e005409491250bea1c642998149008e1a5404e809503661acc260920c8367023c078811a8293005409f8129224a17d41e28719120208f4314809d012a16b4359829c808f17d41e2813f0e3204a40238001036618e432c86b3013a02540a4808f0446009c71c811b04ea02e40bf8191047244bc73541b3808e0054299812b8c3600b2023c13f008e04a400a85f5078a1c642c9872903f203cc08a827904f601140958222808f00542fa858f0bea0f141b68425045a04fc0948047008606cc0a493f50465011e09480a9053600541e285f5045a04a409f836d0cca011c32c91250e3200b404e8095014a0004359808f004e046c62d80b90bbe353c101429b8bea0f141b68665084a005409f8129224a03fc12d8461047e11a440d80a5065a08dc14d8000853b023c43d429b8bbe0e747068e251c26057c70e413f8252005493083a5027d09de05c811a831b06344118e6c845b1a0400a41298bea04a42c78014825304a408e41cb8a8a00b2094c0150a5a08b409f80150bea0f1438c80ef01e6047c2c9808f025604a41cb81cb04ee0db432c86b2853306e40008311066d09de2fa83c50e5209dc2f382990d8607fc37542998aae10cc09683131b4d04a6418812903a104ae1cc88c9025508b614c822d09d2047c2fa83c501aa14ba14cc01504ff17d42c7423380420cc2116c5f5078a0db42128005023e033429784df0661026604c84750059089e0ec8c2283cb35e40c78e3c816f005405b41e18bea15e405b41bd837a159a0eac341059d036e25f80da839b1c7c05141938ec21dd2014c473005200b20b3c5bb100d03e61ba80f8827311bc367802c81bb0b4c01640b78e3e03a405b80a30d364b2408740b780ea21dc10e407587861c6406e837107be49ac8fb8169016e01d414d80fc81bb1c7c0518fad091203a206bc40d005901ee05c80d680e314ac016405587a60792016c02d0272132c02a8a5b00e214d499b907703c101568fe805501fe04e401684cb032640143408c0d180e42bc43c8fb520b23012016c02d24be114c0eb8383002a0e542b990ff05fe47f41ed805504523ebc1b3402d87b607440a98f1701ca47f402a925f0c6600b42bb88b120ee01ec017851b225e11dc06e816715de2384574416783ae162206ec3db03a2054c8fe805524be059c06e83bc805b18cc1ed81d102a647f402a925f0002075c34081cd0a3616240b3802d01bb30cc06e8c3a805b0f6c0e881731e2e497c00081d70c66054c8fe81cd0a361a04285858906be00b4284874f07e60fdc339827f029616a404e81d51c66350c11a91471c21073626e868124be000431991fd00aa07340b390ff186630ec5c381330da214941e881e4839b1a0492f800103ae18cc1ed81d102a647f40e685888273089c1168fd300aa475c09c422d83b2089c1f180710002059c4788487027208ca113c22704590a161f1810e844f089c119d1fd00a9089e00a81398272089c116c1dd0705089e09c83e300e20eac0ee8a6f044e1aac5354227a16221e47da822c82730d8409c90ff044e076411982d10ae645ec1148b8304c22aa2119c3a721fe2bc45c486ab02b2119461a4139827207642294139872a0d84119836704c213f409c834884671bcc1b08261072a13f40cac195043d089e379836103b2089c55d8bc30d562efc10f851b05d1089e0bc83ab21fe0d840008af1155215cc57490591116224c7db87f70e4a17c431e8227152908b682c8a6883cb0d8c3798165237221b42a192ee83ab09fc72c8e5b0df6393a0c9cc0b02ce296a0aac29d1441030e06180c1168d04e61b3813909f90436086849d027213ba086c1310919015602a90ff16ca04348788bea821b04345ed815517e6147c4458fb724a62fb435581d91595055602a851f02ce40145f8410d8a3e04343198bf2821b147c0aa87fd0e9e16540868be907b646f485d92af07e615d4594912904fe10120aac05502ce2fc2086c0550a3e014c4588bf080ab293c02a8bdb03ae497c565407b8a5a41da02ac1dd149d00ae0b58233046a015423a81d5021a00ac20e833b00f603ec81f410d867608d402a81d500f640fc08687e701f5043602a8233046a11d4239850f067607940aa807b03aa40fc288822d02a6043400090ff08ea1a742ca80fb0d0215e402882850e9e17340c9819d07b90a1683d80010cde11ac3e383dd033a38da086c233046a0cec03d81d5207e43fc643907b021a1ad431c829283d714945304155883215dc2cd838702aa050a0f2c1e501d208cc11a805503aa0cec03d903f01f61f9c83d41e583aa0cec03d90ff207d0156119823500aa44440144089811250642114055a222075419d807b207e079422981d721fe01520f2c1e50de2144a0f2c33b00f6075481f90ff0422054c1ab86ef03ca0cd43f087e31f6e22340f581d700e22154340863309b507ae1e992bd15d1079619d807b03aa40fc87f8acb03ae293a0eac233046a0cec21b86130c22183401481730a2615440ea81e51e2e1bc402a835f023e00541c580d101a647920f2c6f103ae114a0eac58f0712114a0e6ca6b0a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x86c79e41818ef64c8204dc625005e18942d285a30135042e0da800109ce15042c582ba812708d411f85dd0bb6175c2ec86230c4a17040018ed91dca024c76e8ea71ab607cc2848e63003a38540da81870a12398c7708ed903ce03542838ee70d7e17f439f80230c82095a00ec4d103020072080c1811ced03466bd83231ec9012e04280d11ab500660a78483046a08fc2ee85d70c461894001810104b627ac92587a10d2e012c08580191006069a00cc5a50b46411c00c84331a9e163a085c5db0b4a168c0498edd1ab60b4c76d809ba08e50746a7404b8c4a188c11f8235029e04041cf88530906168c2ba8651208e07cc31286230906053c2ec85db047e168c4298651208e09542ee800304b6492c3d08697046a175c0d390df0dfa0f040858a4b0096026a0d3c1a71ada355c4238d78834f0b4c14892151d6d04062ee848301ae176c2eb85d90b46069c242810123860c3406f838f072640346d182a70565040624284830cae040406f833283e7356c1698eda82030c74823931f0201069e7708d77066a0c7482383e71bea4c7c08483051451053e31280d7047e176c2eb85d90b46089c0a781e1034e0a7418181f306750c0e2eb86230c4a168c1e086fd21be3e041c0834a853b053c1bb85d90bae0784311875283e7192432283e716a5069e3128623029e0ddc01785d90bae078411385dd0eb6120c7bd8ee90c8a16440f9925924ed053e11381610bba000c113862501ae08fc2ed85d70bb20f9c181833504aa1214322864906660d7414e80490296053c29a81a725d90d765e9804716410a7614e82f505a634ea181c625047e168c181434b847e0cee47e83359e9e0b4c6bb43339a6a0b4c6dd42fb9ce6061c6bb4227847e176c2ec86230c4a009417d82270e0e0ddc12a83e703bd089e31280d7044e0cca04fc0710da6027a113c62306ea035401285db0bb20f9c113433385f6188c012862501ae08fc2ed85d9108203141f386f317f90c860ef825486070c7408e42fb8c4a0b0e2d188fc8207040c59a42bb9cf2061c6bf429d9c620bd47a9429781ae3cd2148c2d31ea109f61698e6e84ab3d4c6bd82d31e75094e1888d7684971ca472f40bb81761572119c5cf0baa3cda111c0031dda00fc6b34209a55636c2103cf611e9e142473941ff9ed23cfc1918d7e83f3181447e41bd822a07e200ac01501d106ee7838efd059e3c02086c10d0376005407e410d821a009422f84ef093a0ec416886d706ba0bec3ea8fb51f9a0eba0ddc1bb08be06f422c41bb804a075c0dd41d39afe0b4c7ab41bd89de1b442b9849d021a465a0ddc16101d105be28d853302561c52083c35d04f9035606a82932106041c8fe8ad4820f00943198b0f0d022c1c85788791f6a416458040d5804a03543408b0681ab0354083802481ab00040dd8a9f01aa05ba0ddcae321fe2acc1d581bb079e093458090f10d0e0a44445888f112603941c687c50fee074c14b908b07be0c8456a416fa1fe2acc012800111e206ec08d80e516020a440b741bb804a000447890ff156608cc0c241958d824dda0b7c233153d05660c2816f154d04de1a582930e6a2b8a085c38f227d03f60eb80e881f7088c1298a0f05822a4a068c10b1a6d031679e8f5505a635f205cc0c50a6a03140b580b901560cda05cc0c5266e03fc05c80d106f647cc0b591f5073606ec987937500f6053a068c535018902e606280758a6a4082020c0c5266e03fc92f82b30a6a47cc0b591f5261e4dd41c78399073601d41bd807b029e06ec02090b680f715d425d914500f6157203ad1f307360e648fa816b0a6a4e743de81bf004e01d405580b91fd20cec16b8136818b4cdc062881301a2092c01282bb07d9034601880c4819b06f419940c5a66e03fc92f82548137077c16183028127356c1918ed880eb02cc07d80fc8037076400080750d5607640008fd303ba006c5288a7324a621e47da905914e1006e0ec800100ea040c10383c103fe0dec00d820927be026c14e4075820605648fe8527032a151c049807509ed024e0ee80e903b2000495680c501a203341af8093023903160ec8001028a03120cac4b305a20d8425981dd03b245ec074800104c213da0acc1030aaa011c19a4103820607745124103812e10c487f8b15032a2c7c1fe8fd3165605643ea81030d022d1a0cac38508620dc412783610de60a6c3558b4b032a2d1a1b8c37103b2000444987f707060d841c2cfd316550e0e1f183ab24ae017a1b8d32316890a46343829086db09348ea43679e9e0afc79b434982c2028a119c0470ea500b606b802d0466204219ec12b05250cee2a8833d0e250cde378833d055501d682d9252809f01d402740c7838a031a19ac1dd01d10cc621d8776865b10ec8b3402d88aa00b2191c44b00590c46226802c85ff112401642e98a4200b2041c08300590b8e223802c85bf111401642d5888600b2169c44100590b3e21f802c857f10f401642bd885e00b215bc42d00590abe227802c855714d419141638c7a058a0a4c149277509d623182748137026c2dc42a381524bfa150c0d1113d018e03185f280bf0a8c0b0401b8036017a14fc07714cd01d600a807480a7014c0b040c98192058214dd005002907860f093f884ff443425d882084f7148c01641cd8eb21d5434d81cc84eb000429d848084e718ec2ae4085810a) (ReplayFast.packedGroup 6 0xa4a018cf1f1dfe0b3c781401380260a9200fc21d003e03a40a080e903ba0bac018841f0182407c3c687c1006e0bb41e982d101ce12bc1f6403783ba00c420f80b901f200dc1b683ec803f03a410e81dd01720dec06383df003e4ad40b492db0dde0fb401b82112589031e10e9337043a03a40ee80c68197005c40d40bb817609ca04dca7114f220d451a40858bc6080a035c3671ec1018e00b862880bb125c19f40598d3e024a00cc6f51db9005e00c85dd0bb6175c2ec86230c4a000c02e8017046e44440498255030a072c178880300821a7c13781e127ee3ebc3a94041830235e200bc5dd000600642ed85d70bb2188c31285a3002e3c2479b8f771d7e00fc44487a10d2e01040c1831d1bea403403140418032175c00b8f090bb23ddc2ee80030bb63cdc01f88890f421a5c75f86230c4a3d3c0358e910082166406840178c46403400b85dd000600642ed85d90c4a168c2e0808503060c7403e822300b2022c04d80631bd637dc42f8dda81373abc7618d5706463aec283809a80c7018c6bc8f0b22c20c8c7bf85071ec5022e75a8f3900c637b202cc7af209607ec06c87af209607ec3da835300b23c347578d611e1637ac73483230c5a0a540458f050a0e3c3a02cc2f11af601646fc40858bba000c00c85db0bae176406587af2096021476c40cb8032176c3128040815f089c6ab40419daa3b647538edb057e01ac27f8edd1f22398c2858ee6802f177400180190bb6175c2ec86230c4a168c2e082410306005c07f900d015e0a041478041022d02be13480fd0f421a5c0578eaf1d223c02057c0ff04d203f43d288570f42216c34b80af1d223cac7a98f5105e2018c34f850d219a37bc1378dbb09060e4498840af81fe3b0c75b8ec105e21a2434f8ddf04de02e4102842681371bfc76240178b8217642eb85db00321774001826901fa1e943e687a10d2e168c31282410306188c00b82930d3e40340808f391ea23b047858281051e0afc27f81171ec606b473a40178b8217642eb85db00321774001826901fa1e943e6877f0f421a5c2d186250482060c31180a5013a4034080828f022a128400080170136153200bc3e9059a06240c8869f1f4e39d471e8f390072121406580af002d0406164869f1ea23a4476040fd810a07dc06cd40d1df9034614090df1ee9026e1458f0a80bb176c312805d046e4444043409383e63b62043c1d31e7d017600c86230c4a0172042c03f24960b6c4448ee504d23dda02ec5dd0006176c2ec85c11e7e3b1ca02803f03f61e8434b85d91f0a175c7bd85dd0006079c2d185c110063e042fc862d00c615946fd86bf063a3e1c7ab921d1081012e03882e9142d012601f8414807b09a4317401d80d610d200cc093046a08fc2ee85db0bae188c3128003044600740c287710f421a5c08586250c46176c11f823501261774001804b009200742ec82550446175c0c287710f421a5c02e87a90ffe0b4c718803d0906006405c8085000101766b38eb51e56485474880d91e71007602585dd0006024c11a823f0bb6175c2e08509003a3cdc6b38eb51cda09a410d85071e79007602585090856012428d85dd0006175c2ec809b00ba3ddc103801d1c75017611a804b0a12026c02e80490bba08fc2ed82230006024c2ec86250b821dc413487a906a61ffc06880870032105428380fd09a2040207ece0f1c06086c7204019829e0064074405d80ba016c73040d18b46170405c8085021200042418415063a376426888488137012c02485dd047e000c04985d70bb235dc6bd8d3b1a9a09a417a84d1024607f409d814f003203f2025c5dd047e176c1118003012608d42eb85d90c4618942d385c10106026c06881871aee35cc3b884cd0f521ffc20a8483029e006401280e90d3e02e46bc80011d1a012a0c3c09b01060c8c75d8f610ee21e8434b92151ec63a346f8825d22a20c7c2fe90091ecd026e0418f331e6e359c75a877104d21e843d4869706a6485479c8e8d1bda454474a85fd04f63cf4288818c8107020c7998d6705be3caa041c08306460b4c7a540839ada0afc6b94049836a026c02485dd0006024c11f85db044618942eb81850ee21e8434b80830001061619a8f368107024c11a823f0bb6188c312810b0c4a188c11f85db012608d40418227242a060486f8281043208542fe831f030a0312024c09b036a177411f85db0446000c04982350bae188c31284a1030e45040244187890617042618187044e095c3d792150302437c1408e911e9e3cac813877084af40b482584150ee23cda0c3c5c11ace0d340854049846a026c11f80690bae176c2ee82230006024c31186250092061c6bb83390215061e0348085044e061c19a82d304d248cc4018f50830f061c73642279d6a0b4c75b41858b4e4854804818185223ce2085cd671ada355c0d38e9101b30a0486f40498bb6175c25081b50c4a150441680b50136177411f82230006024c11a86230b82012407f85b502960b941bb81fb030a1e843d4869706a6021c6b68e911aad012602480930bae188c06c814b06ee0c2437e8136813706d411f85db0bae1894284809b0aa6139c085882d0a81026e28481b50bba08fc2ed82230006024c11a86230c4a168c04d8483208e141c0c081b50b46170401285410986089c16088fd01d1089e84287a90ffe10546b38eb51cda)) (q (ReplayFast.packedGroup 6 0x65c22d40c784f2031a102c2051e6a0afc7a6420584160b5417f8f2a839b176c0e641b181ee3fc20d1c0630172226a0aac4bb0409030e8ef855c8123030c36b815480eb05040b4810b01f203dc10e80910d62205c03181a30282042c0b480f901ee02441148074812305a4027821d043605040858099036206940f380910282371a114c6b1102e02ac031421d843a089e0a081c501560d92110cddd048908760a0849e834705a402781410156086c0d180988437014427141a38d620df40d142199e0a3bf415f8f00842b3b6c15f8ed8842702dc47e420b9e663d2c1678f5e802740c400942078822004a0b7c16f00250816417801280eb01d4009420384ea004a0fec559002507ce19b801283e320b400940898112004a0f6c343002507a62fd801283cf0aac00941d383d2004a0e6c22d002507261aa8012838b1bc400941b98656004a0dbc6e9002506d66658012836744ec00941af8c66004a0d6c287002506ae45880128353458c00941a38936004a0d0c30d0025065e83b8012831b1a740094187864e004a0c0c8f1002505e6204801282d345940094167a386004a0b0cfe10025038e071801282b31ff40094151a00a004a0a7c52d0025052629d8012828314d4009413d8a66004a09dc5750025049e29f801282471d24009410f8e9e004a086c74d0025042e2ca80128213164c00941078b1e004a080c58d002503f62c5801281f315e400940f78aee004a021c04301a902de1928047102d017677486a31ee5010e00980010ab2004c0008043023e04742bb802f20ee017403c8501068241242ae83e50c71017600980010d0215dc2c9802f0086047c02e80b70196028c07b405d8026047c069811d0d3604e411684990922168c2d286392462017207bc679008103ce16e91808087000402180d3019e045445940ed9bea3dac7a784a701963dd2073cde51db63b7c25380e681d30b3c7a840e781963b8a021c001023601b402180cd0aae11fc04e80dd804e22ec0a193cc819b004c34085770d3a1f7425182e12301010e0098681008641bc029869b019a011c87f906d02b203664348ee2819b004c00085770b3e164a05bc00101a643fc556805307fe2b740f68ace80ab004c340801300aa0354156801300aa05e406a40558026308c87f8b7d183a1a54110858500aa156434e8533049e15e423c8c2b21e2222c7db8621068a13147b14055a3fa2f9460e858521fe08840be8c2316fa0f5413d80551856011c59e83b5049a1bcc1b1856d02661d1c445888d111e1e3c1c6878b0f8a072405e811f0236020407283290345015606a804f184609ec8fe8be502661b4402a404f8d02004a012c55d032e049a00fce6d1cde0b3c738401588e20372009c01f01d2058487f91fd004a02dc00981cd0b8a013c28d80150352039c26c80710c4e02a421b8630802b0dfc7884013803e03a413280b723fa0d2487f801507b63ebca0a8f17019a05cc07783b90ae605441af813f0026047c00080bd01b20934076813126de1e3442c40ed81b2007c07482651e2e50540b9835f002647f41a483db1f5e43fc00a80cd02a20ea439084b281b3007c0748f17282a05cc1af82a123fa0d241ed8faf21fe005406681510ae608a425e404f816e47f400f80e902c203641bf81a901ce071402740e7816e007c0748161004a43fc0ec856f00020ac40d08582809f02dc2e2801f23fa07340748161004a0d240f8804e81b302dc2e291fd039a3c4205fc8bb03a202741708509010d02de00f80e904c247f40b08025016e497c89c80a5039a03dc05f82e102cd02de89c80f301de029487f837b027a06e40d5938525fa082a051c2e127b1013e00f80e921fe09c41f6401f803e075c92f80b6803f418c02780ff003e028c9bf82d68147077424580ff009e1a6c8fe80a30a3a1c7c2b980e70452033205bd06307b63ebc24e83af009e47f434d80a32666117a027c1d7016e013c17291fd021a00042bd83b108be0ebc233802507a63f3444580d90b061d4416880010cce041a06cc1d7016e0ebc8fe845f004a3f344478865009e0b441e9810f0762222c1c68fb70fae19e40008fdf18c2116431e8263077e1af436591b4816f043c10983db021d013e14281d701fe036405b804f09b102de06c80b70e3e06da06cc28503ae122c92f849c816f036414280b709aa075c7d6845881b311f4142848b03ae096424e40d19ede3cec17f8f64818f09ac1638102818344441a89046817f021c25281b28173005c809409f81d201ec149874f22da01ec14980e90e9e0f6c7f083f30abd026e1b4809e80f7006c01b80e9282a054c92f91fd0002294c17e868114f500de1dc91c1110221943c38879103a3ed4322857108f219e42c281af063243c489a91710d4a12a405f82cf00ca03b4376832c8037006c8fe8a50803701ec521803700020d6c168801b14ba04c4074863322b229e203dc01b14ba03a443b8a51006e00043198a79282a054c17e868114e500de00d925f14b9006e00d8a4301d247f45288359006e29e40ec800123e647d40b58535266e026c1c7839907364c3c9ba807b0fb629ca01bd1fd14a2006c52180b9146a4cdc04b401b81d207640008fd314a2006c29a933722c600dc51a401b94f207640008fd314a20d8400d825b01374cdc0a4809a817303a40f6837905264494512403783da) (q (ReplayFast.packedGroup 6 0x2c9a00ac141032e0054014804f028213cc22d849e802b0054014814100560114041904900fa05040e2816d037e0dec9d74045805200ac0a08461049900ae0a08227013100560a0813b097613d401491fd002a179413f4015828200a400a81a9005500560aa8019228a16c400a402b828205540a2813b097613d40ae80450053049c02781fd005602ac0e081bf00521444313809900a249e40754029805211b402881cc805707f40278127015600ac0f38fd30c4e210404c87eb085100ae093802b03fa013c0558627044202620e8c3db07ee042c957830682fb1bcc10f406b80d605fc0be41b983a2073c088838f0732045432e814a82fb05f46a641a783ba2b720bec17d1cdd01d61ef807503a1067e736827d1a99066e7158d3b05a638c2090c14f064101ae0358e3880b7016c090406b80d638c20c2c5051cba00bc2cd417d85c639c20b9c5cb0d6905c614584f082b70b8440341499e161bfc7be41298ce6077c6a141218252358202dc18f0336387a026c12100b606140a493d9009a01446e181c31c7505260a48d7705be053c7b0414980b63d3a090c05b1aee3dac1718f4e80b7048402d82531ed50486302807d063a073a046c14f041e19cc120828306fd016e02d8f6b1e6e4124007804f27b1016e6bb8f37011a016c28482fa811b0abc7b0405b855e3d840a0814f0a0e14246c88f791ce6000c776911100b6172475f832f00461ebc3d9904b21d607ec846815b05ca38ec090808c818f3d247ae82d31b19030e00c814100d9029678584e11e1102160618ede80db0154021406b85c634ea030cf571afe0b8c7b9405986d60d8c5ef403f821e042a00cc03f0032013c10d403f8032047c01f8106807b03fc7a78d6d1ea200f475b403f827603dc72e4019807e0164036810b010a016401f8061022a065c00382c7049e02940358803003102960fc805880c302140308df0810b016401f8085008602943028083033e08fc10c40a5807e018c02c408580b200fc052806d8082020a02cc06d007e016404c406d840a0264030803f1dba37c47af81151d1a042c0cb8f63000e1a84163824e80c30f1c04280610422039401f8f331dba0a24063806d0b5a181430086031e960aa47b18f67094e2e6400c8f691ec208f411f80031e0a1bfca108f6504b61ca498b406d80da031e03080851e6600fc1e3820503060844072825d0f5e412c76e860f20aa08e40018cbd020e3d8407b80b6810b039408e803f00b3029402c406d807e018a030c0e500c201b40428eb505fe0afc75e84611d6d021675a83231aad01b608e823722220812030c783040a00fc0308eba807f01b40dc810b0d6207c4042800100e200fc0fc8082810b0714207406d820e042c04c820500e603dc00381d4807f06e40f8810b021e1a6c3578461007e08f4063403f847a045410a806b01fe08dc6f080030cd200fc79940618c0e018a02cc0710085010630280628023010402c8184800f00bc00380fd00c200440b9912e80230184003850900220184003887d00da202c09c80cb21de018c303804104b616b440b80af0e520954049828b018a1ebc3d8904b0f9a076c042823b20f6072c1f482c4818b02bc02081a7242a359a008c061000e03f40178011018904a60c88d3a80ab076402a41179d7a3b7c1458f6c818b477c897406d80c2001c07e802f0d6201b40a7912f278a04e40b9887d0022477a03ac3df02e2134a036c0610a12001a030c06100ea0002030c0c500da001c07e86b100c2045c09c802f039e05cc077930d027d045e01781731a9d044600f817f01d3098c71c40c580da1ac40308007005e03f40be81cf03a20f84068811702710186036810f000e32940e993c50fde052427481d100c20f7c938829880c301840e840a18006030c05082cd0f96412c702924b1b69028606180a10d4203a2061cedb059e3b62036c129000e03f40178213039e01b406185d72026032c87780630c0e096c40b80690e521cc408880c5008202bc12a86ff039608ec049922b03b7088c9c580028223074c405864f209e4c3a036c1cf03b61fbc09482130496001c036914327e209641678edb022236ea12ccdb51db20446088833c84af3d547b882cf1e79092e03690ef00c608f440b81db0e62413c93e421d9d6e0b3c75a40c382724f1440584df0022030a109c1cf000e03f40178173261a095c0948261027203bc09f417387ca09dc8ef4129842600bc00380fd01a3073c0e8807907c21f446a740a19e721a8476c408f83be177c71f404583060262003c045043a0114027869301a201d40478007013201cc7ea80a081a3001c1024045811e001c35881230d5a0994113820500e6013c05692d30c6a01140c1911124364b5c12c80d118b6045c84c8a4a811f001c09486b1024609941028073038a23f47ea921b0a2e05cc04e808e8253001c05b825711fa0812003c0070bc2193c3f7812904ca092c08683ef0d3219ba125c7ef04ca4f1409d80e3038a092a132c6b104c904a66aa87ef0251099604c804f2789098e71882cf1c550986170880a84bb3d7c76e8df108ae3aea12cd04f071e4052050c0ad01a2028400080711ece1bec7af42578d6202dc031424d844e020a116c0d704f63cca105c10f202501be09d806e840b08141054215842a3b72114d19d07ae3eca0f9c14103e508760e281a28437) (ReplayFast.packedGroup 6 0x36011800d0272027400981150062033c45940318046003409c8013022a003c017801901fa02540a780ab000200c498688b9104e0552018c00d004604e4009800f012a05cc014c02f003203f40038493067d004e00680230272003c042869b01fe004c356807d005208e411781bb07d200c415b82bd006a0b3c10e81711e7100d607f8f6d27b63af2018c019001a008c09c800f010a00a411c81bb07d208bc00986ad0d3603fc7a88eb727b60a2c03382cb003e1f242858697042e095a014c029000500b605585850e86222c7db802d0d0e438a016caaf21622ad2014c023001a04e400780130032001c0a285b3021e048c0a78085015600a41338a9307d247f4030402983ea008c0068139001e004c03e86ad010a03fc0a2826703b2028479a8f6d0d0e31da009c023001a04e400c800f023600bc07e809d029e02ac35a84a10c6e0004897855d27ea0442006c031021e1ac401180ab001a08fc11e80350026128413c82f9000247f40144013801a00d411f8237010200640a78031021e1ac435786150d36146c07f80bd022a0aa4009828f00fa03b407383e904d219a45bc8b11007600b41068b74806b08f4001400d8062043c35880230126047c08e804d016600d402e800d039608ec02b80690082040a034d259054222ea02bc023003200c408f811d00ba00340e5823b00ae1ac40268093021e048c07e80170d3602ac07f91731f42034c2b1808d05ca000c13485cf196e07da02ec057003200c408e811f01661ac402680230126053c087812301fa005c055800122e620347d080d300fa038c2b18585011a01741f481cb04760dbc02080618a362a6c548817d1541017600c814f004602ac07f829f15be42c4368887904aa3ed42f590510a3205dc564405780621ac4026811d023e008c049810f015608d411881cb07d200340009173152601061348002806b047408f80230156120c0008035046a00f60e5800d831206440cf800d033500d60558483000200c4358804d0046024c35780ff006a067c0348189039608ec0a380af02ae000a01ac0ab0906000408e811f0046003401e81cb047600d201ec0ab090600041ab805a806b008c04980310d621abc07f8003024e00f2018c0230057003c04340238046006465282e10111008e0118019005600bc17080f304a21304067813e805700bc170802b036200c40ad91fd02861bda018c14f0031008e017811f0b36008c08f864f015600c402186b5023a0b8400c84df0982056c078935c8063047c017802b00460b8400c80ab00ae166c0c293f500d500ae00c814f0586056a011c019029e028a009c07d1e0200ac785400f821602a4009800f1e7d004e00485091eae0b3c7b980231eae0b3c7b9823d00063ba407f80131b9604546fd823707d201944638ec70bfe508465d818109e2096c7bd869b21dd004e00480ab02c2070c0b48e428013002404880eb0062002408580131cf205fc0c48f11047e00d403991431c8500d6048811102c2032a018c0090062073c746805d0012073c0e48019022a033401780311a9e03e4a0a8041006a205c0c1405d88c21ae2018c0ab001239e408481810aa200040c48519004600c435c860921fe18c2018c013001239e40558181000205fc0c48109004600bc0e480e903d205840188377006a03e40dc866e806b017435d80c2804708fc78840138012003e0b0818108b500260b680090c2a01840078d7f06223cfc2838f870df644f47c2400f80121854030816d005e183c6bf83111e7e3e1c43885a30b5e13a48fc86e500fe03e4009848f1a9d00266bf816d005e39e47b98009051a390c4428203001e3d5c0118f87006a181c08c8ec6806b003c3db816101b6041c28c4023805e080c2ed81410c0602e40b080db0a06166c9ec8d911ef602646e580a7000609b48198aa115361b447c2400982da39e404391110a0e3b1c7c3832f006a008c00487b2806b05b404385071f0e05848888ec720923cfc01a81411cf2062c44280231e22191c3d7823b05ca412c2f7800282db07fc0b68f691ee60abc6bf416d82c2040407b8480801f4124007816127b1034628480d082d30274837415f81ee027e04f8a5882bb04ec0f1849320e905160a28dba82ab44bc08841459b820b3c6da412788561a6c35786b103ca016c026823b046a000c057826902bd007630c872d0039041e9f4825081c70ee41d5807681bf177c06a40cba64218d205fc1a5012102ae0a0925f002a038c07c81688133081c0098194812302ac0f9408380c6032c30391ce80fb02fc083808300fa058405f8099035606bc0d6941507b647f428583f301221bcc0e88a52812319cc06f8f831b92024452540bf80fa0604093809900fa05540a28c19027a3c5c1ed80ef017d05160aa8145024e041c04c813d02ba0d5c1b18159062d0576099807d002a24540ae8c1f1882056406b8e2f02960c246f9415d82661b447888f852212390a0aac1d9020d051603e80f90211049e03e8160820f005403e80eb8302000204cc07d0215020e0ec81d714bd01f603e810f002a020c0008add01ee013c0838afd0a361b44929887f0ece47f40cc918f159d020e03e810f03b2013c8fe83b918322f7c02c930680fb048c08780151606076460f406f833a3922028c45b008b053c0374029820600a4104402b894e37aa014c36b06c6)))) (q (q (ReplayFast.packedGroup 6 0x2852007c01500060a4c09586f300961c52002c015000603dc1498a4d03fa00a40d98a5f1f9a161444787c502d62e7c0e7800f146603941ab85d10ea6288c0958315000900a600a8003149a07f4507804f14c209ec1498a5f1f9a22343b3801500062934149819302560bda013c2fd14f5009600a875280470dcc114402181f213b200bc0170415007e05f93088033053c8a2400f8282003a00ad1fd0046008400c8015003e075c564402383ba0086001801923fa0084526801503b22832010c003003247f40a8810f02be042200cc0030032043c0ac8151021204ec1ec801502f20ddc0e481e90402005400c801f821e042407b83068033007c0ee8018803f000c00c836102a2005400f8001143a065c28d86f3043e053c50b401f83b20066001831f02a2005400c8a0f03260a7c02781eb14c21b4437991ba8033054400a81d715ca013c56f82f320b201f2009c003044a230400d400d80060032007c091037d00362cb80ac801711e42544003801e000c054800b00a6505400980f90156000400181b7023e07bc006803f003e0f641bb80df03be01bc094400b800604f48fe81b50026154487f800300160064151401f823a06f408f4019800602ac1bf80a90c4e1584942811d0fce20da009c18d0005003e0fe8002801b04f4001c00d001e00bc00c80fd000614042ae8013003e04fa009c019001a003c00188fd0b5a053c284802f01fa1acc0098047041a50543a940138032003400780fd005e000c47e85ad0d6600842d18501012a44442849049013a004c121820f08f604b40978313282a009400c800d001e000c04a90490a12030401780fd0a0215741a080ab01fe1ad414d807d0c7a124c08d80e500460a7c016836b211d008e00c800d05360254001834120921ad431e807d0a12030487f802b004e003404a80030682412435a863d00fa00640a78509015644c443c8fb500521b4401140278006003404a80190a120304055836b06c22a443f68aa4804739dc0c490591591004e00c800d001e03f4017800311fa16b43598021012a0274280855d0a1202ac1ab801306ee11ec1b7812d061e04bc011863d0926046c0728027053601f4016d0ff0057038c006800f005e006407e80030a02157423b814f0856146c366802b006600c40ec800d001e00bc00c80fd000614042ae8477029e02ac07a802c806316f443f88290ad61b4443980308067076400c80ab00c21fb45574031a16221e440e84aa80570034007802f003203f400185010aba11dc0a7842b0a3601dc898857310f221fc7da881d105200a436884d70a9212aa014d05917c1009e0098377004b02ac021805500be003404a800306824444824812b022d008e00680950006003c0ea81e10ea5004e00c800d00060084280814f012a02740558022801b000c00c80ab023e04740598079001a1424888814f0a020914123861d004e004c011c14b01b9004e180830b0259003600184a50239000e011800d0026200c0318003016e00a4008802502ce02ac0364029804a03e438c800d0026018c00185ad013a00a408d8733261a0d7a014c09d0006009402380f90e3204540708031039d009600c800d0026018c00180b71006008c012823f002200a43a9823f00c616bc1bb932d024100a6011800d0026200c0318003016e009411f80110b5e005c055804302c2030c37283770296023a012c019001a004c03180030b5a00bc01283f701fa00a408d8733225e5052014c0250b8602ac0068043004600d408f4025801a008c3a9802a8007003400980630b5a005c01180030942060408f823f00661d4c00680130046000c2508029023e200c11f8025030202e4394867902923dfa014c00d0026005c03185ad0046000c250811f047e00cc012809d0c7a181c055804300523b540528eaf0516017a019c1af006619aa014c07500b10096009800d0006047c11f81810046128403180ab008600940e3810d00a9009602380330ea5000e00c800d0026200c0678029007a00ec01780d301ee018c30385af002e008c05580030082092411180c5033644743d782552096174c3b881fb009a0b942498024808300ec001800d0026033c014803d005e03dc03186070046045409f84c10aba124c02081251c6238ac7078e3b19763762020c00d002602e428c403d8026003405580430046024c11f813f1daa17b40c481251cc500a600980ab001a010c01180290126064411f8ed48077004c055800d0086008c11e823b006b00f408e4029825e004c055800d008600a411e823b00b500a62418013001a018c30388030156010c0118003007604cc0988029046607ec3d087a90d2e1ffc0628049022a022a014c02f019e03dc055800d0086008c31e849300521574260818f027e359a014c003007604bc2418013001a018c30388030046175401480490fca1fec40086970ec603140fd800f047e0254172940b04563c240ae91f8805300ec009800d00c6181c40180ab0086008c09a81fb0f421a5c062800f012a0454014828f1e9e3a4475f40138046006409c800f013a03f40178013028600c600c912f003f03bc05a811a8027008c055800d0086006400f81890376053c088814b06ee01540068023003204e40558043022202740a793f50a32007c0c481bb02960dbc3778377010a05bc4358fb50372032415a82b90635) (ReplayFast.packedGroup 5 0x24540800500360a4c78b80e50cee47f452c400980060054005800500f60a4a003c10b027a002c0d780150006003c0a780050016006c149812b0012001c00c8013002e018c24088030c0e007406b801e803b000c00a82931e723cf47958eb50cf21bcc00e4013802a000c002800b00360a4c7b5864502c62a1c00982968033003c005850928290026007814f00121424285801500060a4c095800b000a497c000801900c612043038023013e0d8c3798f29047e031a00cc003001600147cb80270de621dc04f400f80060054005800524be0004149800f020201c42a881a302563e32007c0150006002c002925f0526001c0078019009a011400fc07b150d00660018015000a006c1498645009e2a1a007c003002a0014003800b24be000400d82930986003c0b1812b045a004e005800509020e84013400f8006001400d80d70016497c000827b009a01447a1400b8006001400d8571002a000c002801b0526003c52f86790b0a007c4478769226a002c032842b111a1d9c3f1888b0f0200a40008013005a0a7c38c80f9147e22ac01086490c8618fc51183c50056298425d81ed030e0064377815301760f241a38105149900ae1a782e7096e239c30b85aa80430054001800500360a4c0078a5f0cf2161400f888f0ed244d4005806510ca222c3af8479115645c48d486a5007202c416785c711ce2014816855b09720cc200fc0150006003c1498fc31f9a0f248fd8a4c80270054001800f14be001400d8293002600dc14f4013802a000c007804f14c2297c14986790786004c0018015000a006c149812b01ae008479a88031e71004e001800f00261bcc8fe8a4c8027005400180f9027a040400780050052000402781eb0786006c530856914be1614149867908f24004445888d111e00ac3af87810d921d9c3b48013096a002c21585130062068436592f902ca1c3c2058a4d0c2a11bc0ba801f080100c60018015000a006c2b482930cf218f4349904522e213247c7402d802a000c0078005003600b41494013802a000c002801b001e15c41498a230026097a015c003002a16141498679000a006c23c802a80530054014402d806e297a015c88b111e1b243b484b5243e002a007c00f002a0f8c014c1410369003e04b8005832e00140a78141027a47f40ec801500060f8c0c98293142a2834991907d001d00168fe8004804f000c92f87c70006497c525867302963932002c005000600541ed81af24be0a4c0138a59141a15cc0fe812b01363ebc51e402781ee063478b81af282a000c00a802f07a6054c072925f01ee0a4c027802709f211dc2ae912f0389009e0018a81004e)) (q (ReplayFast.packedGroup 3 0x74017817b225e11dc00283d309f2001a002c0030016007456782d91591000e005925f003a000407b8023027a3c5ca0a83db005e000c282912f0362003c013801f004200543038005202a00642498010804f002c92f8001004604f401794150a0a06c41ed800f003a142c8fe81af0256053c7b888550de619cc0a682ef1edd008e005925f032e000200ac3db1982005411f933a802b00540414021802a200a001c00301a1007e00a8062803b005406a401b8006005409b401980063fda00bc003002a03ea009c0150369001683d8004801f000c93d400b83ae0012004c1130009001e0d38005802a000c0058007021a) (q (ReplayFast.packedGroup 1 0x50400e812b00023dcc0128edf0036005c004879f0cce00346ba40058016000c0a080050036008406c801c800b2e7c64380e50016000c0a0800101ee) (ReplayFast.packedGroup 0 0x8003002500060a0800500160002002c1fd0006004c001800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32309 : (runProg 6 (evenMask 217) (s32309,get4 s32309 0) p32309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),Z4714,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5700,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z7177,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1148,(R Z4881 u103 103),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6184,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2803,(R Z7505 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z354,Z4103,Z354,Z354⟩,⟨Z1335,(R Z5032 u103 103),Z1335,Z1335⟩,⟨(R u107 Z2217 107),Z6592,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u60 Z3060 60),(R (R Z7697 u40 40) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z567,Z4487,Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5543 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z6863,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3385,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),Z4800,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1759,Z5733,Z1759,Z1759⟩,⟨(R u84 Z2664 84),Z7241,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3997,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1186,Z4964,Z1186,Z1186⟩,⟨(R Z1973 u104 104),(R Z6356 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,(R Z7560 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨Z1362,Z5436,Z1362,Z1362⟩,⟨(R u60 Z2256 60),Z6664,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7728,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4536,Z585,Z585⟩,⟨(R u93 Z1497 93),Z5570,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R (R Z6963 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4828,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1822,(R Z5794 u103 103),Z1822,Z1822⟩,⟨Z2738,(R (R Z7270 u40 40) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u14 Z261 14),Z4030,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1217,Z4984,Z1217,Z1217⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6444,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4379,Z499,Z499⟩,⟨Z1401,(R Z5465 u103 103),Z1401,Z1401⟩,⟨(R Z2294 u124 124),Z6760,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7748,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4584,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R (R Z7010 u40 40) u104 104),Z2522,Z2522⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,Z4852,Z1101,Z1101⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2775,(R (R Z7324 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z298 u78 78),Z4075,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z6524,Z2165,Z2165⟩,⟨Z2990,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z539 79),Z4434,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u60 Z1420 60),Z5517,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R (R Z6831 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R (R Z7798 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4635 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5656,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2554 113),Z7100,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7212,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z163,Z3881,Z163,Z163⟩,⟨Z1154,Z4894,Z1154,Z1154⟩,⟨(R Z1946 u40 40),Z6200,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2810,Z7517,Z2810,Z2810⟩⟩,⟨⟨Z359,Z4108,Z359,Z359⟩,⟨Z1345,Z5040,Z1345,Z1345⟩,⟨(R u107 Z2224 107),(R (R Z6608 u40 40) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3067 60),(R (R Z7707 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4507,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5549,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6880 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3427,Z7820,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z4806,Z980,Z980⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R Z2675 u124 124),(R Z7247 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 Z186 84),Z4003,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1197 u88 88),Z4969,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),Z6388,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7571 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4343,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z5444,Z1374,Z1374⟩,⟨(R u60 Z2261 60),Z6680,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3195,(R Z7732 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z595,Z4547,Z595,Z595⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R Z6977 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4834,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1832,Z5809,Z1832,Z1832⟩,⟨Z2750,Z7275,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z267 14),Z4035,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1224 u20 20),Z4991,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2144,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2144,Z2144⟩,⟨Z2942,Z7614,Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R Z4391 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1406,Z5476,Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6768,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3304,(R Z7768 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4596,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1553,(R Z5625 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R (R Z7014 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R Z4860 u103 103),Z1108,Z1108⟩,⟨Z1864,Z6052,Z1864,Z1864⟩,⟨Z2781,(R (R Z7345 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z316,Z4080,Z316,Z316⟩,⟨Z1310,(R Z5013 u103 103),Z1310,Z1310⟩,⟨Z2176,(R (R Z6540 u40 40) u104 104),Z2176,Z2176⟩,⟨(R Z2995 u124 124),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4450,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u60 Z1429 60),(R Z5524 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),Z5663,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2558 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4741,Z936,Z936⟩,⟨Z1735,Z5718,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7224,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3885,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1160,Z4954,Z1160,Z1160⟩,⟨Z1957,Z6228,Z1957,Z1957⟩,⟨(R Z2835 u127 127),(R (R Z7540 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z367 16),Z4314,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1352,Z5420,Z1352,Z1352⟩,⟨(R u107 Z2235 107),(R (R Z6624 u40 40) u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7711 u40 40) u64 64) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4519,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1485 93),Z5555,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6911,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3454,Z7830,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z4813,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,Z5769,Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z4974,Z1203,Z1203⟩,⟨(R Z2002 u40 40),(R Z6404 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2877,Z7581,Z2877,Z2877⟩⟩,⟨⟨(R u14 Z471 14),Z4352,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1382,Z5452,Z1382,Z1382⟩,⟨(R u107 Z2272 107),(R Z6708 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3199,Z7739,Z3199,Z3199⟩⟩,⟨⟨Z605,(R Z4559 u103 103),Z605,Z605⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5598,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2513 113),(R (R Z6984 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4840,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1839 u40 40),(R Z5830 u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2758,Z7284,Z2758,Z2758⟩⟩,⟨⟨Z285,Z4044,Z285,Z285⟩,⟨(R u29 Z1255 29),Z4995,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6484 u88 88),Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R Z7629 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4403,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1410,Z5489,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7772 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4608,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1564 29),Z5634,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z7024,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,(R Z4868 u103 103),Z1119,Z1119⟩,⟨Z1868,Z6084,Z1868,Z1868⟩,⟨Z2785,(R (R Z7371 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z329,Z4088,Z329,Z329⟩,⟨Z1322,Z5019,Z1322,Z1322⟩,⟨Z2181,Z6556,Z2181,Z2181⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7681 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1442,Z5530,Z1442,Z1442⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6850,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3351,(R (R Z7806 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5668,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4746,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1751,(R Z5725 u103 103),Z1751,Z1751⟩,⟨(R u60 Z2642 60),(R Z7235 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u84 Z177 84),Z3976,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1171,(R Z4958 u103 103),Z1171,Z1171⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7544 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4324,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1357,Z5427,Z1357,Z1357⟩,⟨(R (R u107 Z2241 107) u111 111),Z6648,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7716,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z581,Z4527,Z581,Z581⟩,⟨(R u93 Z1490 93),(R Z5562 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R (R Z6951 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3469,(R Z7847 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),Z4822,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1814 u103 103),Z5781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4019 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,Z4980,Z1210,Z1210⟩,⟨(R u45 Z2090 45),(R (R Z6420 u40 40) u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7599,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z478 14),Z4364,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨Z2279,Z6753,Z2279,Z2279⟩,⟨Z3207,(R (R Z7744 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z612 u80 80),Z4572,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5603,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2517 113),(R Z7000 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z4847,Z1091,Z1091⟩,⟨Z1847,Z5988,Z1847,Z1847⟩,⟨Z2769,(R Z7291 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u78 78),Z4068,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),Z5002,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R (R Z6504 u40 40) u104 104),Z2160,Z2160⟩,⟨Z2965,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z535 u15 15) u43 43),Z4415,(R (R Z535 u15 15) u43 43),(R (R Z535 u15 15) u43 43)⟩,⟨Z1414,Z5510,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7776,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4623 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1581 93),Z5648,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R (R Z7045 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4874,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z6128,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2795 63),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4094,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1329,Z5025,Z1329,Z1329⟩,⟨Z2185,(R (R Z6572 u40 40) u104 104),Z2185,Z2185⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7686 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4476,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1451,Z5535,Z1451,Z1451⟩,⟨(R u109 Z2358 109),(R (R Z6859 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,(R (R Z7810 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z906 u20 20),Z4696,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5682 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z7149 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z922 84),Z4715,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z150,Z3878,Z150,Z150⟩,⟨Z1149,Z4884,Z1149,Z1149⟩,⟨Z1924,(R Z6188 u88 88),Z1924,Z1924⟩,⟨(R u63 Z2804 63),(R Z7509 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u16 Z355 16),Z4104,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1337,(R Z5034 u103 103),Z1337,Z1337⟩,⟨(R u107 Z2218 107),Z6596,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u60 Z3061 60),(R Z7704 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z568,Z4494,Z568,Z568⟩,⟨(R u29 Z1469 29),Z5544,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6865,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3413,(R (R Z7815 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z969 84),Z4802,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1760,Z5734,Z1760,Z1760⟩,⟨(R u84 Z2667 84),Z7243,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3998,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1193,Z4966,Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z6360,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2853,(R Z7563 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5438,Z1368,Z1368⟩,⟨Z2257,Z6668,Z2257,Z2257⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7729 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z589,Z4538,Z589,Z589⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5577,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4829,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1826,Z5797,Z1826,Z1826⟩,⟨Z2746,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u14 Z262 14),Z4031,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1221,Z4986,Z1221,Z1221⟩,⟨Z2136,(R Z6448 u64 64),Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R (R Z7609 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z500,Z4382,Z500,Z500⟩,⟨Z1402,Z5468,Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6761,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7749,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4591 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1533 93),Z5615,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R (R Z7011 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z4854,Z1102,Z1102⟩,⟨Z1858,(R Z6028 u64 64),Z1858,Z1858⟩,⟨Z2776,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z299 u78 78),Z4076,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1304,Z5008,Z1304,Z1304⟩,⟨Z2166,Z6528,Z2166,Z2166⟩,⟨Z2991,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z541,Z4436,Z541,Z541⟩,⟨(R u60 Z1423 60),Z5521,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6832,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R (R Z7799 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z797 16),(R Z4636 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z7106 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7214 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3882,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1155,Z4896,Z1155,Z1155⟩,⟨(R Z1948 u40 40),(R (R Z6204 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2817,(R (R Z7523 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z361 16),Z4114,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1347,Z5047,Z1347,Z1347⟩,⟨(R u107 Z2225 107),(R (R Z6612 u40 40) u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3068 60),(R (R Z7708 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z573,Z4508,Z573,Z573⟩,⟨(R u29 Z1477 29),(R Z5551 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2473,(R Z6882 u64 64),Z2473,Z2473⟩,⟨Z3434,Z7821,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,Z4808,Z988,Z988⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨Z2681,(R (R Z7249 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z4005,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1198 u88 88),Z4970,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),Z6392,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2867,(R Z7575 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4344,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5445,Z1375,Z1375⟩,⟨(R u60 Z2262 60),Z6692,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3196,(R (R Z7733 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z599,Z4555,Z599,Z599⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5593,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2510 113),(R Z6978 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z4836,Z1042,Z1042⟩,⟨Z1833,Z5812,Z1833,Z1833⟩,⟨Z2753,Z7276,Z2753,Z2753⟩⟩,⟨⟨Z270,Z4036,Z270,Z270⟩,⟨(R Z1226 u20 20),Z4992,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2146,(R Z6468 u88 88),Z2146,Z2146⟩,⟨Z2946,Z7616,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R Z4392 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1407,Z5479,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6770,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3305,(R (R Z7769 u40 40) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u79 Z767 79),Z4603,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1554 29),(R Z5627 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,Z4861,Z1111,Z1111⟩,⟨(R Z1865 u104 104),Z6060,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2782,Z7347,Z2782,Z2782⟩⟩,⟨⟨Z319,Z4083,Z319,Z319⟩,⟨Z1311,Z5014,Z1311,Z1311⟩,⟨Z2177,Z6544,Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R Z7668 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4452,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u60 Z1432 60),Z5525,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),Z6842,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,(R (R Z7803 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5664 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2575,(R (R Z7120 u40 40) u104 104),Z2575,Z2575⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4742,Z954,Z954⟩,⟨Z1736,Z5720,Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R Z7227 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z1161,Z4955,Z1161,Z1161⟩,⟨Z1960,(R Z6232 u64 64),Z1960,Z1960⟩,⟨(R Z2836 u103 103),(R (R Z7541 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z370 16),Z4318,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨(R (R u107 Z2236 107) u111 111),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7712,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4522 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1486 93),Z5557,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6912,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3455,Z7840,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z4815,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1789 u43 43),Z5770,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2713 113),Z7262,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1204,Z4975,Z1204,Z1204⟩,⟨Z2003,Z6408,Z2003,Z2003⟩,⟨(R Z2887 u104 104),Z7586,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u14 Z472 14),Z4354,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1383,Z5454,Z1383,Z1383⟩,⟨(R u107 Z2273 107),(R Z6712 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3202,(R (R Z7741 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z606,(R Z4560 u103 103),Z606,Z606⟩,⟨(R u29 Z1507 29),Z5599,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6987,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z4841 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u40 40),Z5845,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2762,Z7287,Z2762,Z2762⟩⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨(R u29 Z1260 29),Z4997,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2157,(R Z6488 u88 88),Z2157,Z2157⟩,⟨(R u60 Z2959 60),(R Z7631 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7773 u40 40) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4614,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5636,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),Z7028,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z4869,Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z6088,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2786,(R (R Z7372 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u79 Z331 79),(R Z4090 u103 103),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1323,(R Z5021 u103 103),Z1323,Z1323⟩,⟨Z2182,Z6560,Z2182,Z2182⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7682 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4470,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u84 Z1444 84),Z5532,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6856 u40 40) u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3352,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4667,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5670,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),Z4747,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1753,(R Z5727 u103 103),Z1753,Z1753⟩,⟨(R u60 Z2645 60),(R (R Z7237 u64 64) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z178,Z3990,Z178,Z178⟩,⟨Z1172,Z4959,Z1172,Z1172⟩,⟨Z1970,(R (R Z6264 u40 40) u104 104),Z1970,Z1970⟩,⟨Z2840,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4326,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨Z2242,(R Z6652 u64 64),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7720,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),Z4528,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1492 93),(R Z5564 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z6952,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3470,Z7849,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z4824,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4021,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1211,Z4981,Z1211,Z1211⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6424,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7605 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z483,Z4374,Z483,Z483⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨Z2281,(R (R Z6756 u40 40) u104 104),Z2281,Z2281⟩,⟨Z3208,(R (R Z7745 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z613 u80 80),Z4575,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z5604,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z4849,Z1095,Z1095⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨Z2772,(R Z7292 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z295 u78 78),Z4070,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z6508,Z2161,Z2161⟩,⟨Z2978,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z536 u43 43),Z4422,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1416,Z5512,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3316 u124 124),Z7792,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4631 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5653,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2551 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z4876 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z6140 u40 40) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 Z2796 63),(R Z7394 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4095,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z5027,Z1330,Z1330⟩,⟨Z2186,Z6576,Z2186,Z2186⟩,⟨(R u60 Z3054 60),(R (R Z7687 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4480,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u84 Z1453 84),Z5537,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2360 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z907 u20 20),Z4702,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5688,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z923 84),Z4716,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5709 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7207 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z1152,Z4885,Z1152,Z1152⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨(R u63 Z2805 63),(R (R Z7511 u64 64) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z356,Z4106,Z356,Z356⟩,⟨Z1342,Z5037,Z1342,Z1342⟩,⟨(R u107 Z2219 107),(R Z6600 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z3062 60),(R (R Z7705 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z569,Z4495,Z569,Z569⟩,⟨(R u29 Z1470 29),Z5546,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6878,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3417,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z971 84),Z4804,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u84 Z2670 84),Z7244,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z184 84),Z4000,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1195 u88 88),Z4967,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z6372 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7565 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4338 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨(R u60 Z2258 60),(R Z6672 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7730,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4539,Z593,Z593⟩,⟨Z1500,Z5579,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z6975 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4831,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1827,Z5798,Z1827,Z1827⟩,⟨Z2748,Z7273,Z2748,Z2748⟩⟩,⟨⟨Z263,Z4032,Z263,Z263⟩,⟨(R Z1222 u20 20),Z4987,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2139,(R Z6452 u88 88),Z2139,Z2139⟩,⟨(R u113 Z2933 113),(R (R Z7610 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,Z4384,Z501,Z501⟩,⟨Z1404,(R Z5473 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6762,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7750,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4592 u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1535 93),Z5620,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),(R (R Z7012 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1105,Z4855,Z1105,Z1105⟩,⟨Z1859,Z6036,Z1859,Z1859⟩,⟨Z2778,(R Z7339 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨Z2171,(R Z6532 u64 64),Z2171,Z2171⟩,⟨(R Z2993 u124 124),(R (R (R Z7664 u40 40) u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4442,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1425,Z5522,Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z6839,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,(R (R Z7800 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4643 u103 103),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u16 Z1614 16),Z5659,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2556 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z4739,Z928,Z928⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z7216,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3883,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1157,Z4899,Z1157,Z1157⟩,⟨Z1949,Z6208,Z1949,Z1949⟩,⟨Z2820,(R (R Z7531 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z364 16),Z4115,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1348,Z5049,Z1348,Z1348⟩,⟨(R u107 Z2229 107),(R (R Z6616 u40 40) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3072 60),(R (R Z7709 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z574,Z4516,Z574,Z574⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5552,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6883 u64 64),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3451,(R Z7822 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u84 Z1017 84),Z4809,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1771,(R Z5763 u103 103),Z1771,Z1771⟩,⟨(R u49 Z2682 49),Z7254,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,⟨(R Z1199 u88 88),(R Z4971 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2000 u40 40),Z6396,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2868,(R (R Z7577 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z455 u77 77),Z4350,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1378,Z5447,Z1378,Z1378⟩,⟨(R u107 Z2269 107),Z6696,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3197,Z7734,Z3197,Z3197⟩⟩,⟨⟨Z600,Z4556,Z600,Z600⟩,⟨(R u29 Z1504 29),Z5594,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R Z6979 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4838,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5821 u103 103),Z1834,Z1834⟩,⟨Z2754,Z7280,Z2754,Z2754⟩⟩,⟨⟨Z276,Z4042,Z276,Z276⟩,⟨(R Z1227 u20 20),Z4993,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,(R Z6472 u88 88),Z2150,Z2150⟩,⟨(R u60 Z2949 60),(R Z7626 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z509,Z4395,Z509,Z509⟩,⟨Z1408,(R Z5483 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z6771 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,(R (R Z7770 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4604,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5628 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z7016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨(R Z1866 u104 104),Z6064,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2783,(R (R Z7354 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z321 u15 15),Z4084,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1315,Z5016,Z1315,Z1315⟩,⟨Z2178,Z6548,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R Z7669 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4454,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1434 u20 20),Z5527,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6848 u40 40) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3339,(R (R Z7804 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5665,Z1639,Z1639⟩,⟨(R u49 Z2576 49),(R (R Z7129 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),(R Z4743 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1737,Z5721,Z1737,Z1737⟩,⟨Z2628,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z173 84),Z3974,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1167,Z4956,Z1167,Z1167⟩,⟨Z1967,(R Z6248 u88 88),Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7542 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z380,Z4320,Z380,Z380⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨(R (R u107 Z2237 107) u111 111),Z6632,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7714,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4523 u103 103),Z579,Z579⟩,⟨(R u93 Z1488 93),(R Z5559 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6914,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3456,(R Z7841 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z4817,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u43 43),Z5772,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2714 113),Z7263,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z4977,Z1205,Z1205⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7589 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z475,Z4356,Z475,Z475⟩,⟨Z1384,Z5455,Z1384,Z1384⟩,⟨(R u107 Z2275 107),(R (R Z6723 u40 40) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3205,(R (R Z7742 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z607,Z4563,Z607,Z607⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5600 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,⟨(R u93 Z1077 93),Z4844,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1844 u40 40),Z5848,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2763,Z7288,Z2763,Z2763⟩⟩,⟨⟨Z289,Z4064,Z289,Z289⟩,⟨(R u29 Z1267 29),Z4998,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2158,Z6496,Z2158,Z2158⟩,⟨(R u60 Z2961 60),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z533 u15 15),Z4406,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1412,Z5499,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6809,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7774 u40 40) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4615,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5643,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),(R Z7030 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4871,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1870 u104 104),Z6092,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2787,(R (R Z7373 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z332,(R Z4091 u103 103),Z332,Z332⟩,⟨Z1327,Z5022,Z1327,Z1327⟩,⟨Z2183,Z6564,Z2183,Z2183⟩,⟨(R u107 Z3041 107),(R Z7683 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4471,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1447 84),Z5533,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2356 109),(R (R Z6857 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,(R (R Z7808 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z883,Z4668,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5675,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z7147 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z4749,Z962,Z962⟩,⟨Z1754,(R Z5728 u103 103),Z1754,Z1754⟩,⟨(R Z2651 u20 20),Z7239,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 Z179 84),Z3992,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1173,Z4961,Z1173,Z1173⟩,⟨(R Z1971 u104 104),Z6272,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2841,Z7547,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4330,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z5432,Z1359,Z1359⟩,⟨Z2253,Z6656,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7721,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z583 16),Z4534,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1493 93),Z5567,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z6954,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3471,(R Z7850 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z4826,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1820,(R Z5791 u103 103),Z1820,Z1820⟩,⟨Z2734,(R (R Z7268 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4023,Z247,Z247⟩,⟨Z1215,Z4982,Z1215,Z1215⟩,⟨(R u109 Z2116 109),Z6428,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R (R Z7606 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z488,Z4375,Z488,Z488⟩,⟨Z1395,Z5460,Z1395,Z1395⟩,⟨Z2283,Z6757,Z2283,Z2283⟩,⟨Z3209,(R (R Z7746 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z614 u80 80),Z4576,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z7007,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z4850,Z1096,Z1096⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨Z2773,(R (R Z7312 u40 40) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z296,Z4072,Z296,Z296⟩,⟨(R u93 Z1287 93),(R Z5004 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,Z6512,Z2162,Z2162⟩,⟨Z2979,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R Z537 u15 15) u43 43),Z4426,(R (R Z537 u15 15) u43 43),(R (R Z537 u15 15) u43 43)⟩,⟨(R u60 Z1417 60),(R Z5513 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6826 u88 88),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3318,(R Z7796 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4632 u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1590 93),Z5654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z4878 u103 103),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6172,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2797,(R (R Z7493 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z349 u103 103),Z4096,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,(R Z5029 u103 103),Z1332,Z1332⟩,⟨Z2187,Z6580,Z2187,Z2187⟩,⟨(R u60 Z3055 60),(R (R Z7689 u40 40) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z565,(R Z4482 u103 103),Z565,Z565⟩,⟨(R u84 Z1456 84),Z5538,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2361 109),(R (R Z6861 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R (R Z7812 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z908,Z4703,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5689,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z7154,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z924 84),Z4736,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5710,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z7210,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1153,Z4887,Z1153,Z1153⟩,⟨(R Z1945 u40 40),Z6196,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2807 63),(R (R Z7514 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u16 Z358 16),Z4107,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1344,Z5038,Z1344,Z1344⟩,⟨(R u107 Z2223 107),(R (R Z6604 u40 40) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u60 Z3066 60),(R (R Z7706 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4496,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),Z5547,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z6879,Z2435,Z2435⟩,⟨Z3422,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z972 84),(R Z4805 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1762,Z5743,Z1762,Z1762⟩,⟨(R u84 Z2673 84),Z7245,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,⟨(R Z1196 u88 88),Z4968,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z6384,Z1996,Z1996⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4340 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨(R u60 Z2259 60),Z6676,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3183 u61 61),(R Z7731 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z594,Z4546,Z594,Z594⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z6976 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4833,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1828,Z5807,Z1828,Z1828⟩,⟨Z2749,Z7274,Z2749,Z2749⟩⟩,⟨⟨(R u14 Z264 14),Z4034,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1223 u20 20),Z4989,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2140,(R Z6456 u88 88),Z2140,Z2140⟩,⟨(R u113 Z2934 113),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4390 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1405,Z5474,Z1405,Z1405⟩,⟨(R u45 Z2299 45),Z6766,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7752,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4595,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R Z1552 u78 78),Z5621,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2525 49),(R (R Z7013 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,Z4857,Z1107,Z1107⟩,⟨Z1860,Z6048,Z1860,Z1860⟩,⟨Z2780,(R (R Z7342 u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z310,Z4079,Z310,Z310⟩,⟨Z1309,Z5012,Z1309,Z1309⟩,⟨Z2175,Z6536,Z2175,Z2175⟩,⟨(R Z2994 u124 124),(R (R (R Z7665 u40 40) u88 88) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4444,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u60 Z1426 60),Z5523,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6840 u40 40) u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3333,(R (R Z7801 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1620 16),Z5661,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2557 113),(R Z7111 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z4740,Z934,Z934⟩,⟨Z1734,(R Z5717 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2615 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3884,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1158,Z4952,Z1158,Z1158⟩,⟨Z1956,Z6224,Z1956,Z1956⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7539 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨Z1349,Z5052,Z1349,Z1349⟩,⟨(R u107 Z2230 107),(R (R Z6620 u40 40) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7710 u40 40) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4518,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1484 93),Z5554,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z6893 u40 40) u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3452,Z7827,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z4811,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1772,(R Z5764 u103 103),Z1772,Z1772⟩,⟨(R Z2705 u61 61),(R Z7256 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z194,Z4007,Z194,Z194⟩,⟨Z1200,Z4972,Z1200,Z1200⟩,⟨(R Z2001 u40 40),(R Z6400 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2871,(R (R Z7580 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4351,Z459,Z459⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨(R u107 Z2270 107),Z6704,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3198,Z7735,Z3198,Z3198⟩⟩,⟨⟨Z601,(R Z4558 u103 103),Z601,Z601⟩,⟨(R u29 Z1505 29),Z5596,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),Z4839,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,(R Z5828 u103 103),Z1838,Z1838⟩,⟨Z2757,(R Z7282 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z277,Z4043,Z277,Z277⟩,⟨Z1254,(R Z4994 u103 103),Z1254,Z1254⟩,⟨Z2151,(R Z6480 u88 88),Z2151,Z2151⟩,⟨(R u60 Z2950 60),Z7628,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4402,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1409,(R Z5486 u103 103),Z1409,Z1409⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6798 u40 40) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3310,(R (R Z7771 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4607,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5633,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2529 49),Z7017,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1116,Z4866,Z1116,Z1116⟩,⟨(R Z1867 u104 104),(R (R Z6072 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2784,(R (R Z7362 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u79 Z328 79),Z4087,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,Z5017,Z1321,Z1321⟩,⟨Z2180,Z6552,Z2180,Z2180⟩,⟨Z2999,(R Z7679 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z548 107),Z4462,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u84 Z1441 84),Z5528,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2337 45),Z6849,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3341,(R (R Z7805 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4660,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5667,Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R (R Z7137 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z4744,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1749,Z5723,Z1749,Z1749⟩,⟨(R u60 Z2633 60),(R Z7233 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u84 Z175 84),Z3975,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1170,Z4957,Z1170,Z1170⟩,⟨Z1968,Z6256,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7543 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4322,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨(R (R u107 Z2238 107) u111 111),Z6644,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7715,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z580,Z4526,Z580,Z580⟩,⟨(R u93 Z1489 93),(R Z5561 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6916 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R Z7842 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z4821,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1799 107),Z5779,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2719 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4018 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1209,Z4979,Z1209,Z1209⟩,⟨(R u45 Z2089 45),Z6416,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7597 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z476 14),Z4362,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1385,(R Z5456 u103 103),Z1385,Z1385⟩,⟨(R u107 Z2277 107),(R (R Z6740 u40 40) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3206,(R (R Z7743 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z611,Z4564,Z611,Z611⟩,⟨(R u29 Z1509 29),Z5601,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z6997,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u93 Z1083 93),Z4845,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z5864,Z1846,Z1846⟩,⟨Z2764,(R Z7289 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z292,Z4066,Z292,Z292⟩,⟨Z1278,Z5000,Z1278,Z1278⟩,⟨Z2159,Z6500,Z2159,Z2159⟩,⟨(R u60 Z2962 60),(R Z7638 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4408,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,⟨Z1413,Z5501,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z6810 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),(R (R (R Z7775 u40 40) u64 64) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4616,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R Z7035 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4872,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u63 Z2789 63),(R (R Z7374 u40 40) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u103 103),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1328,Z5024,Z1328,Z1328⟩,⟨Z2184,(R Z6568 u64 64),Z2184,Z2184⟩,⟨(R u107 Z3045 107),(R (R Z7684 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u79 Z555 79),Z4475,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1450 84),(R Z5534 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),(R (R Z6858 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3355,(R (R Z7809 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z905 u20 20),Z4694,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5676,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),Z4799,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1756,(R Z5730 u103 103),Z1756,Z1756⟩,⟨(R u84 Z2661 84),(R (R Z7240 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z180,Z3994,Z180,Z180⟩,⟨Z1174,Z4962,Z1174,Z1174⟩,⟨(R Z1972 u104 104),Z6284,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,Z7558,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4332,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R u60 Z2254 60),Z6660,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3158,(R Z7722 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z584 16),Z4535,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1495 93),Z5568,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3472,(R Z7851 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z4827,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,(R Z5792 u103 103),Z1821,Z1821⟩,⟨Z2737,(R (R Z7269 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u14 Z256 14),Z4024,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1216,(R Z4983 u103 103),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6440,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7607 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z489,Z4378,Z489,Z489⟩,⟨Z1396,Z5462,Z1396,Z1396⟩,⟨Z2286,Z6758,Z2286,Z2286⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7747 u40 40) u64 64) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4583,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1530 93),Z5610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R Z4851 u103 103),Z1098,Z1098⟩,⟨Z1853,(R (R Z6000 u40 40) u104 104),Z1853,Z1853⟩,⟨Z2774,Z7323,Z2774,Z2774⟩⟩,⟨⟨(R Z297 u78 78),Z4074,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),Z5005,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,Z6520,Z2164,Z2164⟩,⟨Z2989,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z538 u15 15) u43 43),Z4428,(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,⟨Z1419,Z5516,Z1419,Z1419⟩,⟨Z2329,(R (R Z6828 u64 64) u88 88),Z2329,Z2329⟩,⟨Z3319,(R (R Z7797 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4634 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5655 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2553 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R Z4879 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6180,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2802 63),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,⟨Z1333,(R Z5031 u103 103),Z1333,Z1333⟩,⟨Z2188,Z6588,Z2188,Z2188⟩,⟨(R u60 Z3056 60),(R Z7696 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4483 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1462 u124 124),Z5540,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3375,(R (R Z7813 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z920 84),Z4704,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5698,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7169 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32309 ok32309)
