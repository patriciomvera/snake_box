import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 135255903092846) (lf 57349)) (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 7896161332227578953792) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 1044953871208480856) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731907719) (lf 3522881) (lf 9003056034351061729318) (lf 9731907719)) (node (lf 59926403964941) (lf 6346391609265000529936) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852103) (lf 882790748511567884) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 7674638242969750470664) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3449251) (lf 1153049061109858372) (lf 44531361898505)) (node (lf 4362477615) (lf 7379481341585722294300) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 1130538756467507222) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 8707836057283482812428) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044682629126) (lf 954848888547205148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544570589206) (lf 7379481350381815316524) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 103367511432038939215151126) (lf 1130538757541249062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 118758262374436) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1597575) (lf 3178773) (lf 9076590807967389319204) (lf 1597575)) (node (lf 385063) (lf 954868679756480547) (lf 385063) (lf 385063)) (node (lf 869299194305118384) (lf 1130480481410842632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457315920) (lf 1130537662861443182) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1946263563) (lf 3440973) (lf 7969876242132420296752) (lf 1946263563)) (node (lf 97318390243469) (lf 9371720687753653223440) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 10403037198) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 107212047671312) (lf 1153049062452035672) (lf 114910844559503)) (node (lf 864788446912544912) (lf 7822320292945868685340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712329) (lf 13959299099) (lf 1712329) (lf 1712329)) (node (lf 15906709681) (lf 130851414065166) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563844233) (lf 783715955963707422) (lf 14563844233) (lf 14563844233)) (node (lf 516139) (lf 7822320301741961707564) (lf 516139) (lf 516139)) (node (lf 48934106603593) (lf 1130533260654116912) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248755897) (lf 17181229094) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 9003056033251550101540) (lf 11074084997)) (node (lf 7046897703) (lf 1008916274136809539) (lf 7046897703) (lf 7046897703)) (node (lf 5704851525) (lf 828747552714588168) (lf 5704851525) (lf 5704851525)) (node (lf 1153045214564909264) (lf 81372987424776) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 774698310208405636) (lf 3293529) (lf 1153051258790969392) (lf 774698310208405636)) (node (lf 26941189316623) (lf 7896071233846752313360) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 9932333076) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 9003056017858387312648) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 2097403) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 96766955749396) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 7379562416274619760686) (lf 2056371) (lf 2056371)) (node (lf 1777877) (lf 891820488761327684) (lf 1777877) (lf 1777877)) (node (lf 2089087) (lf 134152767569976) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 8707691956389057855526) (lf 4764917767)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 1130538755527983112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 7969732104954111623176) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3260771) (lf 8707908139066776682552) (lf 96217938927759)) (node (lf 105015240155279) (lf 7084261378811794538524) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436383245) (lf 1107970730417373204) (lf 5436383245) (lf 5436383245)) (node (lf 130307833233580) (lf 6494001588452941152268) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10537312389) (lf 734173611149213724) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1130500274633703462) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 108861718052886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399830) (lf 1008900880973979692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 936857579513495579) (lf 1827019) (lf 1827019)) (node (lf 2105569) (lf 118761215164496) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 17181884534) (lf 548871)) (node (lf 3020201989) (lf 954862082686738484) (lf 3020201989) (lf 3020201989)) (node (lf 17114341567) (lf 9371909865326282195008) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1098997066737025112) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004101) (lf 3260741) (lf 1153055656166457382) (lf 13490004101)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 972862741059141644) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 8781442887394336833544) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 3391869) (lf 8707800060372300988486) (lf 44533509398541)) (node (lf 3288702993) (lf 9371729701549977747484) (lf 3288702993) (lf 3288702993)) (node (lf 999913480043151502) (lf 11141341222) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1153051256375050252) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429708439) (lf 963856087936163868) (lf 14429708439) (lf 14429708439)) (node (lf 466997) (lf 9371729710346070769708) (lf 466997) (lf 466997)) (node (lf 135804116164807) (lf 1130504673351368752) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001657) (lf 135250937036836) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 126455515504802) (lf 963875879145463872) (lf 126455515504802) (lf 126455515504802)) (node (lf 1153027620231119024) (lf 1130484879457419272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 193520556769360) (lf 6124949611188743929864) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 3020038157) (lf 3342675) (lf 8560181059691454447664) (lf 3020038157)) (node (lf 130303739076749) (lf 7822203192758487072784) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 1130511268139532302) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 702640711203520528) (lf 114910844559497) (lf 114910844559497)) (node (lf 942131) (lf 7896161312436369653788) (lf 942131) (lf 942131)) (node (lf 1712273) (lf 14496784472) (lf 1712273) (lf 1712273)) (node (lf 17248886993) (lf 8560027918612425900046) (lf 17248886993) (lf 17248886993))) (node (node (lf 118757323341960) (lf 864780749256523806) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834534455200006170) (lf 7896161321232462676012) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1549287205854937160) (lf 882806692436803640) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153056760913395896) (lf 114361021104176) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 6789194543922755797030) (lf 13221601413)) (node (lf 7046832165) (lf 1144024269602144328) (lf 7046832165) (lf 7046832165)) (node (lf 125908377215173) (lf 1130512367248523272) (lf 125908377215173) (lf 125908377215173)) (node (lf 843811) (lf 101164197019656) (lf 843811) (lf 843811))) (node (node (lf 1171471) (lf 3473755) (lf 7305793459875714990136) (lf 1171471)) (node (lf 61026049810447) (lf 7896107262643771342864) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 1130500273425743892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 1152999579327774732) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004465157) (lf 900827137522073616) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 7379481342685233922078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1130500274499485732) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 118757188632596) (lf 16309182643) (lf 16309182643))) (node (node (lf 1279055281468424204) (lf 810742501865848876) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9224227824150015983770) (lf 9371810776238875213870) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1777865) (lf 972885282054144068) (lf 1777865) (lf 1777865)) (node (lf 14093884494345342271550) (lf 114362363281476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 7674728331454972461094) (lf 11208302727)) (node (lf 7181033515) (lf 1144037459110920259) (lf 7181033515) (lf 7181033515)) (node (lf 15503794375) (lf 1130481581190922252) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1153011673687425032) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3211625) (lf 9076897063737167347768) (lf 10671480971)) (node (lf 131403384938639) (lf 8264852999531353325596) (lf 131403384938639) (lf 131403384938639)) (node (lf 1495239061718728716) (lf 16845553686) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1648378493627318318) (lf 6789194529629104635916) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14295408773) (lf 783715955829489692) (lf 14295408773) (lf 14295408773)) (node (lf 3825623063) (lf 7822320294045380313118) (lf 3825623063) (lf 3825623063)) (node (lf 9002984002601856041108) (lf 1130511269750145062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975162455) (lf 17181098006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 855771350710796430) (lf 810743593928343587) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 7822320306140008218676) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1044943975603830854) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 127557845188696) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 8560036937906308562980) (lf 1106053)) (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287591070) (lf 9371900862525073948744) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1827031) (lf 1062977065811017832) (lf 1827031) (lf 1827031))) (node (node (lf 5033287691) (lf 3211591) (lf 7969822198936891752496) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 9371657637358869921808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 1062934733606715404) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 7231952413996934955016) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 3506557) (lf 1153049061244076102) (lf 10035389090457605750796)) (node (lf 97318524526737) (lf 7896017197248293535772) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 12349300792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248936169) (lf 90169483231246) (lf 17248936169) (lf 17248936169))) (node (node (lf 963857191810515078) (lf 1008913529384468508) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 1130512369932877872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985321) (lf 107763280150566) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 7969876235535350530084) (lf 2483101701)) (node (lf 3288653861) (lf 1008913531800387648) (lf 3288653861) (lf 3288653861)) (node (lf 581699) (lf 10402988040) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 8559919828922833928200) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743115) (lf 3539285) (lf 1153035865627951152) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 7084360451406527102992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 1044920335231418382) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 7969930263337716285448) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256140) (lf 878288798419763216) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1089970077883973778) (lf 9371909845535072895004) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728595) (lf 16846225512) (lf 1728595) (lf 1728595)) (node (lf 1153052362330144976) (lf 7674638246268285353998) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118759605043336) (lf 900827138461597726) (lf 118759605043336) (lf 118759605043336)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 1130522266074546232) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 134152230699056) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 3825606665) (lf 1008922871206674467) (lf 3825606665) (lf 3825606665)) (node (lf 1026937276696404162) (lf 1130522262853320712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925349) (lf 118756383326216) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3375457) (lf 1153029269094957112) (lf 25840603766799)) (node (lf 91277957880799342247591950) (lf 8265096187314162008080) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443769480) (lf 1130512368053829652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 963849490866135056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 9371729702649489375262) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 882795697320525860) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 17181081620) (lf 7852564533) (lf 7852564533))) (node (node (lf 846763051944411276) (lf 864785690951942188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 9371846805035894243374) (lf 4362575901) (lf 4362575901)) (node (lf 614427) (lf 1062957274601717828) (lf 614427) (lf 614427)) (node (lf 9445881521099197104318) (lf 135253084520516) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1153030367398641702) (lf 13355835527)) (node (lf 15772000427) (lf 6420169578360718196752) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 738675560435449868) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3244399) (lf 1153030369411907652) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 7084324429206577840156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415751) (lf 1130511268676403222) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 1153029266142167052) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136348821) (lf 864780749122306076) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986421783) (lf 7896161313535881281566) (lf 7986421783) (lf 7986421783)) (node (lf 65426915254355) (lf 1130517866820010022) (lf 65426915254355) (lf 65426915254355)) (node (lf 17114783987) (lf 9076590800270807924758) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 900815587817930787) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 9371900851529957670964) (lf 532543) (lf 532543)) (node (lf 9224371956932425629850) (lf 140750776483867) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 17181638744) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 6789194542823244169252) (lf 1597573)) (node (lf 1026915284114751620) (lf 900825483422728227) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 9371909876321398472788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1130538761970434152) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3342663) (lf 9076626843361478115376) (lf 13624270987)) (node (lf 95119232770189) (lf 7379472327789397770256) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333810761) (lf 1107970729880502284) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 8560117987306438590472) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015053) (lf 3408255) (lf 9076770976141740277840) (lf 97316511015053)) (node (lf 11879702673) (lf 7822284264148849655836) (lf 11879702673) (lf 11879702673)) (node (lf 6510223377) (lf 16845930564) (lf 6510223377) (lf 6510223377)) (node (lf 17248936113) (lf 114358739402766) (lf 17248936113) (lf 17248936113))) (node (node (lf 12416376969) (lf 774706000279396382) (lf 12416376969) (lf 12416376969)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 1130522265537675312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580601) (lf 129753513033766) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1153030367264423972) (lf 4630683653)) (node (lf 3825606695) (lf 954873077803057219) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 6493893499862860808200) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293082253) (lf 3490135) (lf 8707908134668730171440) (lf 95118293082253)) (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130534357884059662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 8560262102494514708488) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 7084324430306089467934) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 16846274670) (lf 14295916691) (lf 14295916691)) (node (lf 1153052362061512880) (lf 1153035863346249742) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1286299) (lf 963857187447791646) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 7822230230848925761582) (lf 1564827) (lf 1564827)) (node (lf 1777879) (lf 1130534360702631992) (lf 1777879) (lf 1777879)) (node (lf 25502318700) (lf 108863999754296) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 7231952430489609371686) (lf 1543626759)) (node (lf 10920724719606016802824) (lf 1144030862041055299) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1026937276495052932) (lf 1130533257969762312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 17180983304) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3514795) (lf 1153035866164822072) (lf 96216999387275)) (node (lf 97318524510351) (lf 9371954874934276915216) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315529803) (lf 1130531059751780372) (lf 7315529803) (lf 7315529803)) (node (lf 893029) (lf 17181016076) (lf 893029) (lf 893029))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 14295408787) (lf 14295408787)) (node (lf 134702591025317) (lf 7896017198347805163550) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130537657895387172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 1153030366190682132) (lf 16443662517) (lf 16443662517))) (node (node (lf 8117414155484147122316) (lf 954857684640227372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499765) (lf 8265105211006091182126) (lf 499765) (lf 499765)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 17249067201) (lf 127556637229126) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 1153035864956862502) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7822122127965194256400) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 792718755963994124) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 1153012773199069192) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3277173) (lf 1153035866970128452) (lf 9346855575561)) (node (lf 1450033) (lf 8264916049926136627228) (lf 1450033) (lf 1450033)) (node (lf 14027382927) (lf 1130531059885998102) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 8560226075896518934540) (lf 17114718383) (lf 17114718383))) (node (node (lf 2080563219) (lf 900805692213452828) (lf 2080563219) (lf 2080563219)) (node (lf 11437260579666500304918) (lf 9371909846634584522782) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 65426915254295) (lf 1062940781927301158) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 96768029491236) (lf 16577781975) (lf 16577781975))) (node (node (lf 352291) (lf 1008901980485607470) (lf 352291) (lf 352291)) (node (lf 516143) (lf 7822320312737077985344) (lf 516143) (lf 516143)) (node (lf 123160135106716) (lf 1130531063778312272) (lf 123160135106716) (lf 123160135106716)) (node (lf 3318163) (lf 17181769832) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 17181818990) (lf 286725)) (node (lf 1466531) (lf 864790088998453300) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 8265096213702441074752) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1130531064315183192) (lf 8523604055) (lf 8523604055))) (node (node (lf 110510650499207) (lf 3547567) (lf 1153049059096592422) (lf 110510650499207)) (node (lf 26941055082509) (lf 6420178585559972954128) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 891797947766325260) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 7969786148149640167432) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 3187075) (lf 1153055658179723332) (lf 44533509398543)) (node (lf 3288719377) (lf 7822203199355556839452) (lf 3288719377) (lf 3288719377)) (node (lf 14966907023) (lf 11006148635) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1153040261258608652) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544167936022) (lf 7822203208151649861676) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 103367511432038389123694614) (lf 140748629696550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896633) (lf 127554355527716) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1204363) (lf 3195157) (lf 1153018272636338212) (lf 1204363)) (node (lf 319495) (lf 954868685058244672) (lf 319495) (lf 319495)) (node (lf 9445602264933595545776) (lf 698136016694919176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457315920) (lf 140754334679156) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1140957189) (lf 3457357) (lf 8560172052492199690288) (lf 1140957189)) (node (lf 130304007577765) (lf 6641611572038928285712) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 738675560569667598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 7969876220142187741192) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 89620667195420) (lf 1153051262549065832) (lf 97316510998665)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 13959913552) (lf 14027399313) (lf 14027399313)) (node (lf 17248919761) (lf 135249460641806) (lf 17248919761) (lf 17248919761))) (node (node (lf 14564139157) (lf 878297595452440606) (lf 14564139157) (lf 14564139157)) (node (lf 516123) (lf 7896107278036934131756) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 1130537658700693552) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 101166881374256) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1153049058962374692) (lf 13221568645)) (node (lf 7046750217) (lf 1008916280780783688) (lf 7046750217) (lf 7046750217)) (node (lf 6778691653) (lf 1130504670667014152) (lf 6778691653) (lf 6778691653)) (node (lf 1153045214430691536) (lf 90169080578056) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 774704907479523466) (lf 3359067) (lf 1153052358302613552) (lf 774704907479523466)) (node (lf 61026184060967) (lf 8265006115321614434320) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 10403086356) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908937) (lf 9076842994153359736840) (lf 1908937) (lf 1908937))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9371720695450234617886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 747687700647411739) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 107762072190996) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 1144021518340046878) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 7822284274044454305838) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 1130512371275055172) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640382) (lf 135252279214136) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 8781478932684030279718) (lf 4765048839)) (node (lf 3154485291) (lf 1144031961552699459) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 140747891343368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3309923) (lf 8781695115361749106744) (lf 10671497359)) (node (lf 131403384971407) (lf 7379409283991684235292) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315529741) (lf 140754333892628) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 6789149493632830849036) (lf 1957999) (lf 1957999))) (node (node (lf 12147990677) (lf 711654507528044572) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 828753601303609382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 7896071253637961613364) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (node (lf 2105537) (lf 127557308317776) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 6494001601647080685604) (lf 286731)) (node (lf 6778363941) (lf 963869282075697204) (lf 6778363941) (lf 6778363941)) (node (lf 12819226783) (lf 9371954901322555981888) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 1130537661385048152) (lf 1843423) (lf 1843423))) (node (node (lf 13490069641) (lf 3293509) (lf 7231952435987167510576) (lf 13490069641)) (node (lf 90671650296583557193433100) (lf 7822131135164449013776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 1130522263121756172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 9002803816279254106120) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398537) (lf 3416479) (lf 1153035867104346182) (lf 44533509398537)) (node (lf 35737416605713) (lf 7084360458003596869660) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074081079438) (lf 16845684774) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040960233) (lf 82472901722126) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 14429642887) (lf 14429642887)) (node (lf 532537) (lf 7084360466799689891884) (lf 532537) (lf 532537)) (node (lf 118211661586583) (lf 882802294390292528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 17181212708) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1089541) (lf 3375389) (lf 9002839860469435924516) (lf 1089541)) (node (lf 1035923583015338118) (lf 963877535526600768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620096901296) (lf 698140414741495816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123710025179345) (lf 6493884492663606050824) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1946263557) (lf 3375445) (lf 1153030368069730352) (lf 1946263557)) (node (lf 130304812884109) (lf 7895990169053459496976) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 1130512367651176462) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7969885227341442498568) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 878287698908119056) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 8265096193911231774748) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 16846094424) (lf 15101206729) (lf 15101206729)) (node (lf 17248886961) (lf 7674593210272011567118) (lf 17248886961) (lf 17248886961))) (node (node (lf 118759605059732) (lf 864777994370547742) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 1130511270958104632) (lf 119311441764553) (lf 119311441764553)) (node (lf 1108019664322756792) (lf 118759067680816) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 7231916401692590342182) (lf 11074183301)) (node (lf 3825508361) (lf 963886874261880867) (lf 3825508361) (lf 3825508361)) (node (lf 117111478853765) (lf 936833943771676680) (lf 117111478853765) (lf 117111478853765)) (node (lf 942147) (lf 107761266884616) (lf 942147) (lf 942147))) (node (node (lf 17043571204107) (lf 3490139) (lf 7674728341350577111096) (lf 17043571204107)) (node (lf 61026049777679) (lf 8265042144118633463824) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 1130504671472320532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 90169349013516) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509573) (lf 954852740864573456) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025198314593337364) (lf 7822203200455068467230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 828752495148040219) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 127553281785876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 810742495423397932) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 7822320302841473335342) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1130522266879852612) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 118760409858116) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 7969876236634862157862) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 698139315498287116) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 6494001586253917896712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3309929) (lf 7674737355146901635140) (lf 11745222795)) (node (lf 131404458745999) (lf 9371657643955939688476) (lf 131404458745999) (lf 131404458745999)) (node (lf 1495254455284219916) (lf 738675561106538518) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 17114718443) (lf 7969786150348663422988) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295670933) (lf 783712101566103580) (lf 14295670933) (lf 14295670933)) (node (lf 7986421811) (lf 7896107270340352737310) (lf 7986421811) (lf 7986421811)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 6493992586751244533782) (lf 8523800679) (lf 8523800679))) (node (node (lf 999886538786652302) (lf 878300895061114926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 8265042163909842763828) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130531063107223622) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 129756868477016) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 8707610890496253411364) (lf 1138821)) (node (lf 125905692565637) (lf 1008913530995081268) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130533264412213352) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3227975) (lf 8560118009296671146032) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 6420241635954756255760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 1130533258238197772) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 7305739390291907379208) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 3539325) (lf 1153051260267364422) (lf 10035389090457605750792)) (node (lf 11879702701) (lf 8264952078723155656732) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 16845832248) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 91268994875406) (lf 16040927441) (lf 16040927441))) (node (node (lf 10134659209) (lf 1144003926019784732) (lf 10134659209) (lf 10134659209)) (node (lf 1515701) (lf 8264952087519248678956) (lf 1515701) (lf 1515701)) (node (lf 8191327264458147414166) (lf 936845489918836784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985305) (lf 114360350015526) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 3825524773) (lf 1144019869408149568) (lf 3825524773) (lf 3825524773)) (node (lf 614467) (lf 16845438984) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 5534662808028219293704) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293049483) (lf 3359063) (lf 8560262124484747264048) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 7379508356586416799760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906183) (lf 1130531059349127182) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 774708755769425936) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 15838961772) (lf 5839167571) (lf 5839167571)) (node (lf 1153052362330144944) (lf 8560081961807954444302) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269787) (lf 954849988058832926) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 9371954890327439704108) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 1044936279022436408) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 135251742343216) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 9002803832771928522790) (lf 1543577607)) (node (lf 7046897713) (lf 1008922875703066708) (lf 7046897713) (lf 7046897713)) (node (lf 954873085387358340) (lf 1044920334828765192) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990885) (lf 127552476479496) (lf 1990885) (lf 1990885))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 8560181064089500958776) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 9371900831738748370960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443753096) (lf 972862741596012564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 963849490866397200) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544182333624451366932) (lf 1044925283906158628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 6494001592850987663380) (lf 7852433461) (lf 7852433461))) (node (node (lf 990878240020267148) (lf 900814488306475052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532541) (lf 7896161322331974303790) (lf 532541) (lf 532541)) (node (lf 1558297153620230170) (lf 1130533261996294212) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 9408965512754617893054) (lf 17181474884) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 7969930279830390702118) (lf 11208417415)) (node (lf 11745452171) (lf 6641530507245635469328) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 1130493675819008012) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 7969741112153366380552) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 3285391) (lf 7969930296323065118788) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 7379472334386467536924) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415695) (lf 972862741730230294) (lf 14027415695) (lf 14027415695)) (node (lf 1958119) (lf 7674737324360576057356) (lf 1958119) (lf 1958119))) (node (node (lf 117110136283269) (lf 864776894858919964) (lf 117110136283269) (lf 117110136283269)) (node (lf 3422871575) (lf 8265096195010743402526) (lf 3422871575) (lf 3422871575)) (node (lf 48934106587159) (lf 1130522264866586662) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880279) (lf 7969930271034297679894) (lf 16577880279) (lf 16577880279))) (node (node (lf 1335331) (lf 954858784151683107) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 8265105214304626065460) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 140754334302278) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 129757942218856) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 7969786163542802956324) (lf 1138823)) (node (lf 1026919682161262724) (lf 900825489529700416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702576) (lf 9371954912317672259668) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114587295) (lf 140754334580840) (lf 17114587295) (lf 17114587295))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 1153022671488221232) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 7822194185559232315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 140747891376140) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 8707691939896383438856) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059469) (lf 3441023) (lf 1153040265822011472) (lf 114908697059469)) (node (lf 12953460909) (lf 7896071240443822080028) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 13288128539) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040730801) (lf 118756785979406) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563860617) (lf 774708756708950046) (lf 14563860617) (lf 14563860617)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1044931880975925296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 130853024677926) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8560262117887677497380) (lf 4630814725)) (node (lf 3288653833) (lf 954873085252239432) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 6789041405042750504968) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049477) (lf 3178841) (lf 8781695110963702595632) (lf 95118293049477)) (node (lf 26941189349415) (lf 9371756716550672252944) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 1098963530759962638) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908967) (lf 1153040260990173192) (lf 1908967) (lf 1908967))) (node (node (lf 5570224147) (lf 878297594512916496) (lf 5570224147) (lf 5570224147)) (node (lf 64324987412517) (lf 7379472335485979164702) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 16510050422) (lf 16309215443) (lf 16309215443)) (node (lf 1153051262549885104) (lf 1153040261392826382) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1302683) (lf 963877533244899358) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 7896017207143898185774) (lf 2056383) (lf 2056383)) (node (lf 15101272277) (lf 1130537659237564472) (lf 15101272277) (lf 15101272277)) (node (lf 25502318652) (lf 114361557975096) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 7674674288259443916838) (lf 2617368583)) (node (lf 10920940896786848202788) (lf 1144030866671910996) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 9731956875) (lf 3539297) (lf 8560262128882793775160) (lf 9731956875)) (node (lf 105015240155303) (lf 6346391615862070296604) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436432397) (lf 1130533258775068692) (lf 5436432397) (lf 5436432397)) (node (lf 892973) (lf 6493992581253686394892) (lf 892973) (lf 892973))) (node (node (lf 99516339626131) (lf 1144003925214478352) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 140748495478820) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 90170020102166) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 963864884028997667) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 9371909855430677545006) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 1107993270875504708) (lf 2056413) (lf 2056413)) (node (lf 17249067233) (lf 134153707094086) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1122313) (lf 3440961) (lf 8560262118987189125158) (lf 1122313)) (node (lf 26941055131685) (lf 7895909104260166680592) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 1130500272888872972) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 6789194527430081380360) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 3309941) (lf 8560262135479863541828) (lf 26939175854093)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 14966988943) (lf 1098963531296833558) (lf 14966988943) (lf 14966988943)) (node (lf 1958063) (lf 8707800028486463782924) (lf 1958063) (lf 1958063))) (node (node (lf 47830836371475) (lf 900827138327379996) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512784544570687526) (lf 9371954882630858309662) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365782) (lf 101166076067876) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 417827) (lf 1008913530592428078) (lf 417827) (lf 417827)) (node (lf 516127) (lf 7896107289032050409536) (lf 516127) (lf 516127)) (node (lf 1826911) (lf 1062963871671484496) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 135256305746036) (lf 548869)) (node (lf 1351717) (lf 900818886352986164) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9371900858127027437632) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1130533263338471512) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490004103) (lf 3178821) (lf 1153051258119880742) (lf 13490004103)) (node (lf 59926672416805) (lf 6641539514444890226704) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 1130512367516958732) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 8560081958509419560968) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175837705) (lf 3219847) (lf 7969930297422576746566) (lf 26939175837705)) (node (lf 35737416622097) (lf 7895990175650529263644) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 11007123492) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 8707908114877520871436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 963856087935901724) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 828759092217905179) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001705) (lf 129753378816036) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1335435) (lf 3277077) (lf 7305739405685070168100) (lf 1335435)) (node (lf 127005338427527) (lf 954868679756505152) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1130481580922486792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556818520) (lf 76974940848136) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 24740957921293) (lf 3490125) (lf 1153029268558086192) (lf 24740957921293)) (node (lf 130304007577741) (lf 7084333429808762830864) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485861384) (lf 747682759824424974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 117660831105059) (lf 114908697043081) (lf 114908697043081)) (node (lf 434227) (lf 8265042150715703230492) (lf 434227) (lf 434227)) (node (lf 1843409) (lf 16846028880) (lf 1843409) (lf 1843409)) (node (lf 17248919729) (lf 17181032462) (lf 17248919729) (lf 17248919729))) (node (node (lf 14564139145) (lf 810734798842003486) (lf 14564139145) (lf 14564139145)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 140749300785200) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760913527000) (lf 107763951239216) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 1153051257985663012) (lf 10000375941)) (node (lf 3825606693) (lf 1144024264971190307) (lf 3825606693) (lf 3825606693)) (node (lf 5704818693) (lf 882790748243132424) (lf 5704818693) (lf 5704818693)) (node (lf 827459) (lf 91268592222216) (lf 827459) (lf 827459))) (node (node (lf 774704907278172292) (lf 3391835) (lf 1153055656837546032) (lf 774704907278172292)) (node (lf 61026184060943) (lf 9371810759746200797200) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013001) (lf 1130493676355878932) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 900809545336029200) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 6641611579735509680158) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 747687708499165220) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 108861583835156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279038238836817932) (lf 783720904101576748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2056363) (lf 7896071250339426730030) (lf 2056363) (lf 2056363)) (node (lf 15101272265) (lf 936856485035114564) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563509310) (lf 17181376568) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9002839861568947552294) (lf 9597689991)) (node (lf 3020251147) (lf 1144031966183538774) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 140754333794312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283))) (node (node (lf 11745239183) (lf 3342691) (lf 1153049060304551992) (lf 11745239183)) (node (lf 105015105872015) (lf 7822131141761518780444) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315431437) (lf 10066550806) (lf 7315431437) (lf 7315431437)) (node (lf 69826438324271) (lf 7231871351402665394188) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295474325) (lf 774708756574732316) (lf 14295474325) (lf 14295474325)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 1130504672680280102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975260759) (lf 134150485868566) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86441664369572064459407374) (lf 1144008874291871788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 972886381565771846) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 135253889826896) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 6789149506826970382372) (lf 548883)) (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 7896161336625625464904) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1130538760896692312) (lf 17114603743) (lf 17114603743))) (node (node (lf 900799099506311300) (lf 3342661) (lf 7305739412282139934768) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 7895918111459421437968) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852101) (lf 1044920335097200652) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 9076590792574226530312) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035244958226898321416) (lf 3441021) (lf 8560262136579375169606) (lf 10035244958226898321416)) (node (lf 4362477585) (lf 7379508363183486566428) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065159822) (lf 11812429872) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248936173) (lf 6789077437138304417806) (lf 17248936173) (lf 17248936173))) (node (node (lf 118208171532435) (lf 1008895937198424092) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 7379508371979579588652) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1130511270421233712) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577798329) (lf 96768163708966) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 872488965) (lf 3391773) (lf 1153022670682914852) (lf 872488965)) (node (lf 126455045701766) (lf 1008911880586788928) (lf 126455045701766) (lf 126455045701766)) (node (lf 1597507) (lf 1130485978969063432) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 6789032397843495747592) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3020136461) (lf 3391829) (lf 7969930285327948841008) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 8264925050528321617936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 972862741193359374) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 734173610343907344) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 9371900838335818137628) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 15570108443) (lf 123709085524113) (lf 123709085524113)) (node (lf 15638077617) (lf 1153012773601722382) (lf 15638077617) (lf 15638077617))) (node (node (lf 972878684649324680) (lf 878307491057238046) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548467) (lf 9371900847131911159852) (lf 1548467) (lf 1548467)) (node (lf 14564384981) (lf 1130512370469748792) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760108089528) (lf 127555160834096) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 7674638259462424887334) (lf 13221666949)) (node (lf 7046897701) (lf 963886874261880899) (lf 7046897701) (lf 7046897701)) (node (lf 125907571875973) (lf 1130517864806744072) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25839664226315) (lf 3539291) (lf 7969876246530466807864) (lf 25839664226315)) (node (lf 91276186993368266130636814) (lf 9371846788543219826704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 882790749048438804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 91268860657676) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 954842291477438480) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 828752501791981604) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 864785690750451747) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 7896107279136445759534) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 1044942876092203076) (lf 778267) (lf 778267)) (node (lf 9445881521099734106302) (lf 127556503011396) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8560172046994641551398) (lf 10134610055)) (node (lf 11745468587) (lf 5829873768000938803216) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 1130484879725854732) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 6789149491433807593480) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3162479) (lf 7969885260326791331908) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1495254454881517580) (lf 1130494776001740822) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1958123) (lf 1153022669072302092) (lf 1958123) (lf 1958123))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825524759) (lf 8265042151815214858270) (lf 3825524759) (lf 3825524759)) (node (lf 9003002018649834291348) (lf 936839987327189019) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 6494001593950499291158) (lf 8523800663) (lf 8523800663))) (node (node (lf 999903581552459926) (lf 864786796906020910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 9371846808334429126708) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 134154915053656) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 9002758795676143108132) (lf 1204357)) (node (lf 810742502000967812) (lf 1144013269854871604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 9371954905720602493000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 1130537662458789992) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3260743) (lf 8707691961886615994416) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 6641602564839673528336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 1071941932861472780) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 8560262142076933308496) (lf 10035389090457605734408)) (node (lf 106114751783057) (lf 9371756723147742019612) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223433) (lf 13153894427) (lf 6510223433) (lf 6510223433)) (node (lf 16040927409) (lf 96766553096206) (lf 16040927409) (lf 16040927409))) (node (node (lf 12416376981) (lf 1144000075715338268) (lf 12416376981) (lf 12416376981)) (node (lf 1581241) (lf 9371756731943835041836) (lf 1581241) (lf 1581241)) (node (lf 9076798002144061571222) (lf 1130517867491098672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985273) (lf 118758396592166) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1153029267752779812) (lf 1409392645)) (node (lf 2617548809) (lf 1144019866924638272) (lf 2617548809) (lf 2617548809)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 78074452492296) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 86321394720901) (lf 3408215) (lf 8707836077074692112432) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 7822230214356251344912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130533258372415502) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248239752) (lf 774698305241579536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438002440724053245970) (lf 16846258284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1071986469257216176) (lf 1153018271159943182) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 237595) (lf 954870333990141982) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 1130531062167699512) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 17181311024) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 9076590809066900946982) (lf 2617319431)) (node (lf 7046832137) (lf 1008922871206674499) (lf 7046832137) (lf 7046832137)) (node (lf 1026930679425286276) (lf 1130531058946473992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 134149546344456) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879698046982) (lf 3473761) (lf 7969930289725995352120) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 8265105194513416765456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 1130522263658627092) (lf 1925323) (lf 1925323)) (node (lf 893035) (lf 127552744914956) (lf 893035) (lf 893035))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 7379508364282998194206) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623764) (lf 1062939682415673380) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724904574675183108148) (lf 7969822183543728963604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873428) (lf 900827139401121836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 114362497499206) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8560226090190170095654) (lf 13355901063)) (node (lf 15772016811) (lf 7084252365015470014480) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 747682759690207244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 3342703) (lf 8560226106682844512324) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 7822194192156302082076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988999) (lf 1130522263792844822) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 1153030365653811212) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 878307490923020316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7986372631) (lf 9371900839435329765406) (lf 7986372631) (lf 7986372631)) (node (lf 65426915254343) (lf 1044926383417786406) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 1153040261929697302) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 1008901980485435427) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9371909858729212428340) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1130522267685158992) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 134155988795496) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 8560081973902582349860) (lf 1204359)) (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 9371954913417183887446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1071986464089030764) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3375437) (lf 7305793455477668479024) (lf 1155085)) (node (lf 130303739125901) (lf 7895981161854204739600) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 698139315632504846) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1153022668803866632) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015049) (lf 3506559) (lf 1153049061915164752) (lf 97316511015049)) (node (lf 11879686289) (lf 8265006121918684200988) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791027728) (lf 13288824902) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248919785) (lf 127552879132686) (lf 17248919785) (lf 17248919785))) (node (node (lf 14564139159) (lf 774706001822973982) (lf 14564139159) (lf 14564139159)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 1130531061630828592) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 134151559610406) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1153040262869221412) (lf 9463472261)) (node (lf 7046832167) (lf 963880277192015939) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 792718755695558664) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 8559928836122088685576) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 6346382602072256233604) (lf 3211609) (lf 9003056039848619868208) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 7379562399781945344016) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 698140415546802196) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 810737552788455440) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 7822194193255813709854) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 16846340214) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1153052356020912142) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 1130538758749208632) (lf 14564368585) (lf 14564368585)) (node (lf 25502253116) (lf 118759604551736) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 7969822193439333613606) (lf 4764852231)) (node (lf 10920940896786848202760) (lf 1008923970718318627) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12027736550504451858498) (lf 1130537656016338952) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3195235) (lf 9002983986652628320312) (lf 87420906365063)) (node (lf 97318524477583) (lf 6420178592157042720796) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315480589) (lf 1098963531162615828) (lf 7315480589) (lf 7315480589)) (node (lf 15906726061) (lf 6789140486433576091660) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670547) (lf 1143993478645571600) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9371756724247253647390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 792724797103849499) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 96767089967126) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696838159) (lf 963864884029186092) (lf 34636696838159) (lf 34636696838159)) (node (lf 499757) (lf 9371954891426951331886) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 1130538759554515012) (lf 1810587) (lf 1810587)) (node (lf 17249067201) (lf 135253218738246) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4899086345) (lf 3473729) (lf 1153040263003439142) (lf 4899086345)) (node (lf 26941055131661) (lf 8264843985735028801552) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 828747552983023628) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 7231916385199915925512) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3162487) (lf 8707836088069808390212) (lf 44531361898509)) (node (lf 35737416622125) (lf 6641611578635998052380) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 1130537656955863062) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 1153035863212032012) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563207) (lf 954848888546943004) (lf 2080563207) (lf 2080563207)) (node (lf 11437512784544570687510) (lf 6641611587432091074604) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 103367511432038939215151174) (lf 1071947981182058534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001717) (lf 107763145932836) (lf 17249001717) (lf 17249001717))) (node (node (lf 1351843) (lf 1144009971319988270) (lf 1351843) (lf 1351843)) (node (lf 1040447) (lf 8265042170506912530496) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 1071971070926241872) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 17181868148) (lf 155655)) (node (lf 3557138469) (lf 900827139937992756) (lf 3557138469) (lf 3557138469)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 1130534362850115672) (lf 8523603999) (lf 8523603999))) (node (node (lf 9731907717) (lf 3195205) (lf 1153052357631524902) (lf 9731907717)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745223) (lf 936833944040112140) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 8707655911099364409352) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 3375485) (lf 8560226107782356140102) (lf 44531361882121)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159878) (lf 16845668388) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 1153049057351761932) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546503) (lf 963859940924637212) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 828759098861748272) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 134151425392676) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1597579) (lf 3293461) (lf 8560118002699601379364) (lf 1597579)) (node (lf 95668720124038) (lf 954870336271843392) (lf 95668720124038) (lf 95668720124038)) (node (lf 1153027620231151792) (lf 698139315229851656) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 193520556818512) (lf 6051162634893771505672) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1946296333) (lf 3178833) (lf 7969885249331675054128) (lf 1946296333)) (node (lf 130304812884133) (lf 7379481334988652527632) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 882790748645785614) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153029265873731592) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 734172510832263184) (lf 114910844559501) (lf 114910844559501)) (node (lf 417811) (lf 9371846795140289593372) (lf 417811) (lf 417811)) (node (lf 15101206673) (lf 14496235547) (lf 15101206673) (lf 15101206673)) (node (lf 15906513073) (lf 6789140487533087719438) (lf 15906513073) (lf 15906513073))) (node (node (lf 101165137297544) (lf 878300893987373086) (lf 101165137297544) (lf 101165137297544)) (node (lf 417819) (lf 9371846803936382615596) (lf 417819) (lf 417819)) (node (lf 1549291054346977364) (lf 140754334122032) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153056760913526968) (lf 108863462883376) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 1153055656032239652) (lf 11074117765)) (node (lf 3288637449) (lf 1144024264971190339) (lf 3288637449) (lf 3288637449)) (node (lf 97926681115941660810297348) (lf 1130511267736879112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 96766150443016) (lf 843843) (lf 843843))) (node (node (lf 774704907479523460) (lf 3440987) (lf 1153056756349190192) (lf 774704907479523460)) (node (lf 61026049810471) (lf 7822320286348798918672) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1130494775867523092) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 78074720927756) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004465171) (lf 900799095143686160) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 7084333437505344225310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 792723704772952100) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 114359142055956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279055281468424212) (lf 878297596391964716) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 1843417) (lf 1130517868833275972) (lf 1843417) (lf 1843417)) (node (lf 1720444884026638398) (lf 108864805060676) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 1153022670817132582) (lf 10134560903)) (node (lf 7181017131) (lf 1144037461594194016) (lf 7181017131) (lf 7181017131)) (node (lf 14430052551) (lf 698136016963354636) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3178857) (lf 1153051259327840312) (lf 96217938911371)) (node (lf 131404458746023) (lf 7895918118056491204636) (lf 131404458746023) (lf 131404458746023)) (node (lf 1495254455284219972) (lf 10403102742) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 69826438291503) (lf 1153012773467504652) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925125) (lf 878296495806578716) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 9371810767442782191646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 882796796832153638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 135249997512726) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014031999119) (lf 1144008871808360492) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 9371810779537410097204) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1130522267014070342) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 17181573200) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 8265096218100487585864) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 140754334449752) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3162439) (lf 7674674293757002055728) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 8264852992934283558928) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874309) (lf 1130531059214909452) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1153018270757289992) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429028706310520840) (lf 3473789) (lf 1153040265150922822) (lf 82209907429028706310520840)) (node (lf 106114751783085) (lf 7822230220953321111580) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065127054) (lf 16845766704) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040960177) (lf 8559964868217642598414) (lf 16040960177) (lf 16040960177))) (node (node (lf 118208171532423) (lf 1008892084880957468) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 7822230229749414133804) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 891809493645049904) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577667257) (lf 101166210285606) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008911876090257472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 9127026696) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 7674476113383164837896) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 86321394720907) (lf 3424597) (lf 8560226095687728234544) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 9371729694952907980816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 1130522263255973902) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1153030365385375752) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638247921714299016) (lf 711647910458277904) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 8265105201110486532124) (lf 16308920467) (lf 16308920467)) (node (lf 14027399313) (lf 15570526312) (lf 14027399313) (lf 14027399313)) (node (lf 17248690353) (lf 6789194530728616263694) (lf 17248690353) (lf 17248690353))) (node (node (lf 118759605059720) (lf 900806791725080606) (lf 118759605059720) (lf 118759605059720)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 14564384981) (lf 1130517868027969592) (lf 14564384981) (lf 14564384981)) (node (lf 1153055660596461752) (lf 130853695766576) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 7969786164642314584102) (lf 13221798021)) (node (lf 7046733833) (lf 963886881576763476) (lf 7046733833) (lf 7046733833)) (node (lf 125908377182341) (lf 972862740790706184) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226311) (lf 3318163) (lf 8560172056890246201400) (lf 25839664226311)) (node (lf 91277957943850287122169894) (lf 7896161305839299887120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 1130511268542185492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 96766418878476) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 954870333050617872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130504672546062372) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 135249863294996) (lf 7852679221) (lf 7852679221))) (node (node (lf 121508719730837) (lf 864785697394393132) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575917) (lf 8265042160611307880494) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 134153572876356) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 1153029267886997542) (lf 11208351879)) (node (lf 11611234443) (lf 6346382602065745772560) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 10403020812) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 7231871349203642138632) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3211631) (lf 8560181070686570725444) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 6641602571436743295004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1495254455284170764) (lf 882790749182656534) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16040943791) (lf 7969876222341210996748) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986421799) (lf 9371846796239801221150) (lf 7986421799) (lf 7986421799)) (node (lf 1761367) (lf 936839992360697894) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 6789194535126662774806) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 999903581552459918) (lf 878307492130979886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1130534361642156102) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 135254426697816) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1153012775078117412) (lf 1335429)) (node (lf 1026919682631049378) (lf 1144021519816441908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238779568176) (lf 8265105231896812109908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 1108013062084804712) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3293511) (lf 8781478938181588418608) (lf 11476787339)) (node (lf 97318390292645) (lf 7084324422609508073488) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 1098963530625744908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 7969822176946659196936) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 3383707) (lf 8707836094666878156880) (lf 79724190736521)) (node (lf 12953460911) (lf 7379562406379015110684) (lf 12953460911) (lf 12953460911)) (node (lf 5436416017) (lf 13154607172) (lf 5436416017) (lf 5436416017)) (node (lf 17248936145) (lf 101164599672846) (lf 17248936145) (lf 17248936145))) (node (node (lf 14563860629) (lf 1144021518205829148) (lf 14563860629) (lf 14563860629)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 972874286937866288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 127554489745446) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7969885242734605287460) (lf 2483200005)) (node (lf 7046750245) (lf 1144021520621748288) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 1130493675550572552) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 6051171642093026263048) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95117487743109) (lf 3424599) (lf 1153040263674527792) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 7896017190651223769104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 1071941932995690510) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 1153035862943596552) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 878296495001272336) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 15973179502) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362329948336) (lf 8560117990604973473806) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 253979) (lf 963857187447529502) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 7379508373079091216430) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 1130533261190987832) (lf 14564384969) (lf 14564384969)) (node (lf 7852630077) (lf 107764488110136) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 1153018272770555942) (lf 4764803079)) (node (lf 7046897673) (lf 1008922877850550356) (lf 7046897673) (lf 7046897673)) (node (lf 8412670170696942895236) (lf 1062934733338279944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 135249057988616) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3490145) (lf 8560226100085774745656) (lf 87420906365067)) (node (lf 97318524510375) (lf 9371909838938003128336) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 1044920335634071572) (lf 1663115) (lf 1663115)) (node (lf 7315742765) (lf 135249326424076) (lf 7315742765) (lf 7315742765))) (node (node (lf 12147925139) (lf 1008885487811190800) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 7822230222052832739358) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 1130533259848810532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662549) (lf 1153029266679037972) (lf 16443662549) (lf 16443662549))) (node (node (lf 990895282651873420) (lf 954857684640038947) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 1098986071620747332) (lf 1810643) (lf 1810643)) (node (lf 17249067233) (lf 118760544075846) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8707800042780114944038) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 7379400270195359711248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 1130494775330652172) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3482023) (lf 8707800059272789360708) (lf 1187857)) (node (lf 8781505959233624260750) (lf 7895981168451274506268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 1044920335768289302) (lf 16040730823) (lf 16040730823)) (node (lf 2089199) (lf 7969930265536739541004) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 900809546141335580) (lf 1237015) (lf 1237015)) (node (lf 7986274327) (lf 8265105202209998159902) (lf 7986274327) (lf 7986274327)) (node (lf 48934106488855) (lf 1130531060959739942) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 91270471270436) (lf 17114783959) (lf 17114783959))) (node (node (lf 319523) (lf 1008901984982138926) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 1044949473161969744) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 135255500439656) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 9002803831672416895012) (lf 1335431)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 698134917183275016) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 1130537662727225452) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 15944059559947) (lf 3391821) (lf 7674728336952530599984) (lf 15944059559947)) (node (lf 103915728511141) (lf 8264916043329066860560) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745161) (lf 1130485979371716622) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 7305793433487435923464) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059465) (lf 3539327) (lf 8707908156658962727000) (lf 114908697059465)) (node (lf 12953460881) (lf 9371810766343270563868) (lf 12953460881) (lf 12953460881)) (node (lf 15101206729) (lf 16845946950) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 129751902421006) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416360585) (lf 783713199668355102) (lf 12416360585) (lf 12416360585)) (node (lf 516147) (lf 9371810775139363586092) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 1062946279485440048) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248886969) (lf 135251071254566) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 3825524745) (lf 963880284506996808) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 9076437670186895654920) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 702640716170477700) (lf 3277145) (lf 9076843016143592292400) (lf 702640716170477700)) (node (lf 61026184060971) (lf 7822284257551779889168) (lf 61026184060971) (lf 61026184060971)) (node (lf 119310502109321) (lf 1130485979774369812) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908965) (lf 8781695088973470040072) (lf 1908965) (lf 1908965))) (node (node (lf 14161191059) (lf 878300893047848976) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 7895981169550786134046) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 2097307) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 90169885884436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 9371756733043346669614) (lf 1466523) (lf 1466523)) (node (lf 14564368585) (lf 140754334187576) (lf 14564368585) (lf 14564368585)) (node (lf 208914994790460) (lf 127555697705016) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 10920940896786848186376) (lf 1008923970718318659) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12027664485213765386246) (lf 1107970729612066824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3228003) (lf 1153040264211398712) (lf 9731956871)) (node (lf 131403519221927) (lf 6641539521041959993372) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315529797) (lf 1130537656821645332) (lf 7315529797) (lf 7315529797)) (node (lf 15906676909) (lf 1153011673955860492) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 1144021517400522768) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7379562407478526738462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 792724804284579878) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 107762206408726) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499741) (lf 7379562419573154644020) (lf 499741) (lf 499741)) (node (lf 1827027) (lf 140754334285892) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 17181491270) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 8707908129171172032550) (lf 9740205138888510980100)) (node (lf 59926672416811) (lf 9371648630159615164432) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 1130504670935449612) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 7305703361494888349704) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 3252619) (lf 1153040265016705092) (lf 26939175854089)) (node (lf 26941189365777) (lf 7084333436405832597532) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040681671) (lf 1107970730551590934) (lf 16040681671) (lf 16040681671)) (node (lf 140203773485231) (lf 8560262104693537964044) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 954852741669879836) (lf 5838725143) (lf 5838725143)) (node (lf 11437512781245633052694) (lf 7084333445201925619756) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896681) (lf 114360215797796) (lf 16577896681) (lf 16577896681))) (node (node (lf 1368227) (lf 1144021519413788718) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 9371846814931498893376) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 140751447654427) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 17181802604) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143e2ff91c68a17142c2f0850ea4fb19ec2a7875491e323fc47844bd8d06157425e4869922e21a41d4527b88121f742135279827249de2a5803902a549d62a685a8a4e70f9c1b2445f80fe203c43a88990862117a938c163018946360ff918c8adb16e40d545698ad2175c2b6526f91161d5222bc43708ad49b60698367112549ae2fb81d2a4d3179c2f08590a4b30ef41764887910e241403192589053240c41452678bce1642932c437009211521aac2b90dd10d3e1aa834f0791498e16e91bea4c3197432f8028a4bf1a74230525d8ee219aa92dc057249532e648288dd0c99222e65c888a91fb240c47e51f9a3f201fa92cc8912401495e2178033088d12f621b84bca4ab03940995253905a20e28fcd1f9110d49460198598a49f1a6c37444bd809a12f2926c6a90ff112f625e8456a49710c434f857508c54926207861b03d9491e44b92470d711fae3f58884a48f233c4755245a3d2239a2ccc42f0cf6152422345978b2e177c2cc52438b5e490629b8594a47f1cfc346866aa3df152c223455b8d1a156c8f7514f886e453a91ec69f0af6118a406c8cf1019204e01e811724250d9e47f881286c70d9c1d68362a47706dc2ff84030f8a44fc0f052398c22119c2c8518d80ee463291bc1890c2a165291ac1650bee159a919c5250c1618fa918c6170dee1f2a8ccc40d233148be1e983dd171548b600d80c0a45748ac9168f8304963efa916c24f04ae3dea915ce531c9209347215007a00e3e2c1a28f50a45307f40238214a44f0fd430091d28b8714ac2e192258fc21902911c0a923b21b6c1489221921e214e47b88528133143c283809901e90876348821ca43f03a4014521d81523bea117c40b045d486e2f18508a43305c41b05217812603d290ac6110be1484e04980c0a42307fc359822ea39f10148e746438baa176428346418c86175432048738752220c439520f86fa483648d88659202219222cc4370d1a11642fb85612259482e15782b704de02fa0f7c40b03dd075e0dc81d6a413024c05f5207840209bc0145205880a1082447c0df02651fae3f5888f08c1480e00f866aa4031a84230c43108c123e6218806308c523ce47988f8a3ff07fc357866aa3fb1abc034822aa3f701948ef51f9920a201a453d1e9114d47de4478903100947d66dd833f19bd47ce2a891f1921a22be48088aea3df10dc25f804308ad1d1633587b30e8a17c2484c3f3082d1ff648487fd23db234c31251eb87a2106222ec43108b947a6481888ea3cf479c8f48f9704623e0a8f4c249047a3dda8f3cf791f5a08dc7c651e580ee14228f0c7b323c1478e305863aa3c31d042f851df84da025c07a51dd831218540f840c78c36103c3e840c38186004c06351db8a3204428e9d1d30c4922fe1f988bea3b30f7436d87bca3af0f4c2fe91d58c4e474e20d91d191ae236443f41ed837607b28e7c26d061e0bca8e6c5a50c4116062c087ff1075071e0da86250a9a071a8e5c4d50f6a185c37e87d1076e1b42215c1fd00821a3c1ac821a885310ac1d584288fdf013422947ed801e1fbc3f651c98f621dc43e785df0e95471e31391c58f8e470e48a88d0a2eb0c3c8ba5183801200048c151c1881a1f4a413c68308a1202e8d7880a8ff307fc116455f8ff2209a2acc5590abe17c28dfc1ff0d5208aa8dec75f0f5522fe1e9841a8feb1fd445f85a88fa71ec43e9422783fe089a8ddc43708b146e621b81fd009e00a28dbc68908a146d634484589047241441148ed920623b265cc7f911f513d627884f50b1617c265bccb9196e17c28d9c691009e1152421c905108546c62b785a8813706fc04d42d785b60b5c1e451838b52460c22351af91e622fa8d0c4f909ee0bca401c8410c4e200c46d4837a34220da8d6c6e305e546ae4688626a3531acc11651a783fe08ba8d2c0f305e5468e1f581d4a343245c468415d82de0574014519f82b205a4014519d84da0bca0eac5f703a9466e7d48f1509f23e9a0f7c619037603cc0f751998f62185c38487d0a32f07fc35a822ea32b0f9421351878372461a8c9c15323232224412c8f31049463e4828886a31b1ad411648b3922e22ca8c5c82d11a5213e485884ea313451446948b99166245c48348b791b222e23ffc7ff116d461e1f281d6a30b16a48c1c887120a22f23e6c7b10f994606443890511d145fe42f8901121945f613682eea2f744cc4885179813a1b4c8b75177922a241a8bac3e3084144ee1c7913aa2e70ef417b51718402080c1e4516f84da0aca8b6c3af05dd45ae11b8f88a2a70fc48a95169a2b210628b3c879105b242c416481da2b2105a400c8011039459607681eea2c710ec21e85f0a2c314cc2c0515f828a1d342b3515d84da0f9c1e4515b836a071a8acd14510f1455e1f4915582c644b28a9c32506f945460b581b0a29f1a3422b514d923e105c440c8031101216e47b885a90af245c42b514b827a00a28a4c1bb03dd451e29b8566a28b242c484514390ee450648b8836a27f247441fc8d9107d245648b8914a27b0274159513b87c2108289cc3e7055d44de48a891710ed44d61f983d1036a0bf420d80a510fe0724899c801106544c60da80a5039244be0888819905a242c40c41d5837205940ea512d83720752895c1b507a2071a894c1b70c020fd40f0441d87e21072893c6d1078617c2892c4d50a0d) (ReplayFast.packedGroup 6 0x8843e2920d06f54dde2948134a6eb11bc33553738e9a0d829b8c22106f54dbe18d936d8fc64dae1ca84288a4f149c32051e38b66478a9b4c16b06c14d9e037802890cf216c43353618bea4d829b2c911114a18829b1c39108514d863f39232a6bf4884146535d8802100c5a4535b88061f148bfd13f03c50d2e8bf834aa6b30ef4157535790de24729aac8af0aa14d4e30485b10c794d462028426a69f1db43e2534d8fca4d129a5c32510d14d2619d8292a6834d04274534787aa02b40a681c2a68b16ec2f9863ca6871aa41145341914620c245bc8b712394cfe43a8910a67b243c45184eaa67702e40eb523d809a48f299cc04b04293c2636d8f08a66f1a1410b5335842e08543278011234d476e05480d105fe078c8ed9333903620f28c2c54b0072461422353318d0a4cbe0208218a57712d495d532d8d0623928a5c06d229519ee2a7867a85d301bc174532b90d221341485329805e125497c5327808e0862992c68f042d107e20f83c8a6331a4498c531780964c5a3a1c74306614c8e025868f06b6086a990c8b50af94c7e0248452a63b1a4402791ba8d9f1b3c13b531b86b2086a98cc04f08ad453e026914ea6171a0c98552858a024a1298bc685262b0d5c10d531392261efa900d20110094c4698687f90c9e086c987c34d05ae089a986c29f06a60852985c4ab08a94c26028925f23ee01fa983c68f04354c162e4808ca60717542ca530187ce45ba97fc18502854bf6034924ca5f71a1410c52158a6e485297cc54b088d019e033808c88c715dc2408462a5ef1a4410d52f5808612ec04652f38d220862978c2a10431225694585770feb1fd444a52ef80820852976c04301194bae01c842f0272003c93c52e98c221642973c06b096a0232972c04309820232971c385035540be431837c85d30ba481752e18a7e1d1c0a1528b80c24a2a425c85310954b7e312886d11a549b602e925f058a49b296ec2750cd54b6e2ef85e70a194b6616286e88ac315848dd52d788b6142a8c0d1810d714b562038426a5a719bc35c52d18cda1ae2810d0210f12408a900d1e924014b3e0af81428cf719ec22352bda57a034a95fc043257d4b361a18f7aa5970f9489652c9880e07a2963c095017d4b1601e808ca58701a404652c183fe00a295fc68308a9449e8939027201a08f480c52bd86ce1fc23f5c6990fd547f616f91fca29f15848a752bb80d623da95cc61903d54a6e78880fd1d95229e26b850c8a3b229c28e527f9f0612647c0523f8f5e1cfc3d6523d8d121152911c5df0bce14228f7c5090876459626b8028a2a702bc01451318bea074a893d127203a08e480851278482094c805503785be40be35791a6922f245c81b84792061245e2468481205d242e3f18428920718642079148801f209400749018c32452247fc6b508e923de353847491cb10dc93f48e387b644c2470c1bb2535237e1ee922291b31ed489348d7886e48fa467c4312479077e0db81de83c706dc0f1420d83ea08320e4c1b50391070e0da81c2838b06d40e248cd870e454a0f2c1b703c907860db81e088c710c423148cb88164592232c43108c9220e24991ee9083220c4204835910620d240fc883103d21be46c886e914b236446b487591b222923f9c8750fe51fee43a87fa902b21d440a480f90ea203a3fbc8cf0fed230646788c0912f233c44b48a391ee228a44dc8f71135211e47b8846903723dc40d485f9202217a436c90b10d921264858848913f242c44f4871922e21c2430c91710c109ae47f826a8fd3240c3f4464d91ca1932464c8e30c99231e470864c918b237c32645d3919a174a461c8c70ba522a646485d290e3230c2e9486f9196174a436c8c50ba514d64548534875321c41d4486b90da0ea2425c86f0751212643583a884d7212413547f3909609aa007c7f3001d1fc63f8800e8fd31fa400747f78fee003a3fdc7fb001d49ae0dc926aa4bf017492f525b8912496a117c1ff045d08760fe821ca3fb07fc8fe52318f6248c2900c063240147760dd91dc8fdf10dc3f75175880a45d28dbc437236d46d621b91b4904f10dc41352b780e61fe20a1c1bd02851d2e3d9874a84ef080413b47cb8f621f2a3e7c7b10f9d1f463d887d0845307fc11441d1837207420e9c1b903a507660dc81d8843707f410d421783fa085a10cc1fd0431114e21b84528da31ed43684475887211d2198c2030661150621e8540842b07f410a41eb837607aa0f8c1bb03e107a60dd81e8a56b0f7c3dd4455886e1152228c43708a14ace03991a8a50f185c94352838d624a0a958c0732499498e0379262818f1ec4063519780ee465a8d9c437236508ae014865d04554abe0c18028a55b1adc3d542b780d207fc16e822a85630ac41d782b6a557176428652a98df61cd28f7c03923dd4a9e02184c8a54b17542ec8508906720cc1d488d910e14a8e034822d83fe1abc11652a180d246a294fc6cd2249470630991c0a53b23ac35c529b83fe08bc0f452998bce166a94bc6110b294a560ff86b3045146a60ff91a8915b242c45651ef885e19c48f75293a2ce1052945c4312515111e2178446a52301cc908528f8d321182946c0eb00514a2e2bb8462a51302542f852878e124702942c5030be14a0e21c80750b1e11d2940c69b120b1b1446ec6e90c9a23bc48288dca4ff013422a51c787ee)) (q (ReplayFast.packedGroup 6 0x271c0208cb700860ec41e182b30772315c17781b90bca17ac6528c83190209241228dcd1b524a8495881a51bb633bc6e485950af22bdc0538a9c994b0f0c4e38041196e00fc1d882b3194a13946384ca5876217741df85eb049209142728c8d18d631f43cc81a5192e159c1b28c958a9e0d145c74c839906013c0218c34990731140208d5098af315c6418c95186a51c412a91a70d52354a64acc8318ae51c41238249234e1aa46294c918c020e6a641cc6f138e315c0218c83190f13946a84c838086092411884e51b9a46fc6b34c57837e06f48dc89c70082315c60f823b18ea469c35482551919315e2728c450476359c8d386a904aa37324e3c3b107860acca3a8e1107620f0c15981bd077206fc6c989c705e60bbc0ff8029086e315c6438c91190632343948c9a992310dc633c4e51a2d315e65b81b912ce10dc6488d551ba2029c27089371bf6047c1238c56938f32dc0de81bf138e319c64a8e1d058635e4115c1ff045532564e385ef037a17940df84e3194a32546fe8507058610e49608d6e994b17bc0de85e5037e32940ff80291afb10e42884c95837e06ec29480f498cf271c0de81bf0376324464a82c3058a31d463381ff01ea00a421b8529190d32de65b946d192132de14182871aa9329665282c5058235f2652c5ef0bca17742f58ca5058632da6c9cd9f1b2631e2708ce111b3e31e4a358d939a8e06f40df84e309ca364c6c58437005207fc32b8d5f08aa12ec11a8c3ca8d70ec41e182b328e938461d883c3056651ac708947928ea51bc3899476a8eb06f40df9474a8f331d4118823d18e24bec6465477837a06fc64384e3237235bc1188f7ea8eb08640fe8655005137161fa8418990f321c27184df1901321e64384e51b8951c6a388231048e30e2a38cd45047630d2a37d46f049208f46a2546f9aa608c46ba546b87620f0c1598e11037a06fc6bc946f005207f4a35546f87620f0c1598e111af251a4a35c2311aa938460de81bf03fe00a432a946b1922384410c8d549c2310dc6e884e11bf609243898e10a8d751aca37947128e709246465471886e51bc64084df0e26321aa37c43709ca138c6e282490e263732a35c655086e51bc27282191aa1320e1d883c30566324435b8c790e6a320ca35546f843231c2a35cc79047a31d24e3c1bd037e271c4e28028990706f40df81ff005210dc640946b190651b61428c70a8d707fc0de81bf04aa307c020802928d3195410c4c838872320c23e852113a91fd62ba87f52495519e1ac8216a8cb02b40e45463955216945535461887a10e42c9545f8d121a1c2b1545da2d21ef2a2dc3f106f2106443dc86510f5063e0c6818f005151662ff81b510d9515e2fe85ff1811515630a818903d5514e30a818903d95146a20918b0c49513ea20944da316189a40fc6290222207c46d544b8bce17842ca439b83c60a5641b8624851f0a541cd828ea89316bca0b5447922a450420193f303c61b8c0648510a533184494c85108b5714dc30884670b5648e42c994458ec6510e0bb923aa8830f6c05281c8a87f17fc3008b66a87b43d4759847f220d50ee248848f1d8950e687c8ea7093a4402a1bc6e10e6950d604e80c9026150ce2dc81b0a863058c1b1542f8baa17649e0541b879e0bf4a0d50139cca40fc1219012a85b1844238851085eb1ddc30987ce85e30bd41db82f0a85718440c285b90b2950a60b2926aa7db0fa49f6542781ca1bec18c82f2a84b1f543bb9230a8471ddc943542180e211d2a0fd36523b1507617d941b84c60a42a0cc7db28271be4a09541782ca1592a0ac8810ba5504e20687d0a82317d48ab540f92361f12a06d1370f89502e2e3939490bb218442e53db8fce4f6aa04c8570599501e1ae875d264d501604e81d0a807098c17f88dea80314f40a153ff807e02329fec5c70c794fee1ca93d483cb181c201876d03c94fe61f093e2a7ef01bc11353f5a31a142a9dfd3bf12194fce20186070f8d4fc642f8348a7df135c04d53ed82c607429f5c68b04314fa60a29372862b101418a53e787b64d1c3a9883512264f420f2c17f0f9244fc0f251ad819246b29f2c869109a0a329f1c39108494f860398226a7bf1a2c10b53dd84420b329edc5250b8e19029ecc7d923314f5e2ce81b0a7ab0f9421253d3880a0c5c2134315862a44ea9e8c6db0f7d4f3e30687d70c794f362fa93b290a3217c42853cb8a5204ca13dc3a504f60d229e4c32506971d4c1a553c7882e4f1643c93c3a28a47629e0c5290df6039428653bf915e15529d0c4d727414ef63fb88c8a7771b7c36e866aa7731d3495a53b787ee1f129dac38d12114ece3f09232a763171c9d7c7e10a4a19029d6c7e326c54eae1ec87530f7549ee18d927aa7030fac05c81d102aa058499d85d9010200a49039381023a026a9d4c6f70e6d4e8e05b93a2a74f09b418880e5274b1c2420682f2a74702c401453a181b6026a9cfc86f12214e7640e87baa737105c9ccd1590f794e5e99f84e6a41b48343e253958fc2149a9c9c16b0acd0d2e1ec834b0f754e46432883aa71f1a3422a538d8d5e08a29c5c6f9081a0bbc03782f28c77149431d538387d64e0a9c4c53902854e1e11a9050a70b20d445853838bea4cea9c0c0b903a20acc15681610d16086a9bfc3df0da61ef29bec16306c14d461f1830f26a14dee29b8592a6f3) (q (ReplayFast.packedGroup 6 0x1fa152c5e50bd616540158c83189e309c60f8c2b1846317c21792790a9604e404780590af2208452587e8806300c46b141bf994201bc661403180be344463782a5002201bc651803101ee03e40df8c8c8063312c02f8d11193633ac6378e01054a01dc6f485770912354c018805308bd0a96625805f1a22326c6758c6f1aa600c470080530bca17ac8d48e170b2a0a94633880500fe11dc24488ff1bd1319e8f4925b231a37a2152c05f1a2231bc0dc80f718ce328c07c8c8d054a030a64dc1bd0bca17ac0dd80732566326a661c12118cd31be1278d049873017c61c8c6f19863532637cc4119ce314a61cc05f28f61c9c61c8011206e3512625c05f07620efc3938c4b18de1a2ca3d82a30096085c1b08797187232846b74c399a1a314c61c8241188135be2f7872718de51ec00885e528e531be625805f18de3104673872118a531be6258c6f0e423532637c05f0e42330a625c72700be31bc3d18c4a98df51ec0238c6e989717bc2f28d11194251cc2f285ef23ca34420dfc1b9037e312a6a2c5e50bde32842864d119a8a3444629488b911649f2651ccb1049e328a675ccf7049e33aa6b1c05f186134366868d629a9b36cc1278d4c9987095c6614d459a8a35d411a8d529a8b090c1278d449ac736cc1218d629a2330e411b8c349a1b095c11f8d7499cf093412b8c349987314c1258d5298cf06fc0dd82dd01e9312e15280bc8ad71a2c154821880bf312c390856b1a1201a402f8d0d045a35bc6c9456b80be344411c82330ad5312e02f8d111a5e0934129856b9a0a51fc686405f8bca17ac0cf81a50332520402f81ff235246e42ca924d189623fc2b58ce71a3a34a46618d171a7601846fd4c4b8112319c3fc405f833206942f285eb00be49b462592ba80bf49b4a40948300be045c08e822c80bf1e340cc81a5033e4b946738d091a3a34a46618d171a76017c23d8dfaa90717bc2f2926d0e3e1422a40c06500d201aca40926da4da51f4a3f8d04a90317942f794809adf0aa46b754819ace1442a3fc04128f551f668482371a5d51ee15193eaa6371a3c98d54798f460d82a3bc7150a2151d623f8460a58b04949625473a06e1432a38c5bd09a1328616e806f206e32826fbd31b043637961ab85669b2f181c0f14ca18bde17948cb850698df31bc3928d3e98df31bc6fb8ca09b170f7c3de4d839b4a08ec6c14d37a2861062650c22d00e217bc2f28507045a01bc0328c310e3e37f2643cd9b0916363a637cdf71bca1c9c38f8c6f045a00446508c31190e34ba650cc4500d606942b54c87892e127c12a8d8b190e365a637c3c307720bcc6868ca118de34dc697823d196e34248cb8d1ca8df125c24f8dc8a8db21e420a546b90a621f26f2cdf71bc949b66868d2f047a34226fecdfd1abe09546ba4dfd8476090c6cd4df78e1a34fa6f2c5ef0bca14326e0c2511ac5359e00f80210d46359a007c00f02a535563bb859098e308b46868c6f01f604146508065186115ae638856b08fa124c6f24c719b8237342438dc88ad715ac6f44c458d12010c25d8454845b31146388041045a35546864c71845a343411e8c670ff234222b5c47b1c0108b66978dfd0ad608b46384d55849234126a8c03f02e931c69368c450ad607fc68681bd037e31c46fb8d55087200a402082491efd31c6622856b03fe17bc0de85e5037e31c4020946a98e33434622856b24da07fc8dc8c7109c237341248d50a8d700a4960c4390a0d31c6a398c70a4db49342b54d939a0a0914688456b9a1a15ac6c9946f0e3a34fa8dcc1bd037e10dc02180289c2329dc0568a988ccb19943704d939a4631bc0df81bd2372138468b4d6f808251d2622c56b1a1a364c7088c451ade1c2c6aa4d6f991a314c6fb81bd037e13846e691b918f931168c68c4498eb1b0c47b4c4b8f1a1652622cc751c22312c60f8d0d037a06fca3891b909c231126b3c67f077e17ac366866b0f321e343a54c759c2234340de81bf047651c463a8d6f237213846b3526183fa00a270ec2511b6538466c98d2f1bfb1c7c2b54dfb8a961fd26e8c5ef0bca1442669c67b24a2334a6d4c24704a235326cfc9550b3e253a6c9cd0d04aa30c26bcc6610dc135562f785e50a0d32de04780fb24d932962918134993706448c68590992b015c02a8d8f231a357a643c689096e1152633c1bd037e498232cc6590dc1271e25588f68ad715ac68648d9814e2bca2b5cd3307620f0c15989c711b230c42b5804318cd15ae60f8043008200fc65b8c71049232342b58791193515ae6358c7119020ec42ee83bf0bd6325c1b2856b1929236663789c711b209542728dcd009e31f61238d5291b3236403d9471037a06fc8dc823b09ca359a46cc8d90d461fe262bc75906c123664e3801700320ec41e182b30bde17941dc85dd0bd6236462b82ef194a091c12a8251190e0efc2f58c71191a31f434286a9235235e2643c5dd0bde271c2f285eb11b20f0c1dc8c5705de3294123825504a2355400b801907620acc64384e51b99321e64384e51b51321e35483bf0bd646a464386851af319aca33874a9aab005c00c83bf0bd6013c6a98d791a9932961e183b918ae0bbc2ee85e50bde17ac46c89c7002e00641df8ca51aaa10fc6418249048a314c6208d798d521a0c8d4866b0f321d2a6aacca5183e13946224ca587860ee462b82f301ca) (ReplayFast.packedGroup 6 0x220420c4dc18b7e505a6d9c0d117e636a630281e29b4b0fd40f14d9b870a2f941e986c30faa358c6cd84190da64e626cdcbe5070a358c918877717e6357c20a8877228220446b78b5a9b2720445ad4d6387e60fd45de8c5316b5357e17c83050e661be45de4a6797ee302c1e98d630726302c1868a67176634361e991d911be244c1d08d0c94cf302c6af86c3061a0f4c1f8841b10ee21e443085c90f561d8c1c58a669b1f214ca0d4d8782ee06aa6c1c30d083935d602392f09adf05fc30281e09acf05ac2b44d638da61ef448988811a9b0c346204a6b80ea00a2533ca6b14ce0f9c6a68323076a0ef4196837b043e08845ee8cf306261bbc1774d5f861a0f4c6a389131102356e1f8841a9aa70ef415a4d4d88c6321c5994d478e9a1eea6a2c0a9052134ce43a885499ff33fc39846ed8dda1bcc3354d2f8e9a1efa688c9131a1b22041c5841499ff1aac376866a99f70fa48964cf78c221432679c3e70626084413682ae8deb119c2cb46ef8dde1bd43354cef861a1052675c3ff23b530e663193809847182c61c4153880a308a01bc03702a5118624f846099cf0f4ca2e427b87aa09ea670c68d08a131ae2fb8c6a930b17f44c24cdd8d2e4b4266bc05728e9334e29e942a999b14dca244cc38c0e4d6a231c3e926f901860308462997b00e497c4535886a14d23f9c1f90fe509ae0fc826a99770f6ca324c898c0e3222640c3fd1901224e2e08892900b185c40243bf80d60efa658c49524a119ee01c867a995b0f749e84ca787d64cea467c061119d1a7634e82c50d8a1ba2465c1bb1195328e1f281d498e3186463843678d1a0d9a650c04f25e5327626092be91ff01dc47f421d809e087264cc4032282245464c4c9b880e514a64cc607191207843b181770b29325e20c916728c9325689681d701260572646c16f03b1322e30389071226450448a888103c64fcc16288be9913100c3e24c8787be20b48a2915b27d24ad2641c3df22b53206301934e98fb181c8a0891518f307841b887c498e3102c07981f098df17fc3124c6b82e21d7c2b34c678656202a631c0b927d9317e2fe862498a71be4627c7d5018d312e6458c890be116062c081e098830e2c20e4c3d83c64ccc0894c398a4a30d628685d90c7130ae1f481d4801f023c01a800e984f038c0964c23862e45b42114c1f8c32292e071914893b718944dbd1c30f8926162cf91609133186c20787ce912717542ef888b8ebe4e4a408c6f7018d202e17782f301264d9a404c3e726b20d7a402c7030eea1f2a2b5c4090ad62ff44029233081215ac3ed8bfc900b10242b58bfd0c1a10345e0840f16be2af406883ef0bae17d458b80a707be0724415914103c6077c302817717f616cc3bb85948fd31ddc3d446cd8eee1f2a2f7c06f242115ae2048abd0a321874204840f157a2ff45af860107de10345e080d103c620e4416914111a217bc1d58649162e15ac0eb462387be07222f7c6230bde2fe42fb8b170c930f7c2f2c0a7039115ae2048b5f07de10345e08abd01a22ff430081e3107a206c2f2856a8bdf167ca128bfa8bcb102428c8abc8ad702742048abd081a2f0418181108ac3103437c87cc896b1d64335439f8eea49721c0c40f0c36031c3e786f124b90dfe1c0839f06fd054e2a6834502a51186338918124a10efe25892c486cf01342b042a5896a4afa0dfc06d0321017e68b8d2908f63472018c021240500b68c487bc805734cc01580311ac637f402f81b3045a01dc0188d6300be06cc1168dfd00de00b202fc05f1b36093c6a3405f84aa31f2016cd630bde179428886cd00620efc2f58dfd0d5e017c95b81bf04aa091c6f48cb119ee354c218805701fe1a2c0d9822d191a0084008802d011e47fc10d835706b2335c3a58139252a0ae4069881106ce1fb444988090c9251d403f8dcd03bb11dc8d941bf8062321c6c78d9b192a093c34c8d4708c206cc44c8c7118f2203c016807e80bf017c12b82551b0d017e70e8d9a80631c2c01881b3045a017c61881dd037e01bc03b8dd083bb1e340ee805f18621aa40df879f1b05077601881b3045a017c61881dd0f3e359c6c183c3077201bc179822883bb19fc01881b3045a004410d802100be30c40fe83c307720efc2f581bf00de08a417986cd0cd61d643a541bf837e37046af41bf847608fc6c341b3808e15aa018c05f036630f461a805f048a00c462041b38366351c6d4879f1ab506ce12582471b0e1e7c6d2402b9a661c8401540318f3e318a015cd331896017c0de81bb00620814345947b0546012c008802b042e0ccc0d981bf1906314c6278c270ce2124c97c854b111220948d79279185646c40c841bf9a5e090c68441b39a6600c434582a3042e0ccc61c9467189651ec027804b0ad200ac0088047040a0be402f85e50bd6326c0df91a90b2a0a943f481b3196232b464e8cbb194e51bc0ee92508fd333dc6778cbd19e633fc67d86712652152c39e926e836701440d98e011b923224704946f01f247e466941b3836615e470b8ddb19c219c499481dda32249e20d9c1b3037206ec3f481f903f6276c4c289b707b607749f247e9900a33843f48c98900b01442b481bb100a335c66e8ccd18d651bc9288549085e023c4468b7102f21fea402c7e9191a325c640946f24a21cf444547e980a203e404792eb1b9a375ca3792751016)))) (q (q (ReplayFast.packedGroup 6 0xdce1e994b70835077e1f382110eba0d7a033c06724ba4f941f8806724ba0f4c20d8879228a527407b83731c0252ac1f8925d07a6106c43b914103be365ca5441df87a6106c43b91411766077c5bd4e0187d24fb48aa85d50f761d342319431076a524a6c2c6071c01299e371873486e7019c1f8925d07a6106c8f2887884b72ecca208b3280cf0fc4a4e83d306e6019c5ee8b4f26e6096c480c90712261fce63e8dc884b7181c12d81e3019606dc13c83d30f7a1eec36a874d061a118c20d832310ee21a448a87f327e6322447a924e84b70f4c8a0887725f1019e1b983f1293a0f4c18288bf10ee21e443e891510c245144238067120203445bd8c81071608845bb87bb0e9a118ca188323040a4dc412d85b90ec64ab2480c3d3060a22fc43c914500ce0f9c43e8847293a0ccc3de87bb0e9a118ca188323077a081448082050e9a1b4c18288bf10fa211c40d8877122a0fc41e994750ec627eca0491b30b721ea43d5872b0e221aec1598229013a3614088810d047e137c82549fb8d864ca2480ca672965019e18288bf10f220b41b983f1293a0f4c03385e52961019e18288bf10f220b443b914107a6019c0a2915b1666365c5744067860a22fc43c914507a621dc3dd874d258221f442383632866081448a830501ee2404a0485b900cd240636185c90f561d8ca3a437387ce0dcc064890113ee27ec9b993ed22aa02cc05d85d5297307ac957c187255d4dce1f883d3297124061b980c907ce0f4c18288bf10f24514480816322aa17548a487bb076a4dca480c305117e21e44168877122a0dcc064949d07a624040a2915b16663204a2a8b2e92030c1445f8879228a0dcc06483e707a6351c1b083b5120150ce18288bf10fa211c43c91450666299c59994b3256a08143a6836286e70fc4a4e837302c64fb404e94bb17ba0c341e9841b10ee21f448a881b190204345ec807b286552ee9f683d3060a22fc43c91450f761d34a1882a126650dce1f883d306e652e658392f9296f21e441685e486e70fc4a4e83d3060a22fc43b8879122a20b48a28373028a456c5998c811a8e2cbc0c485b928ea0e2c11087630f521eac2cb872b232e41221b9c305117e21f44238879228a21dc48a83e7293a0f4c07b83731a8e4b041b08363076a0814a5994b728130c146408221281152de8ee81890b7206b4a5ac06501195026609838b281152ce1828c1507160884a04c07d04b10dce18288bf10f2451443b83f107a61b0c2e48d470f561d8c182947483bf06dc0ef826306e65022a58cae901a22c1aa57d46722b5527637b949ca95b08443ae8362a9570344a54cd0d1681529ea208bae86e70dcc43454a59682510457454a3970e5104583538983064e2290fc0ef243d5276a4e87d5246152761868c4f07e20f4c3ba8777045252745a78bd929430e2c0bf8605082a527e8a181e0a93b0e2ca41547590c2215c110838b28e9526e30b87d080cf06c403381aaa93316bc29b9234a92f0e94163837aa92b0ffc0f15493a292011c90948df84c6237a946c0f1251952460de832b22b9523e1ef948122b5523616683a507051b06360948b8eba1eaa9bec0ed26f94b06107816706c51b7636e92c114cd5226102835ca90f03441ff8da88dbb1b745168a3114ce148437b86c30faa48c440287310ee24eeaa42cf1727ee3e3aa41c2211f1d52068bd92b49a5f214c41846dd87161b741868a670dee14841f883d3082a21e48a286c30faa172439887af0da634baa3ad371074a0b32a39c20f2411361684b8d8520920b1c434546f856a1c94156540987e622fc131940910ed056e0ad816d0051519e8b3841aa8bb450c20d521987d24862a24d14303c550ae1f983f5169d505e0c781eca7d316d437a53e59a1a2e1a9e8c073234d4e4e1868fb4a2e30ef41d783c322e14e061de83af06bd4df60738028a6cf055c0144d7d887635f29add27d077a0ebc99d534f865a1d2a99dc35f06c2012c10c533387163e8a8e4c32d0eb24722994c5c90f554be6186841aa5e7103430d826d01e631c495982f6a3831ddc8e052f189aa1b42975c32b00511e9e3ae87a6a5bb1b0c39846dd87261b72960cdd10dee14841909160a57f179c283527d85de480c17952799daa08dc76652759fc63dfc11b8f92a4df0124269526d82c60d928b8d17125ba0f2292ec30506162e1a928c04725f5480e03787f8a3ff075c8968045242547e68b3841ca3cb451441691d90bca2be28edc30b1a19470e76693ed014e2c728dccbc706063c548d8cbc727ee464611083031f193c761108f129e233c4478e824f046e38d46cd8f12a2db148437b91618d861f5439c50378faa204270ec1071d9d385e19683c89c1310dc21c84c89c0303440f14d539aa60d926fec43b258137ee3ea8fb49bd3239c8f4925e9bb7450c20a4dd7809246ea6d9ce471f1a366e034822684ef025c13b461b8c36103c3e94d938e0a19aa36eca671b361b726b1c305117d357e2908734992b17dc64a46dd97ca0f4c6af8dd1177a0c141f986dd1726098c6b1884d1a891b763ea86c3141e284c36e86df073e17243d64d5f97ca0f4c6af4d458db635126b1c7d5228248c440887771b662d6a6afcbe51ac61b0c3ea8d5f1ba22ef42e487ad0ec61ddc5f982210716105443b886106fe05fc6c94dd18faa46626cdcd9b14cd37361f891689b93) (ReplayFast.packedGroup 6 0x103460583ef076a0f9c07b8e3b01920bac6cb8839105a537c1ae820f1dca019404686c30c922c749f682a91abd38ee37d82f09c67094412a823b20bd1b7611c8e6e83cf0e4ca78870903ce10245e3840f16ca03443e083330dba4a549fb82271b36550471f8e3b00e60dc471946dda9e21c240f38409178e088419987c12a82103c5b280d101ee1b74722951b1e25079e0f394fd0e1210449fb822700e64ae20f3c39329fa53c4a9b9521178e08847c7950f29e21c241da83e723860d740f382a127da2c728e1ca2d146200fc0ab819319ff487c95c41e7a9e21c2411083b503be0edc1f380f706ba0d8410782a1054633fc78981e72385550e98281aa99ff032467f5537a9fa104438454df828a058c6418b1c9dcb0d840d885c90f2e2ff4a8894de99ff1d7c3ac83e7056a083c67f85c91dc933fe5168a312a6e3b942908cff0e3245d4a9fc4690a1533fe67f87ac9dcb300c5fe8457014e110477255378e2a1aec8ba5521a9e25484a7ec3910636242a956c53b0ee61d649a75175a77644fe978866a9e1b09ac3f8480b84423e82384c3932a863c3413687092a6e3c3437d87091e1a550ca789175231a302ca9f826d24fa1acc3548b650806181c13682f30192078c41f891d107245145168a31255a320458e8c0704da548c2dc81850f561d343dc86d3260202ec4054709a9e245d4786954322fa53f45b28709227e302aa7ecf0d2a8609b4a7e53298806181c99493f2aa8b3e841b78fc4aa870c4c786554181ee01f436e8bfcaa7f07bc786553da56e480c0f455378e124a1c359927caa4716e42cb54f588fa3aa28bac39122e944fe201913ea55b0f7c9565175a2ea3c36a788f0d2a460e44a9e94f52a6d54f65e38b6501a246e2a9bd4f12a6e2f1c7869190aa770a6c1e4553983da01b48a455378722548aa9ac3e702da02ec0e85533920e54c648a8c809f5f3e3478a82cb1f5d4596a978c4304a63152799c5d50bb21442797d1650a2138e671c8f331e5d54be61f8d8904ae3672799c2571e6554b66c48d61047e30faa95d1df242e0acaa94c4672a4f18442835523a9e23c34a9183e708422f1c1818fa3043e08a46d986a92a4b095c7d6552387ce1084a90d191178d5366a6c8e78a57f184495f4f0d87263c3271bce371c76093471e551f92323202a8ec3711e45546e032808d002603d2a8cc7d90849545e2a085f09033188c40c810caa2b18142018c8102fe4ca2a89d513049608fc7bb55139c8a08cc7215511aa22090411f8e52aa233e5c12b8e449e1b0c6c7865507849a3e5a8e1c1ab00ca4c12787c86110553c36a78950716ca470c5e380d10452366c11393f70d5201cc786817f2532301a786ce331e1a095c78751c3a9e22f1c11091c31f1e543e722807d04ae2ff4a86c6c31f2d470ea788bc70442541c5b280d101ee3c4c03292172385541ea7a9506aa1705140d641f18c32487c0f8850d030e4592a84d0671cf2092c80b5507a9e2541c5e351e587be1b4c8f287beaa0f53c41108a2d14623e843959507041e52ee30c81ed29764522a83cf8f1f2e09347bb550587ce083c0b6835c9e1701bc0398f0aaa0716e40d755018dc61f42a7fc03d055953f607982eca9f701b48ef513f84da0bb48be80c90dc644fc6cb54f9a52a1f32a7bc0690ff153d611393f700e607a2a79d391070544fe89f93f2a9e3104c03354ef8a9a1eeaa76ce8f1b36415aa75c59d0f5553a618994e784da4692a72c40b22b933ce36f8cf2a34b102c8d254e381760ab2a6dd38d29b51b9627187bc84d309a437282cea5334a549c69197044e4fdc0399298a9c3488c2c954df80fa3922a6ed295232e089c0398596a9b7465c9fb850aa9b339a411b8ec4a9af1f54a5454d587163f12a69c3d30f751f4e37b87d2a9a3214c41e45cd8b9a1f12a67c5b90f5d469637d91a4a99b1d8c64454cba8822d02a64c3d1079e2be2a63c3b50656525e90f91488deb05dc37a47c3a92e1f0aa62c5b9031206aaa61c61111fd53063af816b06c512d6a5684b506c552fe3b186e30f9152f636184d0a977060c90f4381818e1bac1c054b784ea4bc295fd2bf0b2552ce23384caa6874a4c2f24e01862609b47004f119e224d0c78954ab8ec648c2a54c6f7293550ce1e885e4a7171b8c3b1861a80cf0e4c0334e018df64e2c2068e01250d4556032806d035138068d4917c84b7372448f406780ce50cc1fb825b22aa0f4c07b830d083621dc43c9141122a45147008d0d0df60fdc5a08c810716181c6cb8c89175e078406487630b7218440bb83770b2e512c8c6850d05e21cbc83354a788ce142aa4ed18d0b2d11b60c5846d0b2d524e4878caca923145c22084eea867019c8aa8dd123b62eca633c3b5077a319aa04c2050e9a50c2994d13f03c1096e12d83f722aa019c1e9830d083621dc43c8915105a45146a38c8126525024a52838b191216e47e28fa30ec61cac3d5540987ee0f4c186841b10f220b443b891519024ccc99453e5905a0c2c620537382d60cac9c4425ba2aa096c0335329a94e2cba620c8790835096e1868dd104b6459c62052eb84064baa8aac30d265124061fb890091970f9c20593ed22aa02cc05d85d50bb6232ca488028a35b4fcc8d68d96a6670624638532980ce0c4c99952f3a2f6188a956d145105a188c3de809d0da64c02927c70925e5479648891330bc9)) (q (ReplayFast.packedGroup 6 0x20be417885f068d4e460bf860506fa4e440f05563862e1014211556187120e2c5f2555f880a0c3c211555d8eb619aaaadc38920cd082e1ef820b0c4555660128017017d3b967728fbeaaaf011c022835caaab040472354c9a99221da146c3cf0519364e37f8d92aaa70d84025835eaa97006c00880c0a813181c20181e0a587100c63e4d97807a4b0a066c4031b2d019e06681ef00cd4cfe2e484d2a3635474020835c83cf058c92e93ec80cf0e4c0f3806685ef13bc99f91d883cf37440664115a3620bda033c1152aa6019c6058b650c0e0fec03381e7173a4fb40b180f72a9648b40bb81e11072213c8a29407281232b2aa9c11507d20334210c405062e1082916c1ab034e172401e922d011904560f3955300ce2e745b28c0b163a0fec08a5553aaa6033418b913aaaa703340f383ef080a019c5ce8b6518162c7408ac607014a510441588312282206c6cb81e1019205dc0bf8c070b7206bc0d5816700f603dcaa581150a265384233806b011955461208e78aa9f10fc27646818d0a1a041b1554d88ce538630894e0aa970c341848b9caa931b8c06482f0a7eb4fd4178425b84b61f1aaa3c27327dd550610081ff05dd54ee26a9214aa434e441bc517fa7e6100c303917eaa3b0d74a838218a97b1724a5e42f38eda1f22130c91504c21b8c9f9426187f606dc8a089151b2e0dd4064886904c20bca638cc712a331c1c03982ec86eb0ff43038c8906ea078270bc7b31c2d4646022804706c51c1e38382f29c87394c72282371c851b3e7668ed504863892066c0cd2321025e04b86cea323079c07b806706424642066c3910199543e82a837510d1543629e85f0a92f18648b19496a9e30f3c20d537583fa080c1af4d0d8a1a142c26a9374819b3434a0180cca4331d7c90c53278ebe17dca78525daa0e4c9c1ae40cd83ce03343f18067173934360f38b87019a1f8c92e8d0d178d237e92e88df178d541e1ae868f06c1237e46f8b9c8b371d8c2cd54c78c32531aa80c3e902da0d8c02381d0a9ff4fbc01454cb87523612066c1e7019a497407b94b0a4bb4974a658bc6a9e305c416943a9907e0ea2a6fc35f0d164ceaa03c0a90db60a3a066c0cd280e118c1da93f8a80f079ca0380cca99f098c785540787d2058c9f693f9076a501aa65c30505fe2e72a64c91519111e9e6978290819b1e9c0668b1d160e079c57c82ff1a1952c61908fb4819b53c406654a587ee106a3e1c3f9122a21843e18868a947057c1b054858812543a8a3c26305150b4e2d69146819b06d406681e70f4e2f1c5ce83dd2882029417f8263105620c4429828b040a0d8c0b3948506be0eac13182ff288220ac5168a3105a652ec5b242d3a28203441ff8d8518161f54169548586460fe443447a78f4e520620487dd27f14c4e2e486c30f5d1e9e1f080cd03ce1f8c21283b506be4cec329864f0d0a1e9ca67877a819b4c4c06681e7163a4974a648b0707e62c7420d8879228a351a989c0cd0e9a079c3738b9d170e0f4492e83f3083648868ac92b49e3b101c8a44f178e9a1b9a788c75d0eb21bb2785c3dd195a48846a24e5ba32e142a169c3ff2282215c0f182d30bf6540240cd13312391b9ea4094408c9b10243ee8422864f0934828420b906a4c4a066c3e1019a101ca9040cf814a2062066c3e1019a1024a8c40cda9fe079c1f080cf019a03249fb820b04420c9a194c52129790c9e2108425290a3ddc395950684d31c9c89242099cda396c1268e74819b53fc0f380cd04d2082a066c20907f20332104cbdd07fa0332067d4ff03ce0f8407b83b506ba059c06780c927ee082c11094851eee544c12680652a1a0232067c3ef03ce03341058f1d044e4a5478b951d1e1503360f394df296206d419394a501a2033c0668208864f1d340f38b87294620d44898cac84172f741fe820a84d30884788420b97ba2d3ca5192531b2d08260fa8221168226f45bd94cb07be098c104820b105621a442b8327065209a416787fb0dce19321b4c36910d153fe0f383e10d1e08641ad801500220104a7f9520aa2354447df948504863922a9bc5e90bb61592a90c7e30849543e3ee94a8aa0b20ac20091411b095296a5880d1294a2d041ef8831014a098c429828aa9ff101ca7154fdaa2239247c782431f7d538e0d881a70b720642a6fc30306122e1a9c3c8ad0aa947968b384188b0314cc3028580a373485c0089208a36346342885191978e46c48dc919101a2089c5b291c3830e4ae2384c709203a4e1c74247098e12090c127900a9dcb08dc7c747078e0e1fe41764e5d861a0c0c5e34e3f87ce0d34a9d47099cba08dc73542eba3764c7402482ac85cf0f9c10794e285530f9c10794fe844b101c21241e78726079ca788709080a1034154840b19e646341738c0b16ca181c5168a3107de0edc11294df105645040f0817702fe301c95695230d6645d2112d4f10e12079c202840d05520b6c2058225163a302c5b2860707de0ed41f383610e9a4794980809d0c4620ac8a081e102ee05fc1758c06844b1c240f382a905ca463417382db29e210141db83b507ce54140b18463044a0d7271dc5e11abf02cc04d42eb8b7246340d692a12a45089610880f70a1614845fe91b300fa2ff45168a310eb21d7c8ba8c03044a1aa4220808d1d223a941298e7c8553079c18994f10e12079c202840b16ca) (q (ReplayFast.packedGroup 6 0x1e843c9961501d203ac8cb90512c16587ab0ac3e925d60d841af81fd02b5403eb3a85210d86585439a4e61a01e39cc1188e60a01f091c11d900eaceb59d43d087932a0159d60b683e90a421b0c39a84d31bae0742b39c3d31b894a469488590ace31924570566f950232ec536566d814e2b6ab35c0c31f5a3b3c7d48e47093a041c708566988aa005c3355667aaae0312b32c8d311b620b4440841d2cc72ce465d8ae0acc31b6c59f52cf86564b3ab2fcfad1f1a09047d146658cae1992b2ec68b265d4bfe19592fe8cb3193c32c562b86ae58aab2dcf1501fe040c727561d8c52236c44088d3105a23448a080c92cae52d4b2d961f2c3a3eb472382570839596e30081e3072e0fd41ff8aff0bca2a92b2cca81060e583a772cee51ef5574e7bc95d31f59595e009801101e9595615895ef2c7d594eb29830d06062f02b29cabd06022a9ab28d5ef20a1593e0c281aaac9b06c40d781570321592e1da83ab2361417686d8e97048641729b3c04526cd59264168cbaac8f441488a848b1d6159161808708a4cf499c2835643802e03126ebc6891bad198637086610a81590601f9366ac7f3e347bc82351c8d586eafd961aac7b03fc07d8e24ac7705fc14a563980d65556020808c906f20dc0f04f159e2a55547d442958c020a540f0563787ea5122b19c041296958765438ae1014e5872808c1a906ae06ba104d0112c6a58cc11b824f041158d6808825704820822b19ce5f04864032808d0112c6608cc1258208ac67417c11a8e98a023409c808823f1cc558960b38157243d40ee81d9625046e093c73956259cc2090c807503ba0763ae411a907a9aa70f9c024804d1aa5585eb0b9624ac6358c476881051c9d58c6084810b1c4938767d48e1d1c8d4146b18904920a2095c7355631ac623a141208e7aac63090c11f90928cb711d432d8540ac5f06242db8592ac5b3b4c7f084e11f9557de1198f78abdf57dcaf7562ba3660d642b45629858a0b047cd5627914a189ab12cb39168e0bfc54355efabde2dfc1848aa4abef0c34afb562387a61062b10c06d00ca06b2688c3d31a22534ab0fd621061a587ab10ca8306022a1ab0fc303168d587628c881eac372d1c17d8b38ac330bf41859462ac2f585c59a83051501585e17e830b150558568da84d2ac2718041fa96118c4e20dc0f1560f96720c24543560d9ca23eac12a8fe884ef0fa40dc866104ee385ab05c3fb1921582669b81e2ac0f0ffc6485605a8062ce2b01c51901520c2440f560187f24dc2affc529017204d2afec5d7028557ee180830716690e6e30083f5073557e62f38510abef0c041838a92abeb47645cd55f38bfa15f2af8c3dd16fd57be18182fb152d57b62fb8ca6abd755bcaf4d2531add579e071945482eb00740088174aabb1d5caae55e59976459ca7855e387ee0fd45bd55e181c6240a167c2fb04c60b3aaefc5c1233e06c2acec3df105a451431187bd013a5672525c619080e292aaeed1770f79576e19295a690a348a499c81d0868f21441a355d982ca0762666c5f7199905060a083c8abaf17dc2b255d5817623360b081d090cf0fc4466437f84420b44433837eaba7093c72355d19d9e391c07c8f14ab5b01f4ad64f298046007407a4e379c6e095c7944f279e4e3cdc1278e3689fb141427e84c8a7230fec1c48325272105060a087478e8e0cc2ae7c32507f64e42ae6c2271b3601cc0d355cb836a06dc57455c9840e39a2ae3c5d7247145368a68c80ab8b0f4c1c393ab2b87456448453698ebe4da2ae0c17f043d56fe0c58065035d505e30a9416ab7b0e3c0b193ed27f2212e1da925c866b06d419a884b038532362fb83eb01763232179c3fd05e536162008d84a9070e24a4155bb8c2a4902adcc2071f1556de1659056ab6b184464c55b3870e2ef22e6c9150b9a1f0a03cc47100f156c61e987bcab5f1dcc29d8590ab5b3a0c74284871cfd56ae3b9877927750aee15d8378ab530afc43451c3a43e470c01447458d621d12ad3c26307aa212296ac3e525a956963a98b728f7f0f643df437b864a0fc4ab5887b06f5568e1c38ddaab43450cab55573aae6456a466c3871199567e3bb9242ab3b1b4c158534b87f24d2aacdd17910f11d263a4853d06610b56187840507c60b52accc3250691565e37d8732a5571754955425b87ee096a29fc53f0e9556563c39594a8b70c94a2d55958f261d2aac9d5890f8d564634b8460a8b70e1ca2d558f8f660cbc1e451ada28224548d642f38c060bcaac6c73b09fa1cca3e4d15b256a05143e4517baade45ec9d5558987be5622ac5d17b0c91562648c891f2b0f0b8c6e453f1807a02fa435d3f110d556163028c1cab0717040d5558181863b3aabbc6a70cd5483e1d5914890970cfc19b884b05150cd61ea83348f931d3416942e387be55da04bc2e3012d0cd6415883110d2214c1d283350515087e1fe876d241e32020a9c37b0f92087c3718152aaff0ab43459578aafb011cabdc685043555e6020821a85ab09b48bc8919107246b2168c2d507420b42794c24b1e5155de416914522b655d61a192b4919b233443d8414aae70d1495a55718eb61ebaab7c3d7029a456a1a5c14d069555b643c956b87e210628bcc3df105a45148bc51ad880646b26b7c3fb1add45e631191790f7955a6352877aaacf20b48ad5565849e439297bc04f25ed) (ReplayFast.packedGroup 6 0x3c740f78320aa2f4c74a8b87590eba19ac00b91baaa2f1864a8b55d3936e189aad6c2ff173d44fe182830b17113eee89f83930e521f8c0f78fbaaa5f0c1c1868aa0a9f756b42d285a3159d483e23183b5229144fe3f1839301e6574ca97913f255253ea89fc619241e44fab07c4d70a1154be1c980f30c320fa4a97913f8d7e1e44388933b1afa0cb489f55d387261b0ca97c735255254969c68e32aa2f4524a88c3b507560d7a7f5c16303613b4e7e58ed309ca3faaa52d5ef0e1151ce0118015018106fe11882471ce103ce0798719072606fa9f5c1fd29494d6e1f382af28e60aca27dc719037f1c441748e32827b172426840f3827a13ec0df872f0e4603cc615960ea2cb4594a9740f389f606fc39783930e521c8c1f380f32a5601bc7195359901246cc2b441bf827a13ec079839301921f8c9ac8c2b26b61c740df93eaa947464490453eb827a0e4c8a8535b8626583a9acc7e3027a03cc1c98c2b26b21c74392935b237a17bc719535b819216742de96912c394d6609e839301e61f8c9ac872b01924d6c0dfc59d0b7a06fa9adc0c9237a17bca88535989f603ccb498734a40b178c2f6850689f703cc1c980c90faa4814289872f09f61ca427c84f30fc64faa902c393240a4d643959516a6b304f41c9920501e21d7c9ad92a90cb24d643fc868b23cd4d6e3af86bb0d7e4d669ad83b507564cea902c7e3064204f407987e31856595c902871d2ba5481639a86c30d7e1154af796889bfb0f8490246898c2237f2079c393027a186407980ef0ebe1a2440f865d1bfa1ca4b3e481f87ce207c1af8363040605cca63481f87ce03bc07481fd041e487c97594a28d1304f43f180f307261a2428985210e5e1ca461580c92bde4d642ce881ea6b346f42f7965e8d1304f43f180ef01e61a2419087e318564d64a7dd5ef2cd54d663f186bb2bde469cb4491b32c7d1a2609e83930fc603cc36185bd09a20c8407986892ca14b3e0fe820128dd483605f820f26b2555a4a1ce611285404629c92ce9c9f07f48f344b3892e43ca0dfd6912d0904f60df8393027a0c4c395920c837f1f8c09e84b307264044b498e4f0a261c8ca7d859d0b721e4c0df960f2c3906fe0b18463034e0cac0df54fb87ce5a3a727c13d07264044b4987e309660324a7d859d2a4a5a4472754fb87260f9c0d781b129f6058c0b3920928de5a5e1ad87ab256638cab49c39307ce1c743ce968f835e06c403681632c1e54aa808c393027a03a480880f32419404630c83930e521e4438e879d1bfa404440456878a3214544a4567da34e53f2906d3f729f945968b2825104aa36d2828d67d241938ce7199050acb317fc313501183fa083c9579010ac1f0f9c075826d26020abc02380bea21b0f440e44937926e43ec23f910ca94b080415749db88fa3aaa49bc48b092e43b209ec7e313b60e4c3f180c90faa04f428984fb0e5213e4279893727d75a4ca92901bac1e0c34b2c4943a1223a0c125901a926f0e4cb47439787a6529209ec3930fc612cc06487d5027a1c7449b89430b3a1e4c7d693ed1c3a0e5a4a1c3930362059c9f5922a926f199432c83930c3203bcb4381b10b721e4c23a8363224a1a2c370413d89660e4c86d87e301921f5439a87910f3a3eb40d781b127da387409e81672d1257bc07983972d2a4a344a18307126d5a564a285a512955a4e30096130c4e23444699447228a47645cf56918a321454544839b15795a3e0798fbbabde5492727cfbb04a2393a7d6d1912425391e7238fad04863e32ae9d6572bde4facae9568d8c860762b45c5ff23a544fe35d86bf0f221c7499d8203077a44fa8dac6d300550e5e8da85ff0c4a23444699141105a0e5a97fc53d25fd580e3129465ac92234a8cdc515153138467088af1060a2bb2708c30b05fe2bfa46cccbb106a244c8ec481f81863b3c7238fad2336207c2458e10903f18a446a881b103e044cb01807d11b10e5eb378c91019a0e5c550946514fd5a260618e1d1d9e3e947d48e4709223842b43c6191bfa5892b42cfbb1fc6095c7275683a3b22a02b40c30d2a4b3e8ca928e46a1b746cc22887ef0d1a0d8a74bce9704a2094c75c4e979d2e095486d4e9984a63a62b3fce81047e4132b3ec23b04aa41ea906ce73047a3ae21c1c3fd241a0e0ab3dcb1f014e2b12b3cc3f71a2159de8c487baaceb030c769468981e6465a330caa1155e0bf456244b38a4212cc19486c30f421e4c26686610d121c946a9931d2376193c9018208ac6317fc1fb960b87a6474a6a9c04f1aa51a261f387350d120bac98e93808cc312cc29086c3099a0ca43c987a10fc632841b1804d0cc20c84a8bc2dd29f9325e1ed8c96a36b2a441cd8ac4896712cc8da83130a83465c2a051b589661f8c4edc32105ba15063958503872653f2280c5ff13b505b61f4816d00920742259c5030a02148430e84b30b921b0c26987350d121b4c015854123753876b188e1ca01f406c82782351d0538ce7198e99047a094c7364e999c6639d411c8e989af30cac8074661a36a1cd22a0c4670a42005433087a10f26545caa983b307ce17e42f885410ca635e2a8bc0150bf2403a330c0150d86134c34485f92a2e0ecc1f386610be1545e00a85f9201e013c02695170f2a0d92a8bc015009a013c2fc835d201f0f041969516896701c421c80c92cea403c2ce84b30fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc29487350f3a1e4409a81330362024c8c892709cff168c2d28a4e9ceb0824a3481b10412059c9304e73a3ca0722737c15725fd38f6740823520991a2634493668dbb1b7482c823b1d211b7612886dc948b39f4825823f2115057e2ff86010bfa2de2079c0f300161c64397815f0a161e843958a449c6b1a348dd400b80161c440af87a10df654920b8c0d12c0d04162ff86011521002e0af87a102e203cc2e485b90016142c47f8e328017057c2dc87a10f261f8c0b8859d001603cc3ea85130e4604120e2c301117d0416082915702c6118c79981a7065601d40c841058c52236c44088d3228a20b471a83e7020a071471ccc870c460ef489e41c594f629fca8a8a6c820b0f9c082809d241a006c01194e3028a0714b408b1f163654545704e3581860414b3788e5071659ca6f4c3f523d535f616280cc91cb476454b4809979254545e247b791fe142a2a0c0d1292905c63ce815f8fc6057c0b883130e3203cc39785410a1505c61c981710e221bec37981af27a238ca0b8c39302be0f9c079835b02e21c8c0d881af02ce058cb4b920a82e30e4c0af87d501e60d6c005850b0e6a1b7c0b881b102ce46ec269960d1c7a4ab440441718e6a1b4c01592db25560f9c3af85670ac64dd491e817127ea10421adc3e70e521c741ad92db27d610e435386bf0f0a1e4447244f58bc617b4286435b8e521c44285422d8c22164a0b8c50b08720f9ca9f84d327760cb470b829b06ba0d9c9c0415f872606c40b1815f0186454429090db0e521c8c38b872f02ae059c0d7800b01e618740828ed32d2a17e40b8822d0c22062c6be8f2e845b06bca52964c82e310e403a8809005208b49f783c509e9057e3f1835b0e321bec3718e35072606c40b1815702ce06bc8a880f30faa05c40af87b72d2a38e46f48611031647ba6f4cde928c60fccb3586612c32466c2874e3988724a0c78887aa82bf0e4c0d8816306b61c6437d870d1c6a4544268815f09a50d6e079850b1c6a0e4c0d881af1c724a0c3d5835b245538f6285843902e22024b4a86111a1938e60d7850b00ea10e40d8816302ae059c8a884d3263a46ec06183670cae4e04a7f4e3581e61c4428586a7072606bc03a84390e5606c40b1815702ce45440b886c308ea33dc26b90db018600a4b4a962c9c5b177cafc4837906e189a714c6b50cd537a655f859f1581375ea8a8b9a94d71804415882d2282234c0f181030c4d0416ae8963d1c6a04147634a45a31a53f2404c8ff29f91ede7288fbd04ae3fa234eccf708e91196959859082e33c54b2d8e3502163c620afc0c3263a465cb2a400b80161c6437d871107265492005cf1d0c3203cc6be815f0f261e84005872f02e1002e78e815f0f261e8430c80f31afa002c39181718a1a135c1f393750c324b04a5c400b82be170407986191e3a057c0b887930f4220248d982110f3a1cd4a7383e726ea1e1c2ce87e31afa076c3ea861d08ca14442f3934f05d61a543db8a45001603541298a6a81ab3a4423e8e9280173a147618ec11d7e38f47528ebd1d5a0b1439e86750d8a10bc02e869d11de23d465c881500160352522ca4504aa095c24b908a948b29141288d79a14611fc8544a45a19e11fc86947b7aca6423471c87b71d0a3a247438e7f143337a466e47b784ae42e485f90a3217642a485e873d085e19dc3628cd7112232e44f88a19148a1edc1f9968a88cb0f9c9ba86191afa06ec27892cf241e17e46bc92b9032e0d820b8c3e70f261e849ba879d1afa1484a9f850d0e6a4eec2f3832d2b29057e0798f1d0c3205c4232872b0e5e0c4c28591970e4a0e4c0af90db1bae143426b8d7d041207f4150820f255e06b41ad8e731c5a39d41208e711c5213847374e759d6638c473a8ebf1c7a03f416594629c5b3a5474884e11c5939ce7398257047e41fc83a84df20d939ce739824320c64194ac890589ce7417c86b8f3721c60b2c08094629baf41746eb8eb9048239ca6ebc257047e41ea6a9c51923a911960798f1d02e20e4c232815f0ebe1c8c0b5935888cb0e4c78e80f30c32354ca7381710fc635f41f390db22ea1c8c9f583651bae14442f384d72a2e38cc94a87ab0eb20bac34a8e9708ca594c2d285a318020c34567446587ce4faca7d8e39211a40747428e891d0e3a3473f8cdd00ba15d49228464a03b092c12b901d041e0d6c95781aca11b424c84a8e7b212e422c846965199ba491466b4e979d2e42cc74182572121545e95685910ef20baa6ebcf1d01e618646a9839329ce375a967d2ad08de0baa1b2c75d06c945d6a73850b1baf465c7194d539afa0f9c39486bb0d7e1e143c8871d0a1a4fac2f388e5a69e0baa25acd5308a50d96108869285d719ac138917482e318646be83e70a4254fc36183290a1a134c23585e709aa135c25a931d02e21c94a8b87951aa64bac1b2819503d505c639a817105d512d63af88e485d71b7c1f38dd7263a46ec967804d096905c636f83e70f2a1e249a793bb03fa080c10092cf06ca0bac0b89558ac7f17fc8ea561d87a247524edcea313b63ae2a52c0731c6529ae73e847d1cfd23960b58fba82e7193c23a415f8c3235f43af850d0a16179c2ec84d71f76158c0b9815f11ca4ae432b8a6a9f77179c2ec85669e3b03cc30c8fbb0e1a1c8c28684d50a161c9438e8f1d0dc24fd48c6868b29493eee07986191f76) (ReplayFast.packedGroup 6 0xf042f481fd005204dc0ee87450d5a4b1408f8473066659040a1819923621c1c15995cd188a016c6cc8db1047235ca02dcc251ad632146558dc319a207dc02d842f0a96003a612c47b1ad2363411c8daa8d5b11dc03a86ac8e8b01d423b81290d5b46cc2c2c5850d5a379c23c8df48d5b123423d8de28b0b370c6e384811b9511ce1e283b3042a086c34582b283bb066c0d0814280eb01d40ee8d18887f156c03b43c78e4e363203ac4390f6a1ecc0fe80750cd611cc0fe87b30f6a10e403a866b0d5a1a542f185db0bda0f1c3a28e29247a123c24984970ce210bc23b843f18a2313461d8c6118b613e461282cb0b0a07dc3938c590d8a1ba44778cb90e7a3174120879b1885466e3978c648b0b08f461f443f83fa10e471483c5078217a40209639043210fc0cd81a1028600a49d193a0887f37d40948d99047a35ca03bc1a1034a0d8203ad23d091e124c24b843f08ee01d4626919b034a46346d782411ae101d692b807500ee01ac6168c3b18a20ddc2c28c60a4af1a2c92b8041008e3164930c4e51841495e32784f90d1611d4619924588720f142f683b303fa58e41df812901360acc0148e6f042948f69078d30996707dc199842f078a17b41e085e9023e04946598c8f0136016c0149641026e050c66c800f0336152c701520f83fa1a148f545858f661ec435885849c531ed43d984391c5148362ba845c80071b540018cb8a41711f433d51ef8ce2125c92b51eb8f6a1ecc21c9576a3cb011c1508119242516162c2877aa337466c6e5848f1be947166d884871b59466e24984991b8d46463bc8590a2eb45d4241848f1b8545d66f1847d1b8d44f689e847d090e372a89ecde70926370a889c5b50b21443e338866f1bb1442e0349554a1ff1f8c1c89562a1f30f940e8435786ae48a2871ce43049e090c7bb442787c60c6c21350bd87ea18048ea507190f221fc7bac82d228a229477ac1c725693aee2b485370326158c2ea937a8d4b444c87c8eae8b1b1a9477a80110ff21e1485f8ef50b1a010c3c6804f1cf3542411f82331cd1163677a801700321afc35290bf0f161e1473c8ebb008240d495d918d0ee6163437682eb1a1a19ac7ba811d0e420ec4b2b8c9b06413dd685e907121fe11dc2468f74a0e342c41228f7ea06b42f488590f1091a443a73ccef5217e1e2c3c2872d1cf20104838918d206a091489e50719dea39e401e872d0e3e0104158878b002e006485f878521c641c481a513da16e42ac23d90a4a1c71afc35287130e5a1c7c85f878d0f0a4aec27c877305e214a4278866b0da20edc1d784232bde415c11990229cf31cb485f878b0f0a444c73c4ef58d7e1e143c58ef521c63aec39690bf227a39e673c90f9231a43fc24a907d047642da87fd06f0472429287cd0f1092a443a73cc72d217e1e147578e8f0472463473c4ebba1f23a9c75d848d1d6d43e687f849b092a43e287fd0ff0922446a89ec47708aa444e8898ebb08fe43fa889c47b09123a9a77ac78b0f0a438c77a8ff108f63f4a85ed0bd21fe11e488d50bd88b6120485e5035a06a40f2838c233048a41c48274ef5a1c61e2c3c28ef51fbe0efc89e4ef5a1c61e2c3c2917521e2443c77a848d217a1c7c2729112a2eb4b9c29490e30f161e1489ecff11fa612347f350e38d7e11dc22a50d785423282869c5770b51433e150925091f31a8447c50bf8f0a1e347e250bda1f211ec88550bb9ef63e3c11a8e48a1730f4ca5750a98b3e317a84ec3f70c0650341cb4f75a21e4a0c8c68f7506da41f284bc129011917ce2f98562a0e341c423d906ea11b05142b4507f8bce17642b1417582ea4ffa83dd4b50a2141b62ff95d2a0c7439c82282332109417686f903d04963aea82cc3b7084540e6a8893f8a06b40e423d9034a03b101ca0b500f872a1f8c9894f378026004404495de9e6717fc1e983f70c4e234446988db122a451444093b70f7610643b1874d070a1eaa633c32d0dde319a797c387082d1f3620687cc9e4f0f345394f1da7561d4c9df4f1987ae456a78ac06f237d1a7634e850a9c6f38dc7934d799af2125c245909c9b8317dc6e04da987f636a26cbc1231b2d08961f282248e0305649c4453f81d6551a1e1c32f0a7d0ec638094b680570f0c01586d307620aca788c607288d39ce1e88e729da7092411890749d2f06f4ac74e619cc2403a645c3f3191539d62ff91c50c491a2630892668a07195433186e089f724dcb23835b9d46123c75c422b87b60722079c393045613ec079422b81e61c6434440f381e60e4c1ad872b06320c7428180df01b63a5c0d8816702ae08ac0d8815702ce39d274bc0f306b6140c08c93ed01c60c7417c87e30faa16e42ce8e968a0703cc1ad83190e5614a42814ec792024762281c50b232e140a74bc15f0c4a23444699141122a451474b966507163a3274bce971d870f4c9134e979ade57d2746cb631d0b32045b3402d805a1892344d3cb01e50d6e0798e850a523a3474b871d0d120d6a73fce7f147e167c51d468981b6037c07183e727d60e4c09a81b10d12593275fca3f149254544d84e979d1a03cc74283930a5204cc07280df01b604d40d880b702ae08ac7194e9382ce083c1ae4e8d81e60e4c294879d026603949fb8e329d1317242dc84749d0b0e4c07985291d0a1c7432c813301ca037c8d38e329d0f0e4ca604e858726)) (q (ReplayFast.packedGroup 6 0xc347932301b30d64a9b8760800701d409080010d32001c031867100b6000c34587270846111c12a84611b45000e090807500021a6400380630862016c06c800318ba09546d140038a92118463287890006318206cc1210d32000406c8e1f026e316206cc00102421c6c8cd869900b60364b288e2081b31a642304063a2ca310c393821100c611846dd40638d1e35d42728c7e800f1a6403a81210002016c1c282570482094c8b28c47187611cc003868f1aea4982003cc47070a167462e8549112a30b495987aa800301d402080010d1e4c8c21582191a62018c0038ccb04a6332439382a119b61394636406380b601d40908001085634c434c8dab03ee09041298d691b1a47f46ea8cdd11ce47a49458cf1256648346ee400780b601d4090804100024c1c1998d31110622148f48889104a49dc003928e800301d4698812100b61a6488780011bb2018c9458cfd03320004090805b0d32443c6ec8063251636ec12082531afe368c39391fd1c3e0adc710406380b6224444b918f11d632f466f819f1b7609041298d7f1b461c9c8fe8e1f19ba3882000c3c70002018c06c878900b61a64090928b1122463c0cf843e81b3048402d86992516225c47585e908b6178c2ce81770b261ecc3d8877b0d560364120823d1b72362466e87271b6d03663a28d6880c70f1c0318d0b0482344a031c12100b616640cc8ced00c6067c65f87eb110500061e381210ab600042a48cf103320362000c3c70ab6048403a94eb143200042ccc19919e100062ba805b110e22f445d918f23d21664000924a94330664680488780b616a22adc1210d32016c2ad87458a9222522adcddd06ee35a21e3c1210d324a841e3855b0a9215346ee8ccf06e253dc6d5864f0845156e02d8894878f048488792a100b60f1c0cc8d0119e215242ba91830fe90f1e090859d254201d43d542b78082016c1d983c124be0f1c0c983610436085432782a1056e31a42728ca8878f327c16e8d9a83ef36ac6e98253078d048602d81210ab607dc3a28db11c1a095c120825318a235cc6cc86b30e4e47f415b8e051c0e2864657474583ee156c0908d410f0e36f412b824104a631846c084c5221604a4687455b824234f43c7855a8d7b443c34c92468ab704842ad8e0c8cef221c33d455b8f12383a090c6770242346403a819d0ab51a7e02d86b8888f317461491810cf5000e338873d0d7223a48c791ef088e000c62c455b9a62016c34f86710d72239c8f488cf19d1048634f807500b6380c6e58671024233d492388ce8243372c03a8e030cee156c62885ed0bc6176c2f4824304aa35cc6cc92b70e4e193c7028d75024119de33b8d2a8d5b1394647467783ee19dc03a86710d3e016c35e82570d72239c8f488cf0d5a466c8b246bd9b7e1c8c3978db71b124594272823d098a31fc6b2812522151ab60cd8ce88cef36ac6ef80751b9e1cbc1298d8c81b303646b4455b9b9619c434f805b0856382c35c88e911ce463c8f4920b119e33540c98cf488e731643938c3e887f388c6ef920b19c5108e0259314842336dc12b8c5883ef01d469841dd8e4e34d203ac6c300e904de658888523d2335a090c4e5189501d603a872d0e521aec342805b0f6a1ecc1d983bb03fa19ac0fb89492afa0e4c2118a1f061a369a03ac3c5026e048438983bb023607dc35482ef00ea077468741f78d0a1ed41e287b3076607f4335871f00320acc10c41dd9e2a08ec68540758e3e077403a8c5883bb116c2f685e3098e4cc438980772c66144209bc5e308b61c4c0ee4077878a0ecc1084075988e19dc03a807718c21e14632407798ba311c342845b00b61ed43d985e30bb617a40fe876318ca1e742b18c510b2215242ba8c0d149e1af43354075988e016c9918797185231443bf8c610aea461202dc07703ee4bdc23b931900b601d409b84bd1a3e30cc2448d2a83ef016c03a8d1f186611fc68c41378766176c1e085e90ebe51e42b340779a6201d402d8d1f091630ca02dc0750082016c03b957b25ee04dc6f581f7227908460928129056507de0348d6b034a09046d6413780ea01dc97b80412af6016c034813708fa34c209bcdcf1ad244f40d280d9848236aa03bc05b00ca178c01080750f6a17b43d981fd00ee04dc6f5868501b219aa09bc05b00ea01a46b582411b5a069409b407780b601a403b848708fa08441c2824107660f046b98d69034207da108c3b3078204dc0d281a11b5607de2ad8360826f01d423b85db0bd244f48e293190856379203bc077026e34c20eec5ed0a2104de02d806500ea17b42f1947680ef016c03285e300ea17b403b8d3101b31a8c288407787760f1402d806500d20bb404080210f6a1ecc0fe866b0d0a08446ce913b2bdd016e020807508ee0f141d9808d00b610dc32a8219043603649628129056601dc89e871f1c0637ac23d8dce80ef0ecc1e080770f2e34c409b847d1a3d04de21b8d1881b30ecc1e0858522ea01dc3cb8deb1b9e11e46fc405b88ee010404683c50bda0ecc1e0805b026e0364356843f25ed03662f683c508ee0104046805b026e008c03a83b3078207f42c281a1034a03649d1925d04290366020847700ea17b41e2808d00b604dc2c281a50136047406c93f703ba346423c8d1e83bb36546d782391ae104de962811f0135016e0208477011a01d41e283b30776) (q (ReplayFast.packedGroup 6 0x18c41ac86290b3a1a7e29080028cdb0d64290866c8c6f029c9a043bf8c6e0efc21b862f0c6a346468b91628cdb18c431bc4371f9118c61ac85c90aed18ae319862d22c517ee21c843b0c32038c284459988ba18922bbc5130005156e36184c889eb0fdc20c447392b2019c509445d8bfe17f42fd8513087210ec2638a64888f0f7c41691450dca188a1acc55b1486111c4a485190ab6290c2398439087a0d6431385fb0bfa17fc51f8d5514910d66239843711a620b48a2835919064ad40a2874d0ad228ec2cc845c888f156c5218473086e10f42238a3b09ea0d6441c88d30c56189c28986310aee158a318c4390c864a9437b80c901c6292406689b08c5718042ff89b12bc2292227ac473086e3f2c27a85f391a620b48a2862309ca362a27ac55b148610e421d86290c4a144c2fd84f4888f156c5218473038210dc2a184471f9634ac694859911a618942fd85f922c5166641691451906153c95a44478a86156c5218473086e0d641e38e7f088e24647e9861f087210f43f187d5143e29249db876325d1156e23993950ab515de2b2874d028a523a2adc94908e60f7c0e08019086e009c05385e5017e20d448992b50e9a156c51d87e11de20f1c781455b886e10f42f944738b8e156c2ce8473036a290c31288d3105a45143118d8b09ba21b429985c11475156e2ce8473036a28fc2d88a430c4a234c41691451906188c95a8d8b09ba21b42a385af147511ce21c843b0bf611cc2ad8a3f0b62290c27ac5ff09e9156e2fd84390876180c27aca49098f1bdc283447388e6290c230c6371a7e1182239c51307be18a4469882d0bca14a44a444618c6e18ac3188d4122c5117621b8fca888f150c1ac8e7f11a6189c2fd860128c206244d8443fa5e6362a1e3c5490a96523a1dfc4371fa50d668a2882d086e4ad4641874d028a15342b48a3a86af1b745224355887210dc24d848921d50ade361808c842300f493741f78a9e19ec1a1919283bb0f949e940d981b23fa47f084831fad04de09b8f610af23f7209bc5770aea3d9a090c1211e8615247a641218a9a152c7e741178b8215a206cc0d91fc6121c7ea40d9893212047ec4063897e46ca02dc3df22d2362a003c4ad2365000600092f7263a46cc1d983c10b7a4da40008691009e176c2f48df68003001c000805b241e370c03184df1bd9018e000920f0e3a37ca02dc0011a3e016c06c81fd022e374c34581f71c52018c6c64117800e13840fe8d3503661a2c0fb8e290421036602d80071c26373c0d984e1191d01de16e84f480c708f46b4405b9a32137c003c0011a4a018c369800700b601dc6f58dcf18aa0efc3564077a41e312426393310e2601dc09b8dee80b7001c692800100b637ac06c879f1be503660008dad0e5a09446c8405ba41e34c4003c0071a4a000468f84f71a71001e69286b7022e048400391651a4a045c00381212336095c689400781b2048434b80630d8a016c0ee88e911ce463c4768d0f000e0d541ab8c4718ba139433d8c21056e30a21aac355232d0d5e003918f00c6016c1218d691afe139433d8c77198e0ade1508356800f1ecc3479323000d0776031866d0d3d048600081211b221cbc6f9413780821b8c2f685e320f5048603a8d0e822f349403186d301b2045c020806b096258e408f8077248a05cc10c411781b2095411e918d187503660008d1e80c700040318ded0e4637ca031c1fd0872483c0318dcf1c261a2c3938e291b3a35dc11d8c55008201ac25896391966086a031c1dd00c501d625881292c71018e1e283bb00c6343c11e8d0a80c746848cb40078f360362000c063000e00043da87b303fa0adc03a86850d4619ac00c92fb04361c2c1e283b30e2a0acc26f87150032176c6d0813705d235ec11d8c59022e455c9044075800e137c27080751c2606cc6474075824201d415b4121800e137c270805b03ee384c6498d7523ca1a3c65a86bd00b901d6090800108b617b42f185090002116c1748211008e0d646b0825504a630ec03a8d6486b3011c000845b048608f41208c3f1b1201d6032811700e9084663d823d18ed048627080078002116c0908dcf0422001c6e9421184220ade22d80012409084610886d30242373c34287b5078a1ecc1d981fd0d4619ac00c8219056e1c5415942b78242373c34281fd0f661ed4351866b0032086c10c82e91ad20f142ed8d751b1a08ec623811722ae4d6a108c001026f116c2f6921a8243016c34c81211952017444b88eb026e36340fb92d11ba507de3da868b05461b8209bc05b04a609546d58c470856443c35c41218d32016c0908d8d04a6095411e8dab188e35a4032842b2352443c6ee86b911ce47a422e88cf0aea33c40cd8dca8243000422d81211b56090409b41218d6e000422d8121188e090c09bcd6905d24812090c04100ca047403ac08d034a132202ec05d251d018e0008d24800f1c2c90240038d863822000c1210b3a01d402d87b30002000c6e78c5500ae001c34793232a6e33643b0854b06b206b43fa8db51c3208fc9598d76800f01d40018dcf00023154090805b1c2a15246588885111247a48d7925b21a6386467c92b31aee08fc6da87891c35000e34c80010242016c0018c47048609546b48d8d0e361c9c6ea8dd319ba239c8f4925b251637749598cf08007001c34c80750242167400087b300c6) (ReplayFast.packedGroup 6 0x1eec4d3c74d201d262e05f8996927f156c32a83330d3e199c21e84371b821d8480746a382ee1d8c2cb469f872a156c19993af06aa19543338a430d3e328c51d87610ea63f047f68e7f0d46326c52489b107fa31f445ec90727551a7e1aa88bc8ab70d5434f88bd06aa117434f8a1f140e0f841ca865502c64fb43f193fb26d60ed46ba835c899f544c85d445d88ba262c1aa8a07275e284c2ad83d3087210dc36184cf099224fc289830d1ac63ccc85e89eb142e314c4d34c2191a629168a293aa9317156c356c38d07a655aa2adc45d275e0d5421b843d10f245142ad86ad1486284c6e093ab14ad1ab62ad887f114a21e48a2845d0d5a10f4a69874d246a260c2fe8a4f275628324c1c625148a189a2adc87f114a1ab405f93af06aa10e421b897b1322262c2fe855b0c4d117635680bf275e10dc22e8991131617f4610887910fe451445294d30c4a1d342cf8d67130530861e989da948b15dc73f455b8a26156a22ec6ad072610f46358c21148a1d3400c94310caa08646318163086e30a461285fd08ba293c090862898530f4c50cca1911b5309631286270a32367a610c333275e0d54521893708e529161e994d31226286644089db871655aa4bac59f0c491ab635183d3017e0d5432a8019086e10f44ba86ad1492265c6e08a5b071655ac43c887f228a2294a6993ab0e9a285c1c981632862531410c89c318c6180448b895e92eb0f4c05f93af06aa10dc21e8a43132237041c58a572ad621e48a293ab142611cc1c9893781163faa356c38b0bfe0f4c35649178a32189a356d56b10ee24549db87630d5923d62ff93b6919f0d5434f8a1e917b02fc4bd4891811a0822443c7610f5d205620391dc8b2706242c94713817e25d235ec38f1bf918be18f936c86ab0d5444384810e2618bc36e86bc81a723d440a80d2910f10dc38984391f8d1c4e1aa847b0926123421c86dd1fb118f62fa863c8d7b10e421b86bd21de126487546bd890e120487a46a58baa44b21aac713003200841aa8477011a14a400c80210d4a1af432a821b0cba0e4c443847921aa1fe411c9072910f19740108437219a1fe411c906a8e2710e47eb46bd80321954352821900420d5423b808d087210dc18e90a70a521c4a352c4391fae0064010847706aa023421b86bd110e1a9409490b308fa4282443c6bd0032008423b8355011a197421d8437110e11dc00c802106aa023421b92c502521c7c77590a109ca42d2443c713023a1c5434e4713a15a11e485046bd887210dc35e87130e3e1c7481a483787c649ea389c4371fd211f47e546bd886e1c4c35e8fe88e2720dc38980210cba10e421b888708f2245c11887f920d5221e32e80211efe08c43fc9072906f10dc35e88370c5e0be439b879f110e11e47bf824521a9221e8188245219918be23b8019004218bc1aa483785f2008423b8355086e1cd487d911f258a139477f46bd88fa092481846a58d4a43cc23e91148d4b120c23c90fa8c5f14a40464355887210dc1aa862f0c6a1ca43524635926e122424f849521dd18be1aa862f0e521af421c84370c6a1fae23d84871d4918be21c84370d490d561aa862e8d7b10e421b89da8d5b10e421e92e88d47184c35146359d3e124c75646339f963f5c23f8e508c5f10e421b862f1d463aac23c8eb08c5f10e421b862f090a1244876462f887210dc879847f2209133e21c84370d86172404584ce8c5b10f42ff83fd0c4e234448a8c810f8a262c3b185b9246d18ae30083fb106d11862059148877f017c05f93b30bea170c4bd405f887210dc02f40bf887210dc05f86bd00bf0efc316862b00be347423c84608c5b10e468f847d08f21b74698462b8c560efc21d843d0c5e18d431686330be118d621c86ad0dba0362317c43b087a18bc31a85f08c570efc21c8fdf0c6211ec2308ff0877f0efc21c84371a323f4c7e38d17090218ac7e546bd817e197421c8021086e1af436e87eb1f8e3f3424584871c963f2c0d28fb704821fe47c847f5886e06941298fb68fd702fc35e86dd0fd611fc23d847d1fc63fa472981a51f7e1fd404e81250c46068441688351e96234c4898629256a0d0c23947f5817e1fac23e86bd0dba3f8c7fc8ed509ca1c8c7f947eb817e11dc21c86bd1faa1b747ec8fdf092e39342498fd70872008400c87a11f72023409482531f4d1b7621c86dd1faa1ca47ef46dd8dba11fc23d87eb1fe239642c687a320123f140cd83711ed11fae36e847b0f3a1ca47f046dd886e3f4c3948fc88d7b02fc21c84370c6219b43ce86ad1f8e12047e546ad891a11e47eb466d887210dc3368fc709063f32336c479091e3f62318c439086e3f4c23c8fde86ab0d5421c84370c6118de24b94f48c6317cc74f84811d4117ce246847b1d510d5624a83548b7b18dc324452d91a618a2295c1f903f621221e3c31326010d661f090fe817f0d642f985bd017e295c8bd84730a5a14ac21c8437078d14b62e483588a5717cc05f85bd14ae45ec239852306b102fe31880bf08c311846918d250c563f9a05fc359017e10e421b852d078f022c26540bf86b216f433686310382006401380bf0d5a1af41e3852a8d7b3f8431a8ff08d5b19b435683c71a5634a430591628d5b00640e0802706b202fc2de86310a57253c053852b1da116f61ac869f0b7a0d62351c439087a35522f9c66d0be6)))) (q (q (ReplayFast.packedGroup 6 0xefc0ce80f5087a166446888d3122a45142e4805f0aee1e843c9879d0cda002c50b863727563204506400b8e5e0efc0ce915727da118c2ea83b5229207b408d819b0015017e07a843d147e320452440198032017c07a8a3680bf006402f8a2b0b72109202fc0190e261214513805f2a2a26b202fc019087a28ac02f819d0b3e166450fd53111a1017e00c93af0b8a017c50f471380321c4a63bc30d2c611a8e8a0891522521a8c9db4c6d8736489c1628e749307185423046318c4a16744c145fb8a5217ea2bbc6310aed31a600184390876144ca934c6587a213d262dc0c918b5318679a95b721853176202830f22f9312606480030872312262dd6291f5d109e203842680334dbc00c4c5986364daa62ac0b90559140e2978502989b17fc48b4c498a52142a52dc62714af4f0c4694a4fa9b208d412790828ab7156c7c544cd84ae09347344327a24e0c9c12282490462417a193c4cd04660c9a4ffc7e30cab1b0c3d6463794b63204527402784663f0a010c79d2011006631b8027072a1f8c9b5872d0caa006410c80210a42023491549d58bfe17f453249bb836e100ca6549499cf23f12331c0e505e118de29480268a071b0c39c40278cc6195437083bf033a3134013968700061f8c4dd4027989a000c21c8021003210dc31b8503221243dc3f189bb011a009c23f8eb4804f275400c8027018248744a4463798923134010801913fe295c18f808d0c6d31263698003189231463f187369893006432a82191efe0084626831f011a3122626c0030cc6195437087e325b9312618b872b237e30ce75b823520f1295e00186630caa50da4ffc6db13a927be1e28c3293770c7c39b41bf9efe06fc71e463f8fc218fa001c00313470efc0ce495f80020ab249dd3f30f8e180c4dd470ba01a406411d8e5e899b412411b90928007000c26686e31899199e3f181dc8007199c38585fb00061bec26686e30a2a4d7473a859d0849000e26686670dc61bec0018c491345000e26686670dc6100c001470b899a199c37196870a321bec624893a899b03d43858a370fc627fc07a866713de14644af86c3087210dc26649ff8cce03d452485151fce1c44336470b8cce1c2c388871914ae03d437d830113fd295e07a8fa90a32257c21c843714ae133604584cc94af19b4524470b81ea10dc4f785190a2a257c52486fb13fe0c0452b870b0e2a430426f90a494af022c52b49ef9fce199e07a85130e2e199c29085771491199e33385130dc6471c4f7850e8ccf199c38b871b26c5199e38d87170a26199c2bb936b13d6287a50bca172756296a333c71701ea1954333843718a2285c4f5879b14921d8452d84410ea6440a628c5130dc6471a626c3fd0a1d31167538c451d5d312e064917e88c303842304c498802000e73a859d0005311eaee93f293df100437d89ee988b11f47624c3b87e6106a619c001055d30b60458132932f50eca1c462d8c5a265a614c3db050e0722612c5ff0c02270a530c001078a0ecc18782ae94af10e421b85230999290e1c383cd2b4235ba336c66d087210dc7e48fd508fa3f8a51dc3d1217928c61e990bc8b3316643144577886e15dc7e9496d881228c2495c0bf12d91e1e05f892a8c37031c3c3861a8c6f10e421b8637287a11f42458ea094631f649fd40f58faa03d231bc439086e43ac31b910681eb185c07a4a13860e53c207ad4130872008421d802701e9131e8e8841881eb1bdc28884c7102203d24c8c8d112b345046b744c78a52131a2c9d047218a08c484444c7887210ec30b84c68aab1d7c2e08d66890b05942e08484887b10e421e85b90c2a164a22ed56f270a15520cec0bf1322256452b845d13d60674521495992b21e6c518419d9426067421b816308823d0a22ec33312b228c40ce86550cce11744f5879b0b72290c52b876114c21d4c7a681971475281e3b087531f0d1fd618f93ac8f37170422e465d82423d22242c437087a575a239c40f28a5035606a848b092e43220cec473084a16e42e485c114c2290c52b819d03361214336865d0a9e28ec3c985768cbb10dc7e68fc90fea04a47d24485887210dc3cb878b1476153c7af8fc70af63f420cec4250b82295c2e48a43033a197401084850a9e1e6c3cb87f929f9121621c84371f8e3edc725848b04a212147e68fa50e5a3f220cec19d08491e6e21c84371caa281c7ed4473884a11cc0cecc250666067432a8019086e16e42e485c10f3629845218a571476086c2a783451ef930961c98a1288e7109401080190b9202342394a3b887210dc7b28fcf1fb611f42bd8ff50f164012503c47f1f9d11ce21285c9148625645188439086e11cc1c38e491f6e11fc7dc49e3a03e405411d8e6692b310942e48a430fc60e5432e865500420064214831f062e0c6c4ac89e3234e023410c807d04121e5c81c95c9142527ae2e4842493170f4c9ce481d87b220749d54967a2b24eaa49fc6152c5d233e04581b08dbb459c8ad469f880e4f8a2bbc4391fbe1b7423e8ff88ab7396411a8fa0884b1174467855b06664ebc32e8655004200643338437087a0e5434f821b084a02fc4c88dc114ae1d843a98fc11f0e091411982071f623e744f1830f234d10962ad83950aee10243ec93fb084a0f8c32a80190666086c05f8f8b040e259a2bbc69f0ab60f6449f898b0bfe15dc31388d3228a) (q (ReplayFast.packedGroup 6 0x3fe43968fb4999f320c95a95732599332e1c38cc9ab3a55b24dfc3f507ee26fa663c32506953316424946c997f08c44c54caf8c26567a20ac3ef08291fae3f58cae997b1cac7d04cb5802e00940604cb3ac6e1072657c1ff03fa3dec7c782311f4532ae05480a712c91fae0ff81fd2bee3e3231ac3872b9d17ce0338aca89f7115431a84fb0be61fac74f4ca99a6e078264fc55523663a1a621c01b0022310a64ac0a71ce5324e1f982fd2bc9323e1fa830528ba1502642c0e3257131fe20580e103d131f617e8c7b87ea31de36d8c3898e70c1c85e4c698a3242f2633d4e10a1605dc371932898930bf44844c438c1e232c06e81ea987f1b6c016497ba29254e4318418d8b3e17f48f640238a7a06342ca401d804600744bd4c3987a64e6420d4c3787a202949f2822a984b17fc3fec7fd275529ae233822c94cb09b405980eb27dd29261c981aa947f18343ef84090f9d28de06986e88dbb0f4436e8c64945720b48a287c8944f4504894451f8a3e1902381c82d228a320c8af87ba8dfb0fdc280445d829a1172153c7030dfa147214dc29b054e0f2250bc37106da41521b7cf7106de3db2022c089010a00a2001c093008a000a506d14913d70eac0eb49d5861647e4a204559a3c215643b041019fca3c8c0808e56801f320c0078622938714cc2fe857e8d5f185c26a86fd0a190b7e35782df0451000e001914a936b000c63349b1800640724d6c0031e6d268e001966892f7000cb0a42eb80060baa4aac00325d5207e001881e929f000cb12493b8006577a498c00326cd24ae001964082b7000c0ad492580065572490c0032385232e00192ae8fe3000cad547ed800633fa3cdc0031b2507c600181f08f0f000c68646ed80061bb2389c00329751bbe00194c68d9b000c946467d8006487a336c00326f919ae00191708c6f000c465438180060e02318c00319290e7e001839e8c5b000c9dd45fb80061bba0c7c003031d178e001919e82bb000c0ae459980064e8a2c2c003187115ee00192068a3b000c3354029800600a2241c6130d990176241851d00b9047e08f94b48aef010c256845489431284726847b1c95128624a84891f8d00b62ff802c890b04640eb443d8a663c72141c04308a501de1418077085a093468943c1a2ee3222143c31101190a0e6988d410e5634c46a082830f3a350403b83c10f22176c2f482870d06158c21e8d991b46128461f8d8d0a9212545f4443d800210f46218245186d0a1e000848503fe15dc143843d186d15de0ff952c890b000c3d987b50d7619aa21ec001048e09446a743c180020ecc1e0843a850734c403b8d4100020ecc1e0828308771e441af42839a8201dc69884850f3a327400183b30f6610ec00087b5078a176c38e87290d7e1aec157843d032619ac141912d004a590a242cd410aee1e1424245778f3a350221dc79d0f2210ec3c28193090912860008d891a920d046d144858bd2178c2ca92bb0bda1c4439485068877000421d8d4f1ab20d0c662443d971a27248f58584887747d41a0834519950a0e00082831a9231ec1448da088732c9c5f6917b182110de5718b55084b45ec5b44287848a08c46b24077850e10dc6878d410e5e0a1c03b80011a1608dc6834287884a34c2142d5a710f101de21c8d4100ee1c6468740778872343c9028077232d0a0e0008283050e355a141c2850506324a21cc4251a6210de124842d8002341a212c79f1a810a1e1438c72877f0fd41e881c9105a29ac62043559ac6450c6c2428f840e0a3a0cec003016a454a08dc11b033a3bdc26f8eee833b138c27290f28237445c78084e121f903d629184d2817f391c05f8e5304763e5a05fc255047a391200cc38d060e1072001c0f50005002e2ea9156800727ac00c88d100060efc0ce800b184a02fc4bd84850c4e31a4318401993d610e400c83bf033a046c48a88f50ec645041aa912902ee548c00580031d7d00ee0fa867d00764ef21aac003001627ac4d8417b83321eb2001c3550b82000c0bd800b136a0efc0ce84370a2a11042948fc882f7000c00c83bf033a046c0bd88d100160fdc8a08c25084905ee1aa85c10b720efc0ce800b184a18c2051c30b29e1000e1aa859d077e067400c800b000610e405185130a3624c428580c90735028e00580a31262046c1df819d00320d542ce8c7681470efc0ce801902360d542ce862911a224548a085c10b720fdc0058c25036e078c894817b1b0a032c05183550b8216e431b40a380b2046c1df819d0032002c1aa85b907ee167431488d1122a24ec47a869b11a622b444f8c25085a10ec4928441087a21c427384e902761b1405186e911e21fc221ec69b0b9e1b242a985510dd204e439e88ef19721fb433a803509dd10ee08d83bf033a00641aa859d0c52234448a88f511aa226c21c84370af6110487890eb09461e7439780ff1af105ee1aa859d077e067400c811b0c5223441fb9141001630940f1912900b206dc48a893b11ea1a6c46a889b11a622b42168921129e2554299876502f615ec96f86c90122110425084a30aa61544337802f2779109662481e2823727ac00589c314920d542dc8a650b3a0efc0ce801907ea58ea005c00b0f36006202fc5132c4d002e07a89a3000610ec21c86190a0e144c0f785fb087a002c4ea801907e21e1c495862d060a5872005c4250b3a) (ReplayFast.packedGroup 6 0x58d24cdc39326d11bbe10186ee8cd70f1433543818faa0e024c9c3f501450bd620487d905e925867438ca10aa9131e26386248f730eac60f42ed93364dbc176470d85f233f479e82c1210d0d7e28c862a85db0bb44cd820103fa0be41af93eb22720fac4b089ed0f720fe417c81fd27d60fac4b88201227227249d88a2d22f6288cace88d312320eac2e0870d03fe07f417c852f01161b0c39a873b037e414437187d50c3e1f1c519496193920be40f981fd12590d7e176899b06be0be4369820103fa25844f281f3087e027415683e7125a27224b0c301061a24e24adc3851b910d7e36982ed13360d7c04e843f12e202e44a0830313d91ee6181894086bf1b4c4cd820103fa0be415683ab07d625c4ace88d312c22504a058a2d06be1c3650d85150c4e180460f89a886bf07fc0fe89e285db266c17c835f0e1a256c0ff8017040207f417c87b927d60ac41d583eb24120bb23dcc94103fe08040fe82f90da6344c5198961055a55643dc89072282245468c91a513511ee610181fd0f7a1ee41ec874d24da28024b0c3cb07d61ef4ac589708e1b266c0ff8c5d19b61c34530495b83fa08044f28cf112e226a40ff81fd2b3a246441c8d191a2628ca386c70d1a810d7e1af899a925b0f44665435f84020be418689611a26256c1e9835f234a24b24b0c20103fa0be44f2896107a207ca4b0c2f903fa08044f28cf11326258468989bf2b3a21e4680499385f207f410089e5274e0d7c0fe82f90716264c6e2959d10f127961f58c5486bf07fc0fe82f918960d7c1d58385047209149f583270e3a405a4cdc1ff05f24db44e78d3f060224cc4e28cf11a26266c4f283d307160d7e1af8dc4989707fc10082ef05da1b8c6254d7b819a0b149f94d7983fe3e840fe8f8b05860b2c7da8f25023a08d472c4d7783fe3e840fe8f8b04623ed26b9c1ff1f421c647cd4d7188ea142a6b5c3252b8135a662d8faf1e420b0c7894d6783fe07f43858231048e39b26b2c17f0b3e16026b0c3f52b4635ba31ac7630c6935668b58f9e81fb0f441fa86011476106c07e94489a2707fc1008d12856f07f407b8017004a02f476581ff1d9a007c11a82371c4a0adc76a4d5783fe07f493c8eca99b710141878cda9aab0fdcb1f4d4f87ae17926a4c389071628026a1c1ff03fa3b6c77082331dd134fe1868309139d34e62d991e30312515427c85969a6f06640d285949a6b167c14a465fa572197c00f812d0a16062404584749a5707fc0fe8cd70f3e133a4e4c9c91401107e0ff8201040634247d08d0b083d344e2068d129a030f7c65f4cc9871a10624e4c1f307160f441f881fd11b232544e4893d063a3322676c88105f2107265fc38b0831088e11082231e19261e0ff81fd1f12335c7bb837703323d6a4bfc5b3275d25be18e813092cb080c0fe927292471834a0c435f90ee450448a8d1883e707cc1af81ff03fa0e2c85f8ee486bf0d7c4bf83930f061e24676896e86bf1d8c1f883d303fa3a1c9d8896f131a0e1c1928d01082e21dc48a886111ea0df44c981770eee261c0bf924912c107ce1af81fd1d0e4ec44c68cbf07a634041f8896f070e105c43b8d2510f24514ad889150ea21d3c2e0892303e625944938d2b12d24a1c4c985ff11ea1f1c3b589049a570fc41c3841710ee21848a0832526e208842a0945b12c205dcadd89870bfa15e48e94965864a07fc0fe831912d2088418e8965040e350cad34d2583fe07f43f591e70f3e3ed2680c1fd1d0e25bc1c393b1131a0be41f881ff061a0c04493896919e225843008ca9083205dc0bf8877130e450448a8caf1a32264a65fc96f12ef0e1c2c9c3d31b9a1eea1afc3f10cae19a41af874d0ec20e4c2c98d0105f234422c9c35f0cae19a43b0839303fe5514804435f8b26264c4bf820303fa25dc676896f07260d7c3d483e70b3a171c65f9631131933b61f881ff03fa0e1c3a9881d211208c4823497792fe0fc40ff8977070a0e4c3cf896f0ea6207417c8ced0462092484049778b26264c4bf8d25276225bc4c683870ea627ec87489770eda16944c385b921b9349610181fd06be0f9c6924cbf860e25922c9c97f07e207f42c9874d0ea625bc1c995110faa22643d482f512c216742e389872c7626322c9c6570cd2164c3b0839307e207fc0fe87d50716262c816823120cd164e1f88cbf070a262c17c87d50b2532fe1f8838b03fe07f48328cbf205534a62cf830723a534964b283d307e20e2c691c307278d347e7c58ff904923ed268ed22108313466066954927e5345e0bb857e825f180420c8e7310ee21fc04e9141114a078c31380c90a2604ba689c6f905dd343e16582c5209933c60ff8201081633c2686c5ff0f8d285e3698ce686df343450b836f1edd285e1bb8a172091343684c8a171ee1341e48a8869057e1f1a680c1ff03fa1e441934cff840e0bec81145418c02150267ec6e318c20b141618f2c99f3241c8ec483390664d1a67ac79f03fe393a2c9c1ff03fa164a4f1c6c323cd250e0ff81fd128518ce4f1863320a608d47454cf181c20bb2676c1ff03fa407c820823d202933a60ff81fd064e1c74814906104624252671c70b19bf39ec11a904899b7080410183e327d646d41e44633848e08c473b44a1894218ca66cc1ff03fa335e8718e431f2e08d47c14cd582ee087a668c1ff03fa3e2c7d082370462))) (q (ReplayFast.packedGroup 6 0x22247f790050272209401b405180a24bf472b80531f6603fc791806f2499014e02892fd1cae498c8678f2301f23b5a028c0530e5a014202ac24b1f85014697e8e57000e3f440178f4f00723ecc02a8f2300a2015c446880f00fe094424a8d9480af3ecc97e8e57054a09447e1405580a64bf472b80071fa200bc7a7803909f23f7423f805700fe201c8c7867b00c5014e97e8e571fca01540298fc300ca001c7e892fd1cae3f9402a80531f86092c7c490cf09c23b5a02acfe51cae042c08092631f65014e97e8e5725623d9c02980071fa212440178f4f007201fc403918f0cf6041a017c6a9005e53dc72b402f805e3f940038fd100aa3e2426f84e11ffa06cc76b42db80663f0a017c02f05be130c25782db1fdd0b7e6cf802f0ade23fc16dd2b1026d0a960038fd10f461e647f78cb12009041e3cc9004805f00bc019c79f201100be7e192fd1cae041c79182a51fca040401780071fa212440288033232e117c7ee42a5a5fa395c7e18251050f1cb47d94107a5fa395c7e1802f1e29018e802804f8f224022017cd3b1a7a092c1288f891f66012c97d957b05b60d448ae4007809e395c0038c9d1fed001e0318f89009e395c01782491f66001c0cf867080c7001c03193232009018e017847700c63f7434c804f1cae12fc7f781071ece4a2c44b88eb25a5041e0278e570326001a031c04f1cae0a94256802f1fed013e003804f1fee018c7c493171f86041c7b392b1048f08fc7cf4107800e013c7fb84bd00c63e2498b807b02ee06ba032c2511f65018e0278ff700ab091c0328fb2809f013c0178063096e3fbc1218f9f231a3f7434c847700aa4c740398543112a3d9a031c2431f3e463401786b700f6001c268824f0aba4c747c4405580aa09547d94055800e013469d8257049e3f0c4e48f88809f093c7c4402f800e00bc7e1804f1f12093c0cf8e56809f1a44211402f800e01341268f890d224c640b5821a800f01547fb80071f6600bc7e1804f04ae09341208e571f123e7c0218691043201a41438d9a809f00bc7e1848700aa3fdc25f8d92805f121c0038fb300aa3fdc7a78d3b00c63e7c0d28e57097200bc7c4804f0d2246344e48d751fba01bc76b848b1e460b7c07c81068973121c0d28e5700aa093c7fb406380aa3fdc8b5848700aa3fdc12180631cad121e02a8ff7090e395c25c8fdd231a090c7cf44bb849e395a25cc4871cae01547fb84b904ae3f0a25cc0551fee1a647a78fef090e395c24f80071f6634ec1278f89009e4c6c802854d112a090c7b38f9f00e62722243cfef09723e2425d8fdd00aa3fdc34c84870ce609347e1924700aa3fdc34c84c1a516368225dc4b91f1201547fb80071f66010c25684bb098209347e144c180d6023408e82371f3e47f4a6188ff25b634da243c043000e3ecc02a8ff708ee121c24c8fdd1fca12ee03590968973001c7d9947f1ffa1a446ba8ed709c63622003c0551fee12e4003806184a61302003cd991f124c7402a8ff7097223e425d8fe5000e3f747f784870d3236647c48691009e367421590050cde1ae447391e900c236860cc8f6691f3366447c4d9da37a086a003c4b91b32001c7c444b98972395a6ccc05504923fda6c4cfe5097646ca25cc05504aa3fda02ac0651f6601547ee82a51cae36846c4405580ca3ecc02a8fe5097232748d98e571b13091c7c448f9a3663e2202acd9d00aa144c96b4107a6124002032c72b201101567a7810700ca01c40378e571fba3e7c0178d991f1208ec7d980211fde3624244805523ee23e2083c1071b3f00847f74d9d8e224022260c1a51f85041e2608f891b423f749268f9f1e9e367472b802f0912367c7d9920100ab433c76b805500fe041c3968fe49b43013c9854d9f89823e246ce8e57249a08ec7cf4d9da49a3e7c6ce8ccb1f660e4c11c8fc2898336647cf8d9f24c63ecc260824725da395a260d2631f6613041238e569b3f039478a4d959b2a3f0a6ccc2311f6636646cec065023a4b926ccc2351cad36563d18fee8f2f1e5c8024d9384ae395a338cfc3049a3e24a3f8ffd0ce212fc2628fd119bb137c7f24671849a3e24a3f8ffd0a9612ec86b8fe509c63b5a2a5cfef08ee3f443388fdd0d3236347cf91fd2002152c7e1824d1f1251fc7fe8cdd11d2239c8c791e911064a2c7a78d9183263d9a2a5c6990332067c7b388950a963d3a6c6c699046e09047c48fc30856066480287458e8a3d9a338c47709623f943388f9f046e3e24a3f88ed89be3ff2338c67123fa465c80082b90d2e138435c8ed711d2239c8c788ed11061ba47a786c5033e3ff47e181b3049a3e226c4c06d00e204da6c0c6bf2ae10bde36d82f69aff1ea42c687ae9acf0c4c8b749eb83d607a42ea89ea9a8b4eac572402b837a16640154d4187ee17fcac94d1387a2474a32ed431263a1972680c75f2626327a1bdc3cd06f529861fc8a6099fb0be46b349c38b3e270a14dc00105351a7e1f0869e99e306eca724ceb8c0233aa011c6150045336e1f1955e803b005400e466b876e19aa665c6852af127be1d989ee866b0f6c19a47c987be1f222e6c3f90b9931760dd949698ab0fe4a46437b870e0dea625c3d72ae51e1e308878694c30c04a3a44b5a36e12d2175c6ed05d5219e1e688669467000471f49e387ba35124e4c0012621222e2e0888a937f0e1474c49a9870a) (q (ReplayFast.packedGroup 6 0x194349844f19ae0234035819926f5019605f962b042901860fe801f002e01a2018c6fb00a6011c02b85ad06260c6402a80650ee603ac6c087af0ebe4c9407885210e4e0ec40188061124903c639886650f0d03ae03280570b5a14dc397877d0a164aac169856308ce11c4650804d1121019602b85ad0a6e18442c89239237a1eb43d584710e5e1d5c3ad93250f0e018600b889080af14dc2d6861100ad011e0298313062e0c6437d82dd01e20b64170804700c201942168d0b046e34c2032c6c300ed01862d68657002e080c0fe853700c21b0c04680650792115426787990ad2158c0e7834f07d901966828d09046a30c2030c1fd00c251f46824061802e080c0fe83c900c2018c032846700d1019629b85ad0c221644321877d111652641f640638cca1cc2030c01703fa1484034404780a60b8416c80f101d60c4c18b83190b5a015429b806508ce011c3ab875f124a018c3da83b100c21c8439283ed01f202342f180150086159419885dd0791011e032805301e203ac18985ad008e19441d887210e4a178c2b48577194203e67c58ff9049e396205fcca1011f012c2b440478b5a014c07580f100ca119c16e831300aa184404792410ee6147405f86910ad2012c0239338817f0b7418c85e30d7e16b42b4844f00d1023e2d6858f0bc615a4650808f0f561cac3d4408f833201d666b872b0ab5019607880eb00a60b7418c85ad00aa1844ad785e300ca249428e85690d7e1124227869100d3023466b40658df609a41d840538df6184403280e500a5019629b85ad05e2015e8c6803926f5015629b85ad0c2211bc8c8405381e203ac02a85e30b5a1bec308806500ae01a42f185ad00a606ac0d8858f0086010475d877d0efe347a034c7830f1a1e242b4873925ea02fa032c0f101d601542f185ad0a6e184492085912472334c01c802900ca066405f879f1f6a396411d8fa080cb06c4b1c80430ad2479c3c88fc51f6a09147c540638eb61d7c175932480c314dc2d68611037217dc027815d242a4a142b284d50b22464446b40578a6e16b48c691912405015637d81ff2a820bc41d583b907760fbc20280e500aa01840fe8e871a92015a030c5370b5a184423392390d8651c49bd86430e72064c3be82d280af195c00b8201003e07f40468455199a55641568e1d1266250464b892680ab195c00b820103fa14dc2d686110a4213e4279811f08aa17c42fb955909420ab44a28cab056d014e2f1964f0051014629b92ab28be1e1a027c5f702ba0b4a023d0110d9900e68c68464806f4e3494a87ca804f083c4aa402180b2023c95e4007800e3f440108ff7004e11f424784971fba3f9472b80371f66463403a8d58806f00847fb80071fa2009c24b8e57092601847f740338d4a07b2013c0331ffa00dc0138e56806f013c7cf80211fee34ec69e825504ae093c7d98fc300723e22013c02700423fdc00380471f1209241268fb3006e3f0a023c0331ffa013c7cf8069004e011c80080211fee34eca3f81b30d160104b2e8fb31dae086c3fc82530d6a3f0c7ee8a33196e366c1728f22809f00847fb8243046e08f472b8f8928fe3eca023c0211fee011c7d9804f1f3e090c11b8e5728fe3e22027c0471f6600847fb8d3b1a7a013c01c91fd09763e22023c0211fee095411e8e5725463e7a019c0211fee00cc7d98255047a09241298e571f3e3e247e1842b200a009c0038fd1254640040238fdd09623372023c0211fee1a5c01380071fa2011c7f284c51fde06643a24047800e137c7e84033804e001c7e880211fee00cc7cf82431cae152c2628cdc8067009c00380211fee013c0198f89049e395c01bc1a50a9500ce013804f000e3f4469d80371392011c019404f80423fdc7e186711b2500de0108ff7000e3f4469d8d3d002201a472b82571f8600dc1508032806f4c3410a8219069a193c16b8228804f001c7e880211fee34ec69e80271cae095412b8243049e3ecc7e18f9f1f1200dc7f280391ffa139476b80470542049caa589c880731a2c151947b042e00441a9930e806f001c7e884e11dae23b40108ff7049e06cc7c4402780423fdc0138f89049a3f0c01b81a51fdd00de0108ff7004e3e241268fc3033e3d3c01b8fdd0d32001c7e88883110a47a42604027806e009c7cf80211fee001c01c8fb304a601847e18fef085606640cf81370ad204842cb8c0c8073442c0038fd11b2e04a476b84e11fc900de013918d1f3d00be01f8193005204fc2ca4027800e3f440138f8900423fdc11e8fb328fe3ff4017803389ca3b5a017c0271f1200847fb82411f86001c7e8802f034a3f746c68fee805f00847fb9639024608f47d94027804208dc7fb4021805e3e7c0108f890066009a010c04f1fde1e8c01b8e57009e3fbc0cd8f6700a23d3c09c80071fa200e40108fc303ee1e5a028c0371cae013c7f7819b1ece00bc7cf931706da3f0a027c0371cae00bc7cf80511fba00840038fd100a63d3c02786772009014e0178f9f006e395c0288fdd0d4200840038fd1264640142a488951b21014666593310d0a07f495d86a7255a0baa010c0371cae001c7e8847700423fbc246847b1fca3f740288f890a5258e2028c0071fa200847f7848d1fca00bc7cf8231050d00de16d8247005f4bf472b80511f1201540288f8925fa395c0178f4f25620a943d187991ece) (ReplayFast.packedGroup 6 0x21040f044c188ce49a4a9444bfa81207841fa8a34897b1ddc91c44bb860a0dca25cc08b035112de1fa8919107221e464481e106e23712258c1b7086a10cc3038c6710da032441c80cc895f119c63344a1a6aa230a247c61526f5121e30b87d288ff0fdc13183cf198908fe8728ec5047e420a23dc47b220211fc888447b892e122c878446598362ccc8bd8bf688bf351456f4457a28224546bd444f989a10ee8c58d4e802f01542fb81b908ce005a216c0550c2217dc0dc85ad0a6e164491c801788e201dc90a84d509ae005a215c433086a21b2211c07111ed107e0aa819c848b08cc122904c877317fc3008b7487430e84140827f0763519c0e4439f860a47521c0c3cf1aa90db62f98bea86a7048c139809a8097012cabd435187d6075a027c3b522e5005e00b804e805f005c017402b802e00aa001c01700050d3e00b8c42808b005c02242a7802e0a9a1a6c01712f5067600b819c8663005c4da42f1802e26c2177c01713590bae00b82ea85db005c4a742e5802e24ea170c01712610b7e00b892a82b7005c0ad42dd802e249216dc01712410b6600b88ca85af005c3f842b7802e1fb2152c0170f3507c600b81f08547005c3764287802e1c4a134c01718b9095600b86cc848f005c33e423d802e19b2101c0170c6d080600b838083ff005c31841fd802e0e7a0f9c0170c59073e00b85fa831f005c0c741b3802e178a083c0170b3102f600b8584808f005c28e4029802e00a2012c40d0451007e3698a66802f007c11e8017039e1faa00bc01f26da02f400b8025003e07fc0fe823d064e07cc1008a01281628b4023808b14361c7439482af139e081c28a8f7e808f007c6a48046817b005c00f81ff03fa08f419381f3040610ea00bc01f26da02f40ff81fd047a0c9c0f98657002e1e743c287911d0e0d8c5118107128618cc2a483570d86115a083c3ab003e4db40ff81fd047a0c9c0f9820103261c441b782ef036502f61d5801f26da07fc0fe823d064e07cc10080bd1a920fb413c871105da0bbc824822113d902f600f936d040200940fe89e5139e08f40f98d490db633a2012c01f03fa08f40128247128202f41f583e904a902f6012823d002e080c05e8107003e07f411e8247128202f412ac9cf1a7e28041038d49203102f600f81ff03fa08f419380bd03e5091e00f936c817b1c749f54025847a009413c82ed003e3492012c01f002e00949b689cf017a25044b88309014a350a0d9c1cf036508f60f9801f19e9085e0e881d3075607de2ea81ec83e7007c6bb41cf860e0bb20d9c9ed05f60bb20aec575215504b61e68d54823f1bdc39c410bab3a234a083c1632a3903e61e68d6081d73bb486c84e321cd01d6a1c8997223a125c75b40519ff208dc7d0401f803e07fc0fe805100ea048c2ad407581d6007c294812d00a201d408580eb003e14a418f81fd023e1c5407c8107046e0572083c1ff020d057688e8f0709c6448a09fc233210504de8729067046e40b208fd2ab0a161cc40eb81d325760fa40d08cf70326512c6a490be8217007c18e866480eb007c18f831d002e0094062810b026e009400f831d002e0314085807503e5042e0288ed880eb007c18e831900ea02b44e2407580a2007c0ff81fd1f423e2c6bc823720061c547fc405180ea03ac00f8529063e0c7418c82f903fe07f438c87250e564aac08581231aae49d408f8137027e057402895e5138905761f983f5134104fe00f831912d201462718050826f273c0568970823f075c0e983e903fe07f40cf8d491dc9042e3958cd880eb007c075852903fa01d4091865f0dc61c6438a8d731f1608dc7fc4107a10a41e42718ee682030f748ec86db26bd03e67bf8edf09c64112078ca4f29b2405c121904281d7007c08e807583fe07f403a40698a32475a032c5191aa9014e3008c8e803f014c3f1801e80c74d949d5405380a6007e0fe8f8b03fe3e8400f855b19a208dc7f38ff90e424b947ff84df1fa5014e9d8805305f2018c51683d300ca0c4c4fb83f300ce106c5078879071a20b440e8a53234617944c64065a762018c02989df0e5607fc0fe8067141e35241038ee50f12261a031c72f0e5607fc0fe92750a32014a030c5f50c1e149431f405782ee166a029c1fd00a60c6c4998057127a081c3f18f8a80af014c1f083171272088420f405380a624e418980571266005c0128061127a081c03180c12851018e49e86570cd207f4503894a80c332d49f6405780a624e41898941126623640f9405392820fcc15c83d305f207f420d8879105a4514190805303e6320c95a81450e9a259449e8c4b200e333c3c4872b130d014e1f982f903fe0fac61c8221197a195c0ff8017003e07f466b808d03aa14848dd927509be3e42028c1ff03fa3e147cc8f1f046e0b2c7f987151ff5011e0ff81fd0e1633f466f403180aa14dc2d686110df6014c18c804700621b0c39686bf0e42143428592ab07620144492907f265a3eea028c1fd0cd2005c0ff89a325ce133c3cc8562806314dc30885ad00a248e4029803124820664023805700aa0182027c925009d018618986fb00c21cbc3d2875f264a335a030c50d09aa0184695806280c324940328cd680a300c40238053062616b437d87730f12018403180510e610186308805306260c6401885ad0f061dcc02b80550a421c9c1d880610a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c43888d10bfe10d421986270a2614b4436891909831f143e387630dc61302296c4310a591546438852d88ce346a279c6150a6e17dc0dc81eb229228340c783bb251112a636d85b085e312a4279852d05e215442ff843508664b7c2dc8d268b070624a299455042e0ed41d580dd225a57f40ce4563a34650a404e84e513b915462ff84350866154496f89b9073a00b436d89dd0c7628a41c5863285e314b427984a905e112860b9809d0172161c2f942f182e6297c17885630b0626f40db860702e6328c250866980ce18bc4ab4583870a1f8c112456382e6297c1788a2f0ac626f41c386371421158e1fb817314be0bc430381b70856130c48c8371276d0d3630381b7086a10cc43842f182e60bc44de8607069a158c51745538c0e158a1a6c17305e226f430381b7194612841c785b91f790bc60b982f1193628ba178c3f705e205140b983d3083221e4456834d02ca29521a6c42f086a154a178c17305e228bc1a68a5507a6160cab58a1110f20fa4033914503a2255c3de80b90b0f1b6c4f042f18c2a10bc2188815080e43e404981ed05e201247e585871f8d0d3630a81730cd20d3451746698bee0b4c3a685928afb14644ae452d895214b40b9857d0c17509452f457d8aa2509481b89b88a5b12a42798a6302e629a4305895d0a3210bc219857d013a13a444f852c8afb182c4ae857d028a074487c83eb146a476c4f3457d82e629a4305895d0a3210bc21a84330cd2139c45088a3115e243c2a98a590afa56c451a466982e629a421784350da61b6c4f383eb06a2359c2fb89fd14b2154c45588b1228222042a089c10c76358c51a463b8fc60c6c96a460b82e629a421784350866182c51a8a4b138206dc30088a91186228c457863b230e43e42fb81450aa6296231dc42f0866027405c84ed0db6279a305c17314d215444e0860b14b2160c50a8637831216e40b18a488c17260c4fe83d3264e57b450a89e7070e15fe8ec82fd2b8515f62be89c10c2a0d322bec1730aa229a22bbc6f1090513ce2bb897302e6263c27985ff0952262421a843325be06dc64d89628aef05cc4c784f30bfe18dc4b184a9131210d421986fd25be18cc0c4837119c91546300863689e726542549425131112a621884a90aa225cc2bb89630afa2654924890302ee13cc3ec8df10a0a031a2bbc1b702fe13ce2548173131e17f42794551895205cc2bf898e8953154425485770c1617f431d8637125e15f481b895c8c7717f421784330afe1464310941f11a6274444f83eb280a13a22bfc5fd086a10c4312863311a222ccaf983710afd182e2bb817312ae28bc305862d93c21b6c05485f28c1705cc8d18a5502e6160c30545f3885e10cc26a95b08afb180c21a84310af915de2548173085e10cc87c809d0aee18b427686db13c2521405d80b314d217cc30189bd036e05fc279462d82e6227448a896d190229a22bbc4a921f2027421784330bfa18ec3168515128e52144ae85770ec60e54332c5c913fd18ee2fe90f9013a10bc21985190c5b13a444f88d30c4112a60b1816502e618b40b28161085e10d421884330bfa4b7c6938d150952346a316c62d14a915462a891a303aa50a41d683ab016a02bc318809d02e610bc21a84330c7626f44f081b70c0a1b6c438889d09d918ee2fe86370cc918c6380863f05b207a22a8c6310aa205540b08145085e10d43348553115622cc332816302e618b40b1815502c2051421889c302ee18ec31f89ea8cd305cc52a89b30c7e240c52c876d0aed15460b984350862154452a89b30bfa19940e8821707d605dc4ec857f117247622a8c1730cd226f42a880b5015e19b42f98a2e8aa305cc217843527da074450883eb0ea627842a891f1195919b60b9842f0866027405a80af01720b644f08c7f0db627e42768d33283519a62fe8435086219949f681d107d619a445a857f02ee085c2c189a48cd310bc21a88ad228a15443a991d91395199604e80b5015e02e432f82d919091396217843309c9197e217843309ca2672328c90f23b117ce16c85f2895312a422946318c0a06dc0b9842f086a10cc32893ed18c60274438889d0c6e18c44f04657885e10cc31889d08ca318140db8637094305cc52a84a1142118fe06e80d7005118ee21a89b31e3a269231cc40b047a07a2250c42f086a10cc3a984a08c6f10d421981b725bd15de2fe8435086257cc2bb87ff0746503a319c3d3086a10cc26383a325bd18c636d84ec869b0f94203834c8c5b160c508460b80ce28422fdc7e30d3d17ce20381f72595178e3c793d48afb0ff43b6857d0ffe503a2eec4350866180c43844878ec6121a2bbc435086215da2dec60b0fc24d122ddc42f086616f22d8c42f08664e5c8ec459b8bea18ea279c435086213ca2ccc4c30b2315e4644458f881e0a1a2c2c7db0c1a1bdc9188525186a18e432186b12841160e217843527561d4c8f942839f960a0c7284173a75e16ec2e185b10fc205ca2bbc42b264115d60bb8c8482e710bc2188fdf1fa6114c228801102e5158e0db843508665054b39455d82aa0b6a2a5c4350866180c9ab8c808a931db4003451d861a0dca27ec6d30e611136233822d257e538429d853d0e2213f4151844d048d13ce21588b50afd13968ec86db09ab243c45184ec899f20b432444c5886a10c43b68582898706dc21a84330ba6) (ReplayFast.packedGroup 6 0x17f4290859d08620ca404589290a323784124862682a3003429082f10b3a10c42339425132a17fc1fe84c102a224644b1842b031211346f84367841238cc18e8ca0849310ac4694231923a08364528c4c83030324289816da89633da0a8c5ff036e100c261842b02ee2464a668596824311c4116410383aa0eaca294017885a005ca22822c803f18041e983f50c4e106c08181e2801b0484178801f02da30ac0b1818104920ccc325842f001a00143228f431f9e05442af88fb0ea90606178801f024205b49f6809d185629640b183e9066610bc00680050c8a1d341e58d151e8605442af88450302534c6568a2513b208342048f7d054244ea0c0c42f086a10cc483890f10e2228c30f84e882db167421781810e9a08c452c87d51fa60d9c0b64231885e10cc8d18ca328520274118841d121e228c27684e90db61464318441da9a632b44e84231886a10cc0db8601115221bc451891129a6195a0c0c59d086a10cc0c091a319460594a1494990ad2027410e82311452195c51a85fd0b46227450e8871089206dc10089aa846317cc36d89cb13ce1f548034181885e10c452c8a090faa3f4c7ef931d200e1fbc256918d0ab50486178801f0a86169409081810462509451a900f148d092698e839306c508c6178801f0a8604840c0859d046209221e5c04908b10926a128a3519360e544e081ab0c0205dc1fd84c284631d342178435086605140b183670aae345445588af10e2243430093ab134a11cc50a412185e2167c2d2801f0b3a10bc1188121028a058c0a78a0b140a1ddc3ea86c31fa60d9c3d2414f885e10d43a993ab23e2155a090c2f1003e08c41e9859f0b4a150c2ce842f001a001421a84a9120e24344878913115e228c44081210aae129c0a7816d1f9e0f2c98e8f87067e092420e416d896e1a340b691bb08a21cfc0448049036207440e98795075617543e744b7885e1f547e944a78c9610bc32386451042208c47e88e90ede1ae400383cb0e7e05b43be8fd282db1a348dd816d0ec10f2e21784311fb63f3c1e58ff4824316942178435086210cc3a687530a9a04846608f4510e2187c2748f47013a129c9f68a048953150c00286470c8a10c48ec87bb27561d342a681211e8a4c7479f820d108623a435c8f4b079712ac413423187a6150c2ce82310f764eac3a6854d142a058c1c9865c846310bc21a8907121a243c45788a30462279c1f583cb27da07442c18a14879710bc219809d017215f427442318b3e298c2d28a470826167421a843309ca12a48ed809d0c3e25749f68871096e022c1184181879625b4531859f14b1007e17881810bfe007c2a985a30b3a12fc8d18ca32852027427289d10c62274c28c8632897f17fc00f85530b46167c2ce8a39097e15442cc85a90c671b0c79945518a2614642a8808b190a309c0c38183033918c68d181d5285224d44ce83ad075602d405786308b631ee40ea45a9944a468c25489d08b33328c25487e318b227622a9c435086606dc9ab85528b0705143a98556803f17fc21a8433003e26e40db887110da234448389191072189c9f980cd0a261b8c06492ab0a3247644a98ca713b9007e00f8a291496254c2ff842f086a10c42198519189a23444698871113e346c68a8d2109d2129c04e8ca30fde43e200fc583003d158e36d8ce6803f007c2b18a4c803f254c2ff842f0b4a28f4045801f0b32345200fc3d307ee10d4219887110da21dc4838919072e1ef43e3852f0d860be400f45998012001432386450862346c61784ab00fe34b4406929c8b0710bc21883a71a3634542cc8a4d0b4a160a2ccc42f1a2a30ac8d18a0b13ba08741038d028b0728f425385191a41154e20185988aa3254c2cf894c897f26e42cf89b2879728a42cf8a24874f17fc21a843310e20bde4688c4c830317fc21a8433030207548d1942929320eac1e5809d0e9a514c3dd890710e206dc32f418185e216740c085a505ee326c0c4945307de18dc1d38467140a2874258c75312ed0e9e2ff8435086210cc2cb87630f8a246468d886c8747024c0d49155007a00a217bc5a50bfe16741d183a702c639bc9f6809d09620e3c0d581b102ee062c01e802901660bdc20184c285ef10bc497899d0a320bda258d1570baa175c73784bf096226ba25fc5ff0f8210d421981b7080621b448c88390f8a1d8c2ca8177097d12c69f6809d02c6197c1c980b3008a06c21d3c5ff074e10d42198a05135e4eac0db939e874f17fc1d388d1120e189c9d58513134a119c25843a38b4a16741a4862f07450e9e21a8431086615421d1c42f08620e8c0db8d1b1a2a08c425689ae874717fc21a843310e221b448389192756280c4d28a0529a623d42a9874d0ec60e144fd434982c639bc9f6819d031602040d44231885e10d41d1839d036e0e9c4d289ab27561d4c483890d10c2217c4578557028a06c40d4838502ee20741a4823106f112de2c1945502c2055431f41818bfe10d42198181096e289464d89b3036e21c42c3c8d10a5b145431344b78bfe0f4c29684b7136514b61fb85ff0c6e28241c3841910fe229431395e70a3625320c0c56f05e216742d488bb118220a44758a390ade17fc217800d0012191c32284310a5a28941e984b7136606040c48f5f1ec212ac35c8f62896f10d421981b710da12da296c5ff086a10cc64d89b3036e)) (q (ReplayFast.packedGroup 6 0x1894313859d0a26145456487e313fe1b0c39d923f0e721aac0f942d587ce09845558ad708ae241c41582f90c46320c6c592b5013a0514369874d05660ef41b0830107222b02130cad7061e0b5454e82610cce0f2a198c7630e9a1eaa05fc215264a02fa16acad7061e0b5455b83d904c20cc456089012756468c5674331873a0f1c56a42d583a62b041e982f904c209b417383eb1202058c1c994ad29a61ef43a686d308c60cc46b3426194f6098456083d105f2107454e826d05aa2adc215917905c60eac63291ad10ed10ae20188791991107613083cb860e2b0216ac3d108060f9c8bc8879197d098653d840505f20f7c16a8a9d04c20d3641589071852362a187cad7061e0d3455b8ac105722544002860708060f3420d8877122a1f1c3e2869b1a2230e43a7875112090f1e3f381dc869b199c1a6439d862e0f64202860704da46b446889070c4e1ef428986d30df631421a6c005061e2adc15c8ad70806254453d83d7069a2b0420d887710f245044169409019a44ac8868147029200821a6ca7b15ae0b54177430f95ae001415c8607080625441ac8ac1187234441cb867510ee24543e287c70e7a4a02177c8d91539074e18786bc8397072ca088ab683970f4c30687d7070e371443c914527564d1456740f5833a2332002c39d03960f1c53181d3000a03d40da843508660bbc52385a325bd0bbe1e5839d078e074c0e58005069a28d41e882ef01ea06d421a84330a4221c441588d10392189c04e810912ba022c61343cb873a072c1e381d3000a0d3451a83d1036a10d4219887110ee356a1e3c1cb073a0bbc002834d146a4cccaf389fd029e2572124c82b11a2241c124439da06e0bbe177800501ea06d421a8433073a26e42fe941505de00141a689ab074f0f444ed439d85de072ca1289c0869b0bbc0e594851382292c4ae800501ea14642dd42f18d060a9a177c0f50c0200140da843508660f7c2e9886f085620d448888d3049307243728626845f16740b641cb800a0f7c00280f5039620d40e485ff086a10cca2c88d30c4e06d443789110dc907fe372910c83e31d8c0b641d381ea17f42ff8a628397001407a81b5086a10cc2ff85d282e70e4c680416f8ef21dcc023415b8a6e56d207ac1cb02e600140ad8a2f07a203d453481b5086a10cc438882b10ee241c95a87bd23b21b4c4f081d3137a31940b781c922b627e404e8343078e28420e9c17302b628bc00281cb086610d407a8a69036a21c4415943312ae579c2a58a5e839705cc07a8a690c0e180c4de8a5f2bce4ccc4ab81cb13f1073615181f0839705cc0ad8a2f029e00120b7c00502e6056c51783d101ea29a41fb81b5086a10cc438886f0ba621dc48e8841083635f43e3415b8c5e05cc4ab817302de297c00281b502b610ac45a81cb137a05cc07a8a69080e18640f681770989072e219843502e600140da815b02de297c2e988411add05be0b98433086a03d45348005036a056c438882b0ba62104437891d02de295429b8c9b0b5e26f42018d8509860334a2089f902ee03244f091cf0c2252fc2ca415b82e603d45348607137a180c0ad416f800a05cc0b7882b2ade19a4508416f82e603d45348005036a0d344de85dd02b7326c52f415187a205fc3028ca881eb40dc07a414f87e612ea07ac173137a03d4302860a81eb00140b99485145e10cc21a81b510e221dc006c3df07163712002c173000a03d44de81b7029e297c006854b14d100363ea8173000a263c0068a5505e2053c52f896d145e03d44de81b7086610d43028871120e1684520859d085e10c49d594d314221d342a6816307261ebc7ab84ab1eb1053e0b98005001a295407a89bd131e0bc42ce942514d20d3448393ab14220d24033895681eb05cc002800d14aa263c07a8151145e053c0e981d10baa0fac1f489e1142213941c380a912ae11844fc83f305fa20720a7c14502e600140068a55131e053c0b18a1082a300140b9898f01ea003452a840721f2461c2ea91492a7205140b98005131e053c50880e902b503d60b98005001a29544c780f5028a07348ab814f142103d60028173131e02740068a5505e2167407a85d70baa13944f080bb01660b640fb81eb076a050c1d140f5800a05cc4c7842f086644b467d83eb142227843a986db09aa32b2006c173000a263c2fb800d259628bc07a89570942074a07ac173000a263c2fb800d259628bc0ea83eb0c5901fe0e5816f09e6000c0ff8071091d00360b9800502ca263a004c407072a0bbc1434005801a0bc42ce800512f2168c2d2898913021844a128537132a17fc00489292bce258c64c858680130034178800512f2168c4c49425132a16944c0803112d610042ff85370a360024215839d036e258c64d839f12e5002620085ff001a0bc42ce891910721f142a08763246e258a002c00d085e1484361815113120f2c2358469000a002403f84ad1a2901fe00681b712c60bc42cf89810d86167426984490a3208046ff89950fc63ccc4b94009801a06dc4b1852105e21674494808b01ea038c60f8c27026608bc86b8cd6800b00340a88989000a1f542a58994800b092436183cb074e11dc0048005083a01fc72c441d8c8e191440688eb0d723fe2124c00d02a226242fe8249122d0e9e006842f095a022c4948fd3001a1f541d389948797003417881511312) (q (ReplayFast.packedGroup 6 0x31a4b3045579182155a2d4c87f114a40dc6268b308ab72d643a98b708a971e4c0d84421a2ee4eaa112c0b30bae0b6c16c814281ab089406a831726d90abe1ca84208407152c2ab40d5980e08940e5851904062d8c30080d514b62e6a06acc070396080c5b186010a32189c46888d3105a45143248b1b07d6156c60480d507262f8c9d591a3180103568a08915191250241898d1904da0dc484d908f0e521c8c2909093055e2fec47f91b3221603522adc3131bf5080e6298c09189a234c41691450c92476458d8b9b07d6080c0ea8be32756300226ac82d1c7109ae187826b0ab510be92994408543095caa8429f84422c1214bc297053e0f22112c2a103960e54112842f0b5213545ec8b2f175e192469784e889ab521426a45a983960f8c18d864d09aa2f645978b77183a1666a82864889ab14642cc8c4d16f22cc45ed80a701a213522ccc8d111a645044168649160a1504573442f8fc60e5465183e527f64dac1da831b03ce21442178bd917e62ebc60b8753299d10be7e28f8b0a323f9c396824d1ff108963f183950396109c11280c30fc63b6405480a715ed0a860e58c07178a14641508b63085e18041ff80d119d6302461e8b9b05aa148403e8bfa8543301c0e58bc528062e6c2cc82a116351666324882d11a6313481b8c088543072c8d18c0107d614645e2903718121004626850f11a62354371914510364eac5f1816327da0e4ca9a86ef06ba027415081112b9a316a2c1c163035515f630383f507a630e4688841b0db21b5443b8915276e4fcc34d873d0ad31ba4478855a8aa31d54479855080430fdc1fa8b78800b00140104223800a088a007c005001d00ee002803a8abf00143fd455b800a23122abc0051191154e0028cb88aa30014463454b800a1fda29cc3f507e62d32279c7530f7d13b618d864c89d30bfc13189e289cb1d643ae82a289ab44bc31144c5a5b614e412a42118422030490988a68987476c5d744bf9ac60e5c5ed44bb89ae357a1c0c30b070112de60484ad8c9220b44698c4c89570c94b0044a98802576a253cf0f2c0112868ed8bb088b300141ee84030c4e143c46888d3122a45146448cad0f7a1cf434d86750dae2372228c51305a910d61818bc485ab1f5416a405387a6014a219c3d302130c3463440fd877e03f407dc0fb0212584a032c3d3060a0192218c7e326a110be6c282f7a2820bda215d3f7044e01cc96444098bea171c9e7439d840e0e2481642ef922a53320fbd53522ae4fb40b185d701660b640fb83b502860b6a15dc8391076212443282ba857f1dc41754261872652b20e5c1cb04c22b5c2ff82be84c3098415fd3b115a909861308ad70397072c81b8a8c84c3098400282bf15820fdc0e58a8d12a253a455582ef0a26145456486c3060259e445f8c390cea21dc36a8915276e1f1c34d873d197223a4969822129b63e5a177c3d308110afe0e58a8d0c760afa130c1cb151a2a741778ac104c20fdc17e8c7685df0afc3f18a9d03962a340f78aab04c6101c96a82f90db604047ff86590e4254f402842bf885e2b5c1ce8a9d14f60f7c0da81cb151a53a4555840105de2b0421585130a2a111c564891910f21b0c3e387c50836106437182f9057e1cd43698d8b120e0dac43442ef8fc60bba217c7d505df0bbc56b81cb10222a32215c3f314f60f2e1ef830123a90bbe53d83df05de0f2c560842f1aaa189c21582f911a6236c555882d228a22048bc8c83256a31941f38343156d10be1e58ac114f614545648447123221e446993b718ca18943b183850b3a1952215ca7b07be10261808d5487970bbc0e5842715190e7646c8a7a84c307bc55541cb8396180456a839d04c21f6c29282d5a4621bdc3b8880503e60bac35f8730839709841e58ad50c1a0b540e58ac108121f7c51f85e30c790b5653d83df04c2248c55583ff05aa2b04215914110ee10b6180841a885709844918aab07fe1f6c0f180c90dee1494955923287970f2c3ea8260879709841e583ff085a10bc56083d30856584c0f1851510724504564914510ee534c20c874d070a4c4a215c261085a10bc56086f707a60ffc0db80c9085622fc6888a311872489c43c874d0a2613642ce92db10da48d42a28ace885f0e74130840906364652216c26107960ffc53d83df073a09842158837158242e46888a311872489c0a2854d0e9a144c369859d159e185c37b8fbb0ad2141c398850d00e2271a215c261083b0ae437b923120060b141618f250bde3e821e5d19915550f1e17e93c5117d0e7613087d5073a2aac8cc8260873b0b545608c7d15390bbe1778a7a86eb0bf445f42d5a90a098616a8ad704c22aac303840306ea2b041cb83d3072321dc8a08915019a1f1c164c2c9061d0dd69b782d515ae2a741ba8ac1080631da1bac37504c22aac54e826305aa2adc54e820702010dd656b826115562a7446c8a7b26c22b541ee82630c0e0e443f1830f11a2241c3128cad0b3a1d346bf87af0d862b22187c403036e450448a837510d10b5656b82611556115c18782d5158209841808aaa85ab0b5455b826115562b5c22b890710560be49d58acf073a328c53d439d87c6188c6c5809d0da60acc3f1839520b10b561308aab15ae115c16a830f99f22a7216ac26115560b5453d830f06022b02187cad704c22aac22b88d105f2181c1c8936115aa) (ReplayFast.packedGroup 6 0x122e0c485b91ee653a42458789232e44641bb9072891716e486a837122321e1488a90d508e24844120907285e34c748dd86df25520ac48dc82f0831f14842338611089a063c074960e850711f424582828acf06cc2b347338a6e119c49f471d94fe45ec55d471394ee2b1c8bd8ab28e2313e4a2a470b837a5432026c043009a06a237ac1af1aa206aa378c6f10b4a0ee431388d111a6450441686f519322d84a198ae48deb2dd48948c048de31bc43158b6e8de317fc31388d119322b8c2278b548ddb0e1c66346d7965a30140a78bd68d6329b4542917b1515182e109869285e34b1c284426b88ce54a4a5982f109a108ee74a905b0476423a049c6012c21005ea12801680bf1484233860a802f09ac02f85f3002e2b1456685150dae2aec56985a50d62041403140178be6017c1358017012611b436bcc8d0d5111b623683d30bfe240436686270a2a2b1c9d58ab28d9b0fdc46887f311b51af61e9807f87ee17fc63786bd098d005e2ff85f300be09ac55e85150c4e234c8a286b900fe005c543407f84d617cc2ff805f157a145431388d3228a01fc35c44a584a2094c25246bda586234202fc3eb03aa09ac02f8ac515a617cc2588aba8d6300cc2f98aaf157619c618095c480bf09ac049805f03b209c42da86bd08db2a2c2588a8484e31d8c35885ff11ea24744528627123e220448c914507ee0f4ca6995b1083209c40db84d910de15141c38ab484e32a2c9d58a8483b317fc54386b9080619c4483405f8b6a017c0ec816304c20e4c2da876302de23d41388919123e45144408e6f02c60faca6995b1072e1d3436982f925820acc0598631008a06b202fc5b504d62a1c02f876303b311b4ae381d880bf17fc6618c890192247402f84ae8d7b1bd41fb85ff07a650246548839070a4514a69874d0d861eaa35ccabf27562ac2358c3fd0a011aa63548ccc83b30fac0b18e6f03b11aae2eb93028d534e3ca4c448f8b5a123a150c2a1047d0c0e1868303179112d667084b48d4f1e4c3d083608d4b091c29e86a1a50a08b234cc21305611a5e23787790b2d1a4629d85948d171694314447b88f63112342c00105691a0e2f4911300ed19f62ec809a8cf714ec3a5467787ee588a339ce2d045919c648a865c803f241c488891322822294440801e8cdf1464b09439f879a0e7a318c18b0c6119562d28c2483b3076405dc0b301750d960f982eb0d7e0d9200bc5ad0a6e005a325c62702b62342135c64b086609ac2f983eb03aa192c3008be7180a146432a426b8c9609ac17bcc4d11a2236c44092c32ce509ae32583eb03aa100c2f9860105ee09ac2a094090c4a1404323817711a21d8c18989152a46463468c466d88e2548a135c5f307d6075413c82f7281205dc06680cb0a82100c28c8c4d0a1e23444698915228a32243b1869b2a4609ac5f085a508ce2f7a135c3d927561eec3de8a210ea21d3c36a826a8c8f2ed43238bc28cd3313446d88812c3e0e5a32bc3f70bfe14641e986568cbf0f4c6aa465d8b6a178a325c3eb03aa17cc049864b16ce2dd42588b5c8c9717cc2ff864b16a60f4c1fb85190caf0c348ea464b87d60754325864d861a193232acc210c4d19361fb85ff07b2354a325cb610c8f4eac322d189189918f6110955a8c7711c42cb46338a2a4732318c185005118b60c28155035517cea9a85f28c3f15ec1e4460b8132062c95f45f382c639bc9f680b30052062c2f7c5b9149101fe1f585f70b5a0d4403f912c8bc7148426045dd86022a8a049c5d30b75008e2dc85d328aa0624a918023246e01c42eb802901260d422ddd453076a51540c480e905b61574a00444d8a4211322d4c6011006150229cc7630ac112de0618efc87630f441d8443583fa1f3207dc2f90e6502ee05d8028806f4ec401b80fb077f0be49b6423d87a60b8c6e240fb806e072c1868037047a14e407d81cb180e2c6c6e884b681f7072c21a8305160a2f645a680fb077d14e601b81cb0a720c341848b9a8a7300dc0e5830d0a7209b411e803705f2072c6038b630c02146431388d111a637448a08915228a302406693f3235a346406480ff0dc60ed496193f5231a38b42d48be307b24eac3dd8c010e9a170491a45a98a422fec1f5826d006e0be40b18cf307264864173835d2376300488584411d2108f60f785388067102c13683eb0ba600cc31c823d05b238ec8a44033830605540194539806e072c18681cb086a00da261c407097f1f8c9fd44a187ae072201bd3b1006d03560b481aa806f00dc15c80d5097e29742508b771ba215f460e44bf81aa0f4c0e584a1097e057c0108d52897f374401b44a183de00da14fc7d5262500de0e580d5006e2f6414f83f309422ddc0338bf307e634443a98c1706aa3074243c1d50dee1f541d5949a853f00dc06a8bd907e6072c0338bf3053e30741cb8879228a4eac60b848709430dcc5974487a346130a14fc1cb00ce2fcc207924902ee121c433403781aa072c25085bb07a614e401b815f1aa500de1e98539083621e441684bf0c2e1f5401b8fa128660a7a25fc3d30a72106c43f88a51a22468c63485190ab62dc431481630faa15347a844a1839640dc2d484bf10fe229462684a08b5340dc25f8879105a1774a1985a88bbb12fc43c914529a60f4c8d185191aaa30640fb875317e9174e1f595d48b77072c1e985391872)))) (q (q (ReplayFast.packedGroup 6 0x1b0c0c783288c971e243d085948c77465c31d822c8c8f234c26ad14509a90a861508f7e89ab4dfc26a461f8e8e187a31dd197252118763da953a8bd71c3463045e98f6607cc4f742d18c620b42214c4cd1d890a86769904d046e42ba128ce33232e134211dc3bd028615ea00bc0170bd617a42148395002d08e611d967f04a208e2021c0430f5d090684890b30482413a121d0ad213e1254740413fa15a42bc249909e8087132426880431c6904de09b813f0482093480b423f847e0a8474e824320cd04fe09f90428bd70c6c00b45e98fc6005a1bdc5eb06f516ae41c9141105a45144688ef48b1b1e3439d45878c2216d4361852108ce1ce439d95af0de607ca288d23f110d08e611c8e7080db485c036863a89773e2ca6e849f84663e821bdc5e90e920f2204dc0290176026a178c26f09750b462db8a6a8553127c2498ea0850716b40ad4271963e59ec311420d87be24647ba891c8113132402184d080bf144cb094017802e017c04440998e721cdc35d81f280bf16e41c98098802f017c044801719e64ab40e7831304da1874308803101e60bac2fc82a90b721de4237868324d21444385825480bf16e402f409984264ab4106809884271d7435f87ae83b30624a2a82ed0bdd017e04492ad0726017c0ec86c326261eb43ae820d8ef20baa0ecc393255a327c86d81d90ef20d920ecc393255a02663d487ad0eba1aec175405f8112005c04c86c303b2017c36181d905e102660448393193e436c95683e70c220d9434b86f308de46440c4818b013238b4391872f2a55076623380f3031f1484953818e82f721e4089c82d286504169c582d081ff0c1461d40d98baa1f22044c08900aa00c42d6853701b2509400b80ff0e6648dc3b1877305d636041c2828302262b1455e8ab114ea2a942ff851507be06d419287c32355022600b820d01b25094044848b0b72041423385210d8613440bd827103b105ee2dc817b2a45041600b820d011216e4a12848b0d62041430887130caa145435f86bb0c4e0bac468853b1931022600b80d9284a0dec10986a30b723fc42d2871d08ce148436184d10992022498e91bb1f16193ca7b80508a0f1ea4236c74d29a50dee00b820d01b2195ca12850706264e4a106c01729d20364a12837b041a084c35186470b72062434b85870802146438e850f0b4a140488d87630b2e11c427c8f3b11c20b2c83e437b8b7206242c380170b72062434b94250e26195435f858d0e7d0836a7480d9002e0dec2dc81890d2e17fc10686770a32189c468891511ea1d8c91b87ad0a761afc175437ba84a0dec36b85b903122914469846d0b0f119c2908a6b2a9a0ca429e8089048d11b621c85190d15036600b80d908da03fe01885ad284a03fca1f864b150e2b142d5815b0b0e2af2325c5370c22192c62688d111a6326441696708c972d9c5e4812d8a3216a207fc0310b5a509402f80ff020a1bc437a864b025a056c4158877120e44ac632834329a504b654485152c3e04b2325cab30c962a1237aca6d14ee192e28a864a8de304145488a7f15762b3417bc5150c4e234c46d8881047903fe01894250a0e12b4a1280310a0e03fc17b405f806216b430884670a421b0c02f95af0992112415140ffa84a00c428385ad0de2056c43b80fe8de32b745718515060a04b217bc2f715bd141e28380fd029e2d42283cb0900a62baa1bdc37b162911b606c85370b5a00c4a128017246e1d8c141811315622b1455285ff07fa0c941c4937882270fc41c581130bfe4edc48f88810832319479341139576044c55742838506146423684a78bfe1c42236cbe7163e2f246a783250712129a141c283089b17fc9db891d114a245a141c3f105060dec1c68c9486f7053c5df428396122c54089c22106f503fe186839681b3005c08985b9284a184417880d90d62122c32a86bf0d760bac29d8c99120e11b435c40d98b72509406c943f0a32113431388d311aa20b444d85070d4616947f0872f0e523eac7f482831fae13e478d80ff0882128a351c4ad1631141e3248b1e81b316e4a12874501b2144c3948f3281b3083433b85b90c221a8c28d91c70de21b8c06c85070f0a49a2351c20d0cee0fdc2ff85b907a6106428c86270de22344351838716a91bc62ff85b90c223f8431388d1122a23d43b18cd30dea05dc2c586f08e8b1d2c3a242f18b72184423385210d860ca4264808905e20c4c38c805e8e9710e428c85a51fc21cbc1868faa8e8b2dd407e8b2c8e23189c1fe89b6889b2fe458b917b17bd084e6028be722f62c7a089c7450b7206242268077284a005c30e85f90caa044c39787230e2e1c44109471d895a2c5a109c697089a06ec30895af0b2e08b4175877d1c5a1a9410982b1263e1a4a32ac71309161c745588655157d1c7638985151e65122e38e8ad28227005c30e85f90e8a16e40c4844d00ee1a5ca7481bb091617fc3a585190c8e189c20088d111a62354287891510361b8c3e292bf0ec648dc0b685310a76032435281f305d6084c39a8f7f05f2044c0889197046a35b483b84dd10d91d2e2dc85191e651d162dc81890d2e1e1435f873fa46e14ec1754677870a19da106c20d10fd122e00b861d0bf216e40c4844d00ee1a5ca7481bb284a184421c85190dae169424595af0b2e538495f81f305d61e1407486a50e32591c10993f10561) (q (ReplayFast.packedGroup 6 0x14bc397828508aa11ea11bc731027a1e8427d8284823724145ce40f185520d6a03ac24f06320c7c18e80f10a5248a410e933f050a01d43d082a9023503c618e831f0632093c01282f901e21cbc1c280f10f2a23f440189170e1e23f41f883d3082e21dc48a8921050a1abc0fa8679046e081c484833b17664fcc64495c1103a1b543a7869b0aae169a357cf7f09361aba490c3f10db62d045d9881d07322eac0b78bae8e1f1b6c5ce424f86320c7438787270cb2093c037d197234e01bc28546af8932398a127c31d0e4a4f7c0784141802a00440c84097812e050211bc6af046e093c73b46afa10208d4760425784ae1abc125824d1d791abe74d824f21c1095e814903f04ae39920fec7d50d5e07f49184917a026081c4848b9d07b20fd49cd42a9922e0aa441b4917891a126424d8ea486b70d6c7584909840e2d0244bcba5179e0f1c5fe402592121cac01286bf112e48c2484c529004a1bdc3ea873080bb01747bf4905978e0406131810091fb2e4c5de857f17c923ee5a0820716b50a165b681b70509009618e86590e1e0c6439288fb004a53e247dc7250e4e1c3c32c848311f61c849ef8cd6850b2e945f58bcf050a2ff202ed02700ba409247dc08b010204746b848f984de00a2458ce6f1162020408348b1816239bc31892991162041a47bc08b194923ce18e88c285c35154737863e82870b642eb85d503da07ac1da80dd0c7e0b840a148f1810e0b623f7c7ef1f95198e18c86fb0cc523b6a648c6491d712a448c48e984422f72473c17f29e635ba470c41712120fdc5ee414b8272052c00248dd8c0e5612146c26306ea51ac14648c39192021c46148d790ea553a3f6cf7f09c640a2188c31104da1fb2467d5e7175d0e66ae08399118d23368c68e2d0b72184401c86729197148c61648c9983e32141db8183030e0b6408393a0918f0fdc8a648c5864a0e1cae048c3990a038c0c18187020e04aa460c1892a051f262dc82ef85de1f22442c3d111090e4618083d10c0e0fdc1c8841a824f046409392aa91771704467437f87160dfa00ed3ed003a3faca8080af1173020401448b5993e17041c9808b22a122c606f80788107148c04148af82ae059c01448ad82ee542a137c26f27411d562db8754915757a465d48a9973a02b458e41fb83f207ec43448a79d4a092c81944db8dca136c9cf489f8db6227c8ec48a1aa66476244fcd8f121d22763f1842690e71be42b0877524f909ee13d8872912f472c0fe48958c1e4d32298c607036e14c464c4891ab3659ca179c2f31add22365308877085b0fcc216445d8ea61172381c3df0e05222e1fb882b105a115c620458787b6098c36d82fb0b0d222618094a0910f450443b8374910b55bc1c6929291070fe425a486f9b0a5344274486da3b245643564867879e3b1a422c38d1b89210e1fa86db060e30e2142c3f3070e0c9414286f488ff0bf41c3832508fd21061c38150906f43d488a84951d65003e09c800e90672204b394829871a59ca413c879085920963b683012139208e183963089db09cc01443e387c613b2242d4a9075648c429486f70c2e142c892864303fa1afc242873890430bec8a342f3907e24741794815878e2cfa408d1d915d9203e29482d4901b0fbca6b480794f232ec54d48038f421e7c81d47fb879e0f345ca47ed88161fb23fcc3e704da257c67847f7878e2bda3f9ca97197629d23f8ca1f1899133e31284cf11a51fb6070951918fd1fae18789068fbf295c31247d98a2a2fea041c0df01051f5e8ec8af087430fdc1a683d312020c3c1d08d8a869b21dc1a694f08a6314c443842dd879e0f3454a405580aa0b72041c08302651f4e18583cf18d10a3e184828e8f9f146452d47cda28a5a0a3e4c9152282502468c817729391f0e46c8a808f671bec18c80e50f651efe59c88d915c11ee6a11943e8f6b0f3c56d444388862c7a3d9c52927e91e7607286fb27e91e6e5d380e50df61c8a124c3df049104c60988133007a0312167c3f904420b3a3cbc5a500c51bce57d8ceb14fd161e65d80ad0f4d12d61ee86db197602b44158831041621a4429934886cb145428c8a988133161c95684b501321bcc1b2478f815259b23c3d1d916851df67f0872f1fe11dbe8ec8b888eb3119c02b47558a465532161cd0f1e620b0c795457ba3b22cd202bc9152282184478894091912179c02b418f88ce063a04dc57b013505461fd815081eb005407a455d82c215720b7c5ad02dd160e1c785828b6b17d49fe41738faa05ca25ec5b509791d2e00b80368aef1f542bb468d81ee005a111c1f90445156634685588e930f7c515474587a2347239fc3f519511a261ef90708a8b1bcc3bc846f0d11136626c854510d91cee1f983f707ea2d42399c0b702691ca61e884c6888b111c43c422f8c02246441c88d319124fcca0480cd0c4a1d8c3718177019208ba0b7c5370c22119c29086c3247256bc264844902de0a8c892444399762e7a101c4450886080a391c523294d0ac68ed8b88811f02dc15891b3011d1c7652d91d90db6172c99e4713973e236458f46838d062b1236bc2630dad1c461f384d48e1b0be426a46f5879e31222bfc3d30afd1bc6083896e8daf0f6c0da832510651ac6ad68bc88cfb45241db867d14191a8e956875d008d1a0e5e48677a8062e7a32ad197234e1bcc285418f8b6a) (ReplayFast.packedGroup 6 0xada11fc1f7047e19dc562423f8c6e515c1c981f70c6e00dc0b18cfb143e0d6c9f684e50aae08fc3778621007a4f5a2abc3e9072607dc0f344458a32513a1f6c5ff099d01961f6844500ca155caf08bbe8aaf11141f680650aae03d457e455787ee17fc22283ed00ca23641d88b7d05f2230a1f6c0652bc2155a04bc3ed012d03d60718619183e32141d58183030e067407a867d05b5155e22280650aae15d22c7c52f090115d620980e32bce32142948183030e152c378819d245e2c541bc8b108aaf01941e883f30a52152c04e910d105a209a2a5cc1f076e321461393a111e11116222806505c2050c45a95e10a962c145818b090aa71db4640891b0ffe15d44c2454b87e222d41c9854b0bfa154c5eb88d9076242a45c482f90e22234a2a9c3932a3e154c1f3831d09a9154ea8f882d225605141e881c9013a0e4c60f85292c96309a2a5cbdb17a617fc27dc689074d120604594bc850b0f9c142444580ca57842224479879e0bf48a34445888a11e4032447b87ce307c46483b51d2511e61f38c1f11920ed40b3820f07260d72239c30107630f441d88c3909c64752170c5b905c1111603284450287455c9f680b5015e050a222c44500c90b86170816705c2062404381a8888b038c60f95e7190a0ed41d58187078e111457d8bb10726266c2fe8c87175a234c4ba444587a611141bc8af6888b17fc1f985290caa11143718d0d04b624641c28c86888b0fcc6b482f9083611146aa444d8bfa097a091cb2d02462bd21ccc76d190222dc4c2437986020e2c463423faa960e4c28992ab0c86204c63a919701e608fa1adc4632a021bba127c76d20d903fe1fb8c3680cb019407f824f1546095c1868aa284af146432f424fa06e2efa07fc24f072607dc1f3874b06f229c407f8aaf04ae320417c835a86f3093c0fb80ff07e20de428e8b0886f30e4c11b435b89aa2462127c24f206e2a4c557835b114200da1adca930c6e2364538424fa06e093c01b82b10eda1132127c3930c6e0fc411b8b89186e2c2211bc30d00d317fc6888c39072e197c3a6867510ee146c48a87c711ea1b143b1869b0e7a1ba44fd88ef13e2154a032c0650e96093c03482370e96177409442898c8e42a2142c3930b821d7c4cd87af0f520cb4ab4424f849e01940fb80ff050a0a2453f42cb91a61c348e9428987a61d2c2fe83f3074e0c0443c844723a90a16180825684bf320448a824884af04a43a5424f80ca01a43a540ff840209840b3858e80d30c141f9806880cb019407f83c7152908de81b8aba81ff019407f863707d200dc0ea903707a60fcc209823705fa198454d8a1f215108de2fe841b23a621dc2cf8915044f320456940ff87260fcc20980ff040211cc3ea8037042617f42ce95ef2c1503fe20995ef07a60fcc20d8879105a45141e38a6f15424434372865e80cb019481b8413245e03fc43f88a5078e31345ca4065a06e0192104c13d1026152a09ecfad27d9019603283d3060a0fcc09e8637006e17f46a9413d860a0fcc1e980ff10f2213c274837315f504a63b6909c824714641c0411b871617fc1f883d319ce55ac2c9825b0cea21dc362891511ea1cf43b58568818f06dc1fd8d6f107220b4424827d0c45025e0dd87b1081e031c44c8903012e492208cc32507f2569c81741018faa1be439c40eb8a5e4cfa03ac52f027901760bf95211b51009619282211ade05fca90401180220c6418f831d004a0be403a805d17262e745c38bb307b20e3447083f310ee20745d5852901c62e1c43083f3071a0be4a6d8221064a231c2e6837920ce2ebc3b181770e3216b40b6405d86320c7c18e805d2ac223f202ec2f9063a0c7c18c8227004a0e341ea805c80eb0e1447e822700ea2ecc1e98385118e233a03ac38511fa089c1e9805da78a2382008c31d00224cdc38a87210e561cb403a8319063e0be4075805d0466040464e8081237e418c83c84df20dd04064a492631cb503ae87390d901d6137c36186bf24ca4342008c31f2ac2004418e92ef00ea0c6418f802505f223f411395e307a6105c43b891502323dea008c07506320c7c18e801105f20174102824d049626a476291970e4a095c397824b049a3ab476282051d6604f444b84790902229c75c87930b823b0498f83411c620a245c9405d82360e345c981011779004603a8319063e0c7401282f911fa089caf183d3082e21dc48a811900221cbc11f93352059004603a82f9004a0c7418c831f11fa089caf183d3082e21dc48a811900ba085499c8011002a538a08cd5e3040e24245d98c89103a1d8c5d5898b0e9a17043d5405d863208248cb80f7205a01743928e3702321fb476e411d90a6524a03ac319063e0c7401282f9070a01d403d8123023a04a411b86b70e5623f411395e307a6105c43b887d122a211c12e825f040e24245c38bb327e60b2c9cd8f3909c63b2211bc0750252047418c831f063a009417c838511fa089caf183d3082e21dc48a92ef011606940cc8285046e2d045d993f319120e64371876302da2eba11bc20724fe3dfa03ac38506320c7c18e802505f201d4396872b11fa089caf183d3082e21f442393370d6e0e143d186c30d760a1411482371866081c5c3822104ba126c83e42379efe39a424d903c844f2e74103811a80eb0c6403a9197049e0c7c18e8229271a089c3278011046e))) (q (ReplayFast.packedGroup 6 0x17e0328069168a18040ad818100be2bf40e3c959049106060328069168a10cc551415b80ca01a45a280910c022eec3a585b900be2bf41249141225205dc0ad806500d22d1430083f501221d2c02f8afd177609248a081e3019244a40bb868d13d21d545db814b0c65017e048806500d22d1405c80bd063a04ac09a80c900bd02460348091176a2df40c0862f15450606032806906d62d12048c06901222df20adcbb9195e056c5df409180d201944218b4480d30194034809126de18bc06981810c02071c0e6896115522e0c5eb89f308b21b9c28d874d201e2f2a0e6c0d30302071c31781cd152612b45c441cd81a606040e386010c5e1f8c1f08393039a100c0ec820d0f8a16742d2876313fe1ea478b8aa6839b034c0c081c70c0218bc557944f0dce146c3a6900f17a1071e30080d30c5e29c43e78aec830318bc59a81cd15062b74a2786e70a361d348078b4881a70f841c98163097e212c87c4091a90201a6032809101a60604034825b038e0e4c18e820f07ce135443c83a6841f318c1c98b0306ce05ac743855508ee0984107845484b71d2ca8a817f06be2aba128c08b046f1b0c12841c7846e318c1e98393038e2c2436683670b4a31ba0e3c60109f501a606980650122060439d83d307ce267c5a885ff00d22d2c0b585c10ebe266c7dd8261077a0cb41c58ce70b2613d412d86d30d8a19d443b86e30da2245402388f50d2a1d9c2a840698bfe0f4c0348c6315ba1a241c584f480d30e4c541961f00d106065a3943f179206045e188930b822024993853715fe326412441819792071c6318aff041a4fcc3718c890ec60f9c1c988090b720c7426a883911a65024066862702ee06020e3c0171011034e0328091038e034c13e8c6302e61f54138827f16062f4c1c5815084ff0fd430085a70b0109f63a5817f08a218aa11bc74b07ea169a069c3e70726034c6318aff02e61f54138831d17860a245e240d3838e1d2c0bf81730faa034c5e141c7968e0f4c0b987d504e22d2c5a68a192151055e1e983e705961892069cb47101a167c0ab409192c209f4032827f050208dc0e3809117ae54545e9409181ee0fd41e98601036e0ac45c28b890b3e14cc1cd9227052a00b437e8e7525be016436287690122034c96c42b18c020e4c1588bdb0d7a16742d28bcd01161b0c7f58b05041a32243b180f30f590ac61e9859f060e489a0e3c3930b720d240e38b8317ae0e8458141c787a618041588b8915da1b3448086891bd2534c961882b038d0ac61fa83d30c020ac435e85a506ce1a24183841a86cf0d9c58042b18c0213ec584423780ca09fc13e828107ea0e4c1588867046e2a4a158c2b1155d0a065e4857b2be22dfc1408bc50b3e30fa140c50d072616e41a48aff050216945e0836781161b0c0758075232e0d9a140c601005a189446888d3061e20b414086228a1b18043e78aa486d718043e7427d80ca09fc1c98b47166a2d4439d850d04fa25845a5427d8bfe0f4c032827d1a522d3213ec5ff07a616e41a48add036a0834344834d11ea3194a78836b04f914365a38a832c2e01a213fc50d0aea1f5413f45a78b3e58ea2c0c4fb160909fe1c994d484fb21a413f827d087d15d62ba857b92c22f0a2bac7d504e22f142abc991215114362868173169514363ea8271169a42a446991450af5052e1fa860111a2234c8a0882d029509ae045826a829744a40f1814b225511ee361807484e30e4c2bb827109061bac351414b82964432138c5b90fd107ae2dc834883b30f7430081b70c4a234c4169145190e07243de832305020fec42441cd8bfe52145a841978a2a2d22007c059001e456a01ac60122824b0c89481e31ce61b740bc803482af52ac2c04035806a0012062c17f0c5501960328157039a03140cb41cd82ae01940e68bb526de01940ab81cd176a326c5dd8aa316fa076457e9441105624546409485177d07660ab8065039a130c5da41cd8bf62a9481b8bc9039a07dc0ec41cda06e2f245528b7f039a07662568afe839b40dc5e485ff154a14641f481d50c6e2f0c01b859f283d065e5258bb482af055caf0819682af065c47981971496055c0328be71716055c03281972bce22845f1419782ae073481b8197002e055c032936f17ce2f8ca2b81d9095a2c2a0ecd1a317c214642cf8a1f0c41065e0cb8157039b019455887e30856202a0cbc197080e055c25f87e301860734a018aee839b029c76c419782ae0194a018b8a83270a9c30d4157a06e055c062c3930286038c30c8c1f0a52321423d83b50756152caab80c524ba135c0c981970a1a03cc10984e52675055e2fd806502ae07640f5874b0382073460290a911a620b413841eb82ae2b145cf86b107b6098ca2080a51062214c14582051d0e30145629441105a234c1c990a9006e1b9c3a683632a220bb48ee41d980ca055c30c839303b2005c1f38037039a12b455f876d1902246448d91450ffe4ad44c2874d02ee4b040f586ef05da0d820e6c3e7072605ac9b9875f133652b49608c9f076a0cb429081cc83b3019425681d9006e54cc47241578bf6055a1adc26305fe3c2c11fc74d06b5055e11f8b1f0bfe29d41c98557002e2c6c640876d123624743ff88a50a3218842cf861916321d7c40f81572291155ea018af082af076458d8393076a0eac4cd8b19130a05dcaa9836102ae) (q (ReplayFast.packedGroup 6 0x169489496730aa20dc464445518f362ec2206c4c9099e084c1f0860115362a8410682810d12322489483712ce50f8630083e1062a0c645cf8b99080608341408c891a3250243b18177072635bc5cd85b92a46512c0ad94c327810f861ac8a96873732243b1815a8427133c26483e104262bd457883f50faa508c2b08af70ec63592109c33307c2103415c8551029616741cd831907261f542b091c904261dd4335850c8aa318045cc8281284614ae6b78b9a89b30f7c416914529de456a1cdc59d1536167c2d283930396136454c414b87ea0f7c30081b70c4a0e6c14a88d3105a14ac0a5800e899f13240f784cf0aa22364536831515c237444118aea841f17fc1fb820e8aa3133c30087de8a7f1be43ea87368a471804b01450d881a1f5443942a587264ab42dc877723821c1437f82a50d461a043d544cf899207bc26788d915ca29b427dc59f0b4a2b9c03a8ae289ab0c1c1cb402186320c54045807502be2de45b18021041a1f1c37180f30a05134e23394bc899f0d646e888d9099e2cb44338b18899f374446c84c90b3e169426784d509a6219c59344d38b3a1b0c297808b09a6134418c8393263a463419344d58b3e1694267886714fd133e1ac8a7508c32c6c58b80758d86022c233807482b7022c4fd815b277109ae91d8cc304d632221f0c3e1071e1182264c4d5099213ec1ac84cf15e20f4c1869226899f180426744c98b3a135407b84fb0a1a2bd42cf85a515ee2bcc737846709920ca2286c0f701fa1434a1180370b3e4f645cc450d81fa180407b835917322e7c2cf85a5041a100c01b865d172d13ee1b584d581ee13ec1ac84d489f70d640f78dd109f6476c57044fba88220b443c84ed287e1f3a276c30b07e253c226ac1ef09aa16741c98b3d15b609f459c859f07be00dc26c8b430bfe0fdc344901b08351366956877709b2470226ac1ef09aa2b6c1ac8ae1061658c46e88aea89ab0d6426a80a528a217f401b85b92ce9136636082a489ab07bc59c8393203658c45a1838b0faa3f12002d409000a0332266ca7509970fd450944c9808a030c29f44bda56a32b456d44839066236a23bc17f0e7d05063a6967680e70504a8e83b5065601ca214c47708523a7223bc4772aca40b223bc24b099a410a039c14103225474b10807324b111863ee956286a74fb4a39954b03210a4e63f8187030611842f080e10816021c16c83530525115e86f903d049a08cc89092fd20f910763be8faa87c72bac548944116850da6a8a8b2c84570f6c3d3822a86bf559c46943498f121632165c40b18e10a4e276870682bb42dc0ae90c68513194c327877a84d7206400741a787fe58ea0c0c8871add007600e81810fea00da0c0c01d0c5e019402f8181034e521400b83ff0c0204b41358a6f15420f7c1249141122a078c1648d0c84d7005ca4283ff0c020e3c1358cf92282245402b81e303c2322468680c902ee1d8c37191970b721f8c2f587ad0e5a05b2135c8d90de507168ec83dd0db609aa0c0c62f002e52140d3818106d223642568a80834f005c069419da28a08ba0c0ca6d28062b6a093ce6f02c64fb405780b5033a18c404081a68133021c45c4003800606ba00ec05f00ca026401b8181038a0074093831d072618041f98473060214a45188ec30a2a16741288b22824f18041f983c708e62bda00ec39307e6318c8ab93ed18fa0f4c0938bb1191631b4a69859d0e9a00720e2c39305122b9c1e381c5167d0a266318814838b0f9c18e84d510f207120c0c18116c509ae483890f10d2214c1919489052506063008393006e14a40c08b1b11b22e6c1f3831d09aa234c31286270b3a14541288bfa830300dc631915727da2e6c093826307ba47643f58c08824f1f5437b841d024e3ed204cc05f00ca0a241a48099059618041f985b904d60f4c1af81810a52115c636822f078e0f8c8a283d30c0206dc57a86cd0f7a534c26c862688af0f4c30081b707e60f1c57d8bad04920ec434482812ce644a40e681e286bf04b430083f306be0f1c53783e38492115c1d842cb825a0fcc2dc826b072607ac99382cb07a60d7c63683c7153616946458a9929a61b0c23385210e9a132498e943086bf2a843308c7a86930d2404cc099002d0d262dc826b06be0d240c08369074e324c2ff8b3d0d1209c21d3c3c715b50da65a188d915d50d7e0f580170693585c45f887910fe45144529683189a1e1a144c5b904d650fc144812d06be0d241b48099863a0604737809886d304b41a4943f0a520d9e3088713045e20b48a287d707be07246c5824909ba14c21afc12d07fe16e413581eb264e005c4728ac5157e241c4888915114a178c3198abc851339bc14481eb03022b842c38b39063a0266294809901e6021c04088b111f106062dc81808693005c53a88d9152d0b2e631874a85630f9c1e988d311b6256c26a41578e520e140ab4289802e5814543428187be16aa13fc26305f64f7213ecb3d0b4a2cea138d61b117d09ae95687d50eee15dc24186eb0d46011c35f87a484b71f54138420fa3a6344c3da41d99b0e44a20e6c2bd06d106060488c9e82b7241c4889141226607844568c8281b716e425e85230bce09aa048c5370c22119c291808b0996112c16884d701b6142202fc06500d22d14048805f176a0e540ad83e32a2a2efa0adc06900be2ed4048862f0e95) (ReplayFast.packedGroup 6 0x169448a85e314ed0e662fe859f06290d361f983f716110c561e68387098d06b66408b1e80e7578418a81ef00e6292caf381b500ca06b460c8ba917a611fc60041ad836a0d340d68c04869b0d341c0cc81226e1ab218ac1ef00ca01cc59683152bce2ca218acc81123e22043568314869b2eb4198c3f1053f0e1c64b407383de0194039956f105a21e414f86ad00c901ce52581ef2bce01cc58d87f716090cae1318882835b07bc5e181ad2a3d0c565258b1885df0bf4152c387118d0a7e525800b053e0a940f78c1f2bce0fbc5cd86d717890a96032933317c50a7e2a9800b173e4f9c5f3407380e632140bb83990b3e17f457d8b1f16120e1c37a887710fe22cc45289c30c4218cc22d851309022c9a138cad311d6089a12bc2071041084e2cf803683f3167c21e41c58952547a0d6c4a9173105ae0b588ba832300f4aa1411b86560112039c1ef00c901a62b7819080a705fc1cc400b80a60ccc1c9800b003a01940348073035a046c0e2859d0b46167c0fc8b69126e084a0fcc17303f1084e5b08c9315c90716199800b00e6071400e420391a6236c416888106ea598a0fcc1ad00e6014c1998393001600740328069038a25842cf8b6105fa07e20e2c5fd0fbd046e0d6807300a60ccc1c9800b003a17f403280692c2e07143ef85a30b3e05cc5b08b6907e6046a0e2c3330016019402981ad2c2e01cc1c9801d0bfa01a40e28625215225840fcc5a30b3a2d845ba8b6907e6427468886c30661071646888db122a22041ba8e84835b18bca4089610666002c00e81ad0b3e168c039805300ca2a2c5b480d3201e3c5c57241ad81a60ccc005801d0bfa1894469882d11a22454029806519020f8a039c0530666002c00e806500d201cc59c81ad12c22cf20d6d0a911b6220413840738c5e014c199800b003a17f4032806900e62ce4b0b83f3035a2d0c1e991d30b3e05cc59e41ad8666002c029806500e62ce4b0b8257150101ce029833300160194540807329022d0a039c0530666002c00e806512c2034c59e8adb0b3e0fb2029c33300e6058c1f4800b00d20ffc0db839300a6098c9f6809d0389014e0d6807306660e4c005801d054a16742d1859f00a630ac7f5808b1741014e199800b003a167c2b7806912c207e40298a9a835b034c039c333001601a41ff8393003a080c0d68213054a168c2cf807312c22c6459082fd023734443a6829e80e70ccc005801d0b3e168c03483930bfa0f7c4b083ff00e64ad43a6811b053e2fe2109d481035b0ccc005801d00d2080c0d681a70b3e084c1ef896103ce046e1ba9167023506b610183330016007403482a50b3e25843178369035a545456942a58666002c03483ff2c760072101c333001601a41ff8393003a17f42b7820302e61f54a4281a70b46167c0fc8ba115ea0f4c989807308d9080e199800b00d20ffc00e856f12c2080a109c333001600744b0836884230dd4a358478835b10bca434073920e24448a0913300e5046e1fa8601069a003c513407383c2003e8a081b703c607ec007400b92c2002a010caf10c922a5a005c1ef00420fa40b1800b0726046c8ab81eb0baa06b418c808902be295c312859d00e606aa0d6cb3d167e42a44688915190202245a1411b83de002c0d6811b042200dc10990a915160c2c6e8812916e9084e6e888db1102234448a84ed19022a42108c1ad02360f3c20981ef001600840b182a52036356c10887cd10f108462768879228a14641c08786823706b40f7800b00422cf408d80372152234448a8c811ba22d0a08dc99902c60ae4152811b168506b60f7800b0042034c59c8a87035a2d8c2fe87ce835b002c0f7802101a62ce43dc87ce81131f54a09400b8042002ca179156801700840058213035a00dc10880888427008406981ad006e079c005c7d50016504a108c3f52a2a35bc0bf9141052a21dc2cf84ed15a5079e1fd951502fe34d460241ad835a210c04441ad811200840b183e901a606b410883fb03cd08462dc8abf0b4a2af436186fb0c22148423382112d19079e01081e70192146404941e78df60e4c1f488cd009e079a0d6c0d30c021894469914506d62392044c089006e06b46e883f5040754540bf8213052906b60448dd10629022601081631cde0e4c06982a5035a16e4300820305de189c289836506e21b0c12a846701110bbe46888db071633b417743718c02189c28984af06c9080e1e98aa12a5e31a20d6c5b917322a5c5cf81ad0b4a2e5c361852108ce022412a84ae835b18441fd89cd0b72180431282951922140473a88d111aa05dc02c817901961d8c3b587670a62015c44d81ad27d21b2422d851900f62e5c10184a2862b008401b81ef032254545cf41918726058c87c954b28e60644a718583007a4c12109cbad0b3e2ec20fccb990b3e2e6a0e4cdd7173d056e53f8b310eaa2c9a01ac0fd07ea00d40fc830e804307bc26484cf02b62cf456d8a811ba22d0c0e4859f004209f20e4c5ff15b60f7c312802d11a620b48a2915b039212f42a384dd28b1056e26784c90c02084c0ad8a6f15ea2bec18a8af107a61b346378627215216942898af715e609ae04584d282b7084c30084cf09920ae419983df07c20fd40a5859d081a0dc44eb8bad04d61d8c1c9815b17421b342964371881a0ccc15c84c9099e084c1f0814b0c02083414086890b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x8341c88b82841b0ae401a412f829a0e3436e4101a2f62eb43ea9425246218d45d4407f87a20fd40058b8f02022e5403f805f18da16942cf8529171a09ac5c8407f80162e3c0808b9507a20fd418c807f0b4a2e34045812f070a002c5ca8601041a0e6a03fc3d100fd04061fa86010202017c29486f70a160a041d881e305f20b1416091610faa509447f9086820303dc0058331020216942978b8c82030c649d28275020100d61e886ad006a21da080c6f902021f5429f867f0869078646c810282b7324c02f410382b62bd408185a50b3e2bcc03a8af68207002c0818aee82b707840ad828d165a0da4594820f0c02189c2898515095e2c82146c3cf04ce2ca43098089078e2c0a133c60104cb0e1c23b415b83c2056c108c3cf05fa42f410382fd0422138c146415b83c2056c8a0826482b707840ad826590ee00620add12902ee18041fa81e3079e03dc13382a3215218cc5828265284a056a151c8d3228a2042133d12902ee18041fa81e303c20f3c07b820f0c4a42a42d282651ba2056a132c91500b21f1c3e2869b061e09941338a3683c30fd430082e502ee07848a082a285cb002c587860105ca0c52195c37500bd0c5631990a9161a1d5458842e591a6451419542a390ee284a107c8db110200620a7c009029e0b94152414f80122b9427d800915ca002c0a782a30c5242a428a8ae715c61bdc39140638012002c2ce820f062a018c300862511a620b421740638b3a2d4c031882d11a616e462f8b62862b083c2ce800915c2180418a442f99762e641fed56f17150c5631288d3228a1f5a107c20f07fa0fd4300859d06290ff62ce86010c4a234c8a283f501ee0cac689833107330c0402f43318572052a195c00b23b22bba107c009054a083c172d17b11b22cf2107c0090b3a002c57282a30c5242a428a820e854b002c59b88d915bd0a8e469914508bd085e5708b5322f62d82107cae70b6e2b8a0a7c00915b62bac183820e82070fd4300831480c72b84ab78b60801340dc10b80090546053c004821700c600dc30a81892486040c28c8763094d040e0318009042e00dc08186150312490c99980650ec6053c2ff83fd0f8a246448f882d11021ab43f9414f8012085c0a782a3993600da0a7c2a30012085c031803702064ccc1528afb173e053c5c442a580c6002410b80372666040c15182a5288220d44898713029e1dba151c009042e018c0058aa11576072c64d8103066229fa134c325070e087a0aec325070e3352009c5c102ca17dc91a85650eb64992004c00900c6085ca14954b03aa0eb438083b3075605942fb8ca30c3207bc13491490026012401e85c105ca045c3cc87570eb61e543c195ef06420a8c0ae84f90e71002610b80090732103428c821700162a54195800b042e2a541c08a96881b1464550439991b20e62198c33115890e0e28c8a7e801317f410b800b081a00241c18421085e113c10b832a8707002420685fd042e10842fe8217001610bc25683d707062a5a217c4ad152910860058aa1172a050621d86268013103457d821714de10840058aef00c617041ca87e307b200240a0442180162bbc57883cd061a3552206c5fd07320f86a328626873317f43e78217114229fa0a0caf30bfa168c6bf81410c410cae1ca87e326da0c5c1958a928707189c46988db11020b8c27a432b885618f2152d40316110a7e31c81590355085eaf080632bce0a7c0f780650b620a9419583fd0bfe06d41ec8325042e2e143178b9b04923504ad483b0842f0ff40da8065042e12d41318a4b17890cae0da8bb106562f6a152caf7160a292c1c18b1a853f07bc032829f19020c941fe876d12362194642817707120df214fc1ef00ca0a9403185b1053e292c0da8b9f06562f22152c5fd00c616c40f7806507020e1c1f882a50d5a39cc02d887f09c6589a152cafb0afe2c2214fca4b163d085e1fe829e842721e43564073879a0a92031d03700e6130c1cc821300e6018c10b803680c7018c0f783e10bfe1034032940317320f4c18282a4881b1f3c5c143e1975a500c5eb439983de0194031821300e62a6c55484c3157e0e0e1c3857e80c7084c03181ef070600dc0398217a8aa06242dc85bb002b00540b083a3042d0e0e032859f184909c68ec8b8a80c7084c138806319364ccc341406384e2084c03980370bfa167c0f7838300ca1464031438389862b12138c21300161fec138803728a64ccc1f78065070644fc1f0438388260e0a138c21303de167c2fe841300ca0fc41388383955e1984ae2427180161fec89f91d2842703d4039412388423202039d0370426048c1388c9b03de0194039844f07063012039c12303de01941388c9b036a084c0398aa915362b4c23f8abe84e3048c10981ef00ca09c42278c19175a17f4222427183de019409181b5042601cc554827103950e0e5d6913517ad09c61388a9a8247084c0398a790706326c0918b188707084c59685ff00162c3c59483991632101c0f78b030c3207b40bb83250eda08841c14399842601cc0918a788427084c0f7917b00c9084e1cc81ef00ca01cc1098c9b14ea2c7c5788c250b4a2c5c28c80a90a42063c25b421383de0194039840d04263092206cb3107db3084854439983de01941a683cd082601cc1cc8e1107c3259c20d4399869a0e6401b8a7f0bfe1ab418a88770b3a) (ReplayFast.packedGroup 6 0x2a52101c20f00ea080c1078019041a024c10b826b09622e82135c3d30c02145431388db11022112101c20f07a601d42dc820d07ea180404980190016085c5c68203171d083e1e98019041a1804049827504d6172410782a309622ea2107c08b02ca22ec0d48385041d09ae049820d04ea18041518ba30a2a09aa151c093041a09d41e9826684eb002c5c88275171a0876045852f0d8652f499f821d04fb463466b427587ea168cb1d420d8126002410682750bfe17f45a19425006d09d60498009041a2a0428c800b166e09ae31388db11021ab2106c0190012024c1068b3f00ea00240058b3700322cec10b827d0a2a2cf46108628841b00240058b3707da2cf40b2838112ee08345a140db8c2616e423395af01b507c637181f081274f1426580928407169422087ef040508f628a868a8127002c004809310da47641e3891300be2204a1184d516b9085e0b28537002649aa108c515088218cc2e584e6809305942d78ccd24d6012405786a90c6212e20ecc4670ce5024e00c8093090e0762106c74d0faa045c10e900683b3210c0048093001607644368b5883b300240ec83c707da37445a541d99ba20f1c02f415f87e23cba049d1db0126210c0048a9107ee1b6c80d8c388127024c0af801907e205942e091d90db6241c6739141070a0762101c295098e05dc971415f803200241014093908600240af800b14ae189c289809316e22de42ad8633078e59e45b58b4d05f2022c92a4093a152024c5ab420382ca49ac04e81d5075e0eac44f91d9120e245410194271699080ea138c8116a106765fc8bdf033a4eaa03fc07f045e00da07fc9012755024e1c08b7480c71bec26240218712566200cc01901fe024c031820d0041018e03180c9003203fc0498009042e080c300882b228220340f1420384061fcc256844284071804415882d04050836a2087f28407450446980cd0c4e14645624093841a018c06480ff040618043ea94a907de024c0f1420d80c6032400c80ff01ca080c3898141019a024e04984471071080e00c826a82b730148bd8be6829f1804049862707fe234c41681108283100c1ff8bc88223017cab78bc281ff00640048af115c2180407f87cf14e903fe004801915c2018c06480ff0c021f543eb8907228252a41f781e281ff00640048ae10c02018c0648b1f0806024c0668c9104ea145441f8b19162e24742cf865d163500660a780ff0032180403180c907ea078c8a088771bd203f40a0800b071a2a5200cc009028203fc03180c90016006459b8a81014e353c28c88311036406c0884019801203fc0a080630016056c4168879019200620add4412cdd006600c8a8506161464471414181fe018c0a0860101920fd40f18839228221dc1e880e5047a0fd48a088770732106a0a0c0ff00c603940a780090282056c59a83f30faa14a437b9231070e42fc27e8ce682b700245a18009166a17fc1f995fb0761053e46c80fe8283002c0ad8b3681ff018c064800901fe053c30083f503c6450443b81410cde29ba0a7c0c3054629b207fc0630192053c30083f503c6450443b80e5105203fa0a7c00900c6039410641419326133207fc00b06562bba031c0090016018c07f814f04062ce454b8b8b0c0214640a0420391b2053e07f800900c629d4578836b15c103fe0048063001608440a780fd0f1e4434416887901fe1ab459b40ff81fa00243c780c31db2002c3ea80fd13aa03fc1c68b5c829f0844031800b058218041628a950406189c2898365029e2a8437b94a71082072a0a7c21100c60b04300800b058a2a5410186250b3a0dc40a781ca858b236410842c18422002403187c28423018c004821101860a8c00587d315de0f3408442a395b61e3c28c830b1db23b3c3978ed08423018c53782111ba20f1c538421180c629bc0058a73001229b416e8a7f18e6145453b85130b9212bc1c081ca840703f446888d311b645044168881225244acab78de902ee051440383852b05018e031821104050a3619283a91add080e0318203001209ac13a8529287e170446c8367039109d61358529163e0024a1f85c104ea0d9c58d427595e2002c58583d50fae1b6c4838101005909ae00487be842f236459c420380c6080c108c52903fb1bdc95592db0b821f540fe86bf28be1cc2101c2170406022c294800b0d8603aca5e821d08d211ac8d38cd6841b0e9c56e4203842e080c106821107220f44649826b0c020bdc5d3426b80162e3413a8b948423017c30088d905ee2e02106c20d04d6084413583cd15f62bcc13ac51504e3584c85e82c5238d09ae0058b0d15de14541e782fd217908363008b0115da145452d4203842e002439d820307a209ac6498b43167617fc28a820c84d72d4459a8b490bfe14541f0420395c62b6c56e8aeb0a2a080cb2c42178632232c18c85290cc61bec098850b0036135c35a869c841f05dc39f420d8012586c8ea41e18b4654545ff4005880607ec002414f871a040e1e8873f0af223b2048c5af0121018e0318103163223645cc410380c6002c0a78103106a244c8bd8270829f053c2cf85a500c611820a7c06303c2180431288d3105a053c03181e10c0218944699145105a002c08187d683c300240058216829f2c6465d8b98820732ec1fe4101a282245403fc5912811018e031814f0206078403f8101025e)) (q (ReplayFast.packedGroup 6 0xc04ad886e509be106c7678fa510ee02dc229810105062c8a0fac5ff0a2a07d428a83011f5107d602f8add071a07d210ecb1f16122c9c57583d30602145485e42038a520c743ce41f58906189a0eec53d05a1020e47b8083020d05ae1c9859f0b462c640b58b1680bb0fec02e41c98faa12120afc3cd02bd05c61fc827e82831674154410980020a5a05fc3f5028102c630088dc810b017c5de401d8666007203fc0b104dd014e1f98c6c80a30fe415d402f83761a9200cc1a1005d0026029805100320024651821d010a180405f82492282245408481711222451445286270c4a144ca42807f040505c64d392b4826f1464a268648821302fc029801900120144651821d010a18041b2862711a620b48a28649256a2a643a685c1072a1f8c6bf40bf80a60064004805119460874042860100162bbc53783d90a32189c46991450f761d342e083950fc6403c6bf8af2810b52140058b3715b62d0c2278a8080a72364029836b043a006402880851946002c539900f0e9a0424656408591b2021400c8051001617043f18ca3161a02fcadc408580a6180400c8051072a1f8c2e08d7f0e9a32b448888a50a59014e00c805100a605c400585bf017e0e543f186c30cca081c09b8429205a410c359808504a6469c18b902282e300640288ca300120a92029c053290a0062029c01926da002c02885c1017e006465180090fc60e5410e805305f20c5c0b88ae315122dbc5a480a5040e4d741318335205905c600c8051043a17043f183951afe1d340b88911195905c600c80511946002489988a502e214b2029cadf16ba2d540298a8482e317fc1f140538a3617fca2740518032002c0288053171e0e543f183891f89014e02881dd043a0724114801903920f9400583950fc625b4157885100a63f147c581710b3e00dc94c849e82e31804312817111a24b0c5c4405380320e545498aa100a60e2411081f5006d08a600c83e500162a54157812d00bd072600c8229039216942cf803705ea08bc8bd82c515e508be8bd8afa83930724114c6010032002c54a8aef0502150402f8405055e0c5c1d782290c4a189c85484d90a262e44a42822f040508a646891ad0a1a2e52106c5192899080e57d840d084107d694c906683bb0144004800b166e00641ca87e303ea0f940ee8b3510a208841c490671b3608a435d842883eb00240058b3722f62b6a028c23d0032002c10183e512da0b0412687e3055e21447c581f505ca0834289851b040e2fa4a6d86c300a10b961038bf0849b006410183e5072a08f4004800b049a2d5a160c23d0032080c1f28395043a002c55a824d8fc621441ce4203847a087400c8009001609341608601088a080ca428b2c84070f744be87e3072a083428d8b2104064c4a160cb5715ca5104373882d0e9a5214469900f0772189c28d8092849b236453c42038cca1d343b18202847b08f400c800b072a199480785c90fc61b0c288868f049a25b40ee8289253204da126c23d0032403c2e487e300160e5436185110d1e1a1c10e8009049a00dc17a80c3058202a478442c187ba403c3a687bb122244cc4838915072a19943b187e305820b94644956f14fd0b969f38a6c85830b04542424d8b3e437c890824d20790b169d58759120d0b061608a730b3e02b465d81cb10560e5417a8eed25862aea160c2c114e508f610e801900160e5411e859d0b3e0b141f280370fc607747e2885109750b16004823d0b4a167c2ce8019072a087400587e3006e0bd421c82c5086e0b9445e9141122a502464481770ec61ea43d686bf0ec21d0494b42e5801612b458642c5956645ec53b423d80320874004800b058a0f943f182af10a208f417283950a660bf48548fc51f16234c1a0833f270d0bf64b6805f215205c4468953116b908f64b68395047a0fb4172423d950a2aec11e805305ef16e401b42c580321f8c10e82c505cb00dc2dc8ff0858b0874004800b0bfa42a446888d3228220b416294512ade35bc54242c5a152234c8a280090016155c22f42c18a462a12151d0cd21ba153c7aa4275a6724bbc0d8423d88ae417210ec62f0031000e00181b0842318041af862484070f043dd41c98c021ff206dc2032755024e2128ae28033024c00c80090016084459c8b8b0c02036c54b85190c4e23444699141228a0f649d587bb17321d34a4c852a81b7024c0048211167218040058b8b003207240248b99275624448a288a50c4e08f42898b9701b608bc5cf41c9812608440048b3900162e2c1ec801917360fb45cc816524d614ac0e4922910721f548a28d47200d0846049800904224764483891504ea16e415185150a322a1c55e860104390a8e52d871d0c0202a45434275a3b2241c8a08037041e1f3c135cd6f150d0876a128ac50806178a108c0930032002410e804904222d843008a5b0a2a01d45fc42118032087402480930012002c8ec86db121e244445188a5042201d45af94250a5206745ff421d81260024005820f23b2296c4838515228208745fd8d6f16bd099e04580eb8d8603aa107c5fd0c022d8a0f3c1e71811083630085a908b1080e3a98109921a217c010c3d5040e0082049c203041a024c1e98109041e00dc2dc83f50c020e1c356873f10ee21fc0bb9141114a078c31380c90a2655341b2420f8126083410183d304ce042600583d30212) (q (ReplayFast.packedGroup 6 0x7c6629806483c700d40048e010012022402f81e307a603ea0f1c009011252145588b5308a216a2044d037006a02241e6800901f71f549188771100a1bdc16a81f305d6078c28986bf01f642f2044c035284a00dc3ea94a9011200242e082d51fe214842d1856a83cf468c00441e38e9617f470087d5290a52a416a83ef0a26587c8ea41e180360022044c009290a005c1078089039b005c01b90a90c4e146455f40898c2e521400b820f006e0ccc46991450d72146404482d50a4208bc1f685a916c1005e00b8008833b1d2c0044197884e0022021c5c90085063654388d3109e13a459c82612462201415f40d3a6de034a00dc19702aa15740c6801b0175065e2e98287076a0fac0e882252259063630c816102aa1574123867c82b700c401b4015a8aa16ec0c4801482af08841c48ee2825f0b1c097414f8bee57620a5c1b7051904fe1eb8333040a4bdc84680ea825f0c941fd88e682230f341c68cee82170c8439c40eb905e3c6206bc0c903e1024e1928263040e0e24435402587120ffc012409185f6088480540519ade05fc0db83cd01f20e1c1928050811f14cc22e4013802650a2025c3190a52198c07286fb0a16232c47f40358c5e003a00ec1ab035e02040d9400f8012080c007808f0096002401a808b0b920244049880f017e30140ad83df003a0e4c2cf82108127024401a808b001e023c300804b00120c74075847b263a119c085862507be56741248919107204049f980cd05922f12048c03501260244004800f011e1804025880f038e3022049c035011e002403f808b01d611ec225844908d211ac17581b300521d5c1e1876328864b8201ac00f0096002401a809301ae15bc00e880f02b5035e047800f006a024c004880f03cd024e01a800f0096023c049856f0b72007406b85130a2a067206bc61108061804313814f0a1e234406486e3193214a496d4093806a003c02580930a2a111c5fd818d17f1024e0478403006a003c300804b0012189c0a7850f11a6032441681110dc60c7429487b7058500d601a800f011e18040258009063a203c5ff85150c4e234c41691452b3a08f464140358096023c00785c10c0214a401a8283049100d63e08601006a189c31281e10fb100d620188d111a6450448a81e327e6032437192ab25b61c0a007c093011e003c2898009063a035c01a808b0b9208da01ac0350012203c007804b025e14541fa8601038210e4608801d0b3e055a097c04b001e00d409f805f025e14545e54035801e144c004831d01ae17041288009101e0c74007804b006a04fc64f83f507a218040da851517da090c1d88249107221e40f18de9057a094c434413f80960f440ff4035806a14545e84035806a017a007c3f500960f4430081b501ee584c51d862711a2236c8a08881225237a40e688d3105a44ac4689141225245141fa83d10c02087495a813f0a9a003a09fc3f5043a052a06bc3f500960f4430083852c1250d4739408f80120c74047409384060022047c009040600244618093168e012c294880f16ce50fc200808f16c2035c5a9801d0726167c38891ec81af05349d581f9120e24445b18915114a16e4260863316bd023e00488c301262d1c407943f0096092448a80d7193e023c5a940d7901e05bc746408f8012230c407943f16ce14a403f804b16be145431383330b8210041ef81b511a2234c48a91450f8e4ad46c586e30e9a1b4c04787350d7e55ec22a8f7f027e0cec06b4093832e012c00488c3101e024c2fe85ff077200748bd8b5c81270024461880f0e76012c1e88093011603ac361847b263a11a4235959d234e21e420c89bf0835024e39d81c10126017c1e58201003a07d42d1859f16d1080628a84368127070404985150451065e2a180091186012c40781970bfa17fc00e820116ba090c109419780960024461880f0e76093403f8627032e022c07586c308f61124225846908d60bac014832f232e09bc02f827104365912138c3e7133509be199821b1259065e39d83d10486327c43c84190836065c138826f0a2a2d52137c3d1036a094c06b826e84e314545b7426f9056241caba912a84a70cdc19c948e849b170400488d3043a0ac41218b5d0d86111c7994243801220b48a2959d225608f695a91b3028a1d3408b422f97821e5c5e142298e760f440da86272c3a234446988db105a2204895956f08322d2c5ba833701ad07fe4458c8b03fd08761eb88d32b0e236a108c211115a0a52100cb7901222dd20fac3f302ad012e004831d009605ae05e95fe81bb088402e40d78802341a041c3cd06024ed2025c009101e012a02ec32507120172029c31d0402240c92480dd01ae1b7c0c182d9020e1a62025c62f00120c7446185290406012c04588cb11ee020c2e486c309a211a4282873505560a740f984111d2d012e00482030a520c74461862f043a17fc0298b170a2a012c8d9816b0d7e3274399845482d7536c150404b8c5e002458b8515040614a403f831d02d62c2c3cb8b1903ea1aec35f82eb0eae045ca6d804b036602040df41f58b822bfca6d822120d241cc2499074827f1704858813f04861e4404081b3022d05ae3178b170a2a00241018529063a00741c98c9f02d62c64310844111aa427c865889b0949014e3178009063a230c101821d0a520d340fa8b0115c60f4c645805304e2) (ReplayFast.packedGroup 6 0x7e0048021003e50ac5b98b4f151e1d4c182838d13150086010802d0012009c00f8aad0012104c72e80f8804f008400f8027005b1f842e185b50bbe004a013c60507b2323c00491a328522a7c04e889e80430f6400f8021004e00b420483f5036e0c3420d887710f207ec8a293ab0afa2f5a013c009003e009c2588bd4804f007c010860507b2323a010d3cd0012007c56886711559007e9e6800907b20ccc03183e519464dbc9b684bf12da0e5417c83ef10a2007c0108b4f16e62d0448487530712352c0494021836e009c00480210ea601945ea402180ca00245c3817f064a1db41c4802110ba0df2032c0d100c9009e0048aad15a21d4c013406380122d940318ac280cb0ffc0db83d902fe0c943b68da903ca20e441e883b1092216c43282c718a9018e0048bc701a2037202ed1a3180500d618283f31bb6521a016c605191d009e0048a9f07aa024a00fc00915b22dec5ee88e901a2017200bc40b03d207b407380ed0bbe17542b3400f875607b2005c26d07ce1fe401382ac8013007c0f78009025a002c00f83e7001e0c4c00b91792a3d005e00b802d006a003c09687f114d9005e07d800f801200d400f800b03a60f9c0078017062645e441c887900c6019454840639ade04b200bc009006a007c00581d3005a003c53f8aeb08662c7a004c035003e00242188063025a17f412480172a6204b200bc063003e002400b800f15762f9c07e94e916b9018e00f80090862005c0168a73001e2c5432b8b0a802f00d403180c5089e002400f8431002e018c062812d0b4617f4004801f01aa092408094e915110356004801f0626005c03180c507ae06d409685fd0b3a1b0c06a83f71a823cccac487c50dc6144c2b887350da6136c21f40d5802e04b406280630012007c2fe8249020253a454340c580c6031409685fd026d031609680630012007c21885fd005a03cc00f800f29d221045484063802e002400f84310b3a04b42d18063018a0f6401680d50c9a2c5a06ac6c30012007c189852125521b4c32287bc818b0024016801f14ee03142188a74818b1b0c004801f06260fdc799851325520e3450b4063805a04b42fe800f14fe2c9c1c183d90c4e234c46d914511021eec3a6900f1a9a2c7a002d1410009005e01a801700c604b462f88d3105a3c648a282e318964ad43a6833d0167170409f8f8080c704b42fe8009005a007c007862511a2236c48a88810d5a10c40d6405f81aa0a7a00bc017006e17f43128a1f005a0fb408d402d805a018c02f8657003e0024019812d0862003c1188e8480bf018c09685fd003e0024019802d001e146431388db1102017c032cd4d16cd018e016812d0a32031202fc431001100b601a801f001204b413680330862017c059806507ee040c542876d0dfa41b4189802d0b3a144c17380631515040e05980fbaa2a04b2059c01f001210c402f812d006609b40078abb15222b141fa8d6f02fe20fc14a862b062624742ce859f0a260b9c113806380c631aa02fc05f025a0e0402f801f001200cc0968065aa2a2a1a02fc12d0bfa007c0048033001e2a441ec83ed15a6328c1328ac4803f04b408185fd029e03ec00f8065089e02cc02f801f00ca0e0457f40fb8166017c07d414f803e00d402f8065001e2a941c08aae825b00d40ce405f80be040e9b7800880bf040c059803500121d2c02f801f00ca0e0402f803500121d2c2ff825f14e9040e02f840101ee005c08180368167078400f405f803e01940598035002e00dc2fe812d01e6053c28c805e829f007c03280b3001e00d400b80370bfa04b407983f308e629fa096c01f0fc6065a079c00f006a03cc562411b801e00d400b80370bfa122c09b8b2c81e7003c01a8b1f2cf6083425040b383ce007c032800f006a005c01b85fd07da2b4c28c805f0986301202fc3f3073d007e01a80b3003e2a0c0078b5100be03cc2278adc81e7007c059805f00121d2c1f68b4b1506003c5a88ca30cd22d1a059c0f30236007c05980f300121d2c2268a6c81e700243a585fd0166007c0078a91026e2baa059c0b301e6046e004874b0802040e28c824e81e702cc00f800f00121d2c0798b7519462d9c28c873b060a475a079c0090e9602cc00f800f2152236c4408d6326de2d9a059c01f001e2a44200802d03ce2a2a016c0090e96003c548859f0eda140200fc01f00121d2c05980f300be040c201802c8207180407dc00f026e2c22079c12d016502fe0818fbc8167007c0b9800f00121d2c53f8601038d007e00f80b300be003c0048ca30e9602fc07980fb005b31341ec8601036e23444698915020207ec8a287c70f8a00b43dd87690eca1b143a8856881f7003c651805f17920f641818c6881e700243a5800f2a2a2aba059c19d001202cc651801e8167007c096951507d6053c059856f001e2b140288abb13360a14079811b193d007e07d8017006e04b4004936f00be063420181a713e62f0c28c801f2b62534c287906d0db21b543a7869b0ad1069e1f6805e831b003c096805f07da2f5a07dc0fb02e7005ca8a803681f7005c01b800f15a62abc2cf81a68113535c1da818c801f02240f88dd102e60f4c0f1800b290a003c07d418da4620e4c402877103be0baa0b9c08900be078c0059485001e1d2c2fe87d502e60734468914104d6150409b8ae102c606320f1c08903c6)))) (q (q (ReplayFast.packedGroup 6 0x196c28440838012502caf184650012502c04180a111b245ec5d58b7304060e445ea40a180122cac1c6881d060e0c0457c8203160d020e0048b1316b60e4446c808504062e4a03bc009164a45ec607406380122fcca8a8b5a80b30024a05807700b20fc41e88011190a230c0f781772ac2018c0418bb30afe2f72041cd23001209a45d7406380122fdc5f988a106f22e4c188808480b30024af183d100b22ddc5bd804b06f22d3a02cc009002202c40418063070a0f440da85431bd21cfc02d8e730e8a21dc43c80a1015613743a6874f228207ec438882d228a369409d8c83189601642af833d016615cc29a406381460024031804b07222f62051c00900960e345ee83011f45018e2e08062810700245fb804b0722021203bc00928162ccc5978b1300ee22846408af9123e0c444408083160d01de004940b16662cbc58988c515d101a6092957e80c70e3430180be80bb05fc08c4057863a041c09a40478012004c01080370b7200545478023153e0fd4a128ad90c0e476448389150bc6085c0048ab915a21d4c1c380628027008401b81b9002617dc02a9498802700240098021006e16e40238069002a2d92013c021006e51540139452808f004c01080370b72008c0349425001216e45ce8be51806302c05486db10de13cc5e38907121e1bec8a088a328120334a488177019207645fe40138026008401b85b900d1004e01080370b720054a128021006e011c29b816f0025011e0118021006e06e400495e30c2216e407880a301ae011c43b88790a2614848a0914500ee037404d8057019a326418584f10b1203142eb841d0f921cbc7fc87a52ac21d342ac805d09263f4a04dc0090135015630e805481e300248ed8b408147002405186ad1725035e308887710f2450448a914501ba015c64493f3019a32642c580d6808f509430883d30d761afc186841b10ee21e48a08915228a037402b8c8927e6033464c858b0ec61b8c06480c50a7605b433580470e3e4bc206ec00917ee4eac60d409b97264eac5d5408d8012237a031c00915722b0c16e8a9f151e018c56883f1036e2434489881d064a217c13d405d801201745d2407981e2050403c8837092243ea03cc49d096501c60048b9d040e2f92036c00911f500a60048b9d06122b0a011d36f0037006c010803700460c4c16b85d30b72299401487890f1a565a014c021006e18c431681af04aa00a403586fb0ce5008e01080370036174c5328cd30c6219b4014401b8036008a033c009155a2b0c18080668047008401b85b9004601a6304859a80cf002455c8aad158657145684023804200dc011877708220b5c3b987790ba60fac0ea85b903720bac0338f290e8e01a40c595bf01e6114c07d40699e52477c07e4067804200dc01185d30b720fac178863100ce4a54034912d0352175c09082d1011901a6034819f00f1019e00485d3004200dc178863100460fac0ea85b9035606bc0a2806900d60484ab094e11c5a026c08087171cba426a011c5d3004200dc2dc83eb0372008c0338f2900da01c41a881d123be176c3558195284a104406e4067804200dc2e985b907d60bc4318952328961aac896847100cd04060048ab927922b4207ed2170d0a187a07dc6bf0f121e0cac681090d2503ce5358467065247ec1bd40dd87921d0c3d487ab2af651ba038c18b00e2548a062c00901a227d42be8bdc813719cc38d94e080d30fac0dc816102aa019c2f6861e80c700240318ab880cf05840aa809a8043007c0108163006610148ab81d3071e43e49fc85d500ce08248a44067803e008401981d300d100ce00f81ef006600849f694732a960e4c0b1856f06a60644a71403380120084a0880670012008400f8033072650445618a8f07a605fc0628ad901aa1d3423183230716087a062ce01003d00869e680208127171428f405d8616262a010c0090042007c0f78b5b2a2a37445fb4021803e199c010801f00ba290c6e881ef00122d044508b7a80bb00241ec80331c02290c5bd80d52346569201ac60504c900860048021173a2b0c32880a90db6214c14740218012007c7008c0b00421d4c02e402187b2035200fd3cd0012007c0108085155a00b600480668043007c01084c3001225b4016806700122a3ca8a8ad8805b002455c8b5b01a236a441e885b26de05c45c94021804200b41c993ed03ee027401a8065012608fc1e98305018a0356a9987ba812700241ad8b9c80cb0024561889f153d00d61c981f727da058c481840f04ee04f4409875d032606c2016c0090042007c55c801b28062e4a010c009003e0084016806700122b0c4128ad8805b007c010839302c615bc01693ed06a648b2016c7d5011100860048ab916b62f941e995610069007e00f80610041009e1d591fe804300240108027178e0fc419995b3155a0f6400f801b170e0c2c9e34027801200846518bd512da048c5ee4021805a0194049802701aa0c141f9807300120f6460d8bb3064a059401040d5804e024c01680650ea60c1403980c58012533c5d94093a06e007a032c009005a0f6400f903715b20c941c3876d05de173454f89072346018a016c009003e130c0164063a7562b42016cac32806006c5ce40278036007e9e6801e8043098c36d80a91e1613a4995874d10aa174446b8116803f002400f8021169e2a3c8d194031681) (q (ReplayFast.packedGroup 6 0x9e407b802d0026019c1ea91db00e200a4081806900fe070a034c343023a501a033c02d23b604b2026c0210c6e00da025c0f727da004a022c0a9015a03c201fc0a7015202e2017c1c5034e0c040dc4019825a00640814015a8aa00bc0c485b9035e06ac01f80e905b6077417680ef03660054af38174805f06242dc95e72666326c30a8393005e490c3558d3900ce326c99995e7070a0e4c0c48615005e490c2dc86ab1a72005466982b7009a514c1f793e90b2e515427c94dd038a01e402280dd025a0634192814d024a0464052804a808b01a402280770442021203cc0e301fa088403bcf951f2612347c84069910a0114088818700fa21f411088471f2a3e4c24c825c808b074407e8885032d010e0d3813703720f34216887b095500be3c485b90312515401793530c82175c27c822c805f51543c4804309f214142dc80150f1a1e241c995e72666326c017810a80874ccc1c995e70312326c2478067038a04cca58402f8c2a16e40c4869700ee0004a2a945301d20ed41d583b7008a515407780e9000206cc021817528aa514c1da86150b72062434b8077118204cc27c8505005e1afc3c687990cf60baa017c8c128aa03a407781b30086514c1dd85b903121854398864b00d2175c03c804d005d04cea2983bb28aa18542dc81890d2e01dca91822d2b5e1e343c185d705d600bc026860a808716e402141258c2a16e40c4869700ee049401694e901ba03dca2a9453253203a407783b507560edc1108045036604cc021c6c308ce063c2908043033e0ca2099c18d28aa16e4096818901ee04f40ba807d11821d4c73b87830f32453c2cb84f900f101160d49401008a58cc1d182b4824b579c0d3410987ea42e2083c3f101ba0ffc0a0408387ee31943a288790e9a451404140e587e24be2041c0830f5d037e1a7860f0bea107c0b0863f1419036e2e38526817b171c3d740b981724ebc08440b98b8e042205bc7e50d3d026618b831f0fc60c6c04c83e52b7a026418d81b7010a081c1c483e510a20e547bd409983720c6c0db802d010a081c07182f9288201fe4188853280d012e1ea826305f6081c1a3828a805704dc1f2802303aa048406d8192803b008401b4019a2f60632001c13f005a45ec0a540018c5e006418e816b0002080c02940018a520f9c18e88c3009618bc00e807f026604d407280df016e000c457802b12aa0d841ae800105320f2420886170d4e1e040f187ca809701fc04c81bd010e232405e8081003218bc00e831d0a52012c02983e705be25541ae950706c2203c0f084e505d61aec39a84110535006600e807f0c2202e404c8e6f0022006205cc01d2a06579c00e807f031618c40c28087017200440b394e2817301fc3188087016e4dda02bc22101b9007600e838500ae230c1c9839502d6014c02893a7028205b40968d6b01ad01de16b869103e501a603b80b2803b00740c58199030a041c02b9376803b007402bc393002100762dc801d0a5204cc06f80570a7a00ac09a80b9035208b4034846f0bd101a629e8159034617e4350401d8c2201fc04c819f034a39bc29e9401045a1654008832f08de04940f98348803301fc04386310ada01fc04c80870c6202f400e85f900d214f4040802b0032068411682d713de17c427f87370f0a1cd2034c07f013214f40438631024a068411684f10e160ecc1e2806913dd0496092853d010e0204a00823b075a01a4159401d8b5e00720f2c3d32735078e1f38261054e0786196839318ad077e29493a883b30644376814a80130024a154011801200420e9c00911510746004836c839b0024ab041c78012572a0e2c0091cb906e60048aac836f00245c341ad80122d3a0d3c009158506760048a50832f0024607419380122b420c8c00916e506360048c02830f00245ea41838012306a0c0c009175d05ce0048c1282df0024597416d8012301a0b2c00916d9053e0048ae8829700245ad414180122d9209fc009151d04f60048bfc827700245c9413780122ae2098c00917dd04be0048bf2825b00245f2412380122fda090c009153d046e0048b40823300245ce411780122eaa084c00915f1040e0048b1c8203002459940fd80122c9207dc009162503ce0048b2a81e3002453e40e380122c1a06ec009178d035e0048c0a819b002456c40c780122eca062c009182902fe0048aca816700245f540b180122f3a051c0091749015602a82d281430fdc73940978bea455c0094095a2ae006a041d0bf0a0d01760048ac3070e2ae202cc00916662fdc3768c1a80a70024028805316ca2f9458e83d7180e2f1c1ff8059101e2e74131814a80b300240288b1d17ca301c0298b65178e302c1eb876d07fe052c09782f280a700240288c0703de00240088bc7118600245f28b1d036a2e740e2805318150146004940b010601643ea805117e62d6c407919917260604042405180120164a0580832b9601445978ae900121f54407919924622be45838763070e0172028c00900b21f54041940b0022014440786170dee14a48b087390e6e07f435f86e108464a7a028c0092816025460b8b7300120f4c192805101f2031c5ea8e011755025600493e7101e2ebcaf58b408107578402c40538faa014c04b40598012502c02c85f9002214a404181bb0c3232140718c1f1186152c0c18187119604c41dd80950be2) (ReplayFast.packedGroup 6 0x16c0a5404f83324924002830d08260e1401680a7013e06d402d8123118e013a04fc005005a03ec080838100ed00ee002830d082606640d2838500f600b46c180a710ee21f48a08915108e027c07d8101029e0e0418794090c0e322465993f3006e0ddc0bc817d0ec61d9c3b580c901961b8c365944b04b200eca168cf7119a4bd47c8409f800a0fc428e405b870a001403d83251b0621f44238879228a20b443b83f1061a016c4ea8c830c46312c43486c70292051c04f822304b1003624a800c8143125c006409b8926003203ec07d0019025e28b800c812b1244006408989360032041c5a100190206244800c80ff11f4006407989320032035c3d701d501960aa80de808f104c0234061994e025200fc2b9003d017607b8096802703dc009405186aa15f2026c48d0019000e0a780030321012e1838301036d010e016800480730204447403587a602e408d83f5071605442c9841903021d3443b88790b72451401a809b0e9214dc2ea87d51932031a01ac82d190605141c9896106c6045c65084d9054500ae0358e88802f0a24a4540058056509401a801701a6001201ac043024203340d383d3000a005c1f4802b02c600d41c985b927da455c2f7813f036202742eb85d510261b6c0328c4703721b8c01c4043802e00142f9802a806b00140268017802e001402381a68057001401081ca8047046c1ee826307ca0ccc3f1806d10a2008c09f80a910422134681934a80470ccc0088cfe801b0034011813d275e008c00685c70279008e9ed8023008618bc05f80350fc651044188853014a07441ed936b04ae0262011d3cd001a04f401180b107ca00aa01ad36f014500ae00682af0279008e01180bf001a04f426181650056028c006813d10de5214062402b801a4dbc09e4023801a18bc09e400d804600342e394250b09008e025802300864f340064023806a008c0158a9900a2210c54440518056008c54c805111b2010a028c0610019008e00684130046006c021403587ee1472011c02307a603940bd8023806a0ccc015800d0046010c8bd85bd158d00d61c5802b006a2a240068ab32822010c6328049815621da01ac00d00562acca0880432a2a00dc2d987e107260e2c041402ba8160036209800d017e00b4009802b07ee0fcc1fa80c50162314c0b2402b808600340e88387192a02fa006c04902ca00d41c9802b02e6049c12d8043018a0e84051831d0e2221e4006402b809205941e9802b107245048a2887700a210b40584051aa2a031470091d90145012601a839300f200d417081732bc203141e98379016100d601a84132bce03d40284035816605941e98049006a05ca024c38d0b720fd41e9841910ee21e441691452756065ca1280490a6e031402180d91931012e9d880c48087012c58b80fd00862b8c044804b162e03f40218ae300fe2c8c02e8b27190224648a293ab112a2c82021c07f164603f4a8a8043164d022605b8b0c8097012c03fc97f01f9012e591805d164e012ca8a8ae2809701fc02e8b271646012c53b94e916020c14094407f809629dc8ed80b880bb010c07e404ba81603f2021c043284a2c8a021c5c70ade161200dd3832822006a015cd6f02c9005e0158004801700b4002c005011222740d3838b01e2001404480a1019a069c0058137064a0d2c0c980170086247c440802f02bd005e1e8840b002e1d3406a805c802f1704999807f002d002e07880050112028406681a707a206ec1f38393015a102c189826d19e64ccc70b81cf0396012c06a80ed01ce1d34a51800a815b069c1f883d10086247c440802f082d02ae48a80428143028470081b88143240c064924902ee069c15c8c4f0faa1b8c44c802f0ec60dfa044c12111b203c203fc15d03950176a2980368087320403b400580860014078805d05f20c6c09080ad04c61b6c115405da6da0012021c005072a04fc02180cd0c0e100c07881b503721f8c1ac8cdb026e048425a93e7015a32ec36d83a50326082c41685c10e9a1ea43b1838900fd00160d3813f00860334303840301e202240dc88d902420c4c002839307ce1c440748919107231e2002c1a707a2181c0da805d014237a439f86dd015621dc09c80048113010c078813f019a0e440d3404381e203bca4281a70086324c0904043a90a0ae43ea923101121d8c02e804281df04fc07881b9284638040e588ab024103a6189889081c3088407140c187a60f7408c40bb87e24e6c46386db018d029e053812d07a203ea053c3cd07ae040a046c141025a040caf5818c80ff2464431815280f30c640a1831105260384165812b077a0ebc139966680ef005401b40698236130c05c405f8296130c07d404f802a04ba025c313233900f6205945302da492406b85c1002e017c3c185488073497401c804e80670c940e6834a803300640b6803302060f7c0d385e51056450448a803d1ade050201ed0371902035a00cc033034e040c1ef85d50bae00642d6942501ae17944158c99002a050200cc02d003100ce0d38013009600cc0b68e6f07d2058c2ec85d50bde0e4c2dc818b036202ec01e808d1026030437d827310960452020c2152452010409a406780ce03dc0098069025a275407d406980d2081c1859407109e21e403483d501c901a607b8013020601a442a9133288101a607b8279005201c4a0340678152))) (q (ReplayFast.packedGroup 6 0x7401b802100060044013819d0306063401a8050804f004400a8027024604b41aa83f7010a30dc01a85b9027659e408483130a9a3eaa013d17b002900860098004803b00842b78011004e01641c08062802340dc0119425006e521400e80270086005400882f91ba2041c0ec83df0c0a03e40148084804f010c0464011a2da008c0028035206e008c0218027284a00dc015801d002a004407c90370046010ca128037000a00f4089883880230044047814a805750940118037206e5214010808c804f50940118037000a40dc0418011003a00d400a80431ade04c441c80f9105a0634a20936f022d008e011880f00121f5491894a9004e077c1da83ab0f1a1dfca6f40238056509400487d5004614a40e48039100a11d2015d4250faa18bc8cc8052804f0024294811e803739ac7bc8709046639ec3d1802b1d05003e261802f0036183c2fa802700ca44c489680b5015e0b64007402f8986015407a8004802f4bbc9988017265d002601787e1001100be06d8008801b003485090ad012a3a0a00fc04b01ba0bec08c4015802a00fc00080b8802b007c0228005020200b405380fb020600bc356816f10ee00548a0814f1b0a013c01880e2808b001401680fb003e040c01f80b9008a038ca12816f1486493c0a74045803e040c002802d01f61ab443b8857060a0174022805a80bb00140689037029d016e0a780f9284a05ba022c01f0206001418282b9005a029c44680e1020900fe00f810307e200fc00f8563020500fe00f838b0205008e28188cb0a0a163a00fc01f000a008c3d980e28047007c002936f017200243f182fb1f69007e1ca801f05720264485401fa6de007c0a780f7017200fc011401f81c600b407d832507b24dbc05c82631376007a011c023008a560202ac02d002500fe26181db01c60bfc034403b807e00d401d9224807f149401ac3bf038a03dc01f8037061a00d40a095151ba2035a01fc30d007d013e07f80f2807f509401a80f70086004c17c8141020604b406b8031031a55bc3e4882a807b35bc0a5403b877e171c2e080f7006a010c00982f701ee010c186808c806b4ec417c936d03de0712017c38101f500ae017802b09f213dc01a879f0a52308c03e8004801b0034044804d1cf90036740800d213d00ae3cf802a805f00bc04080358f3e3a3a017c79f215500ae74780892161008e18f800b27b6001200fd4850201002e18b831b003e0c7c061803f00164f6c04c8035004600bc04b84070db613a44268855116621d427584ef0b96173c01d8efb0e42196477c80a1013601fc7178ef700563bca01dc7270e5a3c1430c8015013601fc0f68d17006d00d62fd800a805f002c2fd83170636007c18f80c3007e002c9ed809900460be44d394ce804704ec1ca842b02ad002e005831b003e00fc18f80c3005e389418d802300164cc4997868f0fce006405e4023801600bc011831b003e00fc18f80c31c4e00d43f38317063e024ca8d403580460c6c00f831f0186002c94d85251efd002e011831b003e00fc18f80c3062e002c7659335266e4bbc3674023a7b6008a017c7e7012601f2011c31b003e0be404c802d00da0ffc0688023046a00bc05c813b1a9e20aca4291411b0a031a017c263040e0b3407d964910b1008e18d802d00da007c04c80d1007e0be4086881722823614a428101019e031a00fd36101320c7c0218023003e00dc18d8317072a4a640179483027500be04c80d105f202a4a6784e90e9a21548078801012e01f408740238986070418d802300bd004601e803b006a2d840088a8b061a0644017805d15c900f601a80111516064402e803516c20f4c0088a8b061a0644572802f28662dd4416860d0fb60e2c3e88879082900ee37b8b74806b4f6c0c8402f87ee00441b98a8a8023502c0c8400980220c7417c831f00120304017811902821b6c8ec81ef121e037442982630522050c0e9402f87160c7418f800901820be418c83f103ca00bc36d9037017600540c0402f823615fc0d64009805e002413182b9063e004418e82f907ba0f1c36d91d9120e243c42b885302e20b3c01d829101921b8c1f4809d0a524aac0eb4009805e076c18f82f9063203740048c76805f0c740178319036d00be18e831f0232076c00882b904420e2c017929903d600d41c99066805f04641e981db005d00ee06e81d3283900be0838119036e0604444811a805305fca4f842c8033001c0d293ae800f0e5400380050002001c00287b3000e00140cc819f0726366c03d92ef0022006402583d3005204ec0db82211ea6402c1a290530f2a415a014c3f1070a00a410380850442098c7b68d5d082e53b443b87892a1d00a67b5900b06ee408200cc11901ba01c40484007805a0e5407b803b000e019c08c400780520c4c1c980f700760e5400c80610206015c06e8d9b0332067c1c2812d064a34241a5818d000e05040128055006d001e07b9249002a035c01b876d1f421e24003402980520e5407b803b00f600bc02b8db2805f00a41ca80f7007606640cf802d002604b408180f71e823d740a6818d007a05040bf815a80530e5407b803b03320e1417c802f005209b400c8061020600b4096850d064a035c1a5818d007a0504ae0815a807700ec002802d008d00ee2098005070a013c0e3803b005a360c0538877284a450401b8d6f029e) (q (ReplayFast.packedGroup 4 0x7c001800500120d5c11c8e33012a13849288e2a801700241c98040800f000c002800100161ecc29494db003e022c0038009001e0034193819b0f160dba007c003000a021c0038009002e08640cd828906dd002e001800500ea14a42dc85450c2200043d9800b00de465c17492230c75002e00180050a5216e4004801f0016001c006933119420044120400d9ef20c9c64e800d001e01348488233209d003e122908e801b422c119904a801700348d9801b037e022473040038006002c9b64003805a03dc001800f00f601f429086c3267e51c497b827c801f03dc00185c1003a00b40e6803b001e0064010827500e23dea007c00f028a03dc00185c1003a004c0a081a903de015c9f08e44801f00740098141005a04b419281cd001e005401d80f7000601ac0388021000e39040ac8169032a0ada010cfa31c920c4c6cd80571f1d004e00e802101ae03dc0168003002600543248599105603748a0803101ee35bc01b4021803a03dc016812d0faa509401b8025272214e406e401d805a03dc00e80470029007601d83d307e200b40e6934280230044026809b215d004684f80792145000e00280350086000c008801d024604b40248396803b010c0028013002a0074019818c803b010c0028013006a000c008805900e601da001c043000a) (ReplayFast.packedGroup 2 0xc00280070fc20002003c641000100162e3800080071494000c0010006008c00240018002000c31780048003001c00180050a52000400487b3003e536c0058f79037e1c24361801b0496022467187a31cc1002e00180050f6614a4a6d8001000e3284133800b1942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37572 : (runProg 6 (evenMask 217) (s37572,get4 s37572 0) p37572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h38 h56 h62 h64 h76 h80 h84 h91 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R (R Z7484 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5732,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z6630,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u76 Z172 76),Z3619,Z7620,(R u76 Z172 76)⟩,⟨Z1105,Z4769,Z1105,Z1105⟩,⟨Z1823,Z6062,Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z6821,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3861,(R Z7758 u64 64),Z360⟩,⟨(R u20 Z1206 20),Z5105,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2016 103),Z6288,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),Z7017,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z534 u12 12),Z4163,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u27 Z1385 27),Z5421,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2212,Z6444,Z2212,Z2212⟩,⟨(R u124 Z3081 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z7510,(R u65 Z27 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z4525,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R Z1653 u80 80),Z5956,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6692,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R u38 Z256 38),Z3674,Z7645,(R u38 Z256 38)⟩,⟨Z1133,Z4812,Z1133,Z1133⟩,⟨Z1839,(R (R Z6110 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3894,(R Z7822 u64 64),Z389⟩,⟨(R Z1248 u84 84),Z5150,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6317 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2879 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4198,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1474 29),Z5466,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2244,Z6476,Z2244,Z2244⟩,⟨(R u124 Z3097 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7554,(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z4571,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u38 Z1723 38),Z5986,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2486 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z296 u102 102),Z3730,(R Z7681 u64 64),(R Z296 u102 102)⟩,⟨Z1154,Z4853,Z1154,Z1154⟩,⟨Z1860,(R (R Z6173 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u124 Z2668 124),Z6871,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨Z2133,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4251,Z671,Z671⟩,⟨(R u93 Z1495 93),Z5532,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6534,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3211,(R (R Z7441 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,Z7583,(R u1 Z103 1)⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z6024,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),Z6799,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3771,Z7718,Z334⟩,⟨Z1182,Z5062,Z1182,Z1182⟩,⟨(R u38 Z1937 38),Z6226,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6959,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u76 Z496 76),Z4122,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2182,Z6404,Z2182,Z2182⟩,⟨(R Z2997 u126 126),(R (R Z7298 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4351,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6569,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7461 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R u20 Z895 20),Z4443,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1583 93),Z5742,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6642,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3637,(R Z7631 u64 64),(R u76 Z182 76)⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6825,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,Z3874,Z7771,Z369⟩,⟨(R u20 Z1213 20),Z5114,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2025 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2833 103),(R Z7030 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z545 76),Z4167,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5430,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2229,Z6452,Z2229,Z2229⟩,⟨(R u124 Z3085 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,Z7517,(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4531,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1657 u80 80),Z5964,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6718,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u38 Z263 38),Z3706,Z7654,(R u38 Z263 38)⟩,⟨Z1140,Z4819,Z1140,Z1140⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3979,Z398,Z398⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5172,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6322 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2883 120),Z7089,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4210,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5488,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6494,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3101 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,Z7567,(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z4588,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1752,Z5996,Z1752,Z1752⟩,⟨(R u49 Z2498 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z300,Z3738,Z7688,Z300⟩,⟨Z1164,Z4862,Z1164,Z1164⟩,⟨Z1865,Z6188,Z1865,Z1865⟩,⟨(R u49 Z2693 49),(R Z6900 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z476,Z4012,Z476,Z476⟩,⟨Z1329,Z5225,Z1329,Z1329⟩,⟨Z2150,Z6356,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4318,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1499 93),Z5541,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u76 Z2288 76) 124),Z6542,(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,⟨(R Z3237 u61 61),(R (R Z7445 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7589,(R u65 Z117 65)⟩,⟨(R u29 Z1057 29),Z4707,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1797 103),Z6032,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),(R Z6805 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,Z7730,(R u103 Z341 103)⟩,⟨Z1193,Z5068,Z1193,Z1193⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6236 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6971,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z500 76),Z4134,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u27 Z1363 27),Z5270,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2186,Z6412,Z2186,Z2186⟩,⟨Z3016,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R Z771 u80 80),Z4369,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z5610,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6578,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z7468 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,Z7495,(R u65 Z19 65)⟩,⟨Z927,Z4451,Z927,Z927⟩,⟨(R Z1604 u91 91),Z5773,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6654,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,Z7636,(R u1 Z207 1)⟩,⟨Z1119,Z4783,Z1119,Z1119⟩,⟨Z1831,Z6082,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6829,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3878,(R Z7786 u64 64),(R Z377 u16 16)⟩,⟨Z1230,Z5121,Z1230,Z1230⟩,⟨(R u103 Z2029 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2871 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z564 u91 91),Z4172,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u124 Z1452 124),Z5437,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2236,Z6460,Z2236,Z2236⟩,⟨(R u124 Z3089 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,Z7524,(R u1 Z38 1)⟩,⟨(R u20 Z990 20),Z4536,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,Z6725,Z2472,Z2472⟩⟩,⟨⟨Z276,Z3715,(R Z7666 u64 64),Z276⟩,⟨Z1144,Z4827,Z1144,Z1144⟩,⟨Z1851,Z6146,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6856,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3984,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1304 u91 91),Z5182,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2083,(R (R Z6328 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 Z2887 120),Z7110,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4216,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),Z6508,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7431 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,Z7572,(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z4653,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1759 u102 102),Z6004,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2507 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3758,(R Z7696 u64 64),Z308⟩,⟨Z1171,Z4884,Z1171,Z1171⟩,⟨Z1869,Z6200,Z1869,Z1869⟩,⟨Z2731,(R (R Z6938 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z481 u12 12),Z4025,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1341,Z5234,Z1341,Z1341⟩,⟨(R Z2157 u46 46),Z6362,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z2964 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4327,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),Z5550,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2310 45),Z6550,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3261,(R (R Z7451 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7604 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4754,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z6046,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3821,(R Z7740 u64 64),(R u103 Z345 103)⟩,⟨Z1197,Z5091,Z1197,Z1197⟩,⟨(R u103 Z2004 103),Z6256,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2818 120),(R Z7000 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,⟨(R u27 Z1370 27),Z5292,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2192,Z6420,Z2192,Z2192⟩,⟨(R u124 Z3026 124),Z7341,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z776,Z4381,Z776,Z776⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5637,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2328 109),(R Z6597 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z7501,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z4513,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6668,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z7641,(R u65 Z233 65)⟩,⟨Z1127,Z4803,Z1127,Z1127⟩,⟨Z1835,Z6094,Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6833,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z382,Z3882,Z7801,Z382⟩,⟨(R u120 Z1237 120),Z5141,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u38 Z2045 38),(R (R Z6312 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u120 Z2875 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4193,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,Z6468,Z2240,Z2240⟩,⟨(R u124 Z3093 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7538 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z994 20),Z4563,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2482,Z6736,Z2482,Z2482⟩⟩,⟨⟨Z287,Z3722,Z7673,Z287⟩,⟨Z1148,Z4833,Z1148,Z1148⟩,⟨Z1856,Z6156,Z1856,Z1856⟩,⟨(R (R Z2649 u56 56) u60 60),Z6863,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z5211,Z1311,Z1311⟩,⟨(R u109 Z2116 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2891 120),(R Z7151 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4231,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5514,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6520,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z7578,(R u1 Z99 1)⟩,⟨(R u20 Z1010 20),Z4671,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1763 u102 102),Z6012,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2511 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3763,(R Z7711 u64 64),Z329⟩,⟨Z1177,Z4897,Z1177,Z1177⟩,⟨(R u38 Z1927 38),Z6212,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R u76 Z489 76),Z4032,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1348,Z5241,Z1348,Z1348⟩,⟨Z2170,Z6392,Z2170,Z2170⟩,⟨(R u124 Z2976 124),(R Z7264 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z722,Z4343,Z722,Z722⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5572,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3297 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7611 u64 64),Z139⟩,⟨Z1095,Z4761,Z1095,Z1095⟩,⟨Z1819,Z6054,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6817 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3847,(R Z7747 u64 64),Z354⟩,⟨Z1201,Z5097,Z1201,Z1201⟩,⟨(R u103 Z2010 103),Z6272,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2822 120),Z7010,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u27 Z524 27),Z4151,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1381 27),Z5302,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2199,Z6430,Z2199,Z2199⟩,⟨(R u124 Z3033 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4403,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5710,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6608,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3326,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4427,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5733,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6632,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z174,Z3620,(R Z7622 u64 64),Z174⟩,⟨Z1107,Z4770,Z1107,Z1107⟩,⟨Z1824,Z6066,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6822,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,Z3866,(R Z7767 u64 64),Z363⟩,⟨(R u20 Z1207 20),Z5108,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2021 103),(R (R Z6293 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z7021 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z539 76),Z4164,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u27 Z1386 27),Z5424,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2215,(R Z6446 u64 64),Z2215,Z2215⟩,⟨(R u124 Z3082 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R Z7511 u64 64),(R u65 Z28 65)⟩,⟨(R u27 (R u20 Z944 20) 27),Z4526,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1654,Z5958,Z1654,Z1654⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6708 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u38 Z260 38),Z3675,Z7646,(R u38 Z260 38)⟩,⟨Z1134,Z4813,Z1134,Z1134⟩,⟨Z1840,Z6114,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3903,(R Z7836 u64 64),Z391⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R u103 Z2063 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2880 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z607 76),Z4200,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1475 29),Z5467,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z6484,Z2247,Z2247⟩,⟨(R u124 Z3098 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7556 u64 64),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z4572,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u38 Z1729 38),Z5988,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2487 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R Z7684 u64 64),(R Z297 u102 102)⟩,⟨Z1155,Z4854,Z1155,Z1155⟩,⟨Z1861,(R (R Z6174 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6872,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,⟨Z1323,Z5221,Z1323,Z1323⟩,⟨Z2136,Z6349,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4252,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z5535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2285 124),Z6536,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7584,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6800,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3773,Z7719,(R u103 Z335 103)⟩,⟨Z1190,Z5063,Z1190,Z1190⟩,⟨(R u38 Z1940 38),(R Z6232 u64 64),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2787,Z6960,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z497 76),Z4123,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨Z2999,(R (R Z7301 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4352,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5602,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z7489,(R u1 Z13 1)⟩,⟨(R u20 Z896 20),Z4447,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1593 93),Z5746,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6644,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3639,Z7633,(R u76 Z185 76)⟩,⟨Z1116,Z4777,Z1116,Z1116⟩,⟨Z1828,Z6076,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6826,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z372,Z3875,(R Z7775 u64 64),Z372⟩,⟨Z1215,Z5116,Z1215,Z1215⟩,⟨(R u103 Z2026 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2867 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4168,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z5432,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨Z2230,Z6454,Z2230,Z2230⟩,⟨(R u124 Z3086 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7519,Z35⟩,⟨(R Z985 u84 84),Z4532,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1658 u80 80),Z5966,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2466,Z6719,Z2466,Z2466⟩⟩,⟨⟨(R u38 Z265 38),Z3707,(R Z7659 u64 64),(R u38 Z265 38)⟩,⟨Z1141,Z4820,Z1141,Z1141⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6849,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3980,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),Z5173,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2073 120),(R (R Z6324 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2884 120),Z7099,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4211,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z6496,Z2270,Z2270⟩,⟨(R u124 Z3102 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7568,(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z4649,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1753,Z5998,Z1753,Z1753⟩,⟨(R u49 Z2502 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z302,Z3739,Z7689,Z302⟩,⟨Z1167,Z4863,Z1167,Z1167⟩,⟨Z1866,Z6192,Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z477,Z4022,Z477,Z477⟩,⟨Z1330,Z5228,Z1330,Z1330⟩,⟨Z2151,Z6357,Z2151,Z2151⟩,⟨Z2942,(R (R Z7196 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z714,Z4319,Z714,Z714⟩,⟨Z1500,Z5544,Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R (R Z7446 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7590,(R u65 Z118 65)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨(R u103 Z1798 103),Z6034,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),Z6806,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3799,Z7733,(R u103 Z342 103)⟩,⟨Z1194,Z5072,Z1194,Z1194⟩,⟨(R (R u38 Z1948 38) u46 46),Z6238,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 Z2815 120),Z6975,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4135,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u27 Z1364 27),Z5271,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨(R u27 Z3017 27),Z7308,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R Z772 u80 80),Z4372,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5612,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6580,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z7469 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,Z7496,(R u65 Z20 65)⟩,⟨Z928,Z4452,Z928,Z928⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6656,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,Z7637,(R u65 Z221 65)⟩,⟨Z1120,Z4799,Z1120,Z1120⟩,⟨Z1832,Z6084,Z1832,Z1832⟩,⟨Z2574,Z6830,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),Z3879,(R Z7790 u64 64),(R Z378 u16 16)⟩,⟨(R u120 Z1231 120),Z5122,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2030,(R (R Z6308 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4186,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5438,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨Z2237,Z6462,Z2237,Z2237⟩,⟨(R u124 Z3090 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7525,(R u1 Z39 1)⟩,⟨(R u20 Z991 20),Z4550,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,Z6732,Z2473,Z2473⟩⟩,⟨⟨Z281,Z3716,Z7667,Z281⟩,⟨Z1145,Z4828,Z1145,Z1145⟩,⟨Z1852,Z6148,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3990,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5186,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2888 120),Z7112,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z618,Z4227,Z618,Z618⟩,⟨(R u93 Z1488 93),Z5502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u76 Z2275 76),Z6510,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7575,(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),Z4654,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1760 u102 102),Z6006,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2508 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,Z7699,(R Z323 u39 39)⟩,⟨Z1172,Z4888,Z1172,Z1172⟩,⟨Z1870,Z6206,Z1870,Z1870⟩,⟨Z2734,(R (R Z6939 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z4027,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R Z2158 u46 46),Z6378,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 Z2965 62),Z7215,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4331,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5566,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6552,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3263,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7605,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4755,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z6048,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),Z6811,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3823,Z7741,(R u103 Z346 103)⟩,⟨Z1198,Z5092,Z1198,Z1198⟩,⟨(R u103 Z2007 103),Z6266,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7001,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z505,Z4147,Z505,Z505⟩,⟨(R u27 Z1374 27),Z5293,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2193,Z6424,Z2193,Z2193⟩,⟨(R u124 Z3028 124),Z7370,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z830,Z4393,Z830,Z830⟩,⟨(R u29 Z1555 29),Z5638,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z6600 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R Z7474 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7505,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),Z4514,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5846,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),(R Z6672 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z244,Z3656,(R Z7642 u64 64),Z244⟩,⟨Z1128,Z4806,Z1128,Z1128⟩,⟨Z1836,(R Z6098 u64 64),Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z6834,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z383,Z3883,(R Z7802 u64 64),Z383⟩,⟨(R u120 Z1242 120),Z5142,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2048,(R (R Z6313 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u120 Z2876 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z600 76),Z4194,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨(R u124 Z3094 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7546,(R u1 Z45 1)⟩,⟨(R u20 Z995 20),Z4564,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z6737,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z290,Z3725,Z7674,Z290⟩,⟨Z1149,Z4837,Z1149,Z1149⟩,⟨Z1857,Z6158,Z1857,Z1857⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6868 u64 64),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2892 120),(R Z7157 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4232,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5515,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2280 124),Z6524,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7580,(R u1 Z100 1)⟩,⟨(R u20 Z1011 20),Z4672,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3764,Z7712,(R u103 Z330 103)⟩,⟨Z1179,Z5058,Z1179,Z1179⟩,⟨(R u38 Z1928 38),Z6216,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6947,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2176,(R Z6398 u64 64),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,Z4345,Z724,Z724⟩,⟨(R u29 Z1508 29),Z5576,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6562,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3298 120),(R (R Z7458 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7612,Z141⟩,⟨Z1096,Z4762,Z1096,Z1096⟩,⟨Z1820,Z6056,Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6818,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3848,Z7748,Z356⟩,⟨(R u20 Z1202 20),Z5101,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2012 103),Z6282,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7011,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,⟨(R u27 Z1382 27),Z5306,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R Z3051 u91 91),(R (R Z7400 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4404,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5711,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨Z2382,Z6610,Z2382,Z2382⟩,⟨Z3327,(R (R Z7479 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R (R Z7486 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z883,Z4431,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5737,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6636,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3632,(R Z7626 u64 64),(R u76 Z176 76)⟩,⟨Z1108,Z4771,Z1108,Z1108⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6823,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z365,Z3868,Z7769,Z365⟩,⟨Z1209,Z5109,Z1209,Z1209⟩,⟨(R u103 Z2022 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z7022,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z542 76),Z4165,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨Z2223,Z6449,Z2223,Z2223⟩,⟨(R u124 Z3083 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7513,(R u65 Z29 65)⟩,⟨Z981,Z4527,Z981,Z981⟩,⟨(R Z1655 u80 80),Z5960,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6716 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z261,Z3677,(R Z7651 u64 64),Z261⟩,⟨Z1137,Z4815,Z1137,Z1137⟩,⟨Z1844,Z6118,Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3950,Z392,Z392⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5152,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6320 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2881 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u76 Z611 76),Z4203,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,(R Z6490 u64 64),Z2253,Z2253⟩,⟨(R u124 Z3099 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R Z7560 u64 64),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),Z4585,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u38 Z1730 38),Z5990,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2493 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R Z7686 u64 64),(R Z298 u102 102)⟩,⟨Z1158,Z4858,Z1158,Z1158⟩,⟨Z1862,Z6180,Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,⟨Z1327,Z5222,Z1327,Z1327⟩,⟨Z2139,Z6350,Z2139,Z2139⟩,⟨(R u113 Z2933 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4314,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1497 93),Z5536,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u76 Z2286 76),Z6538,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7585,(R u65 Z115 65)⟩,⟨(R u29 Z1050 29),Z4692,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1791 u39 39),(R Z6028 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z6801,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3774,(R Z7722 u64 64),(R u103 Z336 103)⟩,⟨Z1191,Z5066,Z1191,Z1191⟩,⟨(R u38 Z1943 38),(R (R Z6233 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2802,Z6961,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z498 76),Z4130,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2184,Z6408,Z2184,Z2184⟩,⟨Z3011,(R (R Z7304 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z750,Z4366,Z750,Z750⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3309 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7490,(R u1 Z16 1)⟩,⟨Z908,Z4448,Z908,Z908⟩,⟨(R u93 Z1594 93),Z5768,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6648,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,Z7634,(R Z190 u84 84)⟩,⟨Z1117,Z4778,Z1117,Z1117⟩,⟨Z1829,Z6078,Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z6827,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3876,Z7776,(R Z374 u16 16)⟩,⟨(R u20 Z1218 20),Z5117,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2027 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2868 120),Z7057,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z551,Z4170,Z551,Z551⟩,⟨(R u20 Z1424 20),Z5433,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,Z6456,Z2232,Z2232⟩,⟨(R u124 Z3087 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R Z7521 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4534,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨Z2467,Z6720,Z2467,Z2467⟩⟩,⟨⟨(R u38 Z267 38),Z3708,Z7660,(R u38 Z267 38)⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3982,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z5177,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,(R (R Z6325 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u120 Z2885 120),(R Z7106 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z615 76),Z4212,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1485 93),Z5493,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2271 124),Z6500,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3103 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7570,(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z4651,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1754,Z6000,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z303,Z3741,Z7690,Z303⟩,⟨Z1169,Z4867,Z1169,Z1169⟩,⟨Z1867,Z6194,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2152,Z6358,Z2152,Z2152⟩,⟨Z2946,(R (R Z7199 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z715,Z4325,Z715,Z715⟩,⟨(R u29 Z1501 29),Z5545,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),Z6546,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3259,(R (R Z7447 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z7591,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4751,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z6036,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6807,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3818,Z7734,Z343⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨(R (R u38 Z1949 38) u46 46),Z6244,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6991 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,⟨(R u27 Z1368 27),Z5272,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2188,Z6417,Z2188,Z2188⟩,⟨(R u27 Z3018 27),Z7320,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R Z773 u80 80),Z4378,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),Z5616,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R Z7471 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7498,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4467,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),Z5782,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z6664,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7638,(R u65 Z227 65)⟩,⟨Z1121,Z4800,Z1121,Z1121⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨Z2575,Z6831,Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),Z3880,Z7797,(R Z379 u16 16)⟩,⟨Z1235,Z5126,Z1235,Z1235⟩,⟨(R u38 Z2041 38),(R (R Z6309 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2873 120),(R (R Z7070 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4187,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5442,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2238,Z6464,Z2238,Z2238⟩,⟨(R u124 Z3091 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7530 u64 64),(R u1 Z40 1)⟩,⟨(R u20 Z992 20),Z4551,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,(R (R Z6733 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z284,Z3718,Z7668,Z284⟩,⟨Z1146,Z4831,Z1146,Z1146⟩,⟨Z1854,Z6152,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3991,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨Z2107,(R (R Z6332 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u120 Z2889 120),(R Z7117 u64 64),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4228,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2276 124),Z6512,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,Z7576,(R u1 Z91 1)⟩,⟨(R u20 Z1008 20),Z4655,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1761 u102 102),Z6008,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2509 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3761,Z7705,(R Z326 u39 39)⟩,⟨Z1173,Z4889,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6208,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z6940 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u76 Z486 76),Z4028,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1345,Z5237,Z1345,Z1345⟩,⟨(R Z2159 u46 46),Z6382,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2970 u60 60),Z7241,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4332,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7606,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4757,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6812,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3825,Z7742,Z347⟩,⟨Z1199,Z5095,Z1199,Z1199⟩,⟨(R u103 Z2008 103),Z6268,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2820 120),(R Z7008 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,⟨(R u27 Z1376 27),Z5297,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2197,Z6426,Z2197,Z2197⟩,⟨(R u124 Z3030 124),(R Z7382 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4401,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5642,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6604,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3324,(R (R Z7476 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z7506,(R u65 Z25 65)⟩,⟨Z934,Z4515,Z934,Z934⟩,⟨(R (R Z1631 u16 16) u64 64),Z5856,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2435,Z6674,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3671,Z7643,Z247⟩,⟨Z1131,Z4807,Z1131,Z1131⟩,⟨Z1837,Z6102,Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z6838 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z385,Z3885,(R Z7807 u64 64),Z385⟩,⟨(R u120 Z1243 120),Z5143,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6314 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2877 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4195,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨(R u124 Z3095 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7551 u64 64),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z4567,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2484 u80 80),Z6742,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z294,Z3726,Z7675,Z294⟩,⟨Z1151,Z4849,Z1151,Z1151⟩,⟨Z1858,Z6170,Z1858,Z1858⟩,⟨(R u124 Z2662 124),Z6869,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z5215,Z1317,Z1317⟩,⟨(R u109 Z2122 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7169 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4235,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),Z6528,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,Z7581,(R u1 Z101 1)⟩,⟨(R u20 Z1014 20),Z4673,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1786 u39 39),Z6020,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),Z6794,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3767,Z7715,Z331⟩,⟨Z1180,Z5059,Z1180,Z1180⟩,⟨(R u38 Z1934 38),Z6222,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2764 120),Z6948,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z492,Z4047,Z492,Z492⟩,⟨Z1354,Z5246,Z1354,Z1354⟩,⟨Z2177,Z6401,Z2177,Z2177⟩,⟨(R u124 Z2987 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z741,Z4347,Z741,Z741⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5580,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3299 120),(R (R Z7459 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3617,(R Z7617 u64 64),(R u20 Z160 20)⟩,⟨Z1098,Z4763,Z1098,Z1098⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z6819,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3850,Z7749,Z357⟩,⟨Z1203,Z5102,Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6284,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),(R Z7015 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u27 Z529 27),Z4161,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1383 27),Z5418,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2210,Z6434,Z2210,Z2210⟩,⟨(R u124 Z3079 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4419,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5712,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u45 Z2383 45),Z6614,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R (R Z7481 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z9 1)⟩,⟨(R u20 Z894 20),Z4432,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1582 93),Z5738,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z6640,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3633,(R Z7629 u64 64),(R u76 Z178 76)⟩,⟨Z1111,Z4773,Z1111,Z1111⟩,⟨Z1826,Z6070,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6824,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z3873,Z7770,Z366⟩,⟨(R u20 Z1212 20),Z5110,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2024 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),(R Z7026 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4166,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u27 Z1414 27),Z5426,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2224,Z6450,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z7516,(R u65 Z30 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4528,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1656 u80 80),Z5962,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6717,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u38 Z262 38),Z3689,Z7653,(R u38 Z262 38)⟩,⟨Z1139,Z4816,Z1139,Z1139⟩,⟨Z1845,Z6130,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z3978,Z395,Z395⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5156,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u103 Z2065 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2882 120),Z7084,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4204,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1478 29),Z5472,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6492 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3100 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,(R Z7565 u64 64),(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z4587,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1736,Z5992,Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3737,(R Z7687 u64 64),(R Z299 u102 102)⟩,⟨Z1161,Z4861,Z1161,Z1161⟩,⟨Z1863,Z6184,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,⟨Z1328,Z5224,Z1328,Z1328⟩,⟨Z2146,Z6354,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4316,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6540,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R Z7587 u64 64),(R u65 Z116 65)⟩,⟨(R u29 Z1051 29),Z4706,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1796 103),Z6030,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6803,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3793,(R Z7726 u64 64),Z340⟩,⟨Z1192,Z5067,Z1192,Z1192⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z6234 u16 16) u80 80),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2805,(R Z6970 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z499 76),Z4132,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1359,Z5267,Z1359,Z1359⟩,⟨Z2185,Z6410,Z2185,Z2185⟩,⟨(R u27 Z3012 27),(R (R Z7305 u16 16) u80 80),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨Z767,Z4367,Z767,Z767⟩,⟨(R u93 Z1531 93),Z5607,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6576,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3310 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7494,(R u1 Z18 1)⟩,⟨Z926,Z4450,Z926,Z926⟩,⟨(R u93 Z1595 93),Z5769,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),(R Z6652 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7635,(R u1 Z195 1)⟩,⟨Z1118,Z4779,Z1118,Z1118⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R Z6828 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z376,Z3877,(R Z7781 u64 64),Z376⟩,⟨Z1229,Z5120,Z1229,Z1229⟩,⟨(R u103 Z2028 103),(R (R Z6304 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2870 120),Z7062,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z556,Z4171,Z556,Z556⟩,⟨(R u76 Z1451 76),Z5436,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨(R u124 Z3088 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z7522,(R u1 Z37 1)⟩,⟨(R Z988 u91 91),Z4535,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5969 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6723,Z2469,Z2469⟩⟩,⟨⟨Z275,Z3710,Z7661,Z275⟩,⟨Z1143,Z4825,Z1143,Z1143⟩,⟨Z1850,Z6144,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z402,Z3983,Z402,Z402⟩,⟨(R u93 Z1299 93),Z5178,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2075 120),(R (R Z6326 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2886 120),Z7107,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4215,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2272 76),Z6504,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u124 Z3104 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7571,(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z4652,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨(R u113 Z2506 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z306,Z3756,Z7691,Z306⟩,⟨Z1170,Z4883,Z1170,Z1170⟩,⟨Z1868,Z6196,Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4024,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨Z2156,Z6360,Z2156,Z2156⟩,⟨(R u62 Z2953 62),(R (R Z7200 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z716,Z4326,Z716,Z716⟩,⟨(R u29 Z1502 29),Z5546,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,(R (R Z7450 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4753,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R (R Z6042 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6808,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3820,Z7735,(R u103 Z344 103)⟩,⟨Z1196,Z5089,Z1196,Z1196⟩,⟨(R (R u38 Z1950 38) u46 46),Z6254,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 Z2817 120),Z6994,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨(R u27 Z1369 27),Z5276,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z7332,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4380,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z7472 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R Z7500 u64 64),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z4468,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1628 u64 64),Z5838,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6666,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7639,(R u65 Z232 65)⟩,⟨Z1122,Z4802,Z1122,Z1122⟩,⟨Z1834,Z6090,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6832,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z3881,Z7798,Z380⟩,⟨(R u120 Z1236 120),Z5138,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u38 Z2043 38),(R (R Z6310 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u120 Z2874 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4188,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z6466,Z2239,Z2239⟩,⟨(R u124 Z3092 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7532,(R u1 Z43 1)⟩,⟨(R u20 Z993 20),Z4552,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5976,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,Z6734,Z2478,Z2478⟩⟩,⟨⟨Z285,Z3719,(R Z7672 u64 64),Z285⟩,⟨Z1147,Z4832,Z1147,Z1147⟩,⟨Z1855,Z6154,Z1855,Z1855⟩,⟨Z2628,(R Z6862 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨(R u109 Z2110 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2890 120),Z7122,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4229,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5511,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2277 76),Z6516,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3176 62),(R (R Z7434 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R Z7577 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z1009 20),Z4656,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3762,Z7706,Z328⟩,⟨Z1175,Z4893,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6210,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2743 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u76 Z488 76),Z4031,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1347,Z5240,Z1347,Z1347⟩,⟨(R Z2161 u46 46),Z6384,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z2975 124),(R Z7256 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4341,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5571,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3296 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7607,(R u65 Z130 65)⟩,⟨Z1091,Z4758,Z1091,Z1091⟩,⟨Z1818,Z6052,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6815,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3830,Z7743,Z353⟩,⟨Z1200,Z5096,Z1200,Z1200⟩,⟨(R u103 Z2009 103),Z6270,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7009,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨(R u27 Z1380 27),Z5298,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u124 Z3031 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4402,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5646,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6606,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R (R Z7477 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7509,(R u65 Z26 65)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨Z1641,Z5954,Z1641,Z1641⟩,⟨Z2440,Z6680,Z2440,Z2440⟩⟩,⟨⟨Z249,Z3672,Z7644,Z249⟩,⟨Z1132,Z4808,Z1132,Z1132⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6839,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z386,Z3886,Z7818,Z386⟩,⟨(R u120 Z1247 120),Z5147,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2061 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2878 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4197,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1473 29),Z5463,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,Z6474,Z2243,Z2243⟩,⟨(R u124 Z3096 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7552,(R u65 Z63 65)⟩,⟨(R u20 Z997 20),Z4568,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6746,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z295 u102 102),Z3729,Z7676,(R Z295 u102 102)⟩,⟨Z1152,Z4852,Z1152,Z1152⟩,⟨Z1859,Z6172,Z1859,Z1859⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6870,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5216,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4250,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2283 76),(R Z6532 u64 64),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z7582,(R u1 Z102 1)⟩,⟨(R u20 Z1015 20),Z4675,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1787 u39 39),Z6022,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3769,(R Z7717 u64 64),(R u103 Z333 103)⟩,⟨Z1181,Z5060,Z1181,Z1181⟩,⟨(R u38 Z1936 38),Z6224,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2773 120),(R Z6958 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨(R u124 Z2988 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4350,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5598,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2318 109),(R Z6568 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3618,Z7618,(R Z163 u12 12)⟩,⟨Z1099,Z4767,Z1099,Z1099⟩,⟨Z1822,Z6060,Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z6820,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3854,(R Z7753 u64 64),Z359⟩,⟨Z1204,Z5104,Z1204,Z1204⟩,⟨(R u103 Z2015 103),Z6286,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2828,Z7016,Z2828,Z2828⟩⟩,⟨⟨(R u27 Z531 27),Z4162,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1384 27),Z5420,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨(R u124 Z3080 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4420,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5716,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),(R Z6625 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37572 ok37572)
