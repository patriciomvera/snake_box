import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s29382 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3342663) (lf 972867685371478052) (lf 155659)) (node (lf 6912598055) (lf 684626313432203280) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 9298122900026426048596) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7231763262812585050120) (lf 1990891) (lf 1990891))) (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 1153052357631524902) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 810731499300306968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 891797947900542990) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 1153030365385375752) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956873) (lf 109964249595934) (lf 8560262135479863541828) (lf 9731956873)) (node (lf 101716973625493) (lf 864790088797028382) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 1071946881670430756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928128694) (lf 8560181039900245147660) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3825410069) (lf 963870386754863158) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371881738282) (lf 7896161321232462676012) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1558297154291384394) (lf 1130522266879852612) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3211543) (lf 9002749779680795328532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 1134986279256309776) (lf 3288653833) (lf 3288653833)) (node (lf 8412670170696942895236) (lf 828747552714588168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8559964864919107715080) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 810737552788455440) (lf 972886377069330480) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 783709903281045528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 137998641790996) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936173) (lf 1153056753664835592) (lf 17248936173) (lf 17248936173))) (node (node (lf 5704687637) (lf 810742501865848876) (lf 9002983994349209714758) (lf 5704687637)) (node (lf 65424633258023) (lf 918839882200645662) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 1044926383417786406) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 6124994650483552600078) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 8265096203806836424750) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1071965573368102982) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 8707754996888236507156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 1153056755543883812) (lf 11074183301)) (node (lf 10920940896786177097736) (lf 7527082309176361648144) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 40136939708425) (lf 140747891343368) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118569510) (lf 7969741112153366380552) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7527046280383705464964) (lf 107212584501272) (lf 1108016358136594480) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 7896125281440327368728) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 675616913140924428) (lf 16309182643) (lf 16309182643))) (node (node (lf 17044108140563) (lf 1008900885470511148) (lf 1153049062452035672) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 1135019264605519902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 138001997414448) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652382) (lf 7969822180245194080270) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4362330137) (lf 1008916280780783688) (lf 4362330137) (lf 4362330137)) (node (lf 16980091061) (lf 8265105214304626065460) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130534363923857512) (lf 16980353229) (lf 16980353229)) (node (lf 3326257) (lf 8560027923010472411158) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 8707745999584586399782) (lf 11208302727)) (node (lf 26941055082509) (lf 9298023783451228373008) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 1130531059214909452) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667176464522) (lf 1008913529116033048) (lf 9002983986652628320312) (lf 95667176464522)) (node (lf 31339638579237) (lf 94563234840606) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1107970730551590934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 828739301008605196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819738705199775878) (lf 900818892459933748) (lf 1153056760912593012) (lf 819738705199775878)) (node (lf 466997) (lf 8264925065921484406828) (lf 466997) (lf 466997)) (node (lf 123709622509721) (lf 1130511270958104632) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 9076861011850404134926) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1008911876090347584) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 5239505895649074839560) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1107975676205858852) (lf 1204357)) (node (lf 127005875364007) (lf 9297843639466133225488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8707502788712033533960) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3539327) (lf 972878680487821360) (lf 84122371432581)) (node (lf 1433647) (lf 918817891967811608) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 1130531059349127182) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127393965) (lf 1153040260990173192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 13086867486) (lf 1153040265016705092) (lf 1543675923)) (node (lf 134702322458773) (lf 963869282075574302) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1130538757407031332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913369) (lf 8707836057283482812428) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893705) (lf 1008906378532118582) (lf 5972893705) (lf 5972893705)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130533261996294212) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 140747420860436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 7046750217) (lf 7379472327789397770256) (lf 7046750217) (lf 7046750217)) (node (lf 56630687948871) (lf 891797947497889800) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 738665108900970504) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020038157) (lf 864770297789153296) (lf 1044953867785797680) (lf 3020038157)) (node (lf 1071961176664260774) (lf 7379508360984463310872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101173961) (lf 1130512368053829652) (lf 15101173961) (lf 15101173961)) (node (lf 2105583) (lf 639588116121894924) (lf 2105583) (lf 2105583))) (node (node (lf 117110136283283) (lf 878307491996762156) (lf 8781695123058330501190) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1008911876090232862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 6789140487533087719438) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 1008911876090232867) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 532541) (lf 7822239241346715402292) (lf 532541) (lf 532541)) (node (lf 794717) (lf 1130538759688732742) (lf 794717) (lf 794717)) (node (lf 3424553) (lf 8707908119275567382548) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1044926379994775590) (lf 1105927)) (node (lf 3154485291) (lf 9297969740255699828752) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1130493675819008012) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 9076545756577952743432) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 819744752580083736) (lf 140753998102576) (lf 1171471)) (node (lf 3557187603) (lf 1008889885857792024) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1130504671606538262) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 7231862344203410636812) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447000599) (lf 819750800632234030) (lf 9076897081329353392216) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 138546787237918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 138004279394352) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720439936224313406) (lf 7305793436785970806798) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 532505) (lf 954875276826345539) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 7822284278442500816950) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1130538761970434152) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 8781397859094644441110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 8707755006783841157158) (lf 13355835527)) (node (lf 59926403915789) (lf 9298059812248247402512) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 140747891376140) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1153022668803866632) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 107213926793246) (lf 9076843020541638803512) (lf 9346855575561)) (node (lf 31339638464533) (lf 1135001672419213342) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 1130494776941264932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1062926485121531916) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198214) (lf 954862087988478004) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719541) (lf 7527091331768779194412) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307448473) (lf 1044936279022436408) (lf 119311307448473) (lf 119311307448473)) (node (lf 3547567) (lf 1153056754067488782) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 1008923977362178134) (lf 6778363941) (lf 6778363941)) (node (lf 141300197728441) (lf 9298167925027583557696) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 6124949611188743929864) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 747687701318516772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 8707691955289546227748) (lf 1204359)) (node (lf 1035923583015338118) (lf 819734300642754576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 1130484879457419272) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 6789068426640514777096) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 89619861585936) (lf 1107986671322202160) (lf 684626317392527492)) (node (lf 61026184060943) (lf 1008889885857398808) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 1098963530759962638) (lf 13758980293) (lf 13758980293)) (node (lf 7449960495) (lf 9076842994153359736840) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 123151745310750) (lf 1153049061109858372) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 900819985864507422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 8707908114877520871436) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507029) (lf 900825483422752832) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 140750642962500) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 8560117993903508357140) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 3825508361) (lf 6715398548333900709904) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575462789314) (lf 1044920334828765192) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 8560027915313891016712) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 954870333050617872) (lf 1108004263508508720) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 864774696573861912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173905) (lf 1130531059751780372) (lf 15101173905) (lf 15101173905)) (node (lf 2105577) (lf 8559928838321111941132) (lf 2105577) (lf 2105577))) (node (node (lf 117110136283269) (lf 918828887084204067) (lf 1153051260267364422) (lf 117110136283269)) (node (lf 105015777091751) (lf 954873077803057182) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 1107976778201088038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088509751603462204) (lf 8560036925811680657422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 172045) (lf 1135012670153392192) (lf 172045) (lf 172045)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1062968269717995608) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 9076861015148939018260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 140748628820006) (lf 1543626759)) (node (lf 11611234443) (lf 7896026197850478526480) (lf 11611234443) (lf 11611234443)) (node (lf 12101460469257547055112) (lf 137998104920076) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 891787497708060680) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 900803493190197272) (lf 9076680890955053170744) (lf 43433863667727)) (node (lf 92487031301390908245950482) (lf 9298122867041077215256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8707601870102859120652) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 963865983540813870) (lf 1153051262549065832) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 1008923970718318622) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 138004682096688) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 8560181040999756775438) (lf 17248821441) (lf 17248821441))) (node (node (lf 794689) (lf 1135019264605519939) (lf 794689) (lf 794689)) (node (lf 4228309023) (lf 963870381587415094) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 1130537662727225452) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 1071939182068629526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 9002983976757023670310) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 7896161305839299887120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 747682759824424974) (lf 15638143177) (lf 15638143177)) (node (lf 68726792429645) (lf 8707745983091911983112) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175854089) (lf 98960543219742) (lf 1153055657374416952) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 900815587817930782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 882795697320525860) (lf 117112149942421) (lf 117112149942421)) (node (lf 974903) (lf 8560117989505461846028) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 1008905279020490804) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 7527172396562072010796) (lf 105565532897460) (lf 105565532897460)) (node (lf 977398781112287384) (lf 1071957876786708536) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326217) (lf 1153003977911222292) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 1135030264486920288) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 9298113886230101524552) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 7969624018563054534664) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 8560036937906308562980) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 7305793448880598712356) (lf 1335435)) (node (lf 3825524773) (lf 79170071937040) (lf 3825524773) (lf 3825524773)) (node (lf 125908377182341) (lf 747682759421771784) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 9076464691784659927048) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 774698305241579536) (lf 1044942872669356080) (lf 900803498022609030)) (node (lf 91277957943850287122169894) (lf 7527046284777389129752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 738675560972320788) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 1153051256106614792) (lf 16040943791) (lf 16040943791))) (node (node (lf 3556941843) (lf 138546787147806) (lf 1153055658179723332) (lf 3556941843)) (node (lf 31339772796951) (lf 963870381587218462) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 891803996086911014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 1153051256375050252) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 954858784151945262) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1044943975603830854) (lf 1728667) (lf 1728667)) (node (lf 3277089) (lf 7969876226739257507860) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 9003074047650059616292) (lf 13221568645)) (node (lf 7046897713) (lf 7895990169053459496976) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 1071941932593037320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1153011673687425032) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 1134996725959720976) (lf 1108013059601662000) (lf 112709673787525)) (node (lf 4362477615) (lf 9298023787849274884120) (lf 4362477615) (lf 4362477615)) (node (lf 1646737) (lf 1130538756333289492) (lf 1646737) (lf 1646737)) (node (lf 7852679219) (lf 5534689831825006821388) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230218758660702340) (lf 107213927071788) (lf 1153056757825585222) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 112155421147166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 138001057775664) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 1062927584633159694) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253977) (lf 954873085252239432) (lf 253977) (lf 253977)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 140754334449752) (lf 15101305037) (lf 15101305037)) (node (lf 3522863) (lf 738672805482364950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 9076626837863919976486) (lf 4764917767)) (node (lf 1417261) (lf 864770298527350800) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 891797947766325260) (lf 14564270279) (lf 14564270279)) (node (lf 860263) (lf 1098953083654111240) (lf 860263) (lf 860263))) (node (node (lf 96216999387271) (lf 954846689523949592) (lf 9002902921859335503928) (lf 96216999387271)) (node (lf 12282388627) (lf 819749693805658142) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 1062934734277804054) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 747674507178983436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879239) (lf 819754099167117364) (lf 1153056760107286632) (lf 118207768879239)) (node (lf 466999) (lf 7084333445201925619756) (lf 466999) (lf 466999)) (node (lf 123709622509781) (lf 138005219033136) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 8781623034677966864398) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 123158389325902) (lf 352291) (lf 352291)) (node (lf 516127) (lf 8265105215404137693238) (lf 516127) (lf 516127)) (node (lf 15034212566) (lf 1108019659154571380) (lf 15034212566) (lf 15034212566)) (node (lf 3391803) (lf 8560181045397803286550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 3506557) (lf 9076843010646034153510) (lf 1677860873)) (node (lf 130304812884133) (lf 9298122862643030704144) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 828747553117241358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 8560181037701221892104) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3288473613) (lf 105564055535646) (lf 8707755023276515573828) (lf 3288473613)) (node (lf 101716973740197) (lf 963865983540641822) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1044925283906158628) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805995245751) (lf 7969876222341210996748) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410071) (lf 864791194952532022) (lf 3825410071) (lf 3825410071)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 761939) (lf 140754334187576) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682161262724) (lf 6715299469142098378768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 9298167931624653324364) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9076428662987640897544) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 1153012775078117412) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 1044925280483147812) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 7822104113566684741648) (lf 6912663591) (lf 6912663591)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 7305550239107557474312) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3441023) (lf 9076897053841562697766) (lf 84122371432583)) (node (lf 1062952877763674252) (lf 819738698689265688) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 1130512367651176462) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484301) (lf 8560262102494514708488) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731940489) (lf 112155286855710) (lf 8707836088069808390212) (lf 9731940489)) (node (lf 134702591025317) (lf 900818886352863262) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 1130534359360454692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 8707754992490189996044) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893717) (lf 963877534855512118) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1044942876092203076) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 8560036929110215540756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8707755005684329529380) (lf 1089541)) (node (lf 7046832167) (lf 6420241635954756255760) (lf 7046832167) (lf 7046832167)) (node (lf 8412670172895966150788) (lf 1130504670667014152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8707538817509052563464) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 1044943972181000240) (lf 11476787339)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339946054) (lf 1130504671472320532) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1958125) (lf 5534662810227242549260) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 9076770970644182138950) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 105558351282206) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130531060959739942) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 675618012652552206) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 963875884313002048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8560262109091584475156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 828753594659766310) (lf 13221666949)) (node (lf 10920940896786848202760) (lf 7822230214356251344912) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745223) (lf 140754333794312) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 774708756306296856) (lf 140753461166128) (lf 918828891648401546)) (node (lf 11215908654132681342992) (lf 8265060162915189489688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102158438002440724053245970) (lf 85222217875478) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238247673875) (lf 1008913530458210348) (lf 8781713147352444665944) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 116553870327838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 118757658394672) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652350) (lf 8560117990604973473806) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6509813785) (lf 1135017065582231619) (lf 6509813785) (lf 6509813785)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 1135030266232471756) (lf 1099005862830047336) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3277107) (lf 9076536757075279380502) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 9002893904764476096550) (lf 13355786375)) (node (lf 59926672416805) (lf 7527172381168909221904) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1062934733606715404) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 7969822176946659196936) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667176464518) (lf 1134996726496591896) (lf 9076770962947600744504) (lf 95667176464518)) (node (lf 31339638579221) (lf 954857684640038942) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 891789696731316236) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963853893275631750) (lf 900827139937992756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 7527082324569524437036) (lf 3825639449) (lf 3825639449)) (node (lf 119311441666201) (lf 891813891691561016) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 9076870019049658892302) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 8265096213702441074752) (lf 4362543153) (lf 4362543153)) (node (lf 15101305049) (lf 5460866824533992112136) (lf 15101305049) (lf 15101305049)) (node (lf 3375425) (lf 9076843001849941131286) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 140748494602276) (lf 1335429)) (node (lf 127005338427527) (lf 774698303697960976) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 698136016694919176) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 9076437670186895654920) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 684626312694005776) (lf 1044936275599491120) (lf 110510650499205)) (node (lf 26941189349415) (lf 83568118448152) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052438445024641036) (lf 1062934733740933134) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298226494919463764140) (lf 8707908112678497615880) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570207763) (lf 116553870237726) (lf 8707908145663846449220) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 1008905279020367902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 140754334023716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 9002983962463372509196) (lf 7986913337) (lf 7986913337))) (node (node (lf 5973155865) (lf 1008913531129298998) (lf 5973155865) (lf 5973155865)) (node (lf 2056381) (lf 819750794927980590) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130537660042870852) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 7231952420594004721684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 8707836070477622345764) (lf 4630618117)) (node (lf 3825606693) (lf 7527046280379342618640) (lf 3825606693) (lf 3825606693)) (node (lf 98531217785703672605851654) (lf 1130512367248523272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 6789140484234552836104) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 878307490117713936) (lf 1062968266563715120) (lf 5167521805)) (node (lf 1071952929991475342) (lf 8264952076524132401176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679561) (lf 972862741596012564) (lf 1679561) (lf 1679561)) (node (lf 17248919785) (lf 7231763265011608305676) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190661) (lf 900814494413422636) (lf 9076843028238220197958) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 1135012667535654942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 9076536752677232869390) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850651272) (lf 1008911880586788928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 8264961099116549947444) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 140754334302278) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 9003056024455457079316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1062940778772693030) (lf 1543577607)) (node (lf 3020251147) (lf 7084369458605781860368) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 747682759690207244) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1153012773199069192) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603766799) (lf 864780748853870616) (lf 7305793459875714990136) (lf 25840603766799)) (node (lf 7717953587) (lf 7896161310237346398232) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 882790749182656534) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 7305649320498383061004) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 864786796906020910) (lf 1153055659521900632) (lf 47832447049751)) (node (lf 1515577) (lf 963886874261880862) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 129752774836272) (lf 6510288981) (lf 6510288981)) (node (lf 17249050849) (lf 7969876223440722624526) (lf 17249050849) (lf 17249050849))) (node (node (lf 794649) (lf 963882476215304259) (lf 794649) (lf 794649)) (node (lf 4362592287) (lf 8265006136212335362102) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 140754334580840) (lf 6510338079) (lf 6510338079)) (node (lf 3473717) (lf 9076545764274534137878) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 8560262118987189125158) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 8265060158517142978576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906181) (lf 698139315632504846) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 7305793433487435923464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973581) (lf 95668450738206) (lf 1153049060304551992) (lf 1140973581)) (node (lf 64325255864357) (lf 810743593928343582) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 90170355744804) (lf 119311307530437) (lf 119311307530437)) (node (lf 974963) (lf 1098955282677366796) (lf 974963) (lf 974963))) (node (node (lf 963870385950048390) (lf 954870335466537012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 8264961094718503436332) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 1130531062167699512) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178761) (lf 6789077440436839301140) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 1135030259721961507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 1008916274136858696) (lf 106115624304824) (lf 106115624304824)) (node (lf 843811) (lf 630578717843881992) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 9002839860469435924516) (lf 1335431)) (node (lf 1035927981061849222) (lf 864770297587548176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 698140414741495816) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 7969660047360073564168) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 79169333739536) (lf 140749836845104) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 1134990677302820888) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980237) (lf 1107970730014720014) (lf 13758980237) (lf 13758980237)) (node (lf 7449927759) (lf 1153049057083326472) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 123158389325854) (lf 9076861041537218084932) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 918834384642424862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130504672680280102) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 1153049057351761932) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 900815588220796974) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 140754334285892) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 8707691946493453205524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 7046897701) (lf 7084333429808762830864) (lf 7046897701) (lf 7046897701)) (node (lf 963880284776317062) (lf 1130531058946473992) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 8707601867903835865096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743115) (lf 963877532305375248) (lf 140751984590896) (lf 95117487743115)) (node (lf 3288719405) (lf 7822284261949826400280) (lf 3288719405) (lf 3288719405)) (node (lf 1679505) (lf 1062934734143586324) (lf 1679505) (lf 1679505)) (node (lf 140753462198504) (lf 8707502790911056789516) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 810731505810817156) (lf 918828892922937388) (lf 1153052359779008582) (lf 810731505810817156)) (node (lf 105015777091735) (lf 963880277192015902) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1130538757541249062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 1153012773601722382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279072875734794252) (lf 1135014321366990912) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499757) (lf 7822320306140008218676) (lf 499757) (lf 499757)) (node (lf 761933) (lf 1130533263338471512) (lf 761933) (lf 761933)) (node (lf 3359023) (lf 1153051256911921172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3457383) (lf 7305739406784581795878) (lf 2617368583)) (node (lf 11745452171) (lf 8264961079325340647440) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 828747552983023628) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 972852292208689160) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 900827138058944536) (lf 1153029269094957112) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 9298167903037351002136) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610195) (lf 972862741730230294) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 9002749775282748817420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834835) (lf 1008901984982138926) (lf 1153052362060709992) (lf 100615582834835)) (node (lf 3825655861) (lf 1135024762163740702) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 134150821412912) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 1153030365788028942) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10625756967207314849808) (lf 1135019269370642508) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 516151) (lf 1008906378532208694) (lf 516151) (lf 516151)) (node (lf 6375989279) (lf 1108015261108060268) (lf 6375989279) (lf 6375989279)) (node (lf 3408183) (lf 1107967979624464406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3416479) (lf 9076770953051996094502) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 8265096187314162008080) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270217) (lf 1130494775464869902) (lf 14564270217) (lf 14564270217)) (node (lf 68726792429613) (lf 8781532959386884407304) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3288473615) (lf 100066497314846) (lf 1153056756886061112) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 918829986595848222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 891802896575283236) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040857240) (lf 8265042159511796252716) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 1130534360702631992) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 810742502000967812) (lf 684626310210977808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 8265105225299742343240) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 8707610890496253411364) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 7969876235535350530084) (lf 1597579)) (node (lf 2617548809) (lf 954842291477135376) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172896167502018) (lf 1130494775062216712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1153002877594271752) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609028) (lf 878296495001272336) (lf 1062957271447273520) (lf 900803498022609028)) (node (lf 91277957880799342247591950) (lf 7895981166252251250712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 747682760227078164) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1153052355618258952) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556974613) (lf 138551552344094) (lf 1153056757691367492) (lf 3556974613)) (node (lf 31339772698647) (lf 1008906378532012062) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 1130512369261789222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862825560) (lf 1153052355886694412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280490633) (lf 105564055650368) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 963865983540903982) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130531063107223622) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 9076861023945032040484) (lf 10000375941)) (node (lf 7046832137) (lf 8264925050528321617936) (lf 7046832137) (lf 7046832137)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 747672308155727880) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552868493) (lf 1134986279256612880) (lf 140753058463792) (lf 112711552868493)) (node (lf 3288719377) (lf 7822320290746845429784) (lf 3288719377) (lf 3288719377)) (node (lf 1843345) (lf 140754333892628) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 8559955859918876213260) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 954857689941966892) (lf 8707908156658962727000) (lf 954862087049461892)) (node (lf 135802102669463) (lf 954875276826345502) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 107762541953072) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345000124) (lf 1098956382188994574) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253969) (lf 963880282359513160) (lf 253969) (lf 253969)) (node (lf 12953559213) (lf 8265060178308352278580) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1062977065811017832) (lf 16980386013) (lf 16980386013)) (node (lf 3211569) (lf 6789140491931134230550) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 1153022670817132582) (lf 4765048839)) (node (lf 26941055131685) (lf 7822284257551779889168) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012103) (lf 1130512367516958732) (lf 15638012103) (lf 15638012103)) (node (lf 860233) (lf 1107960283043069960) (lf 860233) (lf 860233))) (node (node (lf 783705509597364358) (lf 954870333587488792) (lf 9076689898154307928120) (lf 783705509597364358)) (node (lf 16308953267) (lf 864785690750451742) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 1071941933532561430) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 8560036924712169029644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 878301994975412276) (lf 9076870070726705397868) (lf 118209782161559)) (node (lf 3825655833) (lf 7527055302971760164908) (lf 3825655833) (lf 3825655833)) (node (lf 119311441764553) (lf 17181138992) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227907) (lf 9002983963562884136974) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 9298167919530025418806) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1130538762775740532) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 9076689879462610255894) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 1153049059096592422) (lf 40133852274697)) (node (lf 130303739076749) (lf 9298167898639304491024) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1130504671069667342) (lf 5302231115) (lf 5302231115)) (node (lf 16980484331) (lf 8707754990291166740488) (lf 16980484331) (lf 16980484331))) (node (node (lf 3288473609) (lf 105557613084702) (lf 8781541999571487998020) (lf 3288473609)) (node (lf 101716973740181) (lf 1008901980485435422) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 1130531060825522212) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 8560172032700990390284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972893719) (lf 900819991971561526) (lf 5972893719) (lf 5972893719)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 778323) (lf 891820488761327684) (lf 778323) (lf 778323)) (node (lf 3260687) (lf 7969732111551181389844) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113556504708) (lf 7084234350616960499728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1008923970718318670) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1152998479547695112) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 828752495148138532) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1106053) (lf 3375437) (lf 1062939679261065252) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7895891089861657165840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 7969633025762309292040) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3473791) (lf 1153055656166457382) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 864774695634059288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 972862741193359374) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 8707836055084459556872) (lf 16980484269) (lf 16980484269))) (node (node (lf 79724123619464) (lf 112163272884254) (lf 9002983993249698086980) (lf 79724123619464)) (node (lf 134702591025301) (lf 918833285130780702) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 1130537657895387172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805122822326) (lf 1153030365653811212) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945329673) (lf 1008906378532012067) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9002902910864219226148) (lf 872488965)) (node (lf 3825524745) (lf 6641602564839673528336) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1153003977105915912) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 878301992559493136) (lf 1062958370958917680) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 8264925054926368129048) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 882790749048438804) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248936169) (lf 6051171644292049518604) (lf 17248936169) (lf 17248936169))) (node (node (lf 99516071190675) (lf 878301994438541356) (lf 1153040265150922822) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 954868679756480542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1062940781927301158) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 8781325797102559870990) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 963875879145463872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 9298167915131978907694) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130537660177088582) (lf 6510321741) (lf 6510321741)) (node (lf 3375401) (lf 8707836061681529323540) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 891803990382477350) (lf 13221798021)) (node (lf 10920940896786848186376) (lf 7896017190651223769104) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933166964745) (lf 698136016963354636) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 8707610875103090622472) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 783715955561054232) (lf 1108019656671526960) (lf 918828891447050372)) (node (lf 1466419) (lf 9298077831044803428376) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 137998776008726) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 738667307924226060) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 1135001675037114412) (lf 9076861052532334362712) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 117653516173342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 138003205521456) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 9002839848374808018958) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4362330129) (lf 1135017070347386952) (lf 4362330129) (lf 4362330129)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130537662458789992) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 747680004737122326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 7969885243834116915238) (lf 10134610055)) (node (lf 33538393350157) (lf 900799095546380304) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 1130533258238197772) (lf 14564270277) (lf 14564270277)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 1134990677303123992) (lf 1153040264211398712) (lf 95667109314694)) (node (lf 29140480991253) (lf 963864884028997662) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 140754333909014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 972854491231944716) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870386017198226) (lf 918833290969448500) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 532537) (lf 7896017206044386557996) (lf 532537) (lf 532537)) (node (lf 123709622493385) (lf 1130512370469748792) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 1153052356020912142) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 9298113881832055013440) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821469) (lf 5534653800828964536328) (lf 17248821469) (lf 17248821469)) (node (lf 3408193) (lf 9076861016248450646038) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7305739405685070168100) (lf 1597573)) (node (lf 819750800901554310) (lf 783705503086919696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 1130481580922486792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1152999579059339272) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 878285499884830736) (lf 1062950674377408560) (lf 110511187370117)) (node (lf 26941189316623) (lf 954846689523646488) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1071941932995690510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 117653516083230) (lf 8781695121958818873412) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 1135006070465789982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 91269867372582) (lf 1761367) (lf 1761367)) (node (lf 7986815065) (lf 9076770938758344933388) (lf 7986815065) (lf 7986815065))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1107993270875504708) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 7305739396888977145876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 9002983975657512042532) (lf 2483200005)) (node (lf 3288637449) (lf 8264916043329066860560) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821732469624815622) (lf 972862740790706184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 918813493921603600) (lf 1071975465952673840) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 8264961083723387158552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758963857) (lf 1130522263658627092) (lf 13758963857) (lf 13758963857)) (node (lf 1941737) (lf 7305550241306580729868) (lf 1941737) (lf 1941737))) (node (node (lf 117108257235077) (lf 900814488306475052) (lf 1153049061244076102) (lf 117108257235077)) (node (lf 101717107957927) (lf 918844280247222302) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1098969578946330662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585662906428) (lf 747675606690611214) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1044953871208480856) (lf 8389369941) (lf 8389369941)) (node (lf 3375405) (lf 1153049057888632852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 1098969576328527910) (lf 2617319431)) (node (lf 7181017131) (lf 7379517363785671557136) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 1130494775330652172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 828737101985349640) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 864774695835664408) (lf 7969876246530466807864) (lf 43432789811215)) (node (lf 3691405331) (lf 8265096191712208519192) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 1130511268676403222) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 7969732107153134878732) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 954858789453594670) (lf 1153056759033544792) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 1008922871206674462) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 138004547862576) (lf 5973385289) (lf 5973385289)) (node (lf 17249050817) (lf 8560172033800502018062) (lf 17249050817) (lf 17249050817))) (node (node (lf 532497) (lf 1008918477656555596) (lf 532497) (lf 532497)) (node (lf 532543) (lf 8265042165009354391606) (lf 532543) (lf 532543)) (node (lf 778327) (lf 1071986464089030764) (lf 778327) (lf 778327)) (node (lf 3506485) (lf 972859988790083606) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 8707836071577133973542) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 9298077826646756917264) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502109321) (lf 698140415144149006) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 7969876220142187741192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175854093) (lf 107214061027358) (lf 9076861034940148318264) (lf 26939175854093)) (node (lf 64325255864341) (lf 819750793317302302) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 137999715532836) (lf 134704738771155) (lf 134704738771155)) (node (lf 974951) (lf 140746883989516) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 963869287243235380) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638600) (lf 1062950677531951160) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 7969669061156398088212) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 1135030262339436640) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 7896161336625625464904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 7305658340891777351716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 9076626836764408348708) (lf 1597575)) (node (lf 8486322024707295297670) (lf 900799095143383056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 1130485978969063432) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 8559955857719852957704) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 107212047630352) (lf 891820483057057840) (lf 900799099506311300)) (node (lf 61026049777679) (lf 6641602569237720039448) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 1130538755930636302) (lf 15906480325) (lf 15906480325)) (node (lf 7449927727) (lf 9003074032256896827400) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 138546786885662) (lf 1153051260133146692) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 100060793061406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 882796796832153638) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 8781713105571002810380) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507017) (lf 918839888039215168) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 972886381565771846) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 1153022669609173012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 9076843009546522525732) (lf 10000343173)) (node (lf 7046733833) (lf 7379481334988652527632) (lf 7046733833) (lf 7046733833)) (node (lf 1035937878814244998) (lf 1062934733338279944) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 1008885487811190800) (lf 1062977062656868400) (lf 112709673787531)) (node (lf 35737416622125) (lf 7896071238244798824472) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843401) (lf 1071941933398343700) (lf 1843401) (lf 1843401)) (node (lf 1990771) (lf 8781289767206029213708) (lf 1990771) (lf 1990771))) (node (node (lf 954846693886673028) (lf 918841537910636588) (lf 9076897071433748742214) (lf 954846693886673028)) (node (lf 135802505339063) (lf 1008916274136809502) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 140754334040102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 972855590743572494) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2080563215) (lf 918844280247222339) (lf 2080563215) (lf 2080563215)) (node (lf 8389107757) (lf 8265042163909842763828) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 1130537661385048152) (lf 1024093) (lf 1024093)) (node (lf 3408175) (lf 1153055654958497812) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 8560118003799113007142) (lf 4764852231)) (node (lf 15772016811) (lf 7379562399781945344016) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 1130504670935449612) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1044909887320358920) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723237347941498886) (lf 918817891968114712) (lf 7969885253729721565240) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 783720896249823262) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1044920335768289302) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 9076536751577721241612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118207768879251) (lf 1008913530592428078) (lf 9076897090125446414440) (lf 118207768879251)) (node (lf 4362543159) (lf 1135030259721961502) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 138005084799024) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 8560262105793049591822) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1135007169977630774) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 1130538762238869612) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 140747555078166) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 8707908129171172032550) (lf 40133852209159)) (node (lf 90673421238059478307602444) (lf 9298113855443775946768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012041) (lf 85221681004558) (lf 15638012041) (lf 15638012041)) (node (lf 59930162339885) (lf 1153029265873731592) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1140957193) (lf 100060054863902) (lf 7969885260326791331908) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 95662746484766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1130512369127571492) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896983) (lf 1153022669072302092) (lf 7986896983) (lf 7986896983))) (node (node (lf 48929945346069) (lf 1135006073083625524) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897432) (lf 918828887218683948) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627771322520) (lf 1130537659237564472) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3244301) (lf 738671705970737172) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631049378) (lf 6346364587667236257808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 9298167929425630068808) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 9002758795676143108132) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 9002893903664964468772) (lf 1335443)) (node (lf 7046750245) (lf 963849490866094096) (lf 7046750245) (lf 7046750245)) (node (lf 7822338331541218279556) (lf 85221278351368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 6789077433839769534472) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 783715955024183312) (lf 1098986069003108400) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 8264916047727113371672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 9076897037348888281096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704458261) (lf 783720904101576748) (lf 8560262136579375169606) (lf 5704458261)) (node (lf 65424767508503) (lf 1135007169977434142) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 972868789379727398) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825528) (lf 9076897039547911536652) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007061) (lf 107215269249088) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 1008901980485697582) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1062958374113345606) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 7969885233938512265236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 9076897052742051069988) (lf 11074117765)) (node (lf 7046897673) (lf 9297942718657935556624) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 1130537656016338952) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 774698310208405636) (lf 89620398456856) (lf 1099008059235991600) (lf 774698310208405636)) (node (lf 4362477613) (lf 7896107267041817853976) (lf 4362477613) (lf 4362477613)) (node (lf 123158994157712) (lf 738675561106538518) (lf 123158994157712) (lf 123158994157712)) (node (lf 16577880275) (lf 9002677717688710758412) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087250813060) (lf 963864889196724268) (lf 9003056061838852423768) (lf 954862087250813060)) (node (lf 135801968320663) (lf 963882476215304222) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 138001863180336) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513899808129212) (lf 1107963581577953294) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 532511) (lf 963880284506996808) (lf 532511) (lf 532511)) (node (lf 16980123837) (lf 1008905279020580916) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 7305649325995941199894) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 26941055131661) (lf 7896071233846752313360) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 972862741059141644) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 140746615554056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79174434898054) (lf 1008889885857439768) (lf 1153030368606601272) (lf 79174434898054)) (node (lf 8929043885775664726162) (lf 900814488306286622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 1098963531296833558) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 8707610877302113878028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 9076897092324469669996) (lf 118209782145171)) (node (lf 4362543157) (lf 783720898397323308) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 17181925424) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 8707908115977032499214) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 140754334679156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473723) (lf 8560262110191096102934) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899086345) (lf 3359103) (lf 9076861025044543668262) (lf 4899086345)) (node (lf 846771849111306380) (lf 774702701744472088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 882790748645785614) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 8781541966586139164680) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724190736521) (lf 107215269134366) (lf 9076689904751377694788) (lf 79724190736521)) (node (lf 103916265447589) (lf 1135002771930857502) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259798) (lf 1153029266142167052) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 100066497511478) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 9298077842039919706156) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1130512371275055172) (lf 778315) (lf 778315)) (node (lf 3293455) (lf 8560027921910960783380) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1135030259721961550) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 6124958618387998687240) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 882795691481890852) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 1098968476816900132) (lf 1138821)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 8559928836122088685576) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3506559) (lf 882806686598234160) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 900803493189894168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 1044920335231418382) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 9076770936559321677832) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 5235040286) (lf 9076770969544670511172) (lf 1204243)) (node (lf 134702859460757) (lf 954862082686615582) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 1107975678689460260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 8560262104693537964044) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410057) (lf 1008906383028650038) (lf 3825410057) (lf 3825410057)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1062957274601717828) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9076689887159191650340) (lf 4630585349)) (node (lf 7046897703) (lf 7084324422609508073488) (lf 7046897703) (lf 7046897703)) (node (lf 47834058006599) (lf 1130511267736879112) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 864780748316999696) (lf 140750776483888) (lf 1155085)) (node (lf 855780147877691534) (lf 9297942723055982067736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879339945998) (lf 891797948303196180) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958121) (lf 6124958620587021942796) (lf 1958121) (lf 1958121))) (node (node (lf 117108257235091) (lf 864785697394393132) (lf 8707908146763358076998) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 963875879145439262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130533259983028262) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 738668407435853838) (lf 2056435) (lf 2056435))) (node (node (lf 7969822186296669536392) (lf 963877535526600768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 7527091336166825705524) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1107994370387132486) (lf 8389402717) (lf 8389402717)) (node (lf 3408169) (lf 9002983966861419020308) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 972868784883105830) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8264952072126085890064) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 810737553325326360) (lf 140753863868464) (lf 918828891648401540)) (node (lf 3691421747) (lf 963853888912998424) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 828747553654112278) (lf 16309199059) (lf 16309199059)) (node (lf 8389566579) (lf 6789140486433576091660) (lf 8389566579) (lf 8389566579))) (node (node (lf 47830836387863) (lf 810743601377476654) (lf 1153051261475323992) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 123151745400862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 127553751547952) (lf 5973401625) (lf 5973401625)) (node (lf 210014103650366) (lf 1153022669206519822) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 204817) (lf 112155421147203) (lf 204817) (lf 204817)) (node (lf 4362592311) (lf 7527136373262611120182) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 1108013062084804712) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8560181054193896308774) (lf 11208351879)) (node (lf 59926672416781) (lf 7896107262643771342864) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012101) (lf 1071941932861472780) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 8707691939896383438856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 94568939094046) (lf 9003056044246666379320) (lf 1187857)) (node (lf 64324987412501) (lf 1008900880973791262) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 747687708499165220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041811574325428) (lf 1044912086343614476) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 98966985883700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466969) (lf 8264952087519248678956) (lf 466969) (lf 466969)) (node (lf 123709622493337) (lf 1130522266074546232) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 1153055654555844622) (lf 3514795) (lf 3514795))) (node (node (lf 3557138469) (lf 1008923970718318659) (lf 3557138469) (lf 3557138469)) (node (lf 141300197744825) (lf 8265105220901695832128) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 6051162634893771505672) (lf 17248821465) (lf 17248821465)) (node (lf 3473729) (lf 1153056754604359702) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8560118002699601379364) (lf 1138823)) (node (lf 1035927981531652258) (lf 810727101253795856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 698139315229851656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 5534689829625983565832) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 79167186255888) (lf 1098979471933243440) (lf 110511187435657)) (node (lf 61026184060967) (lf 963853888912605208) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 1130534357884059662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 9003056017858387312648) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570224147) (lf 123156241842206) (lf 9076843027138708570180) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 864791188308672542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 137999849750566) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 1153040261258608652) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1135014320695902262) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 7969822183543728963604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 9076770951952484466724) (lf 4630683653)) (node (lf 7046832165) (lf 9297933711458680799248) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044231) (lf 1130522262853320712) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 7969732104954111623176) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 79170072240144) (lf 1098997064119550000) (lf 5167751181)) (node (lf 1071961176664227982) (lf 7527136356769936703512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843405) (lf 1044920335634071572) (lf 1843405) (lf 1843405)) (node (lf 2105581) (lf 7969633027961332547596) (lf 2105581) (lf 2105581))) (node (node (lf 117110136316053) (lf 900827139401121836) (lf 9076861042636729712710) (lf 117110136316053)) (node (lf 135802102669491) (lf 109956397858846) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 1130537658029604902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585126035516) (lf 7969741115451901263886) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 8265006135112823734324) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1130531064315183192) (lf 761941) (lf 761941)) (node (lf 3391789) (lf 9003074038853966594068) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1107976775717486630) (lf 4764803079)) (node (lf 11745468587) (lf 7527091316375616405520) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 85221546786828) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 882780298319101960) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863553039) (lf 878307490654584856) (lf 8560172056890246201400) (lf 43433863553039)) (node (lf 7717969971) (lf 8265105198911463276568) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 891797948437413910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564533) (lf 8560027917512914272268) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 954870335063883822) (lf 9076861061328427384936) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 1135023662652096542) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 130852286480432) (lf 5973385241) (lf 5973385241)) (node (lf 141304224555201) (lf 7969885230639977381902) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794641) (lf 1008918473160097859) (lf 794641) (lf 794641)) (node (lf 4228309039) (lf 8265060179407863906358) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1099008061853302892) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 1044917583901753366) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 8781623047872106397734) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 1134986279256702992) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 738675560569667598) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 8560172030501967134728) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1140973577) (lf 98966985670686) (lf 9076897063737167347768) (lf 1140973577)) (node (lf 64324987297813) (lf 864786790262095902) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 828752501791981604) (lf 134704470319301) (lf 134704470319301)) (node (lf 974935) (lf 7969822179145682452492) (lf 974935) (lf 974935))) (node (node (lf 1677910037) (lf 1008905283517022260) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 8265006130714777223212) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638552) (lf 1130533261190987832) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227913) (lf 8707538824106122330132) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8265096218100487585864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 7969741127546529169444) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1153022670682914852) (lf 1204363)) (node (lf 3288653861) (lf 918813493921300496) (lf 3288653861) (lf 3288653861)) (node (lf 125908377247941) (lf 738675560167014408) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 774708755769425936) (lf 972885277557686320) (lf 900803497552822404)) (node (lf 91276186993368266130636814) (lf 7084324427007554584600) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758931085) (lf 698140415546802196) (lf 13758931085) (lf 13758931085)) (node (lf 7449731119) (lf 9076861008551869251592) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 138549404860446) (lf 1153052359644790852) (lf 1220629)) (node (lf 1499191) (lf 954863182198259742) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 9076861010750892507148) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007063) (lf 918839882200670272) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 8265060175009817395246) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1130522267014070342) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 7305793440084505690132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 1153049058962374692) (lf 11074084997)) (node (lf 3825606665) (lf 7822203192758487072784) (lf 3825606665) (lf 3825606665)) (node (lf 8486466154191170060422) (lf 1130533257969762312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 9076536749378697986056) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 1099005860212703280) (lf 95117487743109)) (node (lf 26941189365777) (lf 8265006119719660945432) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101141137) (lf 1130537656821645332) (lf 15101141137) (lf 15101141137)) (node (lf 7986913395) (lf 9076437672385918910476) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087250813074) (lf 94568939372588) (lf 1153055658313941062) (lf 954862087250813074)) (node (lf 101717107859607) (lf 1135017065582231582) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 101165472088112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 1044913185855242254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024061) (lf 7822338320538517733428) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 1130538760896692312) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 6125057705276382412822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 8707691956389057855526) (lf 2617434119)) (node (lf 15771984011) (lf 7527136352371890192400) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 882790748511567884) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1062924286098276360) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 954852741401444376) (lf 8560181064089500958776) (lf 96216999387275)) (node (lf 16308936883) (lf 810742494416699422) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 1130531059885998102) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 1153011673955860492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 1135002774548742190) (lf 1153055660595642472) (lf 100615582834823)) (node (lf 4362543159) (lf 6641611587432091074604) (lf 4362543159) (lf 4362543159)) (node (lf 103971162662587912732344344) (lf 135250333057072) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 8707836058382994440206) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 123151745400899) (lf 319523) (lf 319523)) (node (lf 516143) (lf 8265096208204882935862) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 1108016360619688046) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 8560172038198548529174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209157) (lf 3473789) (lf 9003056034351061729318) (lf 40133852209157)) (node (lf 95119232770189) (lf 8265105194513416765456) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 137998239137806) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 7969885227341442498568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175837705) (lf 107214597963806) (lf 8560181070686570725444) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 954858784151683102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 972867689868099620) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7305793435686459179020) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910025) (lf 1135014320561684532) (lf 1677910025) (lf 1677910025)) (node (lf 105565532881048) (lf 7822338316140471222316) (lf 105565532881048) (lf 105565532881048)) (node (lf 778333) (lf 1130538758749208632) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 7231862348601457147924) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 6420151563962208682000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1597507) (lf 1008918473160114252) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 9002641686692668473352) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 9076545771971115532324) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 7969885242734605287460) (lf 1597587)) (node (lf 3825606695) (lf 1008885487810887696) (lf 3825606695) (lf 3825606695)) (node (lf 8412634141899923931268) (lf 137997836484616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 7969669054559328321544) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 783705504496336912) (lf 140750642249776) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 7084333434206809341976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 85222083657748) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960233) (lf 1153055654153191432) (lf 16040960233) (lf 16040960233))) (node (node (lf 3556941829) (lf 878297596391964716) (lf 8707836089169320017990) (lf 3556941829)) (node (lf 30239992635415) (lf 900825483422728222) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1130522264866586662) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 1153055654421626892) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 954868685058244672) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 1135002771931119662) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130533262130511942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 8560181044298291658772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 1153055656032239652) (lf 13221601413)) (node (lf 10920940896786848202788) (lf 7379508356586416799760) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729259987013) (lf 1130538755527983112) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7305658325498614562824) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 83567380250648) (lf 1108015258624950320) (lf 918813498284261508)) (node (lf 3288702993) (lf 8265042148516679974936) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 747682760361295894) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 6051207673089068548108) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 963864884029186092) (lf 9076843038133824847960) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1008918473160097822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 108862053597232) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 140747018207246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794655) (lf 1008916274136809539) (lf 794655) (lf 794655)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1071984265065775208) (lf 16980353237) (lf 16980353237)) (node (lf 3309873) (lf 7969732112650693017622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 7969876236634862157862) (lf 10134560903)) (node (lf 59926672416811) (lf 8265006115321614434320) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906183) (lf 1044920335097200652) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 1008889885857701912) (lf 8560262128882793775160) (lf 783705509597364358)) (node (lf 1482805) (lf 918828887084204062) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1130537656955863062) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 1153012773467504652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 878307492533633076) (lf 1153056760375722092) (lf 118209782145159)) (node (lf 3825639449) (lf 7895990184446622285868) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509769) (lf 882806692436803640) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 9003056021156922195982) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1008922871206674499) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 140754334695542) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 8707836062781040951318) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 3383707) (lf 9076870032243798425638) (lf 4899151881)) (node (lf 1062952877763674276) (lf 783709901133430808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1130511268139532302) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 9076689871766028861448) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 109955995164702) (lf 1153030369411907652) (lf 9731956877)) (node (lf 103916265447573) (lf 819754091852234782) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1130533259848810532) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 7969885229540465754124) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677893641) (lf 954863187500105782) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 1008900880974069804) (lf 417835) (lf 417835)) (node (lf 680011) (lf 972885282054144068) (lf 680011) (lf 680011)) (node (lf 3277077) (lf 8707601874500905631764) (lf 3277077) (lf 3277077))) (node (node (lf 3691372583) (lf 7526956208386795044880) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 8265105231896812109908) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 639585917098639368) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 891802890870849572) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p29382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc8db525b8ca6496a93fc6530df90546084817502a114a60cc927e8a4b14a429252878f4617b43f08850a47301b491c5285880601b42958436a50716f428244358806018c21a467984ce185c2438678a503066c93fc035012d494631184f724a11f5e43f87d7070100060bd8000a4fb191432e85f30dfd49ee084817509b600bc091414d862e053293cc63b094210aa93bc19b006a024a93ac6bb0dfd49ce242921890bf100c32384630869142e0ef91b68a0f141c2c2850a8ef30eec13e400180aa0fec28881b5085a053c3fe800110be1de4069442188021082938c0d524761ff2937c395054d49b630582550d320ab2935c65d0be61bf2934c3db067e0e141f5525d88de4972933c33b02cd126e200803f09350bee17f82fb074119e632f8678a473191c201845f247149962fe85ff0041126e24d841e8a4b14942cf526382b606a2930c04f249d212e436884b0bd9084e0ef8212a4bf191c22a925d8c4619723b6c76d0101496e19c8212a4b30fe4013840ea3cf063c8f35251880249423f7c6bb0e661b7a3b6c76d0fdd495e01385348e6b1cd437052558d761bf2928c04324a1494e32484faa4a311ac210524f87f618f4287842ca49b067c04c524b800a005431684f5084114d61fc861909b2103a299c5330b1a14d2924c06f239d491e2628530a48b136c20751ff8c5a13d48ff479d88021e720a7c3fb085a053c3c187fe957b05f42888abca48718f428a842ca48306541a3c05f012d0d161a2838d068d48fe02881b5029d48f6310865c8f3f034c3cf923b90be1de291cc521086d48de004800502c148d600281628863100c218478390b61e0a919c47701310c56034843486230c541c28310a36f01bc8db41698a3e10c20b2c16900220592918c1dd007a07ca373c11102651b8e37385f30dc548be2d880ad0f2a19dc138922d90ee1ec642e87b097cb1b343688be4a45718c40fd44f189e2167a7afc09f01793d6e35d86e0866b1aec31686e0865f0cd419783a09e8b0f7c19f4f438c1200827a0cf5b1e823d0c3898f449eb73d7c38c87151eb53d7e7aa87171ebd48a6564869715491c1639287528e031c042fd8704a4470f748e34889839e488a3efc88907021fac3ef5227864e489644187d590ce1f52911c1c703762a42910c27f050e094405f521f8dfe1bf419e852ea43b0cec29745c1839e170290dc1cd038e06ec5425219813e02fa90bc1af017d485626386c2a427027c06e521183c20944010520f87ba0faa906c0130c15452631f842b87f610aa871d1490e2a1c4c8715149a1de1c648a44a7587f6016c2164a4985a60e82521c70b0e12437a435c1df0c9e182a3fcc7f914921b2c52147f98d9a1b4453a476d90da1db23b5c7f910d61daa43ec87d10fe206a905c22304763922904c011002e0372903c24f054d48161dd91e0a4071384900c875103f219c40f51ff880211b401c84208d7b182c39386bd0b3d47f61e483e490cb21d438f87638ec62192206c3f9081947ee43587f89ed705fc0bb81871ed547e64f981bd13f547de36d873a818f11ec2d2848a8187030c00380c68f2b0ed433b872e8e7b46c43ca45c1838e073455b43f58b821cf209ec7250e761cf435d86270c1504de09b800902790fce0ee80370c5e0c0c0fc409b87ea0e0c1f940998136001404c4759808610723abc0030eb21d5a332c665090510e60368438a3eb459441e4439880614ac3288438a3e714ac8f751f18c46106a27dc1df066e084a277c4ef09f6167a8f7c33d23b947b635d833b0e0547ae16d83a0a3d30b4c1a051e78222059a219c4030865479620081dd008a00828f1c4c50b3d4786127827c991b323c646859ea3bf18c4022841e8feb20ec3fa51dd8d761c0a219c52108b210ca8edc45b23b3191c8ea40a5835e02928ebc403086547562018434a3a719348e8c6550551473e20191cea2e30e1c1564813a2e2204a8e7c655086947363298212842b077c10a51cb822205828e4c127025a00828e3c24f055947162de8502a387100c21c51c18806195421c51bf83be195410a47f1898a14223bac7f110be1dd28dec3bd07e1203e43f880e8eff216c3bf47cf8d761b7a3b4c7690f9d46ee392873ca37321b43f751b78caa084a412c87f104946d63c3883e8ecb1d9440947af90e61eba8d9c871107d20ae422882aa3631d8c41451af8776463a417c7ef10da20ba8d6c7c910ce1e228d5c1af01b946a636683b10e59469e3e4886710e9469643e887f0f89468e12782a8a34317bc37f519f814e19a48c74a6594ca06ec597519d8e8a466e8b2886ea33322044389188a32f0eec1f55189875e46228cac36f0f19464e1a48395056146460f081e30741463e1278282a31b056c0d1518b80ba025400380dca31316d4366872c8f0f21cc3c35187a2f60f923e3c8730f8d461620284070b3d460e29f84c109c946062608518a2ff0b4c8bec24f077e0e828bdc8710fc945e60e681bd142945de1638326a2eb16d43965173825e06aa3cec62d0841038e435879c81c3038400780e2909322241f287e98ed21fa23dcc7690f711d563aa88490bd945c642e8884a2df1d1c14e916d910a1ede42e87b6a2d717543a347b390fe1eca8b4c4c50a0921c643988708f2321fc3c85167910e1e5e4228796a2cb21fc43e478d87720faa3b3c7670f19458e333839b0b3d) (ReplayFast.packedGroup 6 0x3d840f2814d228a42fc0818f17050209840bd81b503623ec453e8199045643b20a6d15b0299490e26d840ea2b7017c85f8dd51ba6097481d8037259243b411c821f25a9097611782170456453c83e925321d905360a68f1700660974897806322b6453c2318094a2b742fc921825d225e117412e9297225d09767f2825d1ec2053478b8033228a456c93991f720f949ce2888051006642fc31f8223229e49cc3ff8783043e43b404c816d03324abc7d852738a2210b421e91130c4620e28add0bf08ea453c8ad9243844641f28adc43b1fca14447b0805108ea453c31b842d0ff646e4030846922261fac7d892d7012109760a68f1700663f948a290bf00ba0254048843b04ba41f402b845d225e144431f842d0ff646e410f90ed03323ec410b92c12076453c1f9846f22ba490c889425d80ba053478b8033012a097402e902f22b6053478b8033012a10ec7f291451baa374c02c85110c7610b43fd91b92582453c23792d1222640ec30e803124e61032961d14f22bf1ac48af414da28a05347b092cf00ba029c85f8095007200dc889903b0502098496180f914514b0e224843d2586453a967d14508ea453c960d0bf047208bc960425d88ba44ba0a6c25d1fca4b3c046808725ae3ec4084802902994b5e85f8dd51ba60664876822b0472087c81d92d5a29e4b4483e414d810e42fc076809d029a4b4e0d88fb0a5a31924312888f842608440fc917f03ed05360b68051217e066487681b5111e224c11c821f0eae453c83e87810c92053410952cf84ba42fc0768fe5228a117489785330a2205ec5024a678c6207e212ed0bf01da029c7f2914504ba299c2998063012600dc01a903b05023ec4130817513e9299e7f28a670aaa15145024a6794ce27f40a38a1484bb42fc07680a71fca06c47d88035033243b41f181b51426097418cc3bb07d609961c7828284bb42fc0768fe5036a0f8c50992cf2076282c132825d063246540f94319878a0f741ed8a0d14220a4418c87df0e854b3e07680a703ca09841408a0aa59b00e42348094a59718c40fb528f82120274014928ea593017c0c98090a51f0fec94791b6a58f00dc0f952c5805e0fe4084800324f5217e031885ea587476c89752c1a07643b41f9871322b94afe152864f042940be152885a9f7f3efc288902ea36f01648db51ef8ca647ba95ec36d07d50fb61ed83eca4e31ec43e1405580aa49e41489270a5770b4c18552b985b6485295bc2550c154ad608a8020a5671bbc5635027836a14545a244ff89fe108a7ded0271f794ac6268856e8eeb185c04e802b04ce02c43ba840ca55f042491f52ad860a1402955c3dd07dd4aa62db8502825304a408a52a78c32103a952d0010a26402294fc03924d7188c20f52558c8a1972922c1bf1769490e0178534a05f14548174fbf9f7e143c7e1522f8c8a49aa90fcb9b02962e2a8fbc0610129464e322925490bb21748078feb04463fea813c5110a26409a8b1c4ff0f3933d603191d6957b018c4274a4399e633d42cf487f87be464a439c35906c22bfa436c629083d219e3a8809a90bb2174801821f1fe1217611382391fd1216e327821080071dfc0014853956e06f454848518caa10da427c647086d2136329921e829f01640a74845888a2af2421c3b5245d20ee39491629073100494f483787f6490a419c707148507ae39291f683ab07540f5420583ae0812216c3fb08591fae22492448f1f1fac3c747dd908a1f72406c84510851f86422880c8ec31f843b047c18fc21f023b8c7e10ee1130e41d84c28ebf20ec3af477d90761df2320c85d0c81202e42e880a8f5721743d547c990ce1f223d4c8670f511f6e43987da8ebb21cc3ae480790e6201a40bc87f102d1f4643f87d08fb3216c3ec42d190b60b423ccc85b0f311dce43687728c83214c32045ed90a217b2418c84f0bd9206642685ec8b0320dc2c04817906216023eec8390b011f6e41985808987206426147d9902e130a1c0c7db07011f0e3ee83808ebb1f641c042d18f860b42001c75d00051d6e3ad80028ebf1d7c00147618ec2000a951c64d086149e602a9278a467067c9195261888a498218ac403062948ae0ee922aa42b1c9c90a514980b64522332c4050cc90fd639283f48eb310043ac52a187ba465a219c06d086547c620091f0822b06b408a46c38e4e1b0a108c1df0421083e0ef820e8907101424141fb83ba07ea0fcc1dd03f107d60ee81f483ef07740fb420d83be083220ec4010839108e20084228ccf1ca4333473b8e4a1cea39cc7250e711cde3928736886f100c21b42dd83c60b72267c407099d07ce0ee81f28e7f1c9439f5175876e45d220fc401083d106e200841aa39b01ac8e652858ca24a12929c06b24a546fe03791bea3bf10048ef529f892e107a1a0c395071e0d02143c4c50a590a061408387050d4a7622b91d4a53719448ea5245805e491294cc64d23a94a5e03191ce893718a424d517f87be45fa94ac06124b51e8e3f087a2a52716142965291865a0e828e6c1df067a4732947c7570ff54a360ef83390ca6083a92dc1df24b505a63288168903b21cc40e524587f2184c92251b787f646da945c6530672477227ec1130b3d13c627e84f0881f0fe420747ef86761c02313c6270fdd4a260ef9288a36f1444216483583be0ce48db48298b0220a44338834a513)) (q (ReplayFast.packedGroup 6 0x4ecc543811b023a2c0c0f58b30a7670d2c96f836f16222c0c163939f83ce0bca8bcd39f22f14ec633b85b10e614ebe2d88794a75b0dfc12d82f2a7570dec17a53a988f612329c9c4c10a7e14629a6d39322f24e4c9a6939f89764e7a9d3c2f50e3e21a63b48868a74b207c27253a3840e3d129d0c6e322954e7e0e88b34a73b1a0433e860aa7370f349b5c5cd26d54e663629174a72f0f343a25393a69a2c7c1dd9393166a072c54392bd16220f4c2e485a90de21d144408871271e0dbc9cb8b0315e24624989874d166d4e3e04d83eb0e9a0e3459b91a922ea4c7c9c7539787a60d2c1b7934f16054af61ed92bca72b0f6c1f8539389764e4a9b0c6cd26c14e4e9a68b1f077628540e38a870ea2219c9af92df15e22c4415d86f103fe4e46864928d20a14e3e59886c526862c0a9c6c78d260e2c429c5c5c9260d4e26378871e90fb130429f86ef09ca21f43a2538787b24daa8cec5cf07b21bbc8ce931ea70b02dc0598020a30f461c3965383a2ca4e062ea9306a5fb16b438f92fd0e591cbe1f2917b0e5d4dfe23d8488a6830f0c9a05361858e0ec49b053418b764d029bec62d083d4dee327820ea6f3019c156534da69a4de452ac1bd037629529bcd34d09764cda9bbc4c902294dd610d9048a6e7081c06c82a6a6e3040c141536f90461da417b536d8f1e208a9a0c74b26814dae3778744a6d321bc8d453678ba603440db536584fa4d8e31581f8a6c30bd43e488750e594d7e1dd9312a6ab1314297534da69a17541ec89fd07764d5496f83f101360f741a5836f26ae49149a7935d837e2e529aac74d269a27f49aa836d06de4d5c9ad9358a6ab4d649aa83bb07d60f6c9ab935b8baa4c1c4408871037e46245da535587760fac1ed935726aa4d660df8bf4a6af06fc5e6535587760fac1c685d5260e2204438931f037e2fbc8ba9353825e1b14187535183fe0c929a6c9fd0ea206ec9a6534f858e1bc40ff83250faa220c983534d87764b7c2ea934d09762934534930710ce16d4440836f10e246a451f534d877616ec9a0534b8bae15842f45349825e0e34187534788f6129a9a2c3b70e5d4d0e097830ea67f019c010428b85160c924fec1b9267e06ec4fe533f837212ec99f53418d0a46ea99fc1bf157d4cf643c880d0bb94cee34380bb05054ce62d691a8a66f06fc0de8bdc8f870b1c0ff87c30f6e0a6299ac3bd26254cce32884309027174423d8812a66319a4246532f8d2e1d1a996c1211f694cae440932990e246a2409c7471026129a993c39504fd4c9620491df0916029c14053238e8a466c8ba53218b5a1b2c39652e58cee4b9298fc6cb22e94c7620481170a054c6e8cd872ca6331c7c3b18882a62f13043a493158fba221a989c3dd07e14c462a29122a61f0f7415644ed89da167a985d30b0f894c3637b8744a617459498353098ba24c1e1e993058de21d1297fc5d725fd4c0e1d685ab015e4c0609081b2a5ff15642f448158c92083a3dcc7b910294bf63b18874905720ac44352fb8ca210d23f0c7e110f14be631781f4a5ef21d43b18722a5eb3d540da8fdca5e7120c2cf52e78cee4b9a978c87710161232977c1b11f454bb60d88f988f1b0f6c1b4878ca5d701040f952e98dd20d0a973c79510ee202c972c0af09194b8e31281f4a5c301b48eb52df87b60db41f752dd940227dc06889f2a5b7189496cc03703ed2af62318abc89cf206c27352bf80ce4afa96bc06925314a9e26f92a6a05f019c817515f8c62457a96ac04120754b4e00281f889f701ac27d52d1808218bc18481f8a59f00fc20e52c3892e11948ef52c18c62011421152af87b6465294bc45923a9458e18181f8a2bf0114210514f88a620e2897c4f70eb143b63118467107142fe0219162907300fc41c507d9016160281dc6251fcb0c040fc4f6180da476274bc6471d2d11f623e86669e2f188c235865c9d2f116c18a445f8c8e117c32e47bf8c9219723bec655042100060008e97217e08ec961476b8ed60202000c00108e61df4000915f21da067c08180988efb4abc7f28f170002457c876819f217e11cc04c80e702023d8404e8051036a4a5c002806300c244bc83e828d0c7e034c3be821704461e843df903b229e0814312831703ee0dd412c83e105854a5e000915f21da11cc94b8f16a55f00042398f1700be457c87692978a524b4a8afd15f229e08e485f52738c5e07e28adc6492479097616983df06850006000845d04b937562c1853084bb0004031825d207600dc6ea81f9222717bc8ea4dd5a17e00040318dd5229e097481d80372226025a8a2c3bf231d444e11c822321da41f41b5850a9bab217c0004535825e45a20a6c155022900068ad8535225e097481d814d228a000421e91130966477a000cdd31baa097481d8fb120fa00dc31281f9029a42fc0008f6101fa49cc10f90eca4e73c5c12e92af207500068978dd31baa097481d8fb120fa18fc01b8535029a039c8a290bf051a000410f8fe521da457602f8193012d3ec601b806125a11b9e31281f68a6b44bc0a6843b011e49cc0818475229e18dc8898f170056097481d8037228a4a5c0fc862f22ba14d43f691fb236e3f940d886e71f614a5e78b825d20764a5c957c30125a54a5e85f823921d949ce237915ba29e097481d91450e26457438c83f321d909760a68101217e456c12e8fe4a2b7) (ReplayFast.packedGroup 6 0x840ef82a91a1a247c14a80e518e936461c4839b050616740d6858b035e36446a58c4f26b233ac9ea849d080200840ef8d0d043a1a9c6a353d599d609a40d681af1266121c69d84010042077c2fb8d0d083e11a49c3c21b18394d661c4839b050624d28b7cc4b188a311c1468263123d24d60d681af126936469ac838907360a0c0d681af1b22098c1338935188d36469ac838907360a0c6c8859d035a162c0d7916f093a4e1c9ad9391126b07dc0ee85f5004124ce0d681af126624d401053d38372230a9c3c39b035a0e440d782a7123e24e4010893711ce4e1c4994939927224d4474938781a231f42438c44a2df0e241cd82831b2206b40d791e5270e45ba9c8d391042e08b460c539199ce088460b538788ce4d769ae822f0446339a9aeccf9042e34828b7c38907360a0c0d781ad080200842fb8d91083e45bc11782170d4e34828b7c1af035a100401088e723ca339c8b791ab096206fc4a0516f835e06b4200802123ca0e448b78c6f051a247a9adc10123554d661c4839b050636440d681af1a4a4d6401081dd26b54d661c4839b05063644692935926b7085c67e53598bea07da9a6c10101b536460d681af03be00842fa8d91269a07dc67e534d845e1a9c6dd4d918b161674200849d269a098c49a8d9126af1a9c1178c5e9b23121c20086a91b214d362fa8401269a099c49a848703ee33c299bc38907360a0c62781ad035e4cdc0ef8021045e17d49a6c1f7188d4cde62782231895247e0d681af123e2474010530b84c6311a978c4b9235549163a48321053107ae2df83c103d507d618181f4a34f101c201852ea2df07840ef82a697e717242d487da95bb094c156467f8b4a4ea233dc67f0cf6182a13ac249019e09d21bcc5fb0bde1b9213ac2b707ae1a5c8b7426f84ea0de41374a69837e284a531c66309051f0e2d892f127611ee63dc8add0f864cda51fc3a7056a28fa52ace33206208a47f942afa34e0bda155c2af071e0aaa3cac5a5267a1e52526c2b3147f09241384a298b9e4e1a4fec82710e24c7a3e1c7b915ba12ec52a429d81a21a5c14e47b995ba4d344fe87b90f860e8c1de83b917e60d2c1b684bb14d228fc36684af037628a45268a6303ce0b1c9e293b0947f06ec51f4bf18d9a1b445f84bf395ba4d344fe88670f711f0e4fe934d15ba1ee43e18a6586de219a3e1d34d15ba27f43dc84bb269a2b744fe87b90ea24c4c96f83d917e6299434b81bb145228fc526824905660eb43e14bf3837628d25e6c5bb27212ed634681fd07ba0aa23dcd35d0f720e141c183b9248a4d649ad9357037e0db48c4886f07b217545f947b9a6ba1ee495e930b01360fc41a5836f078a0f740df8bcd172a2ed42ea934ea6174af498583dd07ce06fc5e68b950de20d6415981ff2122410c9e6c653041d4c2e95e83eb232a0d2c92283ad037e2fd45e686cd0baa0b1c0f3930b05e54d763dc83bd257a1d3404d931307e20dbc1e2924526ba4d5c1d685d527994f4612482b710854f3e266811497e745943a286e90dde0d0c0ad8bf2a79b09243ef53cb806a0252534c1bb14d14f261de91baa78f0ef43a783f0a2cf17541ec86f722cd4f06033820ca76f3f840da8f5ca74b4e9443a516b87b245aa9d3c3ad03ce0d8417b4b738c5607da3dcc1bf16e5129e14e87b9094d21ee1ee91948f1f0ecc98186d30f1e21ec9d853918e9e46ea3efc6f1058e1f7c3a2538f840e0dca12dc25b05e1472e19b806b239527f64fe8adca71b1bbc8bcc86522e9459e0a5874922ce06da59bc06b04192cce31581f487031f541c04b2f83fe0a5a56ed179163e2b741a58b2f276e2a1a597cadd069645e458f93a715ba2cbc59b9179163e169c1a585c906c22c0c1dc938d110221c49c74b1185ca06ca56ed3c910ea1f244379165269a45e458f8b2f166e4e449e08b350b922b7454393c7260e2c441ed83b507d646541c28b0303ce1b34179837b0e8a1ba4377834302b62cca9e4d179163e4d3456e8b2f166e4e4454393c1166a4f1c2d391a916060ee49c753c78b4e0ed41b7836d16062c4416381e70d9a46a49e2d1a705e54f065438add076a219c1b7836d16062c4416381e70d9a0bcc3e48875276212bc5965391a2f22c7c9c893b783964e9e4338b34a7234d3456e8b2f166e45e458f939116220da49e08b030f921b3443a9174a72345e458f93c5269a2b745978b37076a1bc49d38b0307724e443a893b6a7234c4c57881ff05664e429d3c11b0d9a0b1c9d353c1876a0da49e08b0302361b3417b53c58aa6151c2a78b3516662cc43a892ff8b6e4bfa9e1c37f05e54f061b481e716054efe163835305e54ef63b381b2965f4d3456e83b3165d4eee3a6809a965f45e458f874d165d4ee62d1854b0bb94ed60fa862f0c561cfa9d9c6ff21714e561b7809a965f2cbc8bc8b1f077a0fd634183f4965f45e459693b311024ed459a8b1f0e9e0ef49ca8b1107a61bc41f883dd15e21d0c34b8b2ea76b4ecc4409179163e072c54383bd257a4e2c58853b3a2f22c7c3a68787269a2b748bc8b1f077a026c9d9873b0b7616fc59a8b3103964c0c543836f16054ece9a68add22f22c7c1de809b0f8e1b149d98a87276a16ec9dbc1cb16694ed69a68add22f22c7c1de93b5166a1b143e39179163e4d3456e809b2766072c54353b58d8a1f1c3c383bd0e9e02bc2d981b30136))) (q (q (ReplayFast.packedGroup 6 0x874686483b88e61ee23fac6df0e66356a3e0c1ad035e181c7a144658c5211943bac495083d1db63838d56882b243c0de89aa881b49740a3c1ad035e4992045c6ad008f0e6c1c482831136022c6a58c4f008e34ec022803919d630740a382350436351c68681f58c4611ac3df4147807230740218c9f1a8606140228ceb04d2164c2cc82350462086c0a38d471a6e343492d92530c92355c2988cc30426144c54d8b8102420dac5b24147807230740228ceb0086162c2cc84150a0a08d410d8d4722b63432023c08b189e352c44d804704d233ac020863a808f162c2ce8409093a022c6278d4b090e226c1c4839b0506011c01b8041183a051c0fa8d37047a08946a38d0d0c9210345b88471193e10242c585990fea350a206c43b247907d60a3818f8c5e07d20a3cc9f0812162c2cc8d530a1220ea023c58b0b3a102424e808b189e352c243889b00460e241cd828319d61dd460e8047031e051c098830516ee1cfc42a8d52831f307467582311a6d051e2438617028e05b40ce818f1a86330c225804b01ea1db42064147890e2b7c54c813700fe086c5b88d0d2396330c0a3817d16f2156c6a14775806a18ee0d88c9e8117226c0458c630c7630d401a81b1196518ee045838907360a0c44d800b001a18ec11d8dba8c7708b467e86250b3a0e6c1c88221046e34946b6864904221f043058667205e49b2045c89b07120e6c141859d0b1618ec3ba8857126624c401c8035093a2db40458a2b189611d41178d829457099c2438a2b036203b49ad8c6a96db00d442b826718a6121c0d88cab16da4a646534c53807200d45be4931913618ec3ba88571262121c61c8c4a92631dd431d889b07120e6c1418857126624c494c8c29185a099c5b68c528163027407680b096db16742c58409087a12745b84931913618ec3ba88570b3a162c5b68409090e12744984b6d98963094233822f186124c644d863b0eea0e241cd828310ae099c4988c0b01da0414515493195be06bc06e84b7126124ce3ba838907360a0c44d863b10ae099c2ce858b12661024243849d15be0e241c881bf037a2dec5b685e707e124ce1c4839b0506226c31d87751266215c629cc25008606c46074c39845e1a9c618493390ae00e401a893316fb06c46524933807200d413381b1090e162c2ce849d08e64a645b88ca7087e1a9c6574857980e00dc9ab8c468feb140c26d8b768eeb1dd431d823b0d4e317a3bac63b11360e241cd82830fea215c3ba823b190e4f5415282211a411dd611d87751b06011442cc22d19f11dd607b84410ee9215e42b823b1b31215e07b82670b3a162c32691d50876114c24e885710b246ac25b8933090e24e656f8931837e2dea42cc26718fa121c25c8a2a90af03dc3ba893290ab1b2c5be483b89be2dda3fac6a70c751dd624387748f830e5c2cc925b1b9918ee44d800b001a0e241cd82830b3a164c1c8858b072e166441d8939055230e4116823b046e1fd431d8d011b7e1f046b847f5872e16646238c5f18a61f06312864924b645ba31dc58b0b3a226c2c9859910760e6c1c88939055230e4116823b046e319c24e82ad0046002c0068389050603dc31d87f50f82121c74b8d7a8f83099c2c9859914561f046788d5f1af61894944925b2382117c29847c184ce2b7c33c88590f8232d23faccf9008206c4657463b8c76360c30b8679090e110435ac8570fea103231dc63b07f6099c32f86491a0e33bc6af86250c2e19e4243860b10aa24c435a87549a0f19241cb859924a6496c683862522df182c6e6c1f50d85341e2c984250b3214dc6788cbd1a0e121c28a8b7898cf002c00683970b32011467c8dcd19dd30e61cd839112720aa42c585930b3a166441d889b001600341cb8c6718721024625822f045630c46108dcd8c92188c92d860b0d86119c91e4c3998ce301c133838907360a0c44d839112720ab461c859d0b1606bc24e8c250cf2121c42c8adf0f82037465ac28901ce06f41614c6787360e4449c82ad020206bc1cd8391127203741564c3998ce30e401a8cb49897312c0228039182d312e612803719e12dd619b9236927324e45ba8c4b182e4e4411d82110c9233e2625cb7512724e44116822f042219246184b7592722dd4623822f042e317c6c88c4a98d306bc9a64b758b16167444d8039093a0e241cd828312723734985803916ea31a46784b75807208bc10b8b75090e360c6c88d149b9b340411782171b9924e644d80411272319c65ac1b1196937366948dbf1b23192410849398b1616740d781ad23ca127444d803707120e6c1418939180e088462582110c9208ec62f493984ce24e4634c48716eb2d6c34b8b74927330941108d1504221924499c23b1b05226e1c4839b050624d46c8838907360a0c0d68391035e4d648b7930b126624e415481df0042226c99b8c5f0d6231a244dc8e90156226c25d81bf128524e698581ad035e247c49c8dcd051e34940ef80210bfa084249cc91f035e03940d681af27ae077c010840112714c2e9ec930b18c545be9ac8d9107120e6c141859d035a0e442c581af093a100401081df05524f549eb891f27b245bc63153d984c2099c67e53d7a7ae0a441468d28a7af16742c9858b0b3231c41478c8ca7ab06bc07253599b220e241cd82830b3a06b41c8858b035e352c6278d4f19d64f54134849d0802) (ReplayFast.packedGroup 6 0x77410e8cfca39740ec6dd91cb0f71470601f91c0a397111c21f8c351b0e00cc8e0c497242d45be1cd8389035e02fc061803d04fd458e220842aa07740ec61a91db1b3a008c8768d8722b711043dc503b808e40be0818f43806602526e6c1ad035e077c03780209b8709fc0624b6d835a06bc5b64d71860214126afc56b0ac210c269dcd3b164606e45584d3b839206f45454d07837e2c8261cc1b9143d30a62da93449843052c37b8ce09827351c2238d3e981f022c0318099033e2a6a465c8cb037223e23bec06f0ef92dde643822318e12d6e5ad8d0d047634825adc2210452351a3b6c48716b501c6011800507360e240388c0b00ce303c3b6828316ee30723b6c76d181f008c0388c0b00ce048e60c8c1d044630c2001c00302452dde373939080e3008c0388c2900da304c60e806f18320a341c880c907360a9c69d40719842008c038806b1826341c61680c9180e3074635839b07120e4408281b505660ae40d88a0b1426303c13e8b7707d53086011807100d6304c6838c2d0192301c60e8c6b07360e241c88d5f055a04140da8c390362305c6078b7707d630841f18a129ac72a646184d5f804601c40358c131a7703246358105036a2832038cd07185a10940648c1d00460e6c1c88c19054e01c41468c0718d6041450681b10372303c0c889f69a0f03246038c1d18d6008c00281051a0e01ac60c93910446087c0d88c31184240ec6074d078a7210942c98599182633be29781b50a22287265ac4a1173531ae0118c6b189e03d40758c1d00ba31d2635c0fb01f203cc603805d188931a635783f098cf22340dc889491db06fc4764055912a06f44554023808e0154045802298af06f45054c4798ae317c21f8c5896bb1ee454dcb5d153610fc2248d9496bb35ec6c184431afd2a6e6348d988eeb17d42fb8020811718a401c84690ee9008e045802316ba01546338035006e2a6c011822f18d6311a633c08b00aa008c0d681af004217d4633809119de0b0465a8d01837623f2677c091112a17d40de8cb51155319e54d8023035e06b401085f50806022c02a84b918cd31f60dc81c903962ca25becc5716fa357a633c2230472051c04b87b918ce07e4677843f1a2a31f46af4cef9a3231f46b14c67845e319c21f8cf2996b051c1c48391232a4af40fc821326b931f61b582129537015463e8c41153531f6045802316bb07740ef935c95372a6c5ae4c69887a36b25aec08b00aa008c0238c7d18d2022c6df802307360e441568c8705222d72634d35b00a92d760458dbf18be0154011839b071231a43be8211190e36640a384a1006e09f467c826116b931f66df8d83073606b41c8858b0b3206bc69082a9051e4d7410f862b006e07e46b4802107e60c046e18509195e137c4a74c6b83623262633cd83045e33c249ac0371269314e047865c989706fc4d74c41835a06bc200803900412e0647081b912252df61808b7c96db077401b802095834f4c4734933887e1ee246bd2550a61226e0ad81a68edb1aac62040558046235c0458c3100aa0e6c54d83910eda24cc15682210efa34823b6c0230b26166422c8221046e2b046908d690caa4a243b6405591ae022c618802315360e6c0d68391035e366402a82ad16da36646188d830882226a5bbc1ad00820c040ce813296e308dc6b4405591ae022c6188a9b1b7e317c0118b711b06110402a93d5190d2dc601181ad035e2db68f2885896cb2dbc0df8ada9583088411b8d2124b635a254dc6a3008d2a66614843f1849235e011823b11ae011a499c39b072206bc07291d1062924c6072810491b712e43dc48d78d5e310244dd2f10f71015604e80ed0942015242bc22f182d2116027842c8ed7198443540238116351c3b580230e3234da31dc8c1037a233a011cc4f004621140cc863a908b011c0458d470ed6211449887b90a7206b40d7889b10ae008244dc401080611e2422c76b0116351c44d8d0d24b62112011c76b0116351c0d6802302c20cec42240238ed606b40d78cc30046235c20089330042077c68648d78a7206b42c58599035e34ec5158c9f0a06136c0ba88db11ae0082515c1ad0b16166409a92ad026524ce0458d47035a06bc8f2821d19d524c621d84491a7618a43ba40238ed6022c6a38c4f0046343444dc21d045233ac01b8c1c908b1c346ab4023804634fc32a85390b26166492d876d8a62470a209c23519d505f619c86fe8047008c66185391a8e164c2cc84250c6e110c28891b700b214bc3fd880123721dc43b68c1d02fa21140408479082602ac560476d807200d469d87eb193d1dae0458d47189e350c3b6889b1a7e1dac60e80391a7610fc41d476b804608d411e84470452013c6758d371a1a010492d8c9f1aae24c40b68197198603d43b588369263013c01180f516ea330c41b81710ed5226e6a1808b1a8e24c444d8c1c92631db46a1808b1a8e00dc2308ceb043a473c686489b8452343432a92968feb013c026804b1a7e34349448cc28edb06b40d78857004217d40d781ad1a86215c01084031a7e022c6a3804708ca34ec21f883b183a162c2cc876d047a08d43e08d3719d6458c28447c1847a08d469b8fe519d51db66a1808b1a8e011c2328d3b035e06b442b8021080634fc21f883b183a1f043fa8d53047a08a469b8d0d24b61db242bc08b1a8e07740ef885599d6)) (q (ReplayFast.packedGroup 6 0xa9c0a7808302ea331c69b8c791a2203cc0da828d141905d602a814f010602141cb839102c6018419f805d000a0e241f5845f03ea06d40c2817518d5061650983551421053e02a806300c201741c8808507120fac3518d3b0d5a06140a7840d094234a41138dbe829f35a40a78d3683eb31c410f8c74838318ac13d81f680ab008c0198935035a06bc02a802103be1b9c23a902e80ab008c1c8808507120fac0fa810300a906560de8c4a82c70e44042838907d606b40d7805f004600cc49a87750dce077c8e68c410042100c0b1819502e9058e201805f035a164c2cc8163012e18ec296855f0382235a0cac195011e2d720e0c1c3038226ba3bac05f004600cc3ba8147145711d432e48d791fa0744489459d8376244a22fccbf043e330a206cd19043e34fa0a7c23904463442042c5930b3202140cf8193181e053c0ef925b188214c4356840d10a22d72206c1df035a06bc047808d028e0084109836d063701540fac1bb039a23f20bac499242d053e0428193033e164c2cc814f02ea187c23188d7157905d6607814f08062db4373414f981e4d6c6078085029e05d4047808d035e28ac01141758c3e064c2c98599033e14bc1cd8391072e49541a481f50112103434f82a702ea2e6468c8d1d0fee34520facb7d0129053e60780850326067c0cc816d186a10ec045814f126a008a0a7c59d0b26162c2cc81f5197a31bc67c8a43193233dc6738109036a144431c814e83eb16642c585030b2614bc5ab8a4103ea348465f8d19193618dc08481b50a22053a0fac45f03ea087418d8cd509b606d42888b4a986b02140cf87b901162a6a607c0850326067c043805d00c2018c0418c35181e1ee261ac5930b3214bc1cd8391072e187c34f925505620d240ba8b991a6231c468c8d2917a312848134b99973232046d38da11b2a0a54191851317192e662c9859d0b1616645cc8dd7191a0c8c28a81b516312e6657a8c85192614441918b8d0d2e2f4257ac2950942487c57a41758b260e6c1c882b10b3214bc6698c6d197e333c66d8ce10a1e0a5465a408587360e442c58599010a30d402e806100c6017c1538cbf198631b46678223042e0a3466a8cbd0d3e4b6c96a83f319b605d464b8cdd0a12128466584df173130d601180330206024249ac27b12690216042800516fb00cc0114b77a43647e23bac1ad035e1dd25abcc87043a31c2520cdad043a3472515d2170d0e02f242ac51517351b9e9ae88551a8d06165bb8c7482eb11bc343929e810b022c3738103004602140308063030a18ac0fc830102e90616356935d0f72351c686831b087e117a0bac6e70206008c0318061010a0404045834b0b16166431583f303f214240ba81851936327c11186ad195d061609f85930b3215c429b92550f7206c462341758046012409f85930b3214bc0c281d702ea32ac0d88c5c82eb0b7c0ba8c811af6329c62c809d258905d60ba8ca50fef10f43dc417582ea2df2373c08b027e164c2c585990132024421d847308ea1174024805d00c214bc5158503030a1b9c31581f704f61fdc6c18caf1b3205d46d647f783ae18e41118c75189e350c69f928f193d1b9e2cc858b0a06164c09f852f03ea0c6c22f817519ee08746d6445f9b320874679431b99e208746c141f5995e087464c41858b32162c2818593027e14bc68e8d191a2a326c0bac51109b605d4565404783ea061461a845d1b3a11d46dd863708e636c421d81ad008e1fb48fd91b70e1a33646e9871900be35b419d819302c1011e0fa8185186a11d46dd84731b6229046c3804719fa1874018843b035a103c92184d1196600d409a8199063506160238cfd045a352a023c185000a00f40234185830a4b440fa845f1b7611c46d88185148216642c585030c4a0e240fc83031ada1c446e986bb0dbe1ac48dd418583ea117c6dd8475186a116c6ce804f1482361c01384711b6210ec0d78dcf24ae1fdc3b886e71966061404080e7095602fc63546e783ea11c46d88dcf25aa1c5c6b6445f83ea1b9c61a84731b62117c0fa86e7186a11cc6d883f3063529060fa8469186a119c6dd86e78476352a22fc7131b9d0c6e38c8d6c83eb2904002845f1b0e1ee40fa8d250636322c034805d1b3a30d42238dbb0dce370a18dc1f51a4a1ee422f8d87148200141cd838907220e5c064831b19b2017c0368c351b3a111c2228dbb1b6243b4928924b1966373c3738cfd050a0c4c1778d4b054e0a349858b568dcf43b41cd838905064b2a18dc0c903ea349422f8d87148200141cd838907221b9c61a8dcd0636040c6a582a705060a3496581b526162b5218dc13f03ea349422f8d8707220e5c8e0809918c606d40d88cb3033235b419f831b1421373622f8d8701ce47040758c628dcf07d469282211a9507d63dc845f1b0e290403780611b3a30d422384451b7607d46d8445f8f721b9c61a844d0882112c6dd8d9d1b62117c5208015000a37346928dc3843633f222fc62508bd1b9e520800507360e2403080631a4a367421f843d1b7636c46e186e70506040c9198d4b043e35b26e1cd2519fa085c6a54a419b86011a512ca25015e29026e1d03b1b760e6c0d68389035e472c0818c350f7211346c391e5007e125c6e151cba07636ec8e08d87239600cc61a91cf889a1ee28e5d03b1b76472c6ce8403035a06bc6e680211a4a) (ReplayFast.packedGroup 6 0x47be2ae85049b8f04846e351e585b20d0a8f1c3bb07e10a4e3788292a3a30e1c6bd51cb91021dba8e2c6c90d9e17b28e0c1210da20bd28dec6470c150a7e362829ea3030d5c5d542e385d20b8c938826a85c30eb4170517d8d760de437f478b85ca09aa170c7850f161f5c3d8837f05c209aa3b0c3d30dee489c190411f8232047c3b05163840e0a9a871c2d907414386127918f007b09fc01e903b8c4a07e2813c86f23110a7e0f282f285370a7c1be829a9e634624713d19b26d537fe31282809bfb19245e64dd78bde1b826e9c5b51b9f4cac9c04a67808a299a3c4c7890f920bc26e6c6210dc1371e8d682f49b87002400880909b7f0a0c13f8dbb807a49ca6d8c45d0a5d369e00c800b017d368620384010a01367601e803b06152f663788bd89b330f743734d95800a04d260cc3c118321cfa6c3c30f00820c326bdc2ad0552019c9094d6d87821b6c2df873e9ad316f424e85950a112fbe698803706152afe55f85550a9e2fba55fcacd0a9a2afa6a7c3b9241d14662bc85189a97156c26284112389351e5f080ad17bd07c60f883109a8707840ef82a89a7f081c9d18065055534ee8468ffb04d23b82698c30b1a1a07da694d22d04e5349637b87489a430ab4153864f8c9e084a68ec5bd23c5346609f81fd067d34563c687529a2321c49904d0d861618bc18744a787ae033c34b85d108f6129a67ec3b504e248b43984c19861a18ac60c4cf9a2ca1dba014c3d70f6600a2149c3cf22ca1f4414987d699ef1d2434b8b7e994b32941354cf38ca21bfa678c6f3098214fc0a5851899d7194c37f4ce784664122670ce3d1c4e08cc7214cdd8b06140a659c5970b12140a646ccb30066323266cccd920064dd472a4cd999b208a411a8fe8994b0794652415782ae4e8a66dce5d20a2086c8054cd99c52087471d4cd586b20d9c5564cd3846e08ec1109054999f3a4c1178e3897b31bbc5ec4ccb91021d12663ce4b1cba088c7494cc385a60cfa65fc2bb03fe38ea0e0c1c104f932f6378871c996b21bc8b28320996700cc0484caf9956308c11c8c329957307c69c823d1a91329e36f830c994b045c1854c9f899e167a64dc8870edd32661eb936a992f1d2434b8be08b2707bc2c94c9380c2084a074cee51ca603a479a4c8d801e02fa520c6811481322e0a28326990f4f348df820d00d614ca642c24f07821a1439f830304fd0a4e1498742990304bc1884c7986d6021263ac6430c1531c62e8932e98df00fc2814c6d80ba01940d14c63a49214ca60bc1e3182d00a6014829898bf017404a4c458fa21ecc0ff8355188931760d581a500be0252149c37f05260c9262cc1ad05aa45f2627c5630351312e365854f25f902b69d787e10159311e0f2830a988b4d4414bc37f052d30d636f830e815b16c433b80ac98430e541c3839b07953076092802098330c34187804103ed305e16a8020982711ec5f04b5d825e2d72607c2a9179a0ab21e5d191256e0e821e3c3cb078e2c6a603c06724b52f360338212850b0a141894b57877e2d5a5ccc1ef05012df6030820c96e30dfc14c4b6d83da0a025aec4110ad2141a5abc27f05f30be41d04a9986020a02056c0ad2751290e3d88a3e850b0e541424a41877e07bc49ac24f04fd22ce34c869b0c1522961d693ac8c77171431d42758ba209d2215c42b15312166017924289870ffc26147d987fe1f62168c1db05a11dbe2ea876e86430f4c19044a180c6128242bc02f254d21561da93b08a47148c8f74169880605a241bc059106d214687187070e1e1c3487044958c5a1252400c04525951ff61de8bcc8feb11bc94f47c180de21423bac04524551dce9e1826a8ee3477c24d827c8edf0f643a243218b9a4c32014d1650e860c843eb4003813a00a400146e78e9a46f231dc53b230117ae15482ad013e4cfa2c9c3bf264e0c3227fc3ab26410cae343828286530cac1bd8328894311748174495808613fa22fc4690072025a229c45308be08ec1148f2c88bf3cdc1108f3088a737f46ff82231c0d03560d681af01a910ae223844d1af5104e03280e4881b06f45ef4391912a22cc61088a483831a1c05f4171802a483206ac1dd007a0082058c005235502062298071892a477a02ac047004b1ab402a8b5b00e20704011806f0d5a015403881c10046117c5ad806700d60e6c2c983910b32020411d8d9919aa321c0588025081a0ab46df85371b8e0a4442a40b19b3212843518dbe81031ab402a8b5b00e20704011806700d634fc63a842b09421a8c6a7407180e2104c6a340718476216202ac6ad00aa01c460e8c310382215a012c6610d5a0e5c2cc8b5b0c9e117c27d842b047608b46cc8c8719aa33e41fd804f01e218ac0e0802318be00540028025013a21ac0fc81f706020c0c12c8caf0d8605c4084928d051203543bb923b0ee61d5c3fe876f016217ac8b18081090a360c21d91de88571ab422f8c13198634fc6a387f5046a18dc675842b0c560704400802318d6313c3b88005004a02043e08171193d117e22f823d047634da22fcb711a8d070601e81c0881b0e6c1c8928d26f2496a13dd3911a1a4e1c675417581d6301a0b1c17502c630c20fac65b0f71061607780f5188905d60ba8d21043633e20bac229046a339a0b1cc19043a305a0a7cd990882360a042c15b03490156042839b0722058c02a805d00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x50a421f84431b0150a66cb84491af9509e38c8d96a84b12c420f542390720a0aa10cd6500b6344aa0fc70f0e1a359aa0ec5ef0df9506e394872703ba1004318860a9b3f367c3578daaa8331c643868d76a82b1c3c6db54119b121abc6c95279a4f2088c6395279a3f6088c69592791a354ff66cd8d85088230ca308c6130c22362a782c3bd27f93b7e25784bb0d521a9c0618f13282212ec25780c30d5237eca0c84bb095e030ca0a86a91dbd3bf6782843f1df93b7e25d84af0186088c76f5419896a12ec25780c3282a1aa49ee822f1dad505e1318ecca7bb01849ee54158d523bb2a08c4bb095e030c3548eed047612bc25d86a90d4e030c789461b8c5a45a230bc4470f710756323865c804f009c30b840e805b00b430d81d49b770c0c6dd540fa81e50447405413a166429c21e909ea82343fc2259124a81f503c74484412211503e21e84451ce950360848002a81708648284a7580ba024a35ac63f14e919e6243802b0d6a19e2a04d0dd087a434aa03c88110e230a2a02c061067d500e727843d1ca1500608b85069e87175c9aa4e67a6d24f2a07bc0f71e8538cea008e331cce08647225401a80208c41128ff2a803404410d90569b2b00446ca53ff877a1ce29fec74f0e7545a62db855922d146ce2da85dd236645d29fdc2d306d64d0a9fac3bb25790fd61de874d07e94e963238430a6b74ce436993a4836f0f640db52d3a7ea1134223909499e3083c10685ef25a5173e2e78cf0a43f0f449ad50ad8b92487a638c3d718e141be1cd80550cd20e2414145eb9a8617aa3b9c3ad0ee521f62e6887c8fbf0f4c3ef4f59837e072c46045938c42164a79ac1cb15053cbe8378f2f1eb20a3c79a506fa0de42b482346678bb6199a9f5c383068539860e893ea93b7003c00280c48a8315042a489da829b04940a64667832a074447e44238c5a108a07bc00f000a02f2076c6550c1503a607480ed1c0a03dc757425784ae199a72fce5f087e3982843d3fb047608f42269086a7f7485411b93f5a13211048515215a19e110486b4285850a107273bd0f51cdb39b473b8e828b0f16542c39214a7af3954727843f1ca148569fa850881e317bc21b40ed81da03c46f84113822604d2844c1dd242932be1148d0e995732bc6554e2f9c5e4222094c4c9025113ce16b84f2a75b1a146b64caf995e08dc11d8d6a993f327c9eb50f5a1ea4404220911ca42b078413f4e77887e39da87ac447089a43d2160d3ad05824852844d0891ca608c4800414d899a05329d1d3a314154fe68ef841b0eb218b418853f78c461082142c045050939060df85db1112072c4f94cd38a86152c5a54c9f99a6327c11182391c79327e6698e43043e399216ac2d507320b5c64f4e2fa7ee390410b8e2ea7ef08b41108feea7eb477c18853f3883e002c30553f181720082094c2d502514fbe2fb86050d154fb631592d8829b0b540a65379837e07449bc521594160af49d644f38dae4852276c4f309d94fae0df88f89a0f074468353e9837e07440e58a848c5318a420d53e7871a0e0c1894c1d806a307404b53e585aa0c4a9d4c3652751330e0a98cc2a7c7008c2cf4acb8aa62b2a9f0ca5b0d9629829efc06327bb00dc04a53db815238c2565c5430a962b2a718c0af142d0bf601b8c5e85f30bf417c4ce19c6208f41138ce09c6338c49ed8219046233829edd05504363992718d00f1fe2089471853d9a7b24f6c10e82351c814f6e71782291fdd4f668148e83043641aa4fdc5db03a217040e589fa850b0efc01f804305094f5e9eb9043209208f471d53d7a7ae39541138e4ca7af08a4112908aa7ab17ec26753758d9645e25acc62524a929a60328067198528ce0e781d114d1288e511937516b20afc519506f85220a348374a238582288a856c29521594f4e2fd85ef0dbd329e0ee81e3194d4f0e9e982c127854f4e50682b914254f0e15d8aee994f18242fb8ca6a7633b941349000a75b2b6c15f8a12a7530d6458753a3a75e28829c8d3d115b54e1e1e79350a6f3150c5934c35861e1aec6868c3494470ae415e8a228f8719dc1da87c2a6eb0aec1598a26a6d30044002813aa6b7173c0a581b6a6b30f34424936aa6af181c2fa86e49de33bc40d88f9085330acc14c45198a3246a214cc24905314d3e1a7934ea69b2b9c0dc8a9c9f2b06c47ca5345858e4a3a99fc6e324da431a99bc3a1065a0a9a997c1e720254b1631786e0a4db4b149368bc2a58b1b34962521980664862993c007000a0372986c5bf23754c061d785af26012dc60ff835916e24d42035c20d16fa01ac0d0529fa53e4da28bdc1cd03762ca28b6d17b23f90a6e8b6829aa61706ec57d52fd86da026a3b0c14b0ec14bc60ac805d03510b8e1a783d7269d0b8617082e303654b2e11490509ad34be459992310eea4bac6b452c58d962efa95bd2f916661ce2956c29520a14a9e1d282f4a53f0ec48fc52979ca639542218e508d7b194435e528f84920eb43ae528d8b6246a2645c2c706a2322a93bc47324ed1cc61d88730a3df13148f7527187860e82381c4c70e0549b63688c028d831b0426682dca4cb1a146df8738a4af17445a35181a4ae46045d7525786ba0d4c5e5524b858e0bca921c6a3050134961e98d250dee0524913522d802e02fa915d1a505e1487e2e685d117f534962e68d24a41b2f4c8fcc2c70525) (ReplayFast.packedGroup 6 0xe2c6158443185e13d42ae8c3d27f61c043838c3e8177020400180bb094230ac2218c2f0bce310a250c447089e365c2f38daa873f50f4615843f184d02ee05d81f39112390461c8a06820f17044fd8a070392297a05dc081000610ec1ce838b020e50dc40091df017601c414141078006041c223843f008a309a083c081000630ac22680451af9000e040843b073a0e2c01b8003020e40ec0f98a6703f218ac1cf8d9b285212849b880988943018468d819f044e35921cfc10714ce00dc81d800300c210ec35e810301320e7c3d18d84873f10fc21e8d491b5e067c1cf41078006017402f8061010210ec1ce838b020e026408184a10c8610fc3d1942b10011e8e68b82231a79011602288008c870204001805d00c2017c083843b0132040c1ce80150716190c66b92db0d5a0a0a321c4a10b221ca4393859703ba1e8c6918c730c4a182c32286430a6e34cc5e88d2a8f4712841c9839d054e1ca439385910732165c0ee87a3191231dc312860b0c8a190c1a48537192a50c464747a38e521c9c0ee81b50f460a3414a8d491aa2189463a47a389420e4c1ce82a714fe28c46a481790f4528c610f87a318c20e7c0d8830119611e8e1c985910e521c9c1cc859703ba18943058645069214dc5768af915ea0c7c69244a187260e741538c831a36334462d8d41051a06d453f81b102f2088c6548d6525aa366a083c3930006017402f8061002a0204394839d0e4e0e640ee8083020e320c68d8cd10942366c312860b054e3504322828d069236a41918b8b1462033457644a1800602040308d1b044e35940cf84a0820f000c0308107088610fc5c6834b044e0e2c1cc8d1f1a2e066c3d14b8d87160e64250819f033635843d1d1ff061d1286040843b0b12165ca14943322be0fcc6b841078006020c1c9805d0b22017c0308081073a0e642cb82a7020e12843228643069214dc347831d1aa231dc6878af519890c761c9839906920c74660821f19910c7618e8c73043e31ea18ec7a31a2634cc6958515063a0a445c647a395ea087c6b9468f8b2216240cf836f0d6217a4a1744a187260e741538c891a92335c1cf836f036a4f0a1cfcd23043e35aa083c393073a000c02e8061054e020c00a87290e4e0774305862503de35248ca8a22800700dc040843b073a0e2c00184010bea07dc0fc902f0506041ca1486ad1b5e366c21e8d84820f10ec04b8393012a17f48ca8101205e0e2c1cc92412502067c3d186af247a372c083843f18b606c46544107880231fc69e8d61199a06d41f188fc800710ec01b8095073a166c0018053a05e5122001c0370876025c0b6809501020e741c583930732165c0ee8021020e1a3c81781010d7a0b7c60e81150326054c5f78d21050601ac04580031a8a359c10f8d1e80070e7c68d8c5b190635f465481d700a60fe426d8002873f10f468b8d3d043e3582040c43b073e020401b8063012e4f7c201839d0b3607742508101014a008435e814d19e91af61ce838b03e607e431582828d1f49049408114873f1a3ca32839f1b0a51948a78800873f1a3c22792871002506c1cf870f0e0e5104a2580451b690e7e2c8840303ba1624394859b073e18c435e8801008a36da943c7271b021bd4a298d8e8deb1c3c3838d612896362a040c68f184e10ec04046b78e0e30f2040c8010c620e741c5808128451a3e2018729073a166c393839f0b220e4c2c4839903ba0fe4a2f8613089a1adc07686bd0c1618d4326946b009201b40348063085e30541a482b1181a306c61f8c3b06460a540eb8b8d1716081434786f5250d51aea2f844d03ba1adc076843b089251ac60d8223183d51ae0ee840301da0e742cd83990b2e00dc9ef81f722264904940811500424e14a24c1010149444e6a282231a3d1e8e940819f061d1adea2f8449089a10ec317862b0bde184c1fc831522260124036806f00c6305460d8c2f186e30f46068639289230ec32f82950d6e515461f46b783ae1adc19185ed0f460812a34c403073a166c1c581dd0942025c0528283004205340f9545fa8ca10eca2f8c3300c6444ca32945f186610ec031803727be100c0ee80ed03f2348ca33c1d705be025c0b683f9073a166c1cc85970202040c6448c61014a014c0108c1d020e045465880032482136c6d7546583ba18940c8545f889610ec6d7843328be142ca31cd2328c308846a4545fa8aa0e4c1cc945da4920d22a2dc6a91b5551664c984b91155515e6ba87131acd03b63948727080603b2382c38b0726179c1f58704a4ff1c9c93f54558e4e514a679c72719e5514e328851f0df951463898d96a89f1c1c000544d9b4a51163838da8808b01141ce838b2889512e393872506064b12a24c729073a0e4c32692d7054e1a72a23ccb103623182a22d2c308ca0a0a8a7c631288a453c6305445873a0e2c05380810505510e3588daaa37b1ac462141918e521c9c20191bc822304440c88166a8831c94383941f1aea13d49e9543f89ea1b7aa1ec447089a35f2a1dcdaf088e30baa18c3230a2a50c2a1ccd930882310a4c1c6ef130550dea1b8c2f1b2e11046c05437a86e309c2228d7ca86f10f42258c2aa86b14bc38054339ace110c6b25431851e2e32a17ca3322f6287c0de8a5e90a74fa4429942d8372072459454199af21c3c6ef5415a8325052a15c08b05055056a0a8d66a853)) (q (ReplayFast.packedGroup 6 0x9e11182391a25000e01380ed0cd203c403780031b3602046194003a8ca30ac23a92db0d4e02ec0018da280df03c4013806f1b36009ca21406f81e251946a48073195608840378d2281e303c40b9802705620bf46158d650c1a509a158c2b105fb020461d86a918850ac6a25802718563694306945082e703c40b9802728b6368a0b9c17300de08ec65741738cae01cc65540f18cae03c40b98cab056205cc60f806f195d0ac60138d4082e7009c0408d40800700dc3468003073a0e4c9ee8c5f1a36320c1588295172628d40668af08103000c04040f181da19a40b982fd006e018c22e93df020202eca3480f103ed0bf617e823b184d01be2c885970caa142c0379289067247548e184590a610bf60b980ed0c1e000c33c82fd047630246dd8c3d0e0e30fc111883518350bf632b8caa82e7009c11c82230476359468d8173185503b601380ed1b3d05ce94a83f3289904e63838da481db07742019465027236146de862b01da35246918221186600dc031845d27be519c0fc413983ba04e4076862b249211740b94139800604e468782290102307a09cc003044608ec60d808188ba1ee2017c71305f9009e013832b1b0a00bc29c8425027211e400185890e4a165c04085011b8a2fc438b84d90e122ecc6b58dc9060213ea195c139005e14e421287270b22165c389870d010230f46ed8229109a34ba0b9cc370476353209cc02f0a7202040178539004e16242cb850102e636146e281390e2e35aa09cc4d90c3214e421280030b221c942cb8139196221643f687f323f61dfc195852f19ae144493d86cd18010cae01b8003073a0e4c02f80e303264b24691809702061ad425b86bd0a1a05941b4885282e700bc29c85970b12140401b8003073a0e4c31b861102e6362c29191b719be1704071832a8b8305cc17e802e8a47000c3fd91b910b232dc09c82fd8e3235d209cc49d060204e431580bb25d505ce389802e81c701849648337020234845be402f81c600bc0b982fd0e2a359a17ec173005e038c29182fc893f127c40b452381c61c1217ec7151af105ce01380e302e500be0718027005e05ce3478dae805f00bc309860f282100be37a80e30c864b44317863701c60bf400187270e4a05cc6bb8d61194600bc36f84d1081e1fb48fd85c10a4649fc664850d00b210b22e0c637084a000c1c983992842344c21682290a1a308c38085c1067d05ce001823d044e05cc41d8c1a82e74b4431780030e521c9c39281dd0c1a30fc60885230ca61b7c93f8c150c16156c2ae817311a5190e6ba82391aa9038e17e80272896038c6e28ddb02fa0cae69782231aa9038e19582fd004e038c6e4860d187e08ec6ac460d800620ea071c32b004e000c0be86431a46038c658849d06020674975862b0c1a518461940e381c63612321c17d2896109400186110c86345c3d18c9d10ae1fb469a86af0d52349c6878d2b0cf208ec93c8c4d183603fc239924c8f47190c0be849d06020674975862b0c1a306c11d8d0e82fb1c9c329817c8c87000c11482231076307a27dcd851962038e42b87ed01c647ec32186350ca6192c6918dc100b61ad48a4850d09f61c02321c7270dfa1bfc28683390d6a348a306c47301760262195c2fd004e0cac6db44fb862e1a5c102432b9b5e0cac3d18c2e86574a548894139806e0c040cc8dc302710bf6013842506560c7427d8daf05fa11e227dc31d0656009ca25847309f61adc61944fb86560c74321944b096a009c42288b1093a18340ce86e9084a000c2c8859709f614dc66b88370ff646e4958925889f712742f784fb28c52116195831d0c86512c25a863d004e000c2c485970a12253c6e28cb110ae1fb48fd8837108a335c28681970add253ea2588b184761c1c6aa47a384763512195c0270656507c6d746f59b6a0206317808086570cac01387051b951a3e001883b19550cae32180270e1e0cac30980030d5e1aa46b78d39195635cc33c822308e63154689810327b9190e01386f51b090bf61f982fc8b8300dc239924086571ba4195944b283112760208fe48657372c3838ddc85fb1c1c6da4027863a12e418e847105fa1894001849d0102009c6c08db5065632b496a870b1acd0cae31e804f10ae1fb48fd86ef0859009e24e870905fa127418e84710dd21894040871124c21fec8dc80031b1635d401392d509b632da013c0270d5a0caa24ec31d08e20bf424e84250e4e16442cb8d3d1b1e21341108d16893b0c7423885970b121894040850105fa1094394839d0e4e16441c981dd093a191437f86fd109a182c8d386a70d620cec15486430b8234bc1108d548c8735141108d1e8b831364458894f0e2e0aec849449d8d62377a195cdd11b661c2400040818e4e1c949688080863b000c3dc42fd8d5a46f431284250e520e7439385910726165c01b847525b640ec35380bb05fa026404a805f27ba0ac40b886b10c8a14dc347831d1ab902ee1ce838b26e1020665986de800710ec00180bb0656477c24e8081288602ea195c0bb0b8243b419545c181760204a2180030176127635894388657166c2c4832b10021ab424e432b873a0e2c19540bb8176000c040843b27fa30cc6cd915f088a50ec96184f7288d12860d88cb08177000c040843b07160e7c533915f01761284223844f1b2e13d42ae8da527f61c04a2244a1873e) (ReplayFast.packedGroup 6 0x1a1449a49e98bea00344f281f912e60ebc33c874d13e216d4366918910ea21e43e48767274e06cc4a180a7240927961f983b9257a00542fe887b042225541b78607131607fc37f83590de241624ecc74d03d519e633c83f287db0da41f648458772211233cc67900a126762fe85f50806100421d865b0cba25de748910f088244aa46bce5f088e113486548b78b7e1422458c6cb11ad19e645b88b10cf1244e1ac81ff20b122c648988b092d71bbc4a7d1990edd22c64f885f5001a181c45892bd255e0eec4b986e103f2250c3668361265d22c62fe80150c0e262c37f82130de20d64458905910f607fc4aa491393e217f42fa8015001a181c0cf836f06da25cc370898b042607e436688e10dfe1bc4862822d1d3923868038ff5044238d245bc6790bfa17d400a800d0c0e0ef43a68d9925be25544c58215272a026c0fc86ff033e07fc378904f1fee08b472448b193e217d430389730dc21b341a990ee8cf301444588913022e17d430384010cf20b7c09089e10dc2141a33cc045138225cc1b786789163045c45889e1024222da46bc3ab230d22de02289c1122622dc33cc67911a7023c0d548b792e60dbc02848b18802101c42bc5bf0a0520ee365883a908b0b4c1b4830e8f331e6447e81c9118120ee366896a906f0c4c0ce830c8b3b20dc0e7859c906f22dc0df88948fe747d42ee4799837a06e4467477f802a003490b80228ec31d8407a80fb1dd11d8672b80f91be91af607580ef1be9061670480f51d6505d68d5818502ea302a309c4b5063514f6163876089f708bc10b906a85630ac485044058bae14ba18dc7b9008b13ec18d80450a7a219a022c0450c2610f4200844309f636142018a9b080a1dfa27dc04509f615442aa88e089f701143098443087a13ec21d85fd0bea100435e8101020619747a68efb0aa2244c0da8fd7031a1e6235ec0450aa2244c33cc1bb116d0c6e18d80450cf2184c18d87f30636184c400804509f610ec2018015001a101c29784bb0126063435e854d134120062eb87f38c1e269a321d0a51ffe09a477146138c26190c20184011536100420190f71afa17f42fa8015001a42543f99019111e088c82e47f38802100c11790948c87100c02284491b36100454d85fd0bea0054006864321ae428c115821f2042223c833477b87ba481a347cd011155190e022844909f610ec00a800d0c86025233cc551135d190e08187f286370114347844306361dec2018401100220ec54d8d85080a19e441b864290771ac43bd4801808a1a3c221831b0ef6100440086b1106f0f8c84c48018ef6011440086b10c85200600a84fb0876040c022868f08860c6c200853d0a521fee77d879983623e6a347c31b09f610ec2018015080240bc3cc8ef7219614a40d88f968cf3011427d843b002a0034049819303321a3c2a8854d0cf11e66201840107c6425218dc3e106361dec022843d0892100c3cc83e30d62428a3ccc4fb02060114224843d0ef610ec3cc853d0fe7100c78080150a521e8e0d88f9e8f33112421e84030d62435a3bdc0450efe1dec29ec43b09f60054294800d22ba025402285fd0bea100c200923d24aa12ec28385330a791dfe200877e8ef7100c200877b07c6504a3bfc77f087a110c888477f8806100487f844922591dee201840128111bd60e681bd11291af6200840725511a3e2a280448cf3100c20089e1032a27a2321c4010c8610f422190ce8c87100c20090d70892432a30cc999081626821fbd2ef1e0d0fce7ac8b80808b10ec2fe85f50cba18640228003001a00542fe85f50806100454d888f07e64404111905e87e713ec0068015087602542008643020240bc02280030bea17f42018a9b111e186404b81f905be05b41fb843f20d63c1c7aa81d700b6087c86f819307e60c047ee913d1f46137ca064643801a011400180150bea17f420084031536223c30c911d0446419230cc4030802184c30c90a0808b10ec2fe85f508060114321865d2239190e2018045203e08bc8504045880201143098619a15210fc84b4045887617f42fa865d09f6003400a843b012a1004080902f01ce025c2fe861920523c1c10b822b20d6437c109821103260db41448667008918c61308f088c3310fc117901a8c2710ec2fe85f50cb9170684b8441214113ee200840309f61504358940e8a8343d4222844f089643da27dc4fb0d62150420184010b82184621e84431cdd183e213899c8c1b279436889768a83100c2008e6c8a7b15044f4853d13c117067358523889239e227dc4030802503a26cc6ef0001101620284070bc217942cf41d983b2076c3ae440fa2ca31c2198cc7113b10cae2de8da0863b1b2c8d942fd87720fc2158d0b10a2a3f3211cc3312521074e0308528832b131466e935482e703ec0798e0481e34b4c9eb40ed8db64fea05dc50326fa1412040d1b50bb901c62a8879480a3065446b404582da3d5404e92f51fba0144069877b0f32074c0d883e31f46066486f40318062103a017c5bb1e09000e001863110020e741c580710006119c2348a67005e0c0c655402f808a000c31885890b2e00bc24e850500df457c25592c0805f0114001831d08ce00bca2b8d6a805f000c18e8467008a00bc022806e805f1c540178db480df01bc6e2407180e2508a037c7171b5d01160228002804f009c68782271a71))) (q (q (ReplayFast.packedGroup 6 0x182c3c186491a6a086c02d8c4300724574672832302a118666dc81711b56000c68586190d1f34d410b8d5c8ccf1c9c32286fc89bf16442cb84de80b31ad42168d3500b2494c67244dfa4a605f429b44dd8006342c1178d5c82e3000c68581711b96087433341718c1a32ec0b88ddf0006342c1c583930b120e642cb8647247a377418982ef09ba364c28484df0e1236e491c86f128ba2ea226ec00d1976000c6858ddd05de0e641c583130e521c9c2c485970c463c5c3058db90a0a13744b441718f721a3c6e594551b72194494d87290e4e018c0b88c430c46112c6c9468f8ca21a3c21a8c428d1f000c11a8d0a8ccf492469a460f9af2000c3078d0a8c3300340ef87290e4e110c21e8dcb1b261924311860a8c2700d402f818d012518360018d0b0c1a35e4307c22b1ab918366ae80031a1608b410b8c4303a634d2303c4c50ab21402301c00d07be093c169917f18b206bc8378d9d004229a48b1405180a22d942fec1bd15cd09be0f3826e8beb003405a93f08b473dac708816f1c391036006862b0ed5035600680d500450fce004923484bb341c2068b3e80a306fc0e88ada808b06fc0e58a7c803f0dac12e400d801a1bd42d18982801b003425c83f2801b007c0068993008a14e42d180510ac2159c4d389a10b9a1bbc26088fd0ede220c8d8860f0a2d168e006866689b3207c404449f8b9a13042d185dd107a45944128741093e145a1f9c00d0d1d007e1f9801f001a073445543f3803e319a10ac5151bbd007e25d83f280373cfc95690c2802b0f748d1400d89b200341dd86190bfa4af400a83dd049e303a00ac01f00a2003426c83bb257a085400a801b01ca24a42fe86070dfe186447681bf11ee1a5c3788f62842b00542fe82150c0e1bfc30c88ed037e23dc48486f10d2e4304146907e8b3b1fcc9c544d9803e0fca006c01f00a200347ac440390ba100c115822f042e4152201c95f0432339a18dd1f527710036006801f0b3907de8d48543267901c636691b2801b17d400f80510bfa181c25984b90b9216a432e831b08061d344ad8071107a20fc8b2887103ee01142ae86df001a0f6c95e836d02b60e14974876e83ef24bc4db93af138900362fa85fd0cba00340fb801f00a220dc482800d0bea07dc32d860d2716240481944038966186430185fd0bea100c00a800d0c0e006c97e809b0d661bfc3458d99018a03940828401833e064c299431b803e014425984b908020c6c0df8070863712e43a6809b033e0c6a200c4b3002a003400d84011b32031449844018bea17f425c865d096613642fe86070dfa17d420184010cb626744b192af06da1b848438e8f0e16399226cc6030bea1a2c2fe86070dfa184c26c89bc906f0ee446788368c2726dc49786771389007e30985e7003d20061ce8924803f184c2f18613111a20042b0801e9003184c1c8c19f10cd007e30985fd0c0e1bf444688950976006c00684af017e177c00f8015100246140ba816b0721223625d888c912b0db4433488d912a23040dd888c912b06e40e38894911f06c47d9477fa3364eba30cc88f00a212bc30c888f00a21d4430984bb0bc6177c3bf918510030e4c1c583f08f3308b410b822f1c8518664c5888f00a2184c2fe84030c0e100447e87990ac2159c2b589a70dfa268430c8993233a1bbc87e89b31b1a363c40085bb2309262e37a888f130712ec02849739fd63fec1108e2a92bf410c10e908a92b717743dc85390089186630c8992925306fc48448cf871a4652447c667111e0ee446743ed87720fb2447c88f1eb1233e35486030bfa4c4c34e488f8d461a9c354888f119e4ffc9e485bf26ad235e805903704463fe2467c5f50c0e1b84006809b03f217f41b686ff119e24a446b898e92531b344ad88d78de243248ac822f2081233e2fe80150426455c842821d207d223e35386a9119e1a342fa8607111e235c37081d112be26cc2e491a90d9a21bc43c915722ca20343a0870d0bb9223e44781d1001a006c06284030802266449481cf015e516477e8f1291d30afc0f38ec4885739d42158e80919f12cc474483b9076233c8ac870b21d5233e383871521e520ee87891610e1e455a306c83b0c1910ae21f8e92829f10ac0a748ab9156071c46749638de2260a492c00304fd053e0a78d629237000c1ce838b04fd23a60df88e8920b258c4e29339137124064ad81e71249183e4d3860f132523a60e78894911f0f0c2038685261a4d5a038c88f120224144748071123525562ee9329107d235e2d385a513a5223e2e385cb12110fbe81f90c7042e42120fdc36907dd014602881fb135d1ce6001888e80a30f8402846798b5e1b448c1440787861a1439c433191ae4854732432b95320c620fdc1fb07760cc44f285f50806007c0068401080e04ec0998199033a01144aa81f913820cac25c84790d5a4882203c1fb13d227944b986790bfa17d400a800d03f2084420389551f0e3e1410b8f8092ab17d430386e10dca250e2df88b78e9a1a149e441fb866227a44f281fa880f100420386c50d9a1b444f888b713c107ee2fa800d03f6250c4aa89730cf217f400f80150422079c1598fe91eea07fc099836d13150cc619893bb13e10cc64f289730b6a27a44aa91a910de459419849e993d227944b98679146227c4366918910ea1f249af93a7128528c64f49334926b) (ReplayFast.packedGroup 6 0x88411d8ff10d3e3fca426c1df03ba336a3b0c5f70c121b840ef81dd05d72384459904d04363962174c2e90bee17fc17584b50cb90bae0ef81dd05d61e6466c42eb877217dc30486e1003a002c09981df03ba2404470885902360baa174c6090bee0ee4370892507721d84175884d03be0774174484d839621623b0c1df03ba25bc46782e983ce23820c0c5ff0bee28ac02a919107721d840c083e905d2231c47b884c924b25040e588c2909b25142fb81df0016007430486e10d9a24940478133109a24a67c28f8704463eaa492c92b0cb6455a484cfef044640a2482c1df03ba22e4803490183be07747ba8f7304463df247bc1e711af077c0ee88d6918f0ee41f482eb011e067c4b0865b097625bc2a8914085d70ee417542e985d2225a45cd03304463fd2174c8a10bee18240ee86e103ce22e481f4181830222841b082e885db404484682611de506060c082e885d7231c0dc88ee85d3026c0ef81dd08061aac8089057042e42320c0c1df03ba100c04d85ff0bee18243558dcd18a6002c00e81dd0266060417588c70396219c4b7418183ba060446382e905da40e2476ce4d0436410a175cf931f5e0bac7bf47618016006407380bd03be077447688f70ec23ba4802904b01d63ce4480821d21692406005847518bd23f6358809a91ef002c00c80e7017a23dc07581df03c2004c0ee80190d5a1a8c15480df1e4e3cb410e8f3691ef077c0ee8ec51db21ab410e8ee691db01548c883b911da002c00c80e7017a03e407988f703be078400980190d5a1a8c15480df1d4e088c75848f781f223dc0ef80f91dba07841548f15051e073c4a948f78d523c62476c00b0032039c05e81df03c2004c47b88ed01f203cc7598edf0552037a47bc4af27dd23b62fb86090dc2002c00c80e7017a3ba485e80a910b9238e0058013003202f4011402583c2078c1dd9089004a0e82467c96f0d9a27b245cc8b90d9a2282460c6890786422220ace61082922ce11682171c8d062e0c08e0e830f061c0c18189031638420c3c1871cc606047094187830e05fc7c748ab915622cc0bb817f1ed922ce4558e1302de387a455c183031205ec70741c18776002c0f081dd0032070484446bd81ce21ac0e688f8830b1af40c2488d9f7e3ef480f486b837a06ec453485d92421b344a24859918e1b34471484d9242046c46148378d3e0aa2404c9750da2278a19fc383067d200636589688a6b1b6c29a431d8a960c723ffc6111cd51e0e001839d100209f435085ea8efb003c00280be8ed7052c1a986f307a245da394c42726211c162d687da8aff122c2bf84e28deb0ad48fe46618c421f3a206c24f238e0a9c8c7840d04f9192e34b88128c3b02340438020827b192c8dd8661027900c630e84db00611ade03491d6850f175c143400d801a4fca35ac00d182d1a3e0068c1c879700341e5467b801a30822f5c00d0bd5199e006939c8c330034459460d801a4722305c00d0cf5166e00693848b2300349084589801a21aa09ec00d027915ce006860a804300340104537a3aa17e4241405980c64a72029c03703f1009e02c80530e0a009a26ec4c1094316b49ad440f8072107209cc40f10dd009e013813900a6128439385910b2e2134a0a44a1a492009e09c8053004d0e7e8cd876e87274bec29742158b22165c679943482a3159c3fc413982a204e20e9c003042a33b462882691a9905f63248c928273014c0018cfb1ad608ac6a4405382a2014c0be8d9b027230cc0e9805d02020e4c0cf8daf0f7210f49668d848727040404c41d39a9204e4619800319f60e741c581d30206318413e8261072612ec0224393833212820e9cd4903a632246cd8139186616442cb83930326067c66b8cef1b5d0e4e09c80991865074e0798c8882fb014c0a8800319f63524924857082733524001822d19f50116022934c80a7183402980e3800608bc1118ce880a701640be8053249204e461f87b901c630aa09cc0592492014c0be87b9089e111c1cf8d971b52162409c40e3873e110c61785890d6d014e071868f00a602640cf84dd28521ee2029c00d0732074c2cb868f022a0184071817d03be0e742cd8591072604040298021011218643be85370f7250a42f385728c331aa4156460d8c1a343c30c8667183d1a3e0c98b7522b9199e0e98ca100c240bc0d88c5081c700340e9806103be0e742cd83930732165c01c92cd01c6014c95a46198f72111c9248d408c1f113c3dc460d843a000c67645898e4e1c94316943e8ae308bc10b8d2289bf23ac15988e689bb16442cb92950a621f0210ac00309ba085467f44dd84c60984632421584ce31220b8c0031a1e33b410d8c1e82a31ac402cc0031a1605c46d584dd1b96183465d80591b2618740a88db9087a21643f691fb042a34d402d86b5249e14343338dde842b183c0b88dab09ba372c0a88db90c1a32ec0018d0b00b2364c30e843d10b21fb48fd85711886136c2cb85890a06494c26f929519ca08545f645718006342c10d92611a6a05f46ef41518006342c0a88c43045a35720a8c4dd1b96183c02c860d02e2000c68585890b2e067c6ae82171a6a192426f923d0a1215c202cc4dd1b96000c68580591e2e19243474059801a05c46d584dd1b96183c31192551bbe18f43068cbb0006342c39487270b22165c6dc852d0a1e186402c89bb0ffe)) (q (ReplayFast.packedGroup 6 0x266a45ec34d058e4a9a459c6852111228e1e1893491430f74012489d83be07747628ed904323b82448c4cf25e51af60ef81e30dd21bc437789791346056c1ef8348817f02fc35e485d8d460aaa05fc0bf03c207741de827d001902fe073800b003202f446080be90b338fc10e8e78846308c44ae484d909a23aa071d0890d56038a426c3bb03be00541ee9089004a1a7c071480986de0302294c4bb05d1137e0e481bd11790ba60de81cd112108c60de88ee8183078c0ee80c08303085c117907681b717dc00585b7098a140c25b942481830c2c0978ca6801b182400683db0bfe1bfc06d80c107ba004c00e818106de058411884df03be077437882e9118a05147e182171f950ba60ef82b303fe230c0a28fca84631bc40ef904f1fa607fc475814511890606304800d07b617fc37f80db03021bc41ac90908303003430483db0bfe1bfc06d81df03ba1bc41ac9059042e405206dc0c1001a0f6c06d892282e3077c0ee900b2816424a06dc3db07ba252415988f3070617fc0ef80130c12078c0ee86ff04620604186831301b60f9c1b78cdb219214a438486ef02e242cc2af898084630f6c30485ff0dfe17dc0ef81dd1fd2402480583e708063fec32e82250e2238a423b900083030f6c30485ff0dfe0f744a482b303be004c00e81dd0302087410c823119b6424c86490bb06de1bbc91e81611302118c23b85328463077c0ee83e71011060630483db0bfe1bfc2fb81df03ba414482783e70806410c32e82310e2238ec23b904681b70e0c0f181dd061a0f9c86340c1801a0f741ed85f70c12077406080db0e561b840c0892312b2252415981e7200d06062fb860901b61cac370800d07b617fc37f80c107ba07740c0891d128e079c378903c830317dc304872b0dc2077c0ff86f12105036e00683dd07b6036c47388ef11e6060447541d386a21f5c3e281d28303077c0ee82b303fe079c7f440db830200341ed80db0376228a06dc00d03020ba41e280db1142225c17ac6f106a60b1c94787d326a1036e304800d07b617fc37f818105d20f74009801901b6032c15d86f11e790ba600683dd0026006406d891d128e22741ed83dd129217fc30481dd0dfe1bc40f38f2b01e640220c0c5d5018200341ee83db078a060448e894712920eb416381e7069e0bcc3e29165260a25220e9c11b05e906060c0800d07ba0f6c1e282e9109a074c30485ff0dfe18142fb8013003200bc3a786e525fe1a74072885912fa260434b80d10dde3d8a42cc2c7251e24dc3b0893c909b17dc304897512b200bc3a786e525fe259c4b687618d2e03448b342e985d206fc4b742e98baa00341ed83c505d24d3c0ee89230ae3079c159900a85d300341ed83c5269e1d344c641d3928a4d144c641818baa00341ed83c5110206044ac86f10e921a5c4b34181801a0f6c25d85d5037e25040e9898682e3261c0e188c882671a3400d8291051e3cca060c6c5001a0e0c0b880c112421b4449d85bf0e9a1cea060c171001a1b1401783dd07b60e0c099874d0e7616fc2e480c1037e23ba060c3ad0da22534060897e8267243c4c38953026625ba0b8c00d07ba0f6c42e8171030219a41ed82e90ae21754a03930683030f6c1ee818102e20ba425781bf119d15c6366895885d31b3447741d3875a03020c0c6090bfe1bfc0b881810cee000436686f112b10606366896482e325d448b898d12ae04ce1d685d5018309243ef400d801600640068133004e05c40e984ab097203020b8c00d071631a2099c1dd026617dc304800d0e4a1b8442e8d051aaa077c10b8d2e826700341c583eb02660dbc1b4800d0c1217fc37f81df03ba05c40c08d35042e342a0c0c1df03c2077435286ab055206046818ce91a120a3c37889488303077c10b8d331a4e1bc4131892282e3077c48f817082670034071c1df03ba024c6a48ced043a343a049c1df03ba038c2b88cfa801b00340058019002607840f183bd0742008c1fa80c4801b17dc30481810ec222cc47e88e307720034370800b03ba006442681330016004c42c82e9120219dc4928093096612ec0e589cc924b11a42398506923f002c009809709720242480c1b9122d00363b088b311c60ee409988fd030218142ff85f70c12067c370891f05d2141c48084690019247e2fb86090dc2002c0ee8019109b213408180bc92031d8400984b32599238e3b081e10026078c1d080230206238a47ec8b311fa0dbc56048fd91661d842fb81df00160784009860903c623f41d0802311c61b8407e82a7123e21746a98d2d051a324247ec5f70c120fa4370885d07dd23de77581b11f0d04ce005801d033204ca1f7c1df03ba0fba459c1df03ba23f4201484d909a09a41339006909b3b4c1318eea8ec3060442687611165238676c8deb04363b123b0c3b90ec2077c0ee885d19b6098c463ce3904423fe2459c3f1109b07840f1884d074207740ef827a909b0fa40ef81dd10131ac420142e985d22022400c1df03ba38ba174c6cd1001060602a919103020ba41f4883783be077420186ab1c650ba61dc81df03ba026c174836d118e24844268cdb03be078410b8799045a0acc7228837128d21364ac85ff03be078430481dd109a0acc4598946918f026c1b6876110ba079c2ff81df03c218240ee86cd131a2134159895711670aa445986ff0de238da459c1df03ba) (q (ReplayFast.packedGroup 6 0x17d205ec00b0321024e005868e8123002c333405b80161862018c00b18810096005860c8043002c305401d8016166a00cc00b0ae5004e0058020801b295c0de8a1680170034071800b09bd00360ef81dd08061ac400e400b80160d9400681df03ba004c20185ff0bee314c39c400d85d2002e0ef81dd0026100c00e802500160034355908880170064012800b03be07740098403003a17fc2fb860903c60c2c1868117025e1b1436f865d0e9a1d2c047899f135623f4476887d0a96268c2b18800804b002c0ef81dd0026100c00e85ff0bee0e0c1c5802500620efc1e089270cba023c41b84ab11dd00c61c1838b004a00664ae800b03be077400984030bfe17dc32e808f06c21ce2005c013001600640e088a68033004c00581c10026002c05f8019077e030200cc0bf1362004c005825901be077c0ee84030c1225746e6891706c2016c809400b801600640068927017a229c15f80a91139004e00e86b103be0774049837519b2004c04782e8802707740ef809306ea33640c98199033e00c41b581e10026400410e9046802700c41b581dd03be024c1ba8cd9033e0664009800b012a036c0c981e10bfe182404886ff026902462ff860903ba08747dc83230dfe02420f0c013001607740ef8cd9012a17fc304904921523f3c06d83232765036e4bd85510a8a15344c3898101b625fa049c0e300620dac049413583be077466c904f2092067c3869046812725e42ff81df0c121bfc3788091012642e410e904e812702440ef8217045e41e2048c1df03ba402481a82231fed00c60ee81df01c6024400e837501be0acc4a5813526ba024c4ae81e70bee18241b883df23221cd44828917006226c209ac0e3003a1a941b883df1a85038e00e800d0776038c09a40918bee182404886e1120217fc0ef81dd1362078432e891705d6023c43541e1920202444d885f70c121b8448b81df03ba05c6803904d043a42da09ac01d07ce0092048c901121d00c600e874b082900760f08289001a007405f88a7065e17fc2fb88c90cba023c26f401d865e078414480bf0016004c00e809105f605c40cc8030803b17fc2fb88c90cba0cbc0f08289001a002c00e808f06ea05c4018837703d604d21bac2bd01bd0cbe0ef81dd19b6077c1978217066708b4725432f83be077446342ff844238e217dc00d114e0af444b41e183c200341dd908904b21de40ef800b0026077406f88c902e2336c0188199012203f4343869f003507860ef81dd03c20bec17f821f04563fe217fc1df03ba405c10b905a85f70d2c0f085ff0bee037c46482bd0566195c32e89b112960ed447c84df0d7a1dbc440888310e21d8c99093af0e3a267c4ca86c516ba245a0f0c5ff0bee077c0f081dd00620fbc0b8863f06ee0dd417f8d5b1aba232466d832f05f6197423b8463066614ca1f7c0310bfe17dc0ef860903ba05c431f8377060a232466d83ef0dfa197486484770e1242ca31fc03103be07740cc8cda80b7077c8268219211d00c67c481df03ba336c0b888c920a2402c2ff85f70026007432e925d087611dc231909f2166429c018805b0c7e1fb48fd91b7085a493c7ea850d2192064c933491d8b4e15442e38954922f1b344ae490f8512003420a8289001a02fc25d88a692030ba41f084bb082921ae43588f891fb0f341ec88f88ef307840ee8779001923ce52a88f320ea086c74548f3846a087472242f783ce0bda477c9b10cee2652476c5a90b5e2772475c5a7267a4ce2458c365116113fe27f886f22ca4e6a461d31b145114c626285590a611ce60ef81dd12e6230c476462f80c200dc317873891cf191c03691c291c70b649e748cb800a475a332c0a109261992432c5a70d9a21948d448c586da1c02460c1ad0b3641ba459c117036510361ef824f054e081c39283c3081a166c0d690e2881b0f0c39283df049e41bc8f5840c9143344441f4397879e0e5a29ac55d0a6919e609086788c23111430842878ab20a1a310c3bb2555181e2db860681db0f0407642ef8c423d6a016c2ef005906de2ea81b68c0b0e3c302484d80063ec2029c62500a50b861d982e090130f7c99b4783879e2dc21cbc2b918890a16314828485ab0e5c16a45938c3e164a17cc00305f11b0e1a58ce08d3b073c8bd467b87a2322a302c39d0cf514a61ed86e685b70b6c361439f8992140a118c2d902a63d1206fc8cb0512037c46581df03c20e7c1c183bb077e181411882a90d1a105429489b111f216d4995916a873f422433486870c0a105426f8529136223e461486bd073d1a1e005801d0d0e4c4c1ee878311411a1e34388c5037223aa343c957257a20244a489471ba62132302c94b03a214a44a940df91961a1c06f841485130f0c45940df919612ec46082890c0a17fc0ef80130032037c34e813291831a1c46083c3077e08c43a985291362266c46bc139231123063439089116619a43a98529136230a4437916511811a1e1dd90890cd2015434386ab03be07840f181dd01260e841f384028d0f07740f083bb211209f43438da707e20f6c46b88f3037e12ec4c348d783be07740ff88c91ff21a7c116813301fa392a099c1331eca0a3484048cf8e4a49c2465c00d124e06f447344df89be232a464c1df11ae2324828821d2175232610b822f20f5230e0ef81dd12e6085c1168e3c804b009400648c198e2) (ReplayFast.packedGroup 6 0x6ec26f44e189c21b7c34383dd08ed1a1e26c83fd03760aec57c459d8b92167226cc3fd09b206ec5a944d989c21b7c26c83dd0ea2478c25786868ccf1df490944d989c212bc270851b0dbe1d441fe866707764b7c38081bb09b24322333c3fd0376199a370c6e31e3d1b7e1fe81cd07fa06ec59346bd8816122a347c7e322ca31c45fd44e187fa13840dd8b508d0f0ff4061867d1dd9145e28b8af9019e2d1233ec0ab01522de2333caf9167a4f44572463f8e4e47aa08ac115002507860f091c4823f078408f463d83c21d6a30ec1e11061180e0f0884a8bdb07842f645f783c220622cdc1e10ea916060f0875e8af307843ab451b8a360ff40dd8a8e8a9f19a402a861f077618841279223002a19f43248bcd00321c9c11c451b838e0ff228bc0cb019a2e6a251c6930e8218f425144fb858e4e1a271c5c7158d13860e783fc89bf0afc57244d98de22c62253c2bb057e2d7a1fec3fd14ba06f450e43fd87fa129c3a793c7013628741ed83dd0baa06e45288a39140a0dbc1718a44894f29e42da83b7094e136452283b90f1a46541b78a51071a28749c0888110e24c7c396935314e1136650e83fd1ba6225452844a7940a06e450e44558fc219fa1fec3fd14ed0ffe990919b27150ff60df8a1c87f71b1494143f98c5a106a0f1c64708aa10c20f0c1e1039607440df85a907fe0ff447d88bf0b922fcc3ee888110f24e2c47a81e312320edc8c49175264223c4362890b07724fea0f1c1e1037e072c45f81d111f60ffc1fe8bf311024e2c20688f483c3078c0f089ad037a24420f0c1e309c2078c0f0898907fa0ffc26c891083c3078c27188df03c20fec43783f913be15741b68085025e25c48c489ef081b0ef43a692de83c3129c27d81e313ce138c46f81e1081a14e42a2813f137e023c0d4836d09bd13ee0f184e089cf0da46a744e383c606e448844a783c6129c45a44e18b6a27bc2d983f5139d137e2bc8988894f078c0dd891087f3078c25388df023a16bc1fc83ff07f6206c2a784e287f7078c1ff83fd07f5129e2d784a703c60ffc1fe83db1222262426cc5d50de21f7464d44a783c6129c8ca8970894f16bc0f186d1024224441fc83ff09b2139a04fc09f034631b4019801287f7205c2e889d68717171c3ca4329a75e0ad48b6428983fe0ca20f1c60305120e2c27088fb07f6180c25a89910a8a078a1c5c28907160fec27d854503c2129c0f18902894f12d414484df07ea129a27dc4b50512137c1c589b507ea270a26fc5cd07fe0ff42da84fa894f0a2425a83fb138624642a281e303c10a26144838b095e272a1c5c5b309c20e2c26f84a7051216cc1ff83fb07fa24342ea87db13aa204425284a301920344346922312a1129e25a84a689f707843ed8545110228a447f44df851212d449f84df125913861448603096a26444d284df8a8a0782206c3ff07fa1734414840c871702bc2d984b50716129e0f084158a8a1ee21c5c5b305120fe41ff83fd121a17541c541e187fe0fec1fe85cd03c10a2614485610a72105426f84a7023a138226fc2890ac2156426f4415851215842ac841509bf23640dc890a882b10542d982890a720fe41ff84e31036129c26f84fb1231138627d88e4894f129c20a44df882a16cc26cc3ff09b1105620a82890ac2137c44581b91125137e14485610ab214e41fc83ff07fa12c44e488d50b5e0474271881b0c3a271a26cc3fd0bed114624584d909c5105614485610ab214e426f8517082a272446a84511006207427044158a2e0a242b085590a72105446c84511006201c1fc83fd015616cc2454415851214e42d584151042138628d84e0882b0fe41fe880b0829145e1448561096a071c46844a78b56129c144853907f20ffc1fe87fd005e19a4362859a89bf0a242ac85170ac2137a28bc2890a7213ec14485610a2e0fd425344e18b5e129c14485610a720fe41ff84e309c20474362802f11c9129e30188fb0512158430181b911990c8e19181b285130a242eb84af0c7e06ec48180ab07f20ffc1fe84a707150a263018289097622a2144c5d7095e18fc1fc83ff07f60ff425d88ad115e18242e888bb05121604408880b0946122424586970cd219dc053889f235e226231fc5a10bd2180c31f874f0b66265a31fc5b50b66274230ec5d1102d14c62eb85308c33009c2cf460d8862475c2f78005083d182e20f8606894f175425346098b761822301c4bb0c0518263a585e88c0706f40e6889288a30fe41fd807b08a117fe2f884828bef175440b45f5883618a431687368b37122426c84e08af30ffc1fe85cd262a0c822bbc007083d15ce465841c86ef1f6c1bb451b8b6a0fe41ff86cb09c1145e0e388e489f716d41fc83ff263e1b2c90144df838e2362253c5d1120d11de3a891e2882b02ac245440d87fe0fec377851a87df16ac1c5d07d09150dde440936a86eb1f744438a28865f0d2c0d54323822e068a0f1c32303c507863ed81e0864746c44418a2883c3209c0f0430d89f6242217dc6dd0dae016a174c2e92222110489642e9889a111c87f428987fa0ffc3ed41e38af215dc0f0c6ef0a2d077e2d3932b2715077612482b7094d070672e822520a1064612980a4827b04f408d8121157504f6554811d176504d608192188017002c20640e38016230206fc00b0c39036e005813c8183002c30140bf8016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e0444287b711061f5437883d903fe0a2440c81b506fe1a6c150455b90a62b0c2d88783155a4e04440887123522aac44287b711061f543c388870de20f642ea83bb052e2a941ee824f25420be40538ac9076e4c7c6149175036611ec56686690d8a045c3ee827f11b212fc2c58d570a0a14242ad8700852f0d640ff8289103206d414b45eb87762a441ed878d07d62aac1d886cd2352230c4378879159e45943b3916b0d1a2b2434b8aa5049e18ac05380b70bd61a040d947839586214c54e83b50cee246455586cd0f06215443a88770f921ec41b081e7114a02bc13947838d9a215443a87c9076a1e0c1bf8361273d1e0e33b85b1015e33f2048c85315a61d34373809b071e101c5698a9d10a6366455282b310a61b9c1ed8aad0de22a442ea83c51b322a943c180910e911e0e4298d9924511a6e34b8ac8851717446389225051518fe65281b285171bc41a98911058e0a2a048c8850f6e220c3ea878280ab015412783dd077618ac31f86671af6202434d809092470dfc15049218b6e141248fd32714e9246e1238906921f243c2184021804246ea1bbc4c106ed24663c68aad122f1dfc9c04911875e1f7a487c6b70c99208612783df10411ffe73b85410ffd193632692490555243605580af13e907ee1dc81fa9217293c0548b688e7f094c009429f84fe0a7c39f490984a6241a47fc72522fe03042c58c848b97171c2e548fb83be23ea406c3b507fd0bde1b183ad05ed1a0608b815c89cf007441341dfa7d220340df81cb03be1fb44f98a7d091236645494489815a2a2a0efc80d1b3220340e581bf1526077c18eca7d275e21dc40586770d0202bc33f41df8b9216941dd8a8b076e0c7454689090a72139c541938b03be22045408787100e21c417c848922ea029c20486c5280206ca273d35f076e4a841dd83dd0b4a139c47f862b15020074053918902ba21e408b93bc921317242ce91b315061b342738a80920f0f7c5244905815e282a481c59d1639240606b80d9002523fe10380d90e6b1aa4155462b849e4784837862b00061cd247ed2f7235123ee0e588fa8f8711ec36687c285330f3c0ff8298901b072c40688fb837e2a22406c80d11f3072c0df8a7e901b072c0e1880d0e9a026c373838f080e176c02282490dce0f6c2e481bf15060ecc3ef8a8113b22a343ab8a8a880f1d341de84070d0a0a0c6dd827e91eb0acc864480d839623d42ed81f3037e2a0c9c58887101a17242d285dd097207c247ac1c30f1a16940df8a81152646a4437916518e22a2a478c5a511df171c24048ed839e2882472c3d726891b761c786e68d03072c54545538d022e620f8c5510aa62a1a098c6dd026207c2471c3d714fd237e2a985510a962aea16ec00505b9192e1eb864a8eab0f4c3aa454f8d56153a413c3c3104d232607388c885f34a8412783dd20de0eec17c449f8a76127a46cc91b16ad03061df80c082eb039c0ba48d587861a1439f48d1a2ca31c459148c7851a416a37ac4c30c39156e2ad91de86530e9c37a41c383a2070a12bc3ab0651070e12b81c316462bbc59085c70aa61694240c3d70d2e1fcc3a34257955e2a7c558875f150908de240825680ab0154463906e843f214489e41c18382424c82d82211cd107060e08237043d233e11a900a8ee3477c3b8827e919b08ec110907a919708ec11690368267083c9bd86490d65006e099801a8997132c299477b8b2209f231fc3db0c7d1a86911877b065a1a8216ec00905b91a861ee824f07760e84350891a9193015463588c78cd245ba460c6d1169d0be617c827c90af131442b461f8c3e37fa45fc5f32341132e26586fe917700e401a8502916b017c0319354915f157428142db89960b6a456d24925f60d121c9c39310d505760ae88e285b71be416d4161a46e1df40b0430d861a4004823821d215122a606588a8807b00f41414161a45a0582211c039084516667b0852c8b1f163c9aa45978b32165a454c0cd173d229e2d385a51589227e06580cf15151b066f982231bd1087e10f8e4a8c570a0c315827c8b2f165c36083a0891311ec2d280c7233e1222398d3c50e6114d62df8534913b2f245e3840b178922660978d4a912f191493a4285883618b4142406d898a14b403692469127171c23d84a4911700e402181a290ff1ac464f404185060a04020859082bf057c0ae80128b97172c59c487d97ca2ec43658bac85bb0b742fd821290d716146ea484b8a96286a272c6cb09c920de53392730a0110ae8698e6908824372174c2e9085520c692492d72345005e00b84cd25e520a69c58bd4803f056c00f415582b20552413c685231d208616c88ce8c03120c30085f90dfd206e2a58b248fdb06fc3f647838de21e0a40cc359270d1fb60e785db285e07cc1dd87ed100228823f6d2bd14224e2c4408871263e1fb48ba8a1b06de200e8ca86c52691200637386850e9a101c1c7827f01360c0c6df40918122246a3f6ca0f03be28423f0c1df162d05560aa80128f171b443bcd38b0de20d4c98c475f87aa1d6e068864a8eaf0c6c63844a18af6128214dc1ff05351d56378922727151d062a885dc85371a5c14d8c7086670ccc7fc473989b21d3436f47378baa0b8a39ac2390c7e016c1544727857e2e12343c54d0da21c8a270c87f04120f2a26fc7af074a0f24124878b251d136626c83fd09c2) (ReplayFast.packedGroup 6 0x1e14430829702320b2c37486eb0dda1bbc30e8be70986056c2ae87db1d7e14cc40881b5084a1292165cec707b21dbc76a888106721d7476182e704461c72164c3d90baa459440b87d726d61dbc16582c909861bb430e410f97be11ec0f38669021e09ac402848c84d7276c1ec85d522ca205c9b5916b097e2f9c346855d047e03140128c6e847f035c56e410f9dae1aac767865b04762f740478de681fb2f7c0e98b2917c211ec268810f03a60b9407e410f8eea48c497192f925d6141c7738569065103f60f38bdf07be0eb4802900b1ff63b1433a866f13b6043c3d287ad0f8a09ac3b9824701fa07f492d823f0e0e402207ec2a7055203f43528cd8821f0f642ea89a922ca205c9b5876f17ce1bac376815b0c3a3ee408784c285cb079c3348b3304de402c3d687330d56459480390030e0e1dba14ec16d053909c6138835d165212cc1ae8bdf0ebe2f82138c3d704e22ca425982e485b30e1419f412785b2049c9bb42e597be0acc0578249075a0e043c287ad052e09ac172928f0f6a0d221c0c2490f660d2608f8be08653196c5ee427186521f8c8b28c71037a2d1a099c1d307021d341de809b07ea1b9c98992bd06960f141a48bab16162eec5c486f103fe0acc101866927fe04cc8be904e84070acc12480af076609c410187ac8c7f41449e690c886930d245cb8b8f174202bc2c5c2c70b150d261a482c711ca1bc43e9938686932f3c1a48bd68c07074c0b684b305390e061c08baf0bfb06f4585438183a612cc1c043978a9a2f721c0c16d053a2f8c5ef83498da24c0c090834886a31e148b28c7117c10a76014825c83a7011414e885307ea0ef43a683510b7e1cec362839701220eb416383d326260f2412481d286a30fd41de874d072e0f4c04883ad06a20b1c98986f1079209243eb83810f8a17ac5a6429d90a60fd4048829d09bd096e1d687c704b61d7214ec52910a50a5e06d85b30365080e3d987d1052d047e1eb829c80af015c101811e87030b1c1c0867a8bdb48c4963810489bf06e458d4397872e2aaa1e4c1b915f50e5e0dc8b0a86af06e459f434d82421b449b78678869346b49d342e18ba21a5c8b287b3248a1f5a167d26f06910b361d48afb079a2d1c15c8365109231c215ac5cf0e7a487a14fc08f189d0a4e3e3875d048e0a7a145c4b916690a2698181210f1100a601485fc83c31abc6b64029805206f41e683a716361bc41f087e322ca076e92b93968053024401483a903b601441e68365015e16cc39281bd16160f041b582bd07c20d3469b891a83b701441ae80af0b660ea41e681bd057a079c1f093590fca2d443c387af0f8e4c0c0d98773169a045c36285bf23dd00a601481bd15f500a602881e105160b841ab83c90a1a0ad4057824907521bc419487e30fca1f4414980290f5e076c16782cd0d2a1a4451f86750c061e041cb923f05110f2615a83a926b21a3c19442e197560f040578249056a0ea42d983c909be0d2c5e98c7111021e1c3d782e10eb9137e19487e322ca31c45e9434d8fc61f943eb87870f5e0b86162863e851707841708b6b069a0b1c1d283c905261f8c8fe828b16fd0b860f083a506ba0ca43f1916518e248320f0c09103c217f40de80af04920ad41d485b307922c2c1e082d306d60f843f287870f5e18fa0f0c5fd0b660f2415a8249015e0b840f087e50651078615a83a90f0e137c0d9411f823e17b40f082cb05e517ae1d791c08b170ebc98086d11b8d146e980936d0cf11396041801284fb09f48d69300853f0f0c14f43038ada069213ec12104f90496092812b002509f636888bc81b702bc5b74091812217ac214866b09ca162c33880db0ea24bfc32c86cb04fa4c4c9af83b90a3509f6272858b0ce2036c3a892ff0cb21b2c07086930d360eec23b8f6710ce3cfc1c786e3060603ec13e8c8d1c19162e6cc93410d25139606d875125fe2804272867113e61964365931f10de4594638938113ee27e49af878d0a37030c48686e089cb28046cc93410ffa038496e89f70186243435186971d6912261a9929e81b719ac28d87510b16036c23b935f07b603843bf40db8b16036c28d87510d264c4c1dc84e507b2122453e458b8a361d444f98a010b1611dc9af83db13ee1d844fc458b93e60f6406d851b0c5627d206dc7510b1616dc3388d99077a4d0407080c3121a1a4c1fe8a0125ba27dc37786971d6e036c75a477f8d361c043778f688d37227c55080cd14fd162e335858b0a36219c1a5869a8d7b38040798e4e8d37196429f86590dde4dd2320c3d911c5162e3388d992682162c32c86930c820ff2349c1bb14fe2a2c0ee8a7c8c8327cc50089f707b211ec34b86408d03173437789fd272519c650481bb152519ae4ff81bb1511196654681bb140519062d586ef262d162e2e685d1158d1396713858a89831304272462b8efe4daa2f5c42916ed162e2d893af23522a522adc2e90f7110a625d8090827304e49d7431f8cee0c7c9d743e1857a0d941f2431f948621da17cc5ab08f61af2161c5ab06ed024604881f282170c7c0db40919522214c04887830baa096456185b101ce0f8446e85eb155a1bc49c08881110a221c3c3887123522aac2ad858b154a0b0c17c87bb0f7a029c56483b7263e30a48ba81b308f619c433586c70fba180c08587d90cb21a4c10184290c81162e55683591522)) (q (ReplayFast.packedGroup 6 0xee41a884c306de0f241ba80fd16821e341f58b13071a4e2c440887122ea4c7c362934316750dd61b783b901fa1e341f584ad071a0e3c3dc933b06ea16a426a84d686eb1574097837489ab13545708b15101a2d0a26bcb4909ab154447743c98792073c50b43c987ea23b41b783c9098a16f42ae812f113245cc0d288bb02b202521e4c1cf1432212c1e444d381121392261c8fb096639021e4c5c90b4e12021d2c86f10ee1f5c3d882c5188e09ca168c1d105a20e9218dc5a508f631c4240888110e21c14269917485a306fc0e883c916420d441688b2b0636130c2a884b9163d130e4788b2286371fb49c88a1285a323ec29a831a821b17dc08682d0894b09241598b2e805331c44408885110e1edc3cb8028879306fc1e4448d825e157463c442981a2032c53743c986a20f24203c1d1164d0f260e883c887f7152c57143c98792176c595885307f61314097855d11324a0c3dc86c50aa217248d943fb87922cac592931f11a221ba1e4c1d10d0635b418dcb250b920f5c1e4831b0e8d0f2634b8b22878f072c54743a5837e2c9a1c0c1cb15690d461a481bf15d50d2647c834906a206fc1b783b9257a2bb48ca838d076e0ffc9c58af706ef2204097887127320c3a1bacbef22e50d762b188d2869323e41a881bf06920d749578aec86bb16a42ce435785a6056c08f4351837e0744577434995fa150c2a58af90a6a2bda19fc5fb1bad0cbe2e285a90a861fcc64c4329815602a45b142f983fe18fa17ac5c70e810b862e385dc859b171427142cb8dee0c84415863a818b041425980c4859316d41d680af052e4ebc43788790fae1d9c58842c38d9a1c7c4308863104a21c428c42af87aa4d9a14ec6c1044208ec76d42978cee02bc69493ae8527157404241158112066408a428b96664b8c359427da6721b4c09082ae84e3054c8f2426b9cfa3a3421f8e7284bf0024002816a84b712540d142038086107a0f5ce85227608a483641e195ce079c5854133816e2db2085c64901fe0aaa00fc4b3003e0f0c400801f02164eb4099882711fe029c0f08bdf17c62f2c5948be10de212e45ee82f919f220120f0c01f0266209c053810b275a23fc0de8b4716362cfc5a685d10de24e5c440880705f20a2a0edc1b3022e06940d0808f0ad9074e0d483050345042e00f86850266228c0f2800b2302042c2df81db175e2f2c59486f1075e0f4c16381d30edd076e00f88d50d8a06f458d8b47161617441d286f1249646949cb410b803e04cc0058827014e042c0de8b0b163609f45a6400b8016036427380e3104104ce09983d9037a2e445ef875b17c1074e149888082670b34594410f8e9a026c36e840682172f2c5f191810b162eba04fc8690d0d007e259801e80530f64124869701a21d7408582a0803f007c014816d008900a600f8b7b013e10a407e802916dd03f63a69394803f027c00f874d272a02444ec80fd03722d3207ec3b3003e027c3a6939501220fb42d7811d09be0d5c0dc933507a602bc1e481b3056609243c282e1168d007ea1680fd0266007c59483b31796027c0f58be308522f7c06d85ab0de217541e887451102220c3c391b10ec6043c0d9413381fa007c5e58b2910a61bc41e885d50e8a220c3b191b111021e1c5ef809f01b60ecc2d981b3021e07845f1410f822e2f7c2d980db100e173c5f38be108f60be43ed8bdd09aa135c0478563065e1c7a00fc0fd165250b45ef83b3013e0f0421480ed17c6043c5c88be108f60dac2d983d90baa0b4c1bb8be7003e056c374811f0ede045c4408787052d043e214809f01da2f8c1d983c106d60f642ea82d317be043c5f3815b023e045c1a88296823f2fbc0d0410f97be304c16140fd853a214a04fc1d3013e2d9c07e874d077a026c3739313257a2b9c1a583c516c22dac0ff85d5058e1bc419287d5110633da07ec09f03a605b42598b6f00522dea04fc1d3026616fc04f80fd0e9a0ef41fa86e726264f2495e8b0b17760f145c4866917561bc410140fd813e12cc5d781d302da00a45dd409f826616fc0e9809f0e9a0ef404d83f50dce4c4c9e492bd0e760d2c1e286c501fa0b1c1d686f105ea2bec5cb85b3015e079c92587c50f9a1f443b3876b064e06cc5d1813f022e15740d18857011e022443640fd8e9a16fc9e48669075a2c6c5c7824903ce0acc13687ad0f66047c5e9409f8966027c07e8b2903a604cc8c0810f17be02bc5e583d1075a175437884b917c211ec0ed855d199616cc3c38807052e122c08b840910ad076e5ee8be117961c045f3890f0296109c39490db032e3f6a087c0fd013e2ca45c88bcb07a2175437888e51102325a07ec1d30266027c14e91810d060f1c1d680fd037a2c6c16386f1168e17443ef874504be220400087c704b61c0445281170aba13141fd40fd878e0f943f19165037a2c6c37881da813f12cc3018b290baa09c45c881330b7e074c5ef85b3015e0d845f0847b01fa027c3ba92f925d614243f884bf06ea2f9a04fcb2906c22f7c5f0847b015e16cc1ef83ad0b7e043c16489db04d61e144028861052e045c16586e90dde2f9c0ad855d02ba068c04f8533011e0b9632691d48597045c1ec85d5075a16fc3b788810fb612fc16586c505ce14243ae840904be123a165c71d0cb612e45ee42c988f6079c05785b30baa26a41d684d11da219d4337825f0592) (ReplayFast.packedGroup 6 0x24c1de83f5257a052c0df8b3d08562cea0a5cba7160a2edc0a58bb888571b44090867910461da49d3434d875a079c1a644078ef22c6208fc121023d0e2e1b081e7057e1dca04fc6d106c2196c04f93a686af0eb40f393be8647024c56b8ae9123a2b8217ac5a50816152417a883f0bba15f42bd845085eb201c40e857e85c34c84586425f87064742105c6d32672480427441278aba4632063ca33018e03240e885a901260e040df81271a0e176c02880af04be0b842e4864b07c22bbc10580d701b216fc01288db08f60bd441e883f101e205c4038893097e122c2138409115e0d5a170c38b0f0e20fc40d82e0824f12cc51940ed82a6049a063ca33037e031c2ed805101260e041d684b31a0e07442e48aef015e09244888b0f04be16942408c710a724de42a8888102b61ee43c3808f0645031e25985db00a2024c1c083ad03a203b40df84b90f72341c2d285c9164602bc23d83e1041616fc2a882f5025620f441f83df102e1e1c40384bf0366031c08b84090a121b6436a805b05560ab4104860487c319dc22a93ae8783154424042d7965a172c5a080718aa201c2165c1e7204103b60df84b301260e042ed805101da341c2d482d705950e2e98082ca870307440df8b0086eb04ec0d684fc86af06fc203434989924a0a190c24905910c6e1a982c70ea90b5e2e4808181024c0a0efc5c911d5047e29d84dc812716a408f81df012627ea0efc4b3012623ec0e582cd023e07441c08aaf15622a5c2a180af08f61bbc2ee838b093e20fc55c8ab3100e4cc46b64093837e047c16f809303be0b5c1a488ef04bd0b5e286937885970744592425f83a22c8a049c2cb0966024a0f8c1b11e25024e0df82cb023e17242ed805101260d2c1b584b90f72154432d85dd1082211c3b187e90e4207c43788b0e83e30f340f8412b8b3a2c3a049c11f037e0b2c2ed8051012604ac9bc85c905ae12e4013825f06360f04105431b89be13940d542d7837e047c09584070b924de404982cb0bb6014438084b90f72177419082d727f20c6c872914d2166442437983e311390c6e9bc93a90cb61ac486f412b812606fc2ed811f00a204ac1ab848d0ea603b487283651656172412f412b812606fc165811f0bb612e43dc8551025614d43a993a921c904ae0df82cb012612e43dc8551023e341c9fc812b21ca42cc88483e308162c92095c1bf0596024c25c87b90aa2053408f812b07820dd421540ed83a2206a049c11f037e0b2c2ed80510a72024c2e4831b097215b412f80ed04150c6e04985c90a72176c08f8051059606fc25c856d0bba0c8416bc6db1ada32049f684e2812714e42ed811f00a206fc049835705ad024e08f855d0a7206fc2ed80510636045c049812b8bb604ac0284375822e047c2ed80510ea6024e04985c9014e177441f8787076606ca18dc2cb029a0c6c04180890026035c1ba838d070634c218dc55d0ac64fe408f87b9037e0f8216bc5c904be082e0e88b2a825707445958b250b920b5a049c14d0782047c16581bf063610ac09584330106023c0c680932752082c06b873521c910ce0d4810501ae0552215c2cb023e06fc0d5808301124ea45f7801321ca0e34354823e8637158c3dc93f90856066c18d8104885705341f0808301122fbc009838d01ae0dd21f0c1a108664ea421586b106610c6e06c80d702490b2e08f8a3283e30e9c1f0411f87720b7c08f82d11b320b2c907834b0f1a06fc79a85c90de24c1c441876303e20c6c2a187210cb61ee425681cb08fd07c60df811f0f1a3cd447d81f10b390b2e720811f87720dbc16592bd232a0e3443d811f069214640df84d511b50b2e0df85190e560dbc1dc82df0bb60b2c1a481df0a823264440887122ea4c7c36293fb09cd150616f81df0a1a0d2429183b50e02073c50883ff0de6244c273812f00d5148e0e78a0a8a330dbc1dc81bf05be21ec0ef80fd232a4af4377838d023e2d3c24f8b4889cf073c50d42d7876a22842ee425f8f2a341a0fdc3dd06d20b5c0fd411f85be077c286812f023e097c69842cb86de0b5c04d414b82960b2a1abc3c10e4a0dac26f8356864320f441f916510e2139c9d78b1306422cf2273cb1d06422d4a272c2d306d6137c5f744c3815602a456f42d79a9e1d4a105c50b0426082c299835d19d649d42c182d71831084e28584c30425137e169815709be0492271c535025e35b436d81a10622097c5b944df835e242226bc65b0e35132e055890a878f23ec2a183c688ff11fc65a8a8283e312ac0f8447f95122a4c9d78a7c816b094c06b847f016a0292261c6530a65121673b87ff0a82184429143c98792232c66743c9a176233c72e43a5998e233496590ba86ef143438086ef0bb615bc565914c86eb1cfc690435d899614ba197c79f04090b460ef832f06a1077e16883b903be1e3418d836f01fa46541c681bf16a62c641db83ff27160ddc5a5431b837e0f1a0efc2d106ea06fc24281df06de16941dc8351074a03f41f5838d0b920c6c097835d061e1ee436284d70aa246ca18dc48503be03f49ca92af06de17241e485a506362d0c24085390aa21ee40478c8710fd0c6e1db831b07fe2c521e4cb4f0eae2d221d2c48503be0dbc2d283b906a21fb41e488ed07ae073c1db8a0b2746092405788790ece22cc9d783b50cee0e921e4c48501fa077a1bac1bf05a2))) (q (q (ReplayFast.packedGroup 6 0x2eba260c00b178512b60058ad2894b002c51644a380162daa250c00b170d127e0058ae6891f002c5bf448d80162e0a245c00b17f912060058bd288ff002c5034455801629ea228c00b172d10ce0058ba28857002c5ce442980162e42203c00b168d0ffe0058bbc87f7002c5aa43e180162fd21e7c00b17d50f1e0058b94878712d4a1743c18976214a1cbc77d205d0e065958377037629821bbc00b09762fa2132c38304c90d46005930a869f002c57d8b1b161612245aa42ed85da098c1338ec6869b16d405793af0cee11ec43b887910161d9c247931d03650c8e19184bb069a002c1a781bd16a10d3e00583cd1e6206f45aa434d801617f2191c00b0976007a0e2c87d0ff2071418ec31d160e1b2c586431d8d9a230210fc31d043e2144873871122a90c76362883310a244fc38b90e88637002c5b78d4717d10c66005839717c50bd60058b6f17c62f742a6814a85c7125c96742e180162dbc0f38bae83c3002c0f042dd80160d941b08bae85af4d9418c42cd8d5600f2164c00b267d03361a991f88197002c06680cb173902060058bd880e32f84005c0711c82002c3f6808085131d34049c0fd012507ee9d5874483ef28840fb8afc83b722a40ed41f7819e032c5a44093a3c60e3c04941db885228f20e8c1e71415072e1a784fa83870de491e4117875a079c08b41bf870a4faa095ceff023f06c47ce4117858e0d3c144410f9f723edc1118fc0813f33d48eb8069020901c625981bf0016072c47d809f151e043c08b8a8d00e2047c54986e70e9a0f6c1bb409f813e043c08bc00b039636645498a89063a002c0e58d99152623ec54781170bb64a841a583c7271a1b342ce8a8103f62a0a087c00b27d1027e04f810f0016072c03885a9151229f453f864104920b2454986e7078e0f6c2ce8f34821f027c4a1800b039601c42d488fb03960b34087812b158e235c568412b8a860f5c47d81cb059a177441e916509024acc3a2410f91f6072c55381f71545027e00581c280e3027c540400b89721ee404080270b5207440df81db001612cc03893f510f62bfc16b8b0480e30e042a880c10255002e040800b037e16a408781bf03a22cac2e4807083b7076c25981bf0aa20d4404082dd27ea0b8459c82d716290b862e485a90901076e00581bf010216a416e810fa7ea076c2e485a90aa2177441e883f22ca21c48c48828801702040df81d10b52043c6cc800b0aa204aa087c081021e0b762e481bf03a216a459183c115dd0b5e2d282d681830dac06042d78aa21672105c5ad04150b461b584de853f039c2654297876a0a5a0f6c3cf0949077e0f682dc839f1a7c2a7411991be2afa08bc8a70121031e1a88b88813f0b7c16840938786499200bc1ad002d0206040809f0972024c3dc8081037e0c8a04fc1bf0a45024e0df80810a46236c04080c715c2171c2d485510902366456a4081837e027c08b8081095623b49ed81cf14320f8450b4081822e031c04083f527b6030c3a682e10b7e0ef404993b503bd027e08b81190aa2024c08b809f053e16a447686cd031e46a214fc117018e024c1de874d07ea4adc06193db03bf079c76b4119839e285208bc4b90f7215440498081022e16a426884b303be17242a883b305ae17740578795107a20fc4208915169245944078787100e1d8c32d836108f606cc33f87230e42128c40b81190cde19d436486ef0de9077e2e48b0d0f2a2c120edc551123a240a0c7c65b06c24bda08bc0c70102024c1de874d0b7e366495e809b0e76063c36281170aa2236a08bc3ff069902060408117037e2b8a08bc1bf0102024c56b86d107f6048408b829f15d1045e0498ad7018e0ef495e877915b102060408117037e139a08bc1bf022e020404981cf1442283c42581de822f06fc0e7808103b6045c06383f501861d34718884b1e1e146c2b183fc822f024c08b42e18126027a14fc4a111d509f61b681a883b7073c0ed8081012609f40df8a0f1442247450c41db83b61ee213ec1bf1429076e04081cf018e0fd404981db037e38c450b812105e9076e0df8a0e8297052c9d88267282d052e81586312155045e0df809f839e283a040c1bf0296027c04080c703b61544598808f075a14e413e829f03460d2c1b68117162e0b1c9c581e7245509f609f815b06362c5a0edc54b0101052e0df8cd30101027e04080930a9610ca040c2e3018e052c1ed808102b60db414f92bd07460e141a186e9037e024c0ed87b9013e0d84432409f813e2d3a0edcb0d160e2c0c17086cb10ea1d8c26b414b85c606fc049814b0766076c0f3887304fa1f82171c0c701260ef46cc874d257a4adc1a681bf0b920b8c36883ff8ef215c4576434d86a206fc57f86f103fe0acc31f409f8242027a0edcb4f0f162c720a5cb0d160e203457f408183b6052c049834d037e02042e28b4b0f1e2d4a040c5a50f2a02045a7434d837e2c242e287951619076e06383bd1b321d3495e809b0696024c0ed81bf0b920b8c368834d080d0b8e57b82e3162d076e3808351037e2bfc58486f311e9052e06380930296076c1ff842b037e2d2a215c1bf169e1b341b0938c87ff06fc2e4842b09662cf20edc5a907660ffc0ed8433837e2c1a1ffc1bf1611076e0df85db161a0b8443a8879103e1d9c26081b107fe2bfc1b681db027e1a02215c679103a20fc9dc414b818e) (ReplayFast.packedGroup 6 0x385a08cc5f32839038e25d80b981c602e4374878d025a14643b7888110e212cc0af93f502320242096c4b301c602e4374812d129e14d2096c0e3251a038c1d8812d01721ba4437887522ca1f240c593f501221dbc20386cd023617440fd418b90de459405c86e903161dbc24f418b825a038c05c86e90f1a21bc8b286cd0ede19dc1d881e103160dfc14b415f89c64ebc26f412d86964a8407180b90dd21e341b0851909c61dbc4408871275e12cc26f40e381c61e3400584c102be0eec25081e7017208e419c83fb037212b4096800b06c2403c7fd865b04760f840478e2a825b002c19e83fb06721304177836120263eec31881b501da3ca44808089025a06da11cc0e302be0e1c00583dd05520fec0dc84ad25fa0db4352840281c7057c1dd800b0f1a130405c92e325d64b1c1fd81b701c6327a0dbc33d06720684256835f0b45057e00592bd036d038e1b6815e817312ec05c800b01c60db40dbc4ad03720fea0c7c6cd031e1cb209ec5bb0015038e05c836d0ce206dc071935f01720db43c6813d023106de05c836d0f1a093c259809105ee04668c483ca81c702e41f480e300620f7c35482a9047212e401340e381720f7c17981b70232038c8f141198172046417982cf036e0db43c683df05fe0fc41c3930f0d3212cc2f682f7185245d433486c52572162419686a708be18ca196c6a707910bfe3c680b90bda046417982cf065a06dc1b683df07d212cc354823f055a0e6c1ce86b10d5e0bdc8ba86c525721104319841908be031217bc091027b0edc2da88790ece04f443a87c9079601140d882f6827b04f40d942f387be0cdc15382ab070e1aa49894229874a4b8c08ec22919b6085c17f4119868604643c6872b01721b8c1b6813706f6047408d8fb4823b1cac3718fb5023a0bca1bdc3430f1a1cac0dc831c868704643c680b906da0244258872b0dc604dc31884d7265a15c208cc0b90ea2046209ec11b079504663c6836d06961cac318917510ea1d8c37184b9026e15d408c87231f4e196c09e42f383722c1a176c33f2479038e07186a0836f02e41b6878d271e036416740b98d56483c1c3930f01920f7c1c28343027e0ef404d80b90ea20fec0db8797110e28a429d815b02bf06e425640b989761aac907838707be0e141a1930f019202e41d192a10f1a04fc366918910de21d43c887c9036e078424f8361274e0bcc08d837b0c0a3cc40ad85428173026c3a886ab241e0e1c98780c907be0e141a1813f077a4a8411f878d0982146427181b70f261e5c438888722ea30a49d7876f14521c2c318866909be132c6b482ed0172057a355c6a901350bb61768d3a879706e428c430b87be4dca06ac2d307be0c2c95d830f1a1a30d406a86d707950b3e1ef82ce8d3702a405785ae8c1710fc305469582fe05dc7b846939c3605bc712443f8c0e010c8b4443d887a3e5c7cf84491f3910f621f8fa3087a3e6a21fc443087e3e62348d2930bd113563a9863127410cce08e84d484530ccc828401f89b6007a0d3c759083a00e40d3421b8452419c10d9020845308d41148fec88c3118467a468fa0ca41cc28a8fc68d0f3e0c0d88eda8c03143c2888fe28b5b16b445844e186d6226a149c12f052511360dc809086c7071c04842c386c60b0a220c3df09c109ae135844d088e1104886444da252113487d45c18b82500c72945c18b82112c2229094889f4a5c30090a1089e428a300c445088e42a2293c5270c02167a342c4bb144d0b0e2e686ef0a8e0b0a341c4871e1d18ae0dd8522873306ec2bd437d8376146213dc1bb093d06b60dd81e0831716d4398414f837614d20a3c1bb080d048e421837d0c55037e2d18f6b031500c606f803107121a040f940b184f6048c00280d4806306b41b680b107360f7401882a9181e019c28581470c92008c01f814f0f7100c605881ad07ba0e241f8836d257e4b5c3dc836f0d4a053c0188398829f2a6c0cf814e8d031d44989439982c6299c0a7403180ba00c20d6c3dd07120faa058c38907ba0fac05880df81b203fc01140b186de06b40d780df0162004c033812384f640ec5ad812286170e64001830a8cff1b2c25040418d5e010233dc00b07f60b7c2da834e85ef1b3417b467987fe146406880c68ceb148c06885a889ff19ac0de857b09fe150a338c4b3012119be25984e68cd70fec0de84e88cb30d642ce464ba7a648f2320c42903fe1672242c4850f7104560c981148c7f0eac397421181060842237c46f0072108200fc4490fd620bc2ab400b8016007a048c00b0121036e00580da8c77002c3934631801649b230ec00b19a9184600589848c0b002c5484603801627aa2fec00b14a517de0058a3a8bbb002c5b045db80162bea2e7c00b1549172e0058ba48b93002c5fc45c78016297a2e2c00b17ed16be0058a6a8aaf002c2ab45ab80162ffa2d4c00b171d169e0058baa8b4b002c5e7459d80162f2a2c5c00b17b515fe0058a728af7002c5a6457180162b322b7c00b17ad15460058be28a9f002c5d0454b8016300a2a4c00b1709150e0058b508a83002c5f3453b8016301229ac00b167d148e0058b1a8a33002c585450980162ca227ec00b143d13ee0058ab689d3002c5f444e780162f7a272c00b17b9138e0058b6689bf002c5dd44dd8016291a26bc00b155513560058bbe8997002c5e044c98016)) (q (ReplayFast.packedGroup 6 0x12e4009802d054a016c1b582a30d4e1a8c2598103014a036c09782fb0b0d036e1b5820901b618bc96c81191075036e2b680b9001613fc17a40c5817212e44878013005a0a9402d836b0d4e081c092803f09a603b40a98302807f12e408280c5007e156a02dc4b300b5035625980b9005a016a060c339067a04fa016c00b097202e401380c1064609b427484e50a8200b4264401387be004c12791a3054e1aa406a40138172002c3a983df00260a9c15480d582021a9c1d24013817212cc009836b00b7002c19184e900e2139c5b284c901b61f0a009c253072a02e4005815704620d04269801300b60b741918c9f05c24b8c4b9405b872a055c12a8253070e0f7c0928d871a1a035461a86d700b6039209fc101034206a4012856c81cb194c32291a30d161aca067c18722e60242059c0b30b9e02de0dc85da8167027c8c4886f22ca02cc2d483db06da4af41c285db12d61dbc14b843281674c24215409f885206f42ed406b81ce09ec00a81f280830d84260402d8b6a15140c74015802a015c016837d059e0eec1d781bb0e9a4af41fd862b019a409a016c01510f6015c9fa835105760d4431580cb0536051a00ac3bb27ea00541b79195071a0f14016808301fa010413280b3003a04940a6830f01021b148569322805b0054016836f193e4fd400a836f10f646541e2838f07764cec016809f237e4dec59b806b097206a489780b706b20cc41e340b7816e1a5c1e78359066102de13587b8813f16a424085a50d2e19d4409402d8d620b3a00ac3bb059e4fd400a920f232e0e3c016809f059a33c464f409f802a465c1c783bb04fe010635782ce805b00548cb838f0776022408182d6802b0b3c1dd802d049e0054357827e802b00b416783e727ea00543548003049e0eec9878c0f006217bc1d081df03f1005601682cf0d520052016d3f501fa16d416783e707760edc02080b7016600b413b80ff020612e40fc88bf207633c404f853908a61ee40c78678813f07e42f7903b14ce121421891d50b2e05544358011106e04ec0d1402d8082040c02080b3016e029c9fa80fd096616d4167800b06960eec12c80ff0d5212e435786b104fe091c1a783d9013e00b406788810ede02040aa8cd908a61e640da810e819f0edc072402d869e46fc9e6820f190e18d42f7833f083e00b204fc34f076e14e404f91bf279a083c31a85ef067e107c016855d0c6245d443a88790ec61d9c0d987b9033a033c09093890b4d00b61ec83b701021ee4000819d04d603c430a865f23961e1c3ae81d903661ae409f859b0f3600b204fc34f07b20edc04f855d01021dbc44080e58f0e21c43ae81b30e5a0b9c33c8452813f1b8c31882ea80830b3c1dd80410d5e0a0a020d3f5059e002c020819f020a12e435786b127820a0453380e5013e020438087b901e2482c4bb419da26a45542238e9c81cb06740cf855d0dc618c447b892903620a72020c251072a0b3c020811509721abc358828114ce039208ac4d3099a0452072c105090a0394217831480830944020819308260412020c2cf07760bc40048005011201040d142f1a7ea02043808251072a0b3c00584b90d5e1ac404f828114ce49cc24284d303324ddc3dc8631087a06c478e42cf859e015c1dd92df00164c4c04d836f05e2031c2ed85a91ba6172a178c09b06de002c1dd92df05e60bc42c542f387760fc41e2809b06de4c4c00592df05e60fec39b84c085e70bdc28c85b505e50bde6e9867a85e71bc4244938107fe19e4441888503fe1a5c3ea87b712462062178c5a711ae1202167c3bb25be4c4c1a882bb0c560b1e37882f8819b1bc41e98353058e45943e880cd0fae1d0c19285db048e2ed202bc2cf00ae0edc2da82cf0bfa07cca1784fd1b9e4e0426e888107720dbc438931f0e5a200c2bf42cf83e650bc27e836d07b61e341f584dd070a0ef422a83db06da4624437896b22ca0ff43b7829782b64ba2126c64523d1092e2b081a283f701c40de840681b7036c27341cb8de2167207ec1fb00ae072c07e809107ea073427d40fd8396015c12680fd0512092a136c3af0752132207ec69d04f603f405580e701861d341de92b7057e06b476240fd81fa1a72126c1cb07ea092e34e8056819f1bc42b740cb8196176c06784068157039c05541cb87f606ec02b413fa06a08ec71b409383760fea02bc09300ae19aa08bc265054d015e04980571106162c378876f07f5015e04981fb095a162c22a813f0982045c25083fb0c061f243ea83570d9e0b1c1a981e7075a0bc41e885d50de21f7c19283270496093402b413f822e128443d85cb07f6122c1d98028822f0eec24585d10de2045c43d91950b960e3c1fd86970ede4cec06888850b921d949a3411789820d4c16384b30de20f4c1dd81170b960f7412783fb0a7a1dbc29d888111061f1c3ea85eb064a0c9c2a581fd027e157425c82a710621dc406b80d9004a065208bc6f107a6122c2e886970e92220c3ea81ca812707ec005847f04da1d34049800b08fe03f400584a507ea16bc1de874d0bfa13741d6869b03ce045c2bf85bf27921cec33486c5277e1f2c3d88a4d1b3217da136c00b0b8e06f427e4239801650ba055c0ab0d3624e20fdc1b907f606e400581c709f907a60478435080106de1da81e90ce609b20c5c64d08690456041811482bf474c8ea412d82ee) (ReplayFast.packedGroup 6 0x1df42c685e90bde17cc36f84150d521bf415882810556288a09fc03901761072094c1bb037a4f8208ac4bb00a102ee2db80ba821f24040c840f7895e014205fc1cd164502d60e68b248103426485187f72151016684b82092129014602c836d00a2023ca17405180b20db4a17801d8016020c073805906da0dac0c9819f03320d2c040815d0ea607d400e826d0992142436691890baa0f64437887522ca1d8c3a287230dd20c6443581e9098a0cfc282401d83ea002c05a80bf1f5a42ec15e8051003a07c205fc2ed029902d626a829b037a15ea040c05906d6002c073836d064609b4264854112d6142202cc19f01ee015c047800b010200541b792c700b202d4371863103ea02fc89e817d022902fe14d84150b5502d602c80f700ae02041b78015011e064c0cf8199016a141c0878129017e12cc3fa4129811e33d2087c199033e141c0418089011e08343278c9307ba17bc11f841f0692134a05fd2c7061a07d49638103017e0404045810f02521a1a087c10f1d9e40c4801851104ce1522094c1e1042e10549db8ee704d2152205fd0a320ce085c81040b581ee015c0818081002a0dbc96380f700ae002c19f8c93011e0bb40cf830d00b2477404184370112064c0cc813f03ea077c3fd854909961fdc165405981ee015c040836f002a4b1c0058083011e064c0cf8199042602fc09480b5067e01648ea819480b30cfc19a80590a6504a6371863102e2060445c40bfa58e002c176814d0c6209ac09480be829b141c26292830fe904a6963800b0dc618c408a87f70d62476c89b4115a05a41c410b90ae817f407484e821720c502d626285050b060e4a040c37101ee015c05a800b010602240478193033e06641df80bf034204a40a693e519ea1e7404040bf833e064c07b8057011e002c05f8129029a457c67a80818ea61c040409139229a1fdc88d40bf81ee015c04781f501ee015c0448083016a0efc2c8801d017e0a0a064c1bd0572176a05fc0b501ee015c041801d03321ab435781f11f5902d607b8057017e002c0c9834b06e203241e68115093e0fec1d382bd0b5a0f942bd87e5025221c426993af016a14d208ac1bd01930dc407b8057017e002c0418089011e064c0cf826d0b3a2d9428481f5036e07b406480d712021ad408a81290a820ad42a841ed8b3a14241e882ab00e21a342e98747110221c49d7866e836f4a540be82130a16077c2a040bf81ee015c047834b00e62df405f859d16ca10a432082b303ea090c3d287b303da0a64064868d001604363a9801a817f064c07b8057011e020c1b8834b00e60f3413081b7021a02fa0dbc00b0bba172c2da863f0cee12cc228410d84c207fc1e680fd07560f943f387ab03ea090a05fc2df001618442c584a30b520eac2d6824903ea0f9412b856f0fc61f943f385a502521ebc43887ab017e06dc8ba8c29048a090c36382690cda08043eb810d1d8103de34e80e7059a0d2c00a836f01ee0afc27180fd07621b340d688750f921d8c925822f197906b600a918909c503de1b7801501ce06b416780f70956030a167c015258e039c76280eb01563c9c255918a835b039c1b78015035a015a166c62b00ad0aa621d8556854f10ec216407780ee1ee2152c44b0f710a8e22487b880fb01f43dc429b8a9a1ee203ac0750f710a5e22287b88413110c3dc41df8412077a13bc6950d2509c63428b6483f311ac0fc406b80d61a72136c37714c109ae311846e80ab038c02a42638c46080a0fbc7b90b8247c422741db83b607da130c2bd0572177212cd247098a166212ac7390dbe4f2426c4253837a296a128c1bd1495091e0de8a58846306ec590413180ae465444440cd8a32148c0988015093e0eb40668230826304c43a9423190de14648c480fc841318047ee8515227d07e6048856723e1077e7ec911d0a2644aa0a7c47909521252092c5d70d2101ee03d87b8820b2994049c0e7024a024c0e6831a8127039c092836f04f6053c08293d10125076690d81c9036706e450941af87c642ea05cc1a30171068600e877a833b002c092413d827a16ec092418f8006477c8af84911a3903c607887b8830f109c3dc40b38166172a0bcc5a10b6a16cc45b85c882af1bbc1fe41558c86055476582631e05055613082672045054e3dc82e923be0f2203fc07f0f7104fe31684b3083d049639580fd020f04943c6810682631cac07e412580ae50bc035836f020a09d40a3411b88161ee2082cd4f06a103962aa87b881bf03948ab80df22c1039607287070e264532072d1590e12450206fc70d2295036e1948a24818310c42fd85f90181035684b8f2f02961db485540cf8986241450b40c59bc605dc75c40c1a3ae003c0088890817322ac04840a58b4605e406f405b9d5a3a8c2888eae807f00fc26b81210ae100fe08d8332805b107c30d841c804707d488840138026002c05c8752802700b4009820707be016c11f80d5024a0b4c1b58023020245c45f7402380b603541b583df047e004c1038125005a082425c890f004e12cc01f80ff018206ac01182710ada1764480813109e6197400c86b30cc6033a01fc2d307be08fc25c82ad070e343432e803e80b700b400984b9121e02e401384b3054a1a9c2ec805b018a06bc052836b020a199406793f90ab5033e1b5812f019e0684276833d1075029606281af0172)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc07d80670e02019402d805f02e6380c2878e0a80b7039c02d814f895e1df2033c1591e8501960b380e709b2095439c93c701360f7409584a71bc21a243be405d81f203ec0b3813101ce0174033806500d206a40f480c71bd2053c96a82171bcd053e6f78df30412053c3898df683d300147af83bb0d0203820f0ceab1d5e0a8c758419d833a3be44998efe833b08241518ef682cf078434e413182ce15ac073942f02ce15ac00a813104f60adc1a8413182ce15ac2b480e707ba04c40ce80f90732146c1be419d82ce15ac2b180150c75059e0b3819d03c3005415f827a833b059c1c880f901e603ec0b385610ace039c0ce80a1095e07846f093270d6e10746f789331bd90786171877d0cce475c70089331c050676073886706de065c3a885610bc612bc35693a504aa231401e80c31bca37bc28a8df8807b478c1dd838f0079028670380a11be5059e0b3869d0ac206742f380fb01ce1b7c05f86b7030e3a020cec0f301f6179c70640a1895e199a027c0a1009d05ee07381bb2785059e34e856101ce462c07381f5031203e407980e70dbe3ac40b38abd02f50626257839682f7179c7a94167830e02fe0dd80be81df03bc10487f7221d03be89f8933220d031e07d80f91be102ce05980c680f337c428784b523ae37ba027c4930905013602780e5009a04ac3388098809b013414b86b1214d013e323925f086a013415286b1213d01363588e5c809701e4800817b1c52012c30781e08097012c0bd8e2900f240040c480ee809705ec71480792002012c026804f1f723fa47ff81671ff6494c801870d03e1059e0bd8e29009a3fa40278fff0caa012c7dc807920021c5c388900723e64022077d00b01de1ac480140ef82f601e480086570e321c347fd9009041a01e4800870d20121c4c803865702ce05ec7148fff08f207a4077819c83e310e480441e3848e28620bdc0792002078c23a90030402078c09581f1012211d480180792002084c3869009067605ec7dc421383c604ac0f8809108ea400c03c90010e260dcc803830503063dd20f8c4ab03c701e480081e31ffe08240f0c1e1200507b62eb8d1c83c710d403c90010c8e1944801870d2011059e03c9001082a151c0f1900304261c647fd8167025603ba0b3c50d00f2078c80090030e1a402438c8ffb0426151c20a853f03e215c404884110b7a059c7dc851108ba3ffa0b3c05f0676059c8f3839e83c701e4800841503c611d411241e380f2400420a850d047a08c40f68fb90a223ffc23181e31c5107b60f684751c5108f603c9001082a151c0774225842601e48008547082a14fc28682250ae2024420885bd046219141218fb9047a3fec38b9193200d090e109807920021054288845b1ffd08f68f6833b0e061402118c0792002143480492a50a1e3ee44738ffe844b084c714850d03c5084e03c90010a1a400c38687130e3240248038ffb25163362106c83519b107c603c9001200614343898719200e3fec945812b19b1078e0f48fff03e2078c7fe41f183d23ffc03c900108b60a920f6c1e908723ffa0f4c07920020a5c03c900103e207a428685111f7247347f482250fde3fea0f4c1f103d23ff40398079200207b4106900319b21c4c25491cd04b6401a106c1e908ce3ff2100c7191ff507b60b6804f03d23ff40f8819d200e01e4800871303d9067603c90010c5a067426882a9105a47ec153863703d9067635d819d0f9d07c60f48ffd00f24004804870d03db119c80141e980f21094039840903c211e20cec19d0dc903be254809080f3402c0f684731c5207a403c80e703c2400c11e8ffb19b211647ff84ab0122158c0cb87391f7203bc28a8f27180e40220f4c1ed097207a402b41ed83c207d480141e98bce402a0f3c00508410786358900a83bb07740f08291051a3f220f0cf21051e3c920eecfc51fa20a5479141cd896a01f209fc1cd016a04fc54681cd038e286a09fc1cd143615ec3a881dd26be04fc57b8b1705760b1a0eec57b096a07d40e68a1b00fa1d4457181dd272a073450d82bf160e079c1b082450f4e1ebc3e3831d01521dca0eec1cd14360fd46cc8b3b15ee07745a141df83ea1c820e6c4bb0af506de0de80af063e176a0d0c07106aa12020ccc3650cb1065634382191de1064613291c683031aa42f4413f87764b7a095c051096a02ee05d836f033201440c9836d033e1d4425d918b095e0e5c08a8cf5030217a4462858d027e4aa40c882891b321ff4356812b07fa145c253867d1d5104ae0ef84150255064667a84d90dc606420c0c0bb00a2067c0c98751022a33d425d836f06da16ec2db84d90dc606040c8c19102fa014c44684150562085c34741918ea2037a0c0c19f032602ec0288751022a23120b8c86b269505761408a22822b4d2c07bc58510d64bec20240bb80a212d408a80f7033e066405d8063012a00e4019800d02ba045405d8063012a00cc028819f033216dc45d84c50dbe213c0fa841507ed02ee08a80f7033e06641cb80bb081e00340aec0b50236057414d8f9882bb06c414d8ef8816b02d41298a1a816b06ec05a400d801a0734118412b825624cc0a6d2ed1df102ee08a80f700a2064c0cf81990b6e02ec0ca85030dbe16342f486b103ea10541cb83f6817701442db811501ee064c0cf8199007200b4436841f259a477c8fb8c5f0176) (ReplayFast.packedGroup 6 0x43401582fd04ca1a8c00d80b6805712ec07f8083021a040c2a984b3002a0244080807900821aa435786b102660cac1a38097083e0124031802b016e02440ee81b902de14d40fa8ebb090e3e6a086c08301cb12ec00a800b09660104072811c810712ec07f810100f2002c04183c100a20b743a980b32126231c7a340838976002c03c80ff0202040c1e0805100820224041815502be1abc0fa810c82bf0efc141826519861642086c6a30d5a043487581af0851055625d800b096601e407f810102060f04028808902a606642a98041083e01443a98f4720b6434c849828d04ad054e005812f03321d4c7ca8ef481ff12ec02084b30016032407f8153012205540ff84bb0372148a0aac04109660324048807f1c961ac40fa8e4282a7039408e885307da0da443f411d87960242072c09106be214c0bc81b907f607d407240ff897601e425980c9016e0242064c4bb002a002c3a980c880f303fc080810300f103fe07f935f096612ec0648c7d012103fe35486af23460aac07f82648217054c92483a4819312ec00a80c90976047408583d9079a142208ec24f096601041ef830b02be054c35391c7234603fc30f826c821712ec0fd84bb0966097423d85d1021622043a281cb037a4c1c291410b8976010425981ab01fa09742d9880710e230a433486b3264a042c1b881c1249207c2085c04114824514085865c819312ec00a800b0966010406480b302aa492408e83a50c4a07520aac04102a61ab4353815523be43b4140415582aa09840f7c2b904d1032625d84b300820324924826d02a6164c1b5881481930054020811d074a477c0f786a70cba191c0aa8261019209a2136c7bf02a507c60cc81f084d301c434b842883e343740f890d284af114408d854e84a731c41ff408f84ae44241298e88803b023c00e40cb80ae03840b380cb1e7500fe31886e3007e059c47b42238d962882084c491008613c49fb402b81ce09a411190b51e223d7483a8fe11f5200ac04e828d03ae042431e923b276e034a111c933214a088c8344269a1364184111910a84c3445c899915b1d35096e84f90a70fee42ca12bc257052e0a9487f42579d021fdc73a4253a2b64492123c29b027d02ae05590a0848b149499940d5809a035477242438bca186211ec1bd0701039607286cd11f908c610184f10bde06cc00791d4844b089411882090c2e3a12118ce7b0c1e447a112ce8b22760a5c89342139d3244c48ad9114841b08047428e7105463a2a100c2012206183c8854201a39e0a9489d41c9839239ec74287f71ce107260e49103052e43e20e4c2a522b6447a088cd95022106ce2f8841709050316062817f02de3792096c12d02fe05bc711412d825a3dba09ec13d0b7203dc04881c9040204f42dc80f701221e3490d81b2840312ec09e40f7827a15840ad836b01ee06a20f9c11b221104f608381f302b60dac09e9249115a0d1428f81a8827b07cc09e815b0b061614297855d0966170a0f4c5830b0a07a20f9c1f3027a34520f9c3ed10a507c68ad8e6883db154408d84e683d3487429641df8c3e19720d5c6a90d4e0e942858152831303940ef40d187aa034434b8c71110a221c3db879705423464157417b8b6201c423d92e4807f1b8c01f81370c623af407c8f8682ab427c853915b1cb9041604884af0ce207ca07dc14b052e0552056cefb0fee3c1a055ce5322b6425a040c2970fee393a02cc08100b224cc15190a08083062407d84b9096a12ac082817b002a015c06180ab035602b407e83db06da1b9c0208ee0815b005402b80ab018607a405684df11d21b3497c8eea83d301ac02b41ab828e015a082c05702f60054082418989720f0a0bdc091038e015a07dc4ab097212d402b816706c5031e93b8db08147039c0d540679d2e1a9c155405d83d2059c02d813101ce017407d80f301f205ec2578189018e378499380a300ce37b474b82a31be5028e25780e7014621b414081ab83760b020c4d18b03163abc75682090fee3ac43fa8eaa82d70a943078efa829f3a4c1518e74822f47841c191c6814712bc8ef407990ba093c08b40679bda37bc3fb8df080bb039c02e8667095e059a02ec16701ce062402e406580ca3d2c7a789331ea901960328f4905463d42032c7f704123d3202ec0f302ce04c4073805d095e1df40328067054a0a5c3078f4923b23d32033cf4b239e456c7aa91d91e9d019687688390bde47540328f550c2e3d3a032c2970c1e3d4202ec1311c0a059c02d80e7095e05ec061877d05ca093c7018d210fee0e0c3b88e0080b7059c09880e701f603cc07c805b00ce07a403c80a3035605cc1b7805d0d62019202ec0e7029e0172051c12b0066317203ccde10256219a033c1e902ce016c0988c6d01ce037405180e107ba484c993920901f203ec8c5815f018e068c6f784af02d61fdc0168dec80b703e407d81670262039c02d8067242607a49e588670ea20dbc0709209264e04ec6cc92ff0e02136403c8df883d312d40b3406780b6059c25a80f901e603ec0b3813101ce4f2c6f0817300ba219c358836f00cb12bc356803d0185017670382090546380c70087512532126c359405b82ce0044002805d00b6299409d405b81f203cc07d81670262039c2db805b00c6302c6f08173181a1df42548493093207b420a825480b704c40b385b701f2)) (q (ReplayFast.packedGroup 6 0xf404f8561269605c412581a903d203dc37d936923a900f60ad803d013f4bf4a174097a20a4484499913c81130ce463140839e1605ac6fb40798c1e0a948884071829e3a22026d0d704d6432a025c2390ea500863ac841f036613c2005c00b0ac2175c013815b004201342db84c50a62012c9aa86f90df63d6c17792fb2492475496285f1095e003c24181630b3d01360058561004e056c37181d318f242fc038402180161d2c010400b8042013400580790dc64abc3a940798016056c2ae8753255e038c1b6926903520cfc108404d820e01340ad942f06da4af493483bd037e4924041404d80421b8c3a6942e80430134010836d000650ba010c021009a000ca1783db05fa10343714021809a056c2ae8079249214cc9aa86f90df6160c001808300420ef4a174079809a056c16c83450df21bec2ae807926aa160c01080030107157437c805702ce0a4c19a8dcd00b101e60ad855d115a06a2026d2ff00f20dac02686e280f301e42b0926280f315840ad811480e704f49a5813d06d61584042815b115a175c16988950302000c0398d3f279501ce3a58561095e000c35881a700b2038405a829b1e82076c07986cb00aa046c882407182b615841b588ad0a66045418383090c4e0b4444a84af00061ac41cb815d00b1012e2b085d706d6056c0979355115a1382015c01d00e2015c433836f069612d4015875100aa16cc02b804b07fa055c3808415229a05448bc404b80ae4bfc5088a0f009604fa038c02b00ae1d441db8091037201c450886f106b6312c97f813e80e3024450883fd0e02055c02b8751029205947f3402b80ae00ac44a844c8057015c3a883ed00aa283c8c4887510ee1f243d8807100562832038c0570ea20fb450783db07ae0c8423b80448057015c3a8805500e219dc015804480e3015c3a883ed141e0d8436683db076e11dc02280cf03a209bc452827280ab285c02a81bd14ad015600e8a1680a30a04022404d8b764d2a025c12126c1011662b8a27003a282a01ec561022900ae02a8620803b0074257844d0047011400e88670256008c02580eb095e000c3a8802b06de036c02086ad25c61ff4176803d0d9a3a7c863822d207d012e00e84af0046000c3a8802b10ce04ac1b6836f00820114356927d0ffa0bb4025805b053e1bc40e68e5a8097036c01e86cd045237f47b3404580820074257875110ce04ac085403d94da02bc517402b803a219c3a8836f005204ac25780410215008e00e886702560dbc3a884af0082008c08580298d5a00f2011c01d10ce04ac1b6836f00061d442578edf01860a2c01180291bd637846f38217045e37a46fe80a0805300a40258ea911c208d46fe8ee6805308ec110822d1d863a946fe8ece804700743a88867000612bc061812b1bf6010400e88670256000c3a884af01860dbc76f828b004606d40148221045a3b0c9298ebe8053010400e88670256000c3a884af0186008c11d8f12804737ac0da8ec1032e3b94026860f1dcd007600181bb00ad004e0ec8090800712ec00584b30026008c01484bb000612cc009801c805312ec0148013096600ac03884e7027210a2015c013097606dc01484bb09660972009c4bb005212cc12e84bb002603f400184b3001600a40158045275e06f443b880b02f50116005802b01ce06f4138402b805614d2014c0450976000c24f84bb00a200a418b80fd275e21dc405886f22ca16c4972857d260d011601484bb00a212cc001831701fa01cc00e938310de011443d81ac80e70c5c48b80fc80a300a425d800b0966000c02880e300560f6400e807309161d7c2e54073a75e21bc3c6916501660c84129402b8b660fec24f802b080d01462d980fd0902128c015c47b25cd00a625d84b30052004c29a85a50056137c43d844c8057002c6e985c8805312ec25985c50006114449c8249001617241da83d718e222043ae82c5005216941ed853501a206e41b680908053002c2e48939076a00a429a4023891617242e5875f07f5007649c848f093e1d7c2ee401380f2004c07180030976002c25980410ea6007401181ed06ca00ac15e893902361232015d09306d60b22011c041096647c435680030976002c84f911500560af401184e88057123433f864b2231008e15e867709cd007607184bb00161d4c03c80130966010404181010316103c00e80730192008a009c0e30976214c02080510056062c08184bb01da022400984d302b615742c7810e8057038c25d800b0966010401580838ea6042a015c6a700f20f7c11f80510556081c012802a80f3038c1e0405181c612ec06c80d700a20094429402b897600aa028c10101c612ec429802b824e004a001c083013e025c03c80410056492425d84b30202040c028906f016e477c4268003228a064435482dd00e703fc8754003820641bc0158097020202dc02084b300060794127809f011212ec028807300f219a413c9363120e03f40a98c2904ba03f42da81fd10ea21dc3d4880b01ca07d412040ffa1a624cc86e40e583424dfc064c36503d902de9218116813f01e41e0409780f212ec020802b010601846c8885b0016027c3a981f5217607bc8a94083897601e4064885280f3039425984bb002a0244020878d002a06e430e8523080e4c24378804991061d8c0c4402b896612ec03c80ff0202040c04180150122) (ReplayFast.packedGroup 6 0x34c03980792492000403b80cb031e23ca069c62d07f2107c00380050c1a14dc08a407980e61244122407784aa4b842898e2280eb01343898e84809b0134063915f0cae4924479404d822213d40918e948097034c025804d0c1a011c03c404d8202011c2908079225e04b2025c0d30c1e040403d807500ee01340658db3008e024c025809d84621d62026c7c120da18e4970860d0d6e4a8c7ef84971eae450c7848295013a0132025c04b1f4904063078657020204943e081ea824b183c08080470196063c11a902a8203011c03c8100824705a4a274111a3ae0444218411f816202dc06c91d7022317bc0f34101812202dc058857280f30224064849100f2186428e8011a3ae10c400893d481a7195c100808b222901c6038910b1ce2185c87c407180e2473c4998e7a817f11b4207405f80be119204ac4d901020952046c08d1cfe0824748408d852e183c895404d809a05040a1832e809b075c2c085790f421ddc102814501a500ee01d804c810f022c1094079815e0324275861880e3449c8ad8e8a80df44c488a87f7228d00ee0378297007501be72882091ca9018e20d841d0be617c400484cf00c501ae045855a80c703240448007000a009c24193e280c301c403c9141239e442202fc00714c501368548e530c2e428201ece87227e185c891403980d6426485482a51ca900de0ec8b76806b00d486f87f7219d00d62128933024500ce05f81e28043003405a811b0041008e00680b5022e07ca00bc017016900863718117038a441200fc01f0072008409580b100be4bc4031808700c2002c011812500ca3f6488e81b5048d008e01180330546089c82e4033844e4192011d0cb0546435200fc039004204ac058800302da01340468033006a0694011801f1f1a3e2c7c7885f05463e4200fc50d006e195c01e852b003e433438690d0803f007c0d88eee806f00dc29590cb21aa136c09f801d016900de778885f0d6203da011c0b10256013401a81a5006602340058037007214340b680230a1614ac42f806f012a04040ca801f03621c3c78641018ff61c640a64095846608647c1406f80de06c47bb8f7d05463dea037cecd1d9e0a8c7644023806a00cc01b8039004202c4001809500de407c7bc84db027e008c05a406f811a002c037817d043208ac82240959f2e06c477b406f806a00cc0468039016204440ce8719023d01360018041012900f686590d521ae007c7c64021819602c400180af098a22d445d81010042025201cc0cb0162000c01c88b5259900e6037826b0006049c01c812b009a4084806803d012a01841138fec807b02c4001812704d60134810901f007a108c3899024809b02c40018127081204ac09490d5009a04cc01e84230e264362099c4090006049c095804d00720254030821d20a504a61358003024e00e40948469012a018410c906682531c6413580b10006049c01c911d08d21e7438a9120824f00e4031845701290496299864501960d72091d0cd0412432a090c4c50201047609482230169045e14d80b4822b032c27741118f463c0200ac8950029043e1218014821b092c00a410b822a0052083cf430029040e0b8801482034aa400a40ff83f2005207ec921002903de0928014805b00b400a40ed8c160052075c47700290396304801481c70a1c00a40db9dbe0052017c02f002903666af801481af4d0400a40d1a5fe0052066c8670029032e2eb80148193177c00a40c78ab2005205bc567002902ce2b280148163158400a40af8b6e0052055c56b002902a63a5801481431d4400a409f8e9e0052049c4af0029022e2f380148113178c00a40858bc20052040c5bb002901ce2dc801480d701ac84b91cf1ca501ae30782a31c9d015e3239249062a0aaa025c18302fe3a12024c049004e00542f3856b08e615942548091026e310c0bf8cba809300542f380270ad6157c2398565096e12a4048801307da1c040248c3f038e055a024c72509b21bbc0bf817719720444671403f88f2121201ec4a900290096055802501024252012c0ab01020a947284015802a000c02b401583761a7403580a91112010400a83f5028e0fec13a802506fa1b348c4887510ee1f243d8838a802b1a7400a816701ce024c0618535007a0334776403d82ce1a74294800b07f6048c2a1403b8c1e428a012c36f1a9e176a010c18d018d00661b380490e89005e08d800c8017056c00b80190016000c13e942e8017006400b803d001614e42ae800300960f6c02b86b10e9a00740b391950c62146409f83fb1cb242dc09091cf0415006600b803d001600642ae819b0096211400180570d521d3495e8631007e097c065401982b604ac4568017007a002c16d85330df6008426293550b0614142808003011604ac25e84170d52006411b847d004a0e541c794048043005c01e804b255e04ac04280031ccd005e01e80270016056c2eb85610bca005c09588ad010a4d54202803500e6027a00bc003007a17942b085d7004e002c0ad81a903460dac1b686b1011200849b480a12532475425785ef0bf2127400b874b0d5e04ec01d932705020aac51181c503ea42da050c5610346175c20284850b2a222c1ba40218ac2056c0d4836b0112068c2eb800b0a623d0c21f86070df64754257800f004e02c4010409f8b2a0dd201ec003007a4bfc04f403d82b6))) (q (q (ReplayFast.packedGroup 6 0x144414b8072801b086c018400b8c92077a000c09300820004006841b07f247c400580b1117e037c10f80a100220a141b840118082002c000800d083622fc0008041001a0fe48f880b1083617bc20e8005000e18a4967840f23be037c050800301ba47540fb811702e6003e0a58044801b034426280af0002010400580b1000602a405086af001a01540088a21143228442d883b708f60d340079308802308f400180550b66131405783b700660944378876f08f60d34007c881008a201c992400d8082009c000800b0162032c05788c9005a041c07188bf0aee149a000c0b10196039400c8093001e010400580b10006000437193d3002e006c01f801f0256003401a801107c6015452d811b05364404387927501dd006e00780010dc64f4c02080b1086a47540ac81d2802f003c00086e3001a024c00780b10082000c08b8017212d00361b780cc800300640588041003600e4020801b001a00043578041003202c4030400d808202c400c801b007e49240018021001a01a4909829c801b0084334801b0046006400780b10082032c014803f0126000c3be91d5253217e4359804f0142043c01980b5002e003425f847b0ba20fba011c0210cd2006c00c800f01620104001808303c203cc01180db023a0284359402380060994075811c804319a413380a70126003c0588041000603e402a8045090e09940758117023a441200dc0190126003c0588041003e109400d80a100b200440018117023a025a00dc0b10082024c00780030216064c06680228033024c0078041001602c4358801910be042c07b818d0326191437f80cd0196039442f80f70cc2000c35f80430041006605880410d62023c058804100061ac435386ad0126003c9248e9723b63d8402b877d020604340d48b5926d20dbc1408a2301a9003e05880af098a1404020800b0196003c44b8258801f02c402080cb0032039400740198242000c0838613007d003e0588121025e02bc2628501067e010400580cb086a4754014800f02b201b404982151eb617fc2924011884a03e40798065026a06740564009812601d400180ab016e02c400c802f0dbe0134008806b22be107420d83f90eb24b3c0038009000a17cc2f88483099e1bbc08c80c901120124031801b02ea1fe46ec406b815601aa008c0b10dbe02ac05b80d9023e475c99980110bf2003c3778483001a02d408d80c90112363430c404d815202ac05b80810bea1c9405886df0192013499980c10dde003405a811b1b19013605480ab016e02042fa80ab0ab500be00c80750162000c05580b7002a03341b7804d0112007403880d7005e00dc6cc80cf06f2083c218829d01e101c605880ab016e03240448049003a00ac09888c9018203c200cc003015602dc03880a1019a0dbc0e1802f0032030c00e802b063a033c0988eea80e302c400186df01564e940b680ff016e02d40458070809b02ac026407180e2003203ac0b108c202dc04980bf0116000c0cf80cd0dbe02ac00680b500e300cc08d818721fd019e04980cf01b5017e0c380328097131c35d80fc806321647164029805200c46d682a51b0500c630791cf1afd00a66188c2d0546309200cc02907760fc41ed838f0136000c1b7801900821ab404c828304fe058418080b88033026c001923300320dbc048935f07760fc41ed88150062035c238801d050a04fc015807b00962c4c65f8af2809701ec08d86bc8063012c02f83bb00060f74018824f1af6019c34f90e080cf093c1ee8d4f0d3e236202fc04b039e46ba025c00301c100de1fa88b70185006602f80b7020a02dc001803700ea019c0598003018e006403b802f09f2027c02580b70166000c04c807f1d42156c94282768033019c03a807f018e000c1fe85cd016e02cc04c81f500320d9c1ec83d3142201e40b7807109f23a3c73286cd06d2283a03fc0b70166000c04c80c7245e0284750407987fa173400c83d907a62844161878d141d01de1fe85cd14420f6400c4075816601fa039ce211d221fbc7324071816e02cc0018099018e38549178e1880cf000c02f80c702ad017e05b8051838e0412025c08b012602cc00180b70132012c063810509ea13dc8ef8051019213ac057801d01d60fc41c4861900be030c06780c501b60fcc93586b280a304141ed93e706e60594052404b816e011e001803680870c3c18883bf25b5006e2cf82d507120c4a000c001008e010c025822500e2006c04980630121006e04480c9008e05b40bf8051225e13dc248801b0c31018e0498089019202c405b841b083a17cc2f880070012120c267861880a33ea430b8fa0809b024c05880b705c6018a025c0010096021c0e4402b80562882025c093009a0004021804b21da000c8ef80f501f60142026d25101160004021888f009743b478182971e12022c78c4043808600040e4822521da30dc023804d0096021474c404d9bea06c470b404b8212098a021c08b1d31006e021811280030004204801b041a022c74c91cf0116454200dc6b10036039c323831523b20614049877c8037000400193a501a2191c18a924901261a9c02a80670236006c51b4001812600040258047005a442c3589114805b1834065809d005a001c00291d50a6e17bc20d84ef01d9012e6de8d890c4602f2000c0470cae012c7388c37009a000c74280751d2a) (ReplayFast.packedGroup 3 0x6c02e80168023000400693a5002a004402d802480371054000800d274a1ab4358800301260154001808f221201bc1cb8682801f0a040074019800200349d286b1011d005e000800d274a1ac412d400d802e000400693330126183467a86ef082a44fc88391cf1d0d005e0498001001a183467a80030dbe0ff400a805b007100360018001001a005c00886de802f00340018011006610540c381f52239004605d80cc801b000c000800d00221b7c00a805b00750046006841500fa07d4741400d8002000c1fe800d0dde023401e400d8002000c1fe80930dd200fc8ef81190406106c02586fd0ca600349ec86c30412)) (q (ReplayFast.packedGroup 2 0x160288001808200240018001001a1ab404a800d0d5a024c001800b23be43b40028415001d00160068093001649ac0038003000a037487687f5082a03a2005c001001a4e94001841500360044005805f2141002e00a801b0022003435680030126028c00c83970176002c30f828104ca19741268052802b) (q (ReplayFast.packedGroup 1 0x366498980c3019e019c015838700f60ab448f8dfa800f000402340058006024c00280010026028400e8a0d143200ac34b808101ae00dc06780671e35) (ReplayFast.packedGroup 0 0x2800707ba0074050800101260244020800326be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29382 : (runProg 6 (evenMask 217) (s29382,get4 s29382 0) p29382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h79 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29382 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7505 u88 88),(R u1 Z12 1)⟩,⟨(R u20 Z943 20),(R Z4743 u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5841,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6738,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z163,Z3882,(R Z7629 u64 64),Z163⟩,⟨(R Z1144 u88 88),(R Z4924 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),Z6134,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2773 120),(R Z6855 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4216 u79 79),Z7748,(R u104 Z386 104)⟩,⟨Z1347,(R Z5236 u79 79),Z1347,Z1347⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,⟨(R (R Z3048 u124 124) u127 127),Z7003,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z577 16),Z4490,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5488,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6544,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3424,Z7212,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7533,(R u65 Z34 65)⟩,⟨(R u20 Z995 20),(R Z4782 u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6773,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3998,(R Z7653 u88 88),(R u65 Z227 65)⟩,⟨Z1174,(R Z4971 u103 103),Z1174,Z1174⟩,⟨Z1996,(R Z6188 u88 88),Z1996,Z1996⟩,⟨(R u120 Z2868 120),(R Z6883 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4318,Z7779,(R u14 Z478 14)⟩,⟨Z1375,(R Z5259 u79 79),Z1375,Z1375⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),Z7055,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4528,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5567,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6586,Z2329,Z2329⟩,⟨Z3505,Z7260,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7566 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z1013 20),Z4829,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1822,(R Z6026 u64 64),Z1822,Z1822⟩,⟨Z2600,Z6811,Z2600,Z2600⟩⟩,⟨⟨Z296,(R Z4056 u79 79),(R Z7683 u88 88),Z296⟩,⟨(R u20 Z1218 20),Z5023,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2084 45),Z6244,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z6920 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z513,Z4350,(R Z7822 u64 64),Z513⟩,⟨Z1408,(R Z5283 u79 79),Z1408,Z1408⟩,⟨Z2247,(R Z6460 u88 88),Z2247,Z2247⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7121,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4572,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1533 93),Z5638,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6660,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3551,Z7314,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,Z7592,(R u65 Z117 65)⟩,⟨Z1107,Z4857,Z1107,Z1107⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4104,Z7715,(R (R Z350 u79 79) u103 103)⟩,⟨Z1309,(R (R Z5214 u79 79) u103 103),Z1309,Z1309⟩,⟨Z2157,Z6286,Z2157,Z2157⟩,⟨(R Z2994 u124 124),(R Z6971 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4430,(R Z7852 u64 64),(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5426,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2275,Z6496,Z2275,Z2275⟩,⟨Z3327,Z7165,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5727 u103 103),Z1606,Z1606⟩,⟨(R u104 Z2469 104),Z6713,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3613,Z7383,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z7510 u88 88),(R u65 Z21 65)⟩,⟨Z980,Z4749,Z980,Z980⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6743,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3886,(R Z7636 u88 88),Z178⟩,⟨Z1148,(R Z4928 u79 79),Z1148,Z1148⟩,⟨(R Z1945 u40 40),Z6148,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2780,(R Z6868 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4224 u79 79) u103 103),(R Z7753 u64 64),(R u1 Z408 1)⟩,⟨Z1353,(R Z5241 u79 79),Z1353,Z1353⟩,⟨Z2187,Z6396,Z2187,Z2187⟩,⟨(R u60 Z3055 60),Z7017,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4495,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R (R Z7237 u64 64) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7546,(R u1 Z40 1)⟩,⟨(R u20 Z999 20),Z4803,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6794 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4007,(R Z7667 u88 88),(R u14 Z261 14)⟩,⟨(R Z1196 u88 88),Z4981,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2067 104),Z6200,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6889 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z495,Z4328,Z7783,Z495⟩,⟨Z1384,(R Z5263 u79 79),Z1384,Z1384⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),Z4533,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5591,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6596,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3510,Z7278,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7572 u88 88),Z88⟩,⟨(R u29 Z1044 29),Z4836,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6048,Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6816,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4074,(R (R Z7687 u64 64) u88 88),Z300⟩,⟨(R u29 Z1260 29),(R Z5031 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z6252,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2950 60),Z6949,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z522,Z4374,Z7830,Z522⟩,⟨Z1412,(R (R Z5290 u79 79) u103 103),Z1412,Z1412⟩,⟨Z2253,(R Z6472 u88 88),Z2253,Z2253⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7128,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4595,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1555 29),Z5656,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6668,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3566,Z7328,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,Z7600,(R u65 Z127 65)⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨(R u104 Z1857 104),(R Z6098 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2734,(R Z6838 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z354,(R Z4196 u79 79),Z7721,Z354⟩,⟨Z1321,(R Z5220 u79 79),Z1321,Z1321⟩,⟨Z2162,Z6352,Z2162,Z2162⟩,⟨Z2999,(R Z6977 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z563 u79 79),Z4442,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1440,Z5445,Z1440,Z1440⟩,⟨Z2283,Z6510,Z2283,Z2283⟩,⟨Z3339,(R Z7172 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z896 20),Z4676,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1645,Z5745,Z1645,Z1645⟩,⟨(R Z2484 u80 80),Z6718,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3619,(R Z7489 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7517,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R Z4772 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,Z5964,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6753,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3982 u79 79),(R Z7641 u88 88),(R Z188 u84 84)⟩,⟨Z1158,(R Z4932 u79 79),Z1158,Z1158⟩,⟨(R u104 Z1951 104),Z6158,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2802 63),Z6872,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4235 u79 79),(R Z7758 u64 64),(R u65 Z434 65)⟩,⟨Z1357,(R Z5248 u79 79),Z1357,Z1357⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R u60 Z3062 60),Z7022,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z595,Z4515,Z595,Z595⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z6566 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7242,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7552,(R u1 Z45 1)⟩,⟨(R u20 Z1003 20),Z4814,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1812 u103 103),Z6006,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6800,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z4024,(R Z7671 u88 88),Z270⟩,⟨Z1200,(R Z5004 u103 103),Z1200,Z1200⟩,⟨(R u104 Z2071 104),Z6212,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6895,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z505,Z4333,(R Z7790 u64 64),Z505⟩,⟨Z1391,(R Z5270 u79 79),Z1391,Z1391⟩,⟨Z2238,Z6442,Z2238,Z2238⟩,⟨(R Z3183 u61 61),Z7101,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4546,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6634,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3531,Z7285,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R (R Z7577 u64 64) u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4843,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u40 40),(R Z6056 u88 88),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2615 113),(R Z6820 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,Z4083,Z7695,Z320⟩,⟨Z1278,Z5045,Z1278,Z1278⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R u60 Z2962 60),Z6954,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z536,Z4399,(R Z7836 u64 64),Z536⟩,⟨Z1416,(R Z5298 u79 79),Z1416,Z1416⟩,⟨(R u60 Z2259 60),(R Z6480 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3310 120),Z7139,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4615,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1565 29),(R Z5681 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6680,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3572,(R Z7339 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z7615,Z139⟩,⟨Z1119,Z4883,Z1119,Z1119⟩,⟨(R u104 Z1861 104),Z6118,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2751,Z6843,Z2751,Z2751⟩⟩,⟨⟨Z359,(R Z4203 u79 79),(R Z7731 u64 64),Z359⟩,⟨Z1328,(R Z5225 u79 79),Z1328,Z1328⟩,⟨Z2171,Z6362,Z2171,Z2171⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6986,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z567,Z4451,Z567,Z567⟩,⟨(R (R Z1461 u84 84) u124 124),Z5464,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2292 u124 124),Z6518,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3359,(R Z7187 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z929,Z4704,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),Z5772,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6724,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,Z7495,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,Z7522,(R u65 Z29 65)⟩,⟨(R u20 Z991 20),(R (R Z4776 u79 79) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨(R u49 Z2530 49),Z6762,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3991,(R Z7646 u88 88),(R Z192 u84 84)⟩,⟨Z1170,Z4957,Z1170,Z1170⟩,⟨(R u104 Z1966 104),Z6178,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2817 120),(R Z6877 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4247 u79 79),(R Z7767 u64 64),(R u14 Z465 14)⟩,⟨Z1363,(R Z5252 u79 79),Z1363,Z1363⟩,⟨Z2212,Z6414,Z2212,Z2212⟩,⟨(R u60 Z3072 60),(R Z7030 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z605,Z4520,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z5559 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6578,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3472,Z7250,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7558,(R u65 Z65 65)⟩,⟨(R u20 Z1007 20),Z4820,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1817 u103 103),Z6014,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6805 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,Z4042,(R Z7676 u88 88),Z286⟩,⟨(R u20 Z1206 20),Z5010,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6228,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u49 Z2902 49),Z6901,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z509,(R Z4340 u103 103),(R Z7796 u64 64),Z509⟩,⟨Z1395,(R (R Z5277 u79 79) u103 103),Z1395,Z1395⟩,⟨Z2242,(R Z6452 u88 88),Z2242,Z2242⟩,⟨Z3206,(R Z7113 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4564,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1527 93),Z5619,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z6652 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3543,(R Z7308 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,Z7586,(R u1 Z103 1)⟩,⟨Z1095,(R Z4851 u103 103),Z1095,Z1095⟩,⟨(R u104 Z1849 104),Z6066,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z6826 u88 88),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨Z332,Z4095,Z7702,Z332⟩,⟨(R u93 Z1292 93),(R Z5210 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z6274,Z2150,Z2150⟩,⟨Z2989,(R Z6959 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z547,Z4422,(R Z7842 u64 64),Z547⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5420,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2269,(R Z6488 u88 88),Z2269,Z2269⟩,⟨Z3320,Z7154,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5693,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6702,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3591,Z7364,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3878,Z7621,(R u20 Z158 20)⟩,⟨Z1139,Z4892,Z1139,Z1139⟩,⟨Z1868,Z6126,Z1868,Z1868⟩,⟨(R Z2757 u56 56),Z6850,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4210 u79 79),Z7736,(R u16 Z367 16)⟩,⟨Z1335,(R Z5229 u79 79),Z1335,Z1335⟩,⟨Z2178,Z6378,Z2178,Z2178⟩,⟨Z3041,Z6994,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z571 16),Z4470,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z6532 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,Z7206,Z3385,Z3385⟩⟩,⟨⟨(R Z933 u84 84),Z4739,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5809,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6729,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R Z7500 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7506 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z945 20),Z4744,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5845,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6739,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3883,Z7630,Z172⟩,⟨(R Z1145 u88 88),(R Z4925 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),Z6136,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2774 120),Z6863,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4219 u79 79),Z7749,(R u104 Z392 104)⟩,⟨Z1348,(R Z5237 u79 79),Z1348,Z1348⟩,⟨Z2184,Z6388,Z2184,Z2184⟩,⟨(R Z3049 u124 124),Z7004,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4492,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6546,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,Z7221,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7534,Z35⟩,⟨(R u20 Z996 20),Z4799,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6774,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R Z7654 u88 88),(R u65 Z232 65)⟩,⟨Z1187,Z4973,Z1187,Z1187⟩,⟨(R Z1998 u40 40),Z6192,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6885,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z483,Z4322,Z7780,Z483⟩,⟨Z1380,(R (R Z5260 u79 79) u103 103),Z1380,Z1380⟩,⟨Z2225,Z6428,Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7056 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4530,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7272,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7567 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1014 20),Z4831,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1826,(R Z6028 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4062,(R (R Z7684 u64 64) u88 88),(R Z297 u78 78)⟩,⟨(R Z1225 u56 56),Z5024,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2107,(R Z6246 u88 88),Z2107,Z2107⟩,⟨Z2942,Z6946,Z2942,Z2942⟩⟩,⟨⟨Z515,Z4352,Z7823,Z515⟩,⟨Z1409,(R (R Z5285 u79 79) u103 103),Z1409,Z1409⟩,⟨(R u60 Z2248 60),(R Z6466 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7122,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),Z4583,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1535 93),Z5645,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2381 u78 78),Z6662,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3559,Z7318,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,Z7594,(R u65 Z118 65)⟩,⟨Z1108,Z4859,Z1108,Z1108⟩,⟨Z1854,Z6082,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6832,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4114,Z7716,(R (R Z351 u79 79) u103 103)⟩,⟨Z1310,(R Z5215 u79 79),Z1310,Z1310⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨(R Z2995 u124 124),(R Z6973 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4432,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1429 60),Z5434,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2277,Z6498,Z2277,Z2277⟩,⟨Z3333,Z7168,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5733,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u104 Z2472 104),Z6714,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3614,Z7386,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R (R Z7511 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z981,(R Z4769 u79 79),Z981,Z981⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6746,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3975,(R Z7637 u88 88),Z180⟩,⟨Z1149,(R (R Z4929 u79 79) u103 103),Z1149,Z1149⟩,⟨(R Z1946 u40 40),Z6150,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2785,Z6869,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z415 1),(R Z4227 u79 79),Z7754,(R u1 Z415 1)⟩,⟨Z1354,(R Z5242 u79 79),Z1354,Z1354⟩,⟨Z2188,(R Z6400 u64 64),Z2188,Z2188⟩,⟨(R u60 Z3056 60),Z7019,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4496,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1488 93),(R Z5524 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6560,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,Z7238,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7547,(R u1 Z42 1)⟩,⟨(R u20 Z1000 20),Z4804,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1788,Z5996,Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z6795,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4008,(R Z7668 u88 88),(R u14 Z262 14)⟩,⟨(R Z1197 u88 88),Z4986,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6206,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 Z2877 120),Z6891,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z499,Z4330,Z7785,Z499⟩,⟨Z1385,(R Z5266 u79 79),Z1385,Z1385⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨Z3158,Z7093,Z3158,Z3158⟩⟩,⟨⟨(R Z617 u80 80),Z4534,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),Z5593,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z6600 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3512,Z7280,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z7573 u88 88),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),Z4838,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z6817 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z308,Z4078,Z7688,Z308⟩,⟨(R u29 Z1261 29),Z5036,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z6254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),Z6950,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z531,Z4378,(R Z7831 u64 64),Z531⟩,⟨Z1413,(R Z5292 u79 79),Z1413,Z1413⟩,⟨(R u60 Z2254 60),(R Z6474 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3304 120),Z7130,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4599,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1556 29),Z5658,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R Z6672 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3568,Z7330,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7612,(R u65 Z128 65)⟩,⟨Z1116,Z4871,Z1116,Z1116⟩,⟨Z1858,Z6102,Z1858,Z1858⟩,⟨Z2742,Z6839,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z355 16),(R Z4198 u79 79),(R Z7722 u64 64),(R u16 Z355 16)⟩,⟨Z1322,(R Z5222 u79 79),Z1322,Z1322⟩,⟨Z2164,(R Z6354 u88 88),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6979 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z564 u79 79),Z4444,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1442,Z5449,Z1442,Z1442⟩,⟨Z2286,Z6512,Z2286,Z2286⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩,⟨⟨Z908,Z4701,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5763 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2498 49),(R Z6719 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7519,(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4773 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1751,Z5966,Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6757,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,(R Z3983 u79 79),(R (R Z7642 u64 64) u88 88),Z189⟩,⟨Z1161,(R Z4935 u79 79),Z1161,Z1161⟩,⟨(R u104 Z1954 104),Z6162,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2804 63),(R Z6873 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4236 u79 79),Z7761,(R u65 Z441 65)⟩,⟨Z1358,(R Z5249 u79 79),Z1358,Z1358⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨(R u60 Z3066 60),(R Z7026 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5543 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6568 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,Z7243,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7554,(R u65 Z62 65)⟩,⟨(R u20 Z1004 20),Z4815,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1813 u103 103),Z6008,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6801,Z2574,Z2574⟩⟩,⟨⟨Z276,Z4028,(R (R Z7672 u64 64) u88 88),Z276⟩,⟨(R u20 Z1202 20),Z5005,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6214,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6896,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4334,(R Z7793 u64 64),(R Z506 u78 78)⟩,⟨Z1392,(R Z5271 u79 79),Z1392,Z1392⟩,⟨Z2239,Z6444,Z2239,Z2239⟩,⟨Z3195,(R Z7106 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4548,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5610,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6636,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3536,(R Z7286 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3789,Z7579,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4844,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1845 104),Z6058,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2616 113),(R Z6822 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z4084,(R Z7696 u64 64),Z321⟩,⟨(R u93 Z1281 93),Z5049,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2139,Z6266,Z2139,Z2139⟩,⟨Z2965,Z6956,Z2965,Z2965⟩⟩,⟨⟨Z541,Z4402,(R Z7839 u64 64),Z541⟩,⟨(R u60 Z1417 60),(R Z5301 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),(R Z6482 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7144 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z802 16),Z4616,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5682 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2397 45),Z6682,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3574,(R Z7341 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7616,Z141⟩,⟨Z1120,Z4884,Z1120,Z1120⟩,⟨(R u104 Z1862 104),Z6120,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2752,Z6844,Z2752,Z2752⟩⟩,⟨⟨(R u16 Z361 16),(R Z4206 u79 79),(R Z7732 u64 64),(R u16 Z361 16)⟩,⟨Z1329,(R Z5226 u79 79),Z1329,Z1329⟩,⟨Z2174,Z6366,Z2174,Z2174⟩,⟨(R u60 Z3009 60),Z6987,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,Z4452,Z568,Z568⟩,⟨(R (R Z1463 u84 84) u124 124),Z5468,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6520,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3373,Z7202,Z3373,Z3373⟩⟩,⟨⟨(R Z930 u84 84),(R Z4734 u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5774,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,Z7496,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,Z7524,(R u65 Z30 65)⟩,⟨(R u20 Z992 20),(R Z4777 u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R Z6763 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3992,(R Z7647 u88 88),(R Z193 u84 84)⟩,⟨Z1171,Z4960,Z1171,Z1171⟩,⟨Z1969,Z6182,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R Z6880 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4248 u79 79),(R Z7768 u64 64),(R u14 Z471 14)⟩,⟨Z1368,(R Z5253 u79 79),Z1368,Z1368⟩,⟨Z2215,Z6416,Z2215,Z2215⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7033 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z606,(R Z4522 u103 103),Z606,Z606⟩,⟨(R u93 Z1496 93),(R Z5560 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7559,(R u65 Z66 65)⟩,⟨(R u20 Z1008 20),Z4821,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z6806 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z289,Z4043,(R (R Z7677 u64 64) u88 88),Z289⟩,⟨(R u20 Z1207 20),Z5014,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6232 u64 64),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u113 Z2921 113),Z6911,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4342,Z7818,(R Z510 u78 78)⟩,⟨Z1396,(R Z5278 u79 79),Z1396,Z1396⟩,⟨Z2243,(R Z6454 u88 88),Z2243,Z2243⟩,⟨Z3207,(R Z7115 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4566,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1528 93),Z5620,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6654,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3546,Z7309,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨Z1096,Z4852,Z1096,Z1096⟩,⟨(R u104 Z1850 104),Z6068,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6827 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z347 u79 79),Z4096,Z7703,(R Z347 u79 79)⟩,⟨(R u93 Z1293 93),(R Z5211 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨Z2991,Z6965,Z2991,Z2991⟩⟩,⟨⟨Z548,Z4424,Z7844,Z548⟩,⟨(R u60 Z1423 60),Z5422,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2270,(R (R Z6490 u64 64) u88 88),Z2270,Z2270⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5700,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6704,Z2435,Z2435⟩,⟨Z3593,Z7368,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3879,(R Z7622 u64 64),Z159⟩,⟨Z1140,Z4896,Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z6128,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2762 120),Z6851,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4211 u79 79),Z7737,(R u16 Z370 16)⟩,⟨Z1336,(R Z5230 u79 79),Z1336,Z1336⟩,⟨Z2179,Z6380,Z2179,Z2179⟩,⟨Z3045,Z6995,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z572 16),Z4474,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z6534,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3386,Z7208,Z3386,Z3386⟩⟩,⟨⟨Z934,Z4740,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6730 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z7501 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7507 u88 88),(R u65 Z19 65)⟩,⟨Z962,Z4745,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5855,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6741,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3884,(R Z7631 u64 64),Z174⟩,⟨Z1146,(R Z4926 u79 79),Z1146,Z1146⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u120 Z2775 120),Z6864,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4220 u79 79),Z7751,(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,(R Z5238 u79 79),Z1349,Z1349⟩,⟨Z2185,Z6392,Z2185,Z2185⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7008 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4493,Z580,Z580⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7224,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7536,(R u1 Z36 1)⟩,⟨(R u20 Z997 20),Z4800,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6778 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z4004,(R Z7655 u88 88),Z244⟩,⟨Z1193,Z4974,Z1193,Z1193⟩,⟨(R Z1999 u40 40),Z6194,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2871 120),Z6887,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z488,Z4324,(R Z7781 u64 64),Z488⟩,⟨Z1382,(R Z5261 u79 79),Z1382,Z1382⟩,⟨Z2229,Z6430,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7064,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),Z4531,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),Z5579,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3508,Z7273,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7569 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1015 20),Z4832,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6813,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4066,(R Z7685 u88 88),(R Z298 u78 78)⟩,⟨Z1254,Z5027,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z6248 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z6947 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4362,Z7825,Z518⟩,⟨Z1410,(R (R Z5286 u79 79) u103 103),Z1410,Z1410⟩,⟨(R u60 Z2250 60),(R Z6468 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7125,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z785 16),Z4584,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6664,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,(R Z7320 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,Z7598,(R u65 Z125 65)⟩,⟨Z1109,(R Z4860 u103 103),Z1109,Z1109⟩,⟨(R u104 Z1855 104),Z6084,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4115,(R Z7717 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1315,(R Z5216 u79 79),Z1315,Z1315⟩,⟨Z2159,(R Z6292 u64 64),Z2159,Z2159⟩,⟨(R Z2996 u124 124),(R Z6975 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4434,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5437,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2279,Z6500,Z2279,Z2279⟩,⟨Z3335,(R Z7169 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z883,Z4668,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5736,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u104 Z2475 104),Z6715,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3615,Z7390,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7513,(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R Z4770 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z5960,Z1735,Z1735⟩,⟨Z2522,(R Z6747 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z182,Z3976,(R Z7638 u88 88),Z182⟩,⟨Z1154,(R Z4930 u79 79),Z1154,Z1154⟩,⟨(R Z1948 u40 40),Z6154,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,Z6870,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),(R Z4231 u79 79),Z7755,(R u1 Z420 1)⟩,⟨Z1355,(R Z5245 u79 79),Z1355,Z1355⟩,⟨Z2189,(R Z6402 u88 88),Z2189,Z2189⟩,⟨(R u60 Z3060 60),Z7020,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z593,Z4506,Z593,Z593⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6562,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,Z7239,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7549,(R u1 Z43 1)⟩,⟨(R u20 Z1001 20),Z4808,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6797,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4015,(R Z7669 u88 88),Z263⟩,⟨(R Z1198 u88 88),Z4997,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2069 104),Z6208,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6892,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z500,Z4331,(R Z7786 u64 64),Z500⟩,⟨Z1388,(R Z5268 u79 79),Z1388,Z1388⟩,⟨Z2236,Z6438,Z2236,Z2236⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7095 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6630,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3527,(R Z7282 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7575 u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z4839,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z6052,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z6818 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z4079,Z7690,Z309⟩,⟨(R u29 Z1266 29),Z5037,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z6256,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z6952,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z533,Z4394,(R Z7832 u64 64),Z533⟩,⟨Z1414,(R Z5293 u79 79),Z1414,Z1414⟩,⟨(R u60 Z2256 60),(R Z6476 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3305 120),Z7131,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4602,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5667,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6674,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3569,(R Z7336 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,Z7613,(R u65 Z129 65)⟩,⟨Z1117,Z4874,Z1117,Z1117⟩,⟨Z1859,Z6106,Z1859,Z1859⟩,⟨Z2743,Z6841,Z2743,Z2743⟩⟩,⟨⟨Z356,(R Z4200 u79 79),Z7725,Z356⟩,⟨Z1323,(R Z5223 u79 79),Z1323,Z1323⟩,⟨Z2165,(R Z6356 u88 88),Z2165,Z2165⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6981 u64 64) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨(R Z2289 u124 124),Z6514,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨(R Z1654 u88 88),Z5768,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z6721,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,Z7492,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7520,(R u65 Z27 65)⟩,⟨Z988,(R Z4774 u79 79),Z988,Z988⟩,⟨Z1753,Z5968,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6758,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3984 u79 79),(R Z7643 u88 88),(R Z190 u84 84)⟩,⟨Z1167,Z4953,Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z6164,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2805 63),Z6875,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z455,(R Z4245 u79 79),(R Z7762 u64 64),Z455⟩,⟨Z1359,(R (R Z5250 u79 79) u103 103),Z1359,Z1359⟩,⟨Z2209,Z6410,Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z7027,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z600,Z4518,Z600,Z600⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6574,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7247 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7555,(R u65 Z63 65)⟩,⟨(R u20 Z1005 20),Z4816,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1814 u103 103),Z6010,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6803,Z2575,Z2575⟩⟩,⟨⟨Z277,Z4031,(R Z7673 u88 88),Z277⟩,⟨Z1203,Z5006,Z1203,Z1203⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6218,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2893,Z6897,Z2893,Z2893⟩⟩,⟨⟨(R Z507 u78 78),Z4336,Z7794,(R Z507 u78 78)⟩,⟨Z1393,(R Z5272 u79 79),Z1393,Z1393⟩,⟨Z2240,(R Z6448 u64 64),Z2240,Z2240⟩,⟨Z3197,(R Z7111 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z729 16),Z4555,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),Z5612,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6644,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3538,(R Z7291 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7582,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4849,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6823 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z323,Z4087,Z7698,Z323⟩,⟨(R u93 Z1286 93),(R Z5208 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2140,Z6270,Z2140,Z2140⟩,⟨Z2978,Z6957,Z2978,Z2978⟩⟩,⟨⟨Z542,Z4404,Z7840,Z542⟩,⟨(R u20 Z1418 20),(R Z5305 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2262 60),(R Z6484 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3318,Z7152,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5685 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6684,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3575,(R (R Z7342 u64 64) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3876,Z7618,Z150⟩,⟨Z1121,Z4887,Z1121,Z1121⟩,⟨(R u104 Z1863 104),(R Z6122 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,(R Z6847 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u16 Z364 16),(R Z4207 u79 79),Z7734,(R u16 Z364 16)⟩,⟨Z1330,(R (R Z5227 u79 79) u103 103),Z1330,Z1330⟩,⟨Z2176,Z6368,Z2176,Z2176⟩,⟨(R u63 Z3011 63),(R Z6991 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z569,Z4462,Z569,Z569⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5473 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2294 u124 124),Z6524,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3375,(R Z7203 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z931 u84 84),Z4736,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5781,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6726,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,Z7498,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,Z7528,(R u65 Z31 65)⟩,⟨(R u20 Z993 20),(R Z4778 u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1760,(R Z5982 u88 88),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3994,(R Z7649 u88 88),(R u1 Z195 1)⟩,⟨Z1172,Z4961,Z1172,Z1172⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),Z6881,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4314,Z7776,(R u14 Z472 14)⟩,⟨Z1370,(R Z5256 u79 79),Z1370,Z1370⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R (R u60 Z3074 60) u64 64),Z7034,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z607,(R Z4524 u103 103),Z607,Z607⟩,⟨(R u93 Z1497 93),(R Z5561 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6582,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7564,(R u65 Z67 65)⟩,⟨(R u20 Z1009 20),Z4824,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,Z6020,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4054 u79 79),(R Z7679 u88 88),(R Z294 u78 78)⟩,⟨(R u20 Z1212 20),Z5015,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6238,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u113 Z2933 113),Z6914,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4346,Z7820,(R Z511 u78 78)⟩,⟨Z1406,(R Z5279 u79 79),Z1406,Z1406⟩,⟨Z2244,(R Z6456 u88 88),Z2244,Z2244⟩,⟨Z3208,(R Z7116 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4568,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1530 93),(R Z5627 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3548,Z7311,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7588,(R u65 Z115 65)⟩,⟨Z1098,Z4853,Z1098,Z1098⟩,⟨(R u104 Z1851 104),Z6074,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6828 u64 64) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4101,(R Z7704 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨Z1304,(R Z5212 u79 79),Z1304,Z1304⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨Z2992,Z6966,Z2992,Z2992⟩⟩,⟨⟨Z554,Z4426,Z7846,Z554⟩,⟨(R u60 Z1426 60),(R Z5423 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2272,(R (R Z6492 u64 64) u88 88),Z2272,Z2272⟩,⟨Z3323,Z7158,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4654,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6708 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3594,Z7377,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3880,Z7625,(R u20 Z160 20)⟩,⟨(R Z1142 u88 88),(R Z4922 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z6130,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),Z6852,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z380,(R Z4212 u79 79),Z7739,Z380⟩,⟨Z1344,(R Z5233 u79 79),Z1344,Z1344⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7000 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,(R Z4482 u103 103),Z574,Z574⟩,⟨(R u29 Z1474 29),Z5479,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6536,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3388,Z7209,Z3388,Z3388⟩⟩,⟨⟨Z936,Z4741,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5830 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6735,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R Z7502 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7509 u88 88),(R u65 Z20 65)⟩,⟨Z979,Z4746,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6742,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3885,(R Z7633 u88 88),Z176⟩,⟨(R Z1147 u88 88),(R Z4927 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z6867,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z406,(R (R Z4223 u79 79) u103 103),Z7752,Z406⟩,⟨Z1352,(R Z5240 u79 79),Z1352,Z1352⟩,⟨Z2186,Z6394,Z2186,Z2186⟩,⟨(R u60 Z3054 60),Z7016,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4494,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,(R Z7235 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7537,(R u1 Z39 1)⟩,⟨(R u20 Z998 20),Z4802,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1770,Z5992,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z4006,(R (R Z7659 u64 64) u88 88),Z247⟩,⟨(R Z1195 u88 88),Z4977,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2001 u40 40),Z6198,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6888,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z489,Z4326,Z7782,Z489⟩,⟨Z1383,(R Z5262 u79 79),Z1383,Z1383⟩,⟨Z2231,Z6432,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z615,Z4532,Z615,Z615⟩,⟨(R u29 Z1502 29),Z5589,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6594,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3509,Z7275,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R Z7571 u88 88),Z87⟩,⟨Z1042,Z4833,Z1042,Z1042⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6815,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4070,(R (R Z7686 u64 64) u88 88),(R Z299 u78 78)⟩,⟨(R u29 Z1255 29),(R Z5030 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6250,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2947 60),Z6948,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z519,Z4370,(R Z7826 u64 64),Z519⟩,⟨Z1411,(R (R Z5287 u79 79) u103 103),Z1411,Z1411⟩,⟨(R u60 Z2252 60),(R Z6470 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7127 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4591 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 Z1554 29),Z5654,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),Z6666,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,Z7325,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,Z7599,(R u65 Z126 65)⟩,⟨Z1111,Z4862,Z1111,Z1111⟩,⟨(R u104 Z1856 104),Z6086,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2731,Z6834,Z2731,Z2731⟩⟩,⟨⟨Z353,(R Z4194 u79 79),Z7720,Z353⟩,⟨Z1317,(R Z5217 u79 79),Z1317,Z1317⟩,⟨Z2161,Z6350,Z2161,Z2161⟩,⟨(R Z2998 u124 124),(R Z6976 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,(R Z4438 u103 103),Z562,Z562⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5438,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2281,Z6508,Z2281,Z2281⟩,⟨Z3337,(R Z7171 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z894 20),Z4675,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1639,Z5738,Z1639,Z1639⟩,⟨(R u104 Z2478 104),Z6717,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3617,(R Z7397 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7516,(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R Z4771 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6748,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,(R Z3981 u79 79),(R Z7640 u88 88),Z185⟩,⟨Z1155,(R Z4931 u79 79),Z1155,Z1155⟩,⟨Z1949,Z6156,Z1949,Z1949⟩,⟨(R u63 Z2801 63),Z6871,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4234 u79 79),Z7757,(R u1 Z421 1)⟩,⟨Z1356,(R Z5247 u79 79),Z1356,Z1356⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨(R u60 Z3061 60),(R Z7021 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4508,Z594,Z594⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,Z7241,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7550,(R u1 Z44 1)⟩,⟨(R u20 Z1002 20),Z4811,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1811,Z6004,Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6799,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4019 u103 103),(R Z7670 u88 88),(R u14 Z267 14)⟩,⟨(R Z1199 u88 88),Z5003,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6210,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6894,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z501,Z4332,Z7789,Z501⟩,⟨Z1390,(R (R Z5269 u79 79) u103 103),Z1390,Z1390⟩,⟨Z2237,Z6440,Z2237,Z2237⟩,⟨(R (R Z3182 u61 61) u64 64),Z7100,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5603,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6632,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3528,Z7284,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7576 u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4840,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R Z6054 u88 88),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z6819 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z310,Z4080,Z7691,Z310⟩,⟨(R u29 Z1267 29),Z5042,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,Z6258,Z2133,Z2133⟩,⟨(R u60 Z2961 60),Z6953,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z534,Z4396,Z7835,Z534⟩,⟨(R u20 Z1415 20),(R Z5296 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2258 60),(R Z6478 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3306,Z7138,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4603,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1564 29),Z5675,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6678,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,(R Z7337 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,Z7614,(R u65 Z130 65)⟩,⟨Z1118,(R Z4881 u103 103),Z1118,Z1118⟩,⟨Z1860,Z6114,Z1860,Z1860⟩,⟨Z2744,Z6842,Z2744,Z2744⟩⟩,⟨⟨(R u16 Z358 16),(R Z4202 u79 79),Z7730,(R u16 Z358 16)⟩,⟨Z1327,(R Z5224 u79 79),Z1327,Z1327⟩,⟨Z2170,Z6358,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6985,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z566 16),Z4450,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1451,Z5459,Z1451,Z1451⟩,⟨(R Z2291 u124 124),Z6516,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3353,Z7183,Z3353,Z3353⟩⟩,⟨⟨Z927,Z4703,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5769,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6722,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,Z7494,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨(R u20 Z990 20),(R Z4775 u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6759,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3990,(R Z7645 u88 88),(R Z191 u84 84)⟩,⟨Z1169,Z4955,Z1169,Z1169⟩,⟨(R u104 Z1963 104),Z6170,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2807 63),Z6876,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z459,(R Z4246 u79 79),(R Z7765 u64 64),Z459⟩,⟨Z1360,(R Z5251 u79 79),Z1360,Z1360⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R u60 Z3068 60),Z7029,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z601,Z4519,Z601,Z601⟩,⟨(R u93 Z1494 93),Z5554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7556 u64 64),(R u65 Z64 65)⟩,⟨(R u20 Z1006 20),Z4819,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1815,Z6012,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6804,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z4032,(R Z7675 u88 88),Z285⟩,⟨Z1204,Z5007,Z1204,Z1204⟩,⟨(R u104 Z2074 104),Z6224,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2895 49),Z6899,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4338 u103 103),(R Z7795 u64 64),(R Z508 u78 78)⟩,⟨Z1394,(R Z5275 u79 79),Z1394,Z1394⟩,⟨Z2241,(R Z6450 u88 88),Z2241,Z2241⟩,⟨Z3205,(R Z7112 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z750 u13 13),Z4556,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5618,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2356 109),Z6648,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,Z7307,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z7583,(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4850,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨Z2628,(R Z6824 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z329,Z4094,Z7699,Z329⟩,⟨(R u93 Z1287 93),(R Z5209 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨Z2982,(R Z6958 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z546,Z4414,(R Z7841 u64 64),Z546⟩,⟨(R u60 Z1420 60),Z5418,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2264,(R Z6486 u88 88),Z2264,Z2264⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4631 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5688,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2409 109),Z6694,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7356,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z156,Z3877,Z7620,Z156⟩,⟨Z1127,Z4889,Z1127,Z1127⟩,⟨Z1864,(R Z6124 u88 88),Z1864,Z1864⟩,⟨Z2754,Z6849,Z2754,Z2754⟩⟩,⟨⟨Z365,(R Z4208 u79 79),Z7735,Z365⟩,⟨Z1333,(R Z5228 u79 79),Z1333,Z1333⟩,⟨Z2177,Z6374,Z2177,Z2177⟩,⟨(R u63 Z3018 63),Z6992,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z570 16),Z4464,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5474,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z6528,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3384,Z7205,Z3384,Z3384⟩⟩,⟨⟨(R Z932 u84 84),Z4737,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1659,(R Z5791 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6728,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,Z7499,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,Z7532,(R u65 Z32 65)⟩,⟨(R u20 Z994 20),(R Z4779 u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1761,(R Z5984 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6772,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3995,(R (R Z7651 u64 64) u88 88),(R u65 Z221 65)⟩,⟨Z1173,Z4968,Z1173,Z1173⟩,⟨Z1989,(R Z6186 u88 88),Z1989,Z1989⟩,⟨(R u120 Z2867 120),(R Z6882 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4316,Z7777,(R u14 Z476 14)⟩,⟨Z1374,(R Z5258 u79 79),Z1374,Z1374⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7035 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,Z4526,Z611,Z611⟩,⟨(R u93 Z1498 93),(R Z5564 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6584,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7565 u64 64),(R u65 Z68 65)⟩,⟨(R u20 Z1011 20),Z4828,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1821,Z6024,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6809,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4055 u79 79),(R Z7680 u88 88),(R Z295 u78 78)⟩,⟨(R u20 Z1213 20),Z5016,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6918,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4347,Z7821,Z512⟩,⟨Z1407,(R Z5280 u79 79),Z1407,Z1407⟩,⟨(R u60 Z2245 60),(R Z6458 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,(R (R Z7117 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4571,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z6658,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3550,Z7313,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,Z7590,(R u65 Z116 65)⟩,⟨Z1099,Z4854,Z1099,Z1099⟩,⟨Z1852,Z6078,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z6829,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4103,Z7712,(R Z349 u103 103)⟩,⟨Z1307,(R Z5213 u79 79),Z1307,Z1307⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨(R Z2993 u124 124),(R Z6970 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,Z4428,(R Z7848 u64 64),Z558⟩,⟨(R u20 Z1427 20),Z5425,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2273,Z6494,Z2273,Z2273⟩,⟨Z3325,Z7160,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4655,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2466 104),(R Z6712 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3596,Z7378,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3881,Z7628,(R u20 Z161 20)⟩,⟨(R Z1143 u88 88),(R Z4923 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z6132,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2771 120),Z6854,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4215 u79 79),(R Z7740 u64 64),(R u104 Z383 104)⟩,⟨Z1345,(R Z5235 u79 79),Z1345,Z1345⟩,⟨Z2182,Z6384,Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),Z7002,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4486,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),(R Z5483 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6542,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3417,Z7210,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z941 20),Z4742,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5838,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6736 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,(R Z7503 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29382 ok29382)
