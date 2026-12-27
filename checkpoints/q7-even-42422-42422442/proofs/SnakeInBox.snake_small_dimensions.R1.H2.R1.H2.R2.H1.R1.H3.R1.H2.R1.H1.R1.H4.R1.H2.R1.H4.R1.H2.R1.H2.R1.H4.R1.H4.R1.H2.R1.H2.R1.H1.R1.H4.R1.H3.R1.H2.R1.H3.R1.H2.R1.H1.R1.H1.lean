import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s38269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 127552879132686) (lf 57349)) (node (lf 119307280490633) (lf 107214463893556) (lf 119307280490633) (lf 119307280490633)) (node (lf 1035945575395639430) (lf 918821190503039006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549))) (node (node (lf 13355835527) (lf 3342711) (lf 114361557975096) (lf 13355835527)) (node (lf 11745419399) (lf 7822122127965194256400) (lf 11745419399) (lf 11745419399)) (node (lf 7449665551) (lf 954875282731991116) (lf 7449665551) (lf 7449665551)) (node (lf 909419) (lf 1130517866820010022) (lf 909419) (lf 909419))) (node (node (lf 2080497671) (lf 810737553325326360) (lf 8560226106682844512324) (lf 2080497671)) (node (lf 101716973625493) (lf 7895918115857467949080) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1130484879457419272) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577667257) (lf 1071965573368102982) (lf 16577667257) (lf 16577667257))) (node (node (lf 99516339626131) (lf 11677491246) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 864785696924631068) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1130485979371716622) (lf 1728667) (lf 1728667)) (node (lf 3326231) (lf 6789077433839769534472) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3424599) (lf 134150351650836) (lf 1138823)) (node (lf 10478020865789331144716) (lf 954868685058244672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259970569) (lf 105564793733166) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 16845930564) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 3539327) (lf 17181491270) (lf 83572078723204)) (node (lf 1062952877763674252) (lf 116557896908816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 963865983540854830) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153052362330144976) (lf 138001997414448) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 1153049061915164752) (lf 9346855575561)) (node (lf 855785096216887446) (lf 954857689203769368) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153055660596461752) (lf 1130537660848177232) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564847) (lf 8264952078723155656732) (lf 1564847) (lf 1564847)) (node (lf 193520556769360) (lf 1130533258372415502) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 1153012773199069192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 101165136543766) (lf 2483134469)) (node (lf 855771350710796430) (lf 123158389325896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928551710789) (lf 123158187999296) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 16846323828) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 783705504496336912) (lf 17181884534) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 7084360451406527102992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 7896125296833490157620) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 1130533261190987832) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697059469) (lf 878307490923020316) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 7527136356769936703512) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 1099005862830047336) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171548823) (lf 11543314499) (lf 118208171548823) (lf 118208171548823)) (node (lf 565315) (lf 105563719991326) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 882790749048438804) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195187) (lf 7969885227341442498568) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 101166076067876) (lf 1006706695)) (node (lf 1315106070263537698) (lf 83572547584016) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306155323533) (lf 963865989312331822) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 963849490866397200) (lf 140750776483888) (lf 112710479093893)) (node (lf 1482805) (lf 774704908015468568) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 963886874261880904) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684411689229664342) (lf 1071964473856475204) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 711654507863588892) (lf 2056383) (lf 2056383)) (node (lf 14564368537) (lf 936833944040112140) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1152998479547695112) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 878307492130979886) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377247941) (lf 783713201413275678) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 10403102742) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 114358605185036) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 1153035863346249742) (lf 90119)) (node (lf 972878684850667668) (lf 954862087988478004) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 40136939708425) (lf 7896125284738862252062) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 140754333909014) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3375485) (lf 108864805060676) (lf 1122313)) (node (lf 11745468587) (lf 6641539514444890226704) (lf 11745468587) (lf 11745468587)) (node (lf 1504262754050555918) (lf 1008923975818674262) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16040911023) (lf 1130531060959739942) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365063) (lf 864774695835664408) (lf 1153040265016705092) (lf 87420906365063)) (node (lf 134702322458773) (lf 98966247473176) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 738675560167014408) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580633) (lf 1130538759688732742) (lf 16443580633) (lf 16443580633))) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992669) (lf 963864888726962204) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 747682759824424974) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 9127198728) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3293529) (lf 7969822183543728963604) (lf 1204363)) (node (lf 103914386137229) (lf 963875879145463872) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 13959299099) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033271307) (lf 734170311808974864) (lf 17181573200) (lf 5033271307)) (node (lf 26941189349415) (lf 810742500590780432) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 7896161322331974303790) (lf 15101206673) (lf 15101206673)) (node (lf 140753462165712) (lf 138003205521456) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 44531361898505) (lf 13087506460) (lf 1153052360986968152) (lf 44531361898505)) (node (lf 1107989974287171734) (lf 7084333434206809341976) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804116066455) (lf 1130531058946473992) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502318700) (lf 1044953871208480856) (lf 25502318700) (lf 25502318700))) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (node (lf 35738356228145) (lf 7896071240443822080028) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556769360) (lf 140754333843470) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 1044909887320358920) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 118757322850326) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1008918473160097859) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 15033172040) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 2097403) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 878300893047848976) (lf 140748494602276) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 8264952072126085890064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 918839882200711232) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724904574675183108148) (lf 140754334187576) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936828446616682632) (lf 954852741669879836) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 499739) (lf 918817891968155672) (lf 499739) (lf 499739)) (node (lf 48933972287513) (lf 10403020812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1130534364192292972) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 112161729380419) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 936833944576983060) (lf 843843) (lf 843843)) (node (lf 3277113) (lf 8560226073697495678984) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 11140464678) (lf 1543626759)) (node (lf 125906229502117) (lf 7084234350616960499728) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 918833291573428276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 734172511369134104) (lf 140751984590896) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 7526974227183351070744) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 8265105227498765598796) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 1107993270875504708) (lf 2023655) (lf 2023655))) (node (node (lf 46731190509587) (lf 918821190502998046) (lf 46731190509587) (lf 46731190509587)) (node (lf 1400987) (lf 8264852999531353325596) (lf 1400987) (lf 1400987)) (node (lf 190221015138330) (lf 1044920335097200652) (lf 190221015138330) (lf 190221015138330)) (node (lf 3178765) (lf 8559928836122088685576) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 918829992434565166) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026932878448541828) (lf 8264925058224903012382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 747682760361295894) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 7969876222341210996748) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 7969669061156398088212) (lf 286739)) (node (lf 1269787) (lf 1008905279020367907) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 12081004596) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 11141341222) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143286557491204) (lf 3506557) (lf 130855037943876) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 7822131135164449013776) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 8264952088618760306734) (lf 6510223437) (lf 6510223437)) (node (lf 16040960209) (lf 1098969578946330662) (lf 16040960209) (lf 16040960209))) (node (node (lf 96217938911367) (lf 107212584845336) (lf 1153035867104346182) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 116558433779736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 137997836484616) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248886969) (lf 972891879123910736) (lf 17248886969) (lf 17248886969))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592287) (lf 7527055294175667142684) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 891797947900542990) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 114358336749576) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3473755) (lf 8560172037099036901396) (lf 1597587)) (node (lf 990895282651873428) (lf 112155286896707) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 876619) (lf 112162266251316) (lf 876619) (lf 876619)) (node (lf 6912794663) (lf 14496784472) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 734173610343907344) (lf 17181638744) (lf 13624254603)) (node (lf 61026184060967) (lf 954857688666898448) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718232147) (lf 7527136372163099492404) (lf 7718232147) (lf 7718232147)) (node (lf 7852679251) (lf 130852286480432) (lf 7852679251) (lf 7852679251))) (node (node (lf 44533509398541) (lf 783712101566103580) (lf 44533509398541) (lf 44533509398541)) (node (lf 171527639564312) (lf 7895990173451506008088) (lf 171527639564312) (lf 171527639564312)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986864191) (lf 1130534362850115672) (lf 7986864191) (lf 7986864191))) (node (node (lf 47830836371463) (lf 98967589650467) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047669808) (lf 963856087936204828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890961617) (lf 10403086356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162411) (lf 7969822176946659196936) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 891795194289455126) (lf 13221568645)) (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 12248998395249496195084) (lf 117661971955796) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1621353597059760200) (lf 828752501791981604) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835723) (lf 878307490117713936) (lf 1153030367398641702) (lf 112711552835723)) (node (lf 1466419) (lf 8265006115321614434320) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7822338327135587500096) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547861) (lf 936856480001851419) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941221000) (lf 1008892084880957468) (lf 114358941221000) (lf 114358941221000)) (node (lf 1564861) (lf 7896161310237346398232) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 1130494775330652172) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 1108016360619688046) (lf 3326211) (lf 3326211))) (node (node (lf 118208171532423) (lf 117659287601187) (lf 118208171532423) (lf 118208171532423)) (node (lf 1613893) (lf 864785697058848798) (lf 1613893) (lf 1613893)) (node (lf 548899) (lf 1044920335634071572) (lf 548899) (lf 548899)) (node (lf 3522875) (lf 1153049057083326472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3228021) (lf 13153894448) (lf 4764917767)) (node (lf 1026915284114751620) (lf 7895891089861657165840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 105564659580992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 1130538757407031332) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582788) (lf 711652308504789016) (lf 7969885253729721565240) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 86871619387416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 138001057775643) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 140754334285892) (lf 16577896681) (lf 16577896681))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 6789068426640514777096) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028832560988180) (lf 1008901984982138926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5839069255) (lf 7822230222052832739358) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8707836057283482812428) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 108861583835156) (lf 1138821)) (node (lf 1302683) (lf 105557948653632) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 14228488276) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 12349300792) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 3408255) (lf 127556637229126) (lf 84122371432581)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 7896071250339426730030) (lf 6510223377) (lf 6510223377)) (node (lf 17248919785) (lf 140754334040102) (lf 17248919785) (lf 17248919785))) (node (node (lf 783713206245908618) (lf 963859940656201752) (lf 1153052359779008582) (lf 783713206245908618)) (node (lf 12416508055) (lf 810742501127651352) (lf 12416508055) (lf 12416508055)) (node (lf 119311441748119) (lf 1130511267736879112) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913526968) (lf 1130533262801600592) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117110136283269) (lf 13691805772) (lf 117110136283269) (lf 117110136283269)) (node (lf 516127) (lf 7084360458003596869660) (lf 516127) (lf 516127)) (node (lf 15101321375) (lf 972862741193359374) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 130851011411976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8560262109091584475156) (lf 1409359877)) (node (lf 1288063580369010710) (lf 116561319460936) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15772246155) (lf 12885491776) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 15838961772) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 94568939913232) (lf 135255768875116) (lf 15944059559947)) (node (lf 91277957943850287122137102) (lf 783705504831881232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309199059) (lf 918833285130944564) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 891813891691561016) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750796) (lf 810733699330375708) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953526425) (lf 7527082313574408159256) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348821) (lf 140746615382024) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652350) (lf 140754334449752) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10268893331) (lf 105564659515427) (lf 10268893331) (lf 10268893331)) (node (lf 140750441922748) (lf 8265105201110486532124) (lf 140750441922748) (lf 140750441922748)) (node (lf 9445746397716005191888) (lf 747682760227078164) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211569) (lf 7969876220142187741192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 1153035863883120662) (lf 11074183301)) (node (lf 1400995) (lf 1008923970718318627) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 864786797510000686) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908965) (lf 891802896575283236) (lf 1908965) (lf 1908965))) (node (node (lf 95118293082253) (lf 918841536031588368) (lf 972885277557686320) (lf 95118293082253)) (node (lf 16308936883) (lf 7822338300747308433424) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623764) (lf 8265096213702441074752) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1103514964915290292) (lf 1130522266879852612) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 107213927727134) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 774706007795548188) (lf 2056381) (lf 2056381)) (node (lf 123709622509721) (lf 882790748511567884) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 7231754255613330292744) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 123158389948512) (lf 1253401) (lf 1253401)) (node (lf 97926681115943860034904130) (lf 963864888861179934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1130534358286712852) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 78074720927756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3228023) (lf 15570108464) (lf 11208302727)) (node (lf 1324083581831888902) (lf 6420169578360718196752) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5436399631) (lf 1008911881190768704) (lf 5436399631) (lf 5436399631)) (node (lf 15906676909) (lf 1130511269750145062) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603766799) (lf 94568201084952) (lf 7969885260326791331908) (lf 25840603766799)) (node (lf 134702591025331) (lf 7084261376612771282968) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 1130480481410842632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001689) (lf 1130522267014070342) (lf 17249001689) (lf 17249001689))) (node (node (lf 83418980840614172431630340) (lf 1008893184392585246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074909) (lf 117658213859356) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1130538755796418572) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 7969660047360073564168) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462601) (lf 864790088998453300) (lf 101715094462601) (lf 101715094462601)) (node (lf 126458200121538) (lf 7527136360068471586846) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258149) (lf 936833944711200790) (lf 7047258149) (lf 7047258149)) (node (lf 3457353) (lf 107761669537806) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 129751902421006) (lf 155653)) (node (lf 119309428007049) (lf 918833285130780707) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120453701) (lf 954849988058873886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130534358420930582) (lf 7852564517) (lf 7852564517))) (node (node (lf 11208417415) (lf 3449251) (lf 118759604551736) (lf 11208417415)) (node (lf 15503581351) (lf 86871082516496) (lf 15503581351) (lf 15503581351)) (node (lf 1504262754050588742) (lf 963882481986748492) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 909415) (lf 972868789379727398) (lf 909415) (lf 909415))) (node (node (lf 3154370575) (lf 810731500307120152) (lf 1153035866970128452) (lf 3154370575)) (node (lf 134702591025317) (lf 8264852997332330070040) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 698140414741495816) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985321) (lf 1130534361642156102) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670547) (lf 13087653934) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 94568469561372) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 10403037198) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 7969669054559328321544) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3473751) (lf 17181081620) (lf 1204359)) (node (lf 1279038238836817932) (lf 954868679756505152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57730333810761) (lf 11677532206) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 13288128539) (lf 7047274567) (lf 7047274567))) (node (node (lf 83572548509830) (lf 107214061027363) (lf 118761215164496) (lf 83572548509830)) (node (lf 8707709974640019669132) (lf 117657408552976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206733) (lf 7822338317239982850094) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198504) (lf 114359611818032) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 26939175854093) (lf 10469269532) (lf 1153052360450097232) (lf 26939175854093)) (node (lf 1107989974287270054) (lf 963864888458526744) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116164807) (lf 972862740790706184) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1130538760359821392) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 15033172003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564831) (lf 864776895194464284) (lf 1564831) (lf 1564831)) (node (lf 193520556769360) (lf 1071941932995690510) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 882780298319101960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 107762206408726) (lf 4630618117)) (node (lf 999886538786652302) (lf 954875276826345539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 42336231399437) (lf 13690830920) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 16846340214) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797105876965343236) (lf 810727101253836816) (lf 6789149506826970382372) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 810727102596153360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 8265060178308352278580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564565) (lf 1130534360702631992) (lf 7852564565) (lf 7852564565))) (node (node (lf 114908697059465) (lf 85766739353628) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 1130484879725854732) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 1130537662458789992) (lf 3162371) (lf 3162371))) (node (node (lf 10268893319) (lf 13087637576) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 10603790366) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 1130511268542185492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424565) (lf 8560181037701221892104) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 107763145932836) (lf 1543577607)) (node (lf 1315106069256880132) (lf 774702708455309328) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306960629957) (lf 1008901985586118702) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1130531060825522212) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 963877532305375248) (lf 140751447654448) (lf 112711552835717)) (node (lf 31339638579221) (lf 6420169582758764707864) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 1008923970718318664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1130534361507938372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 7526983236581629083676) (lf 1466539) (lf 1466539)) (node (lf 15101272217) (lf 1130517865075179532) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 78074452492296) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 95668450951214) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 7527055295275178770462) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 118756651761676) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 1153040261392826382) (lf 155655)) (node (lf 7969822186296669536392) (lf 963869282075574307) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 48933703852103) (lf 8265096195010743402526) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 11006148635) (lf 15638241477) (lf 15638241477))) (node (node (lf 40133852274697) (lf 3391869) (lf 114362363281476) (lf 40133852274697)) (node (lf 11611234443) (lf 7084261372214724771856) (lf 11611234443) (lf 11611234443)) (node (lf 1504262753647902734) (lf 7084360467899201519662) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 131407344877742) (lf 1130533259983028262) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387271) (lf 878307490654584856) (lf 1153049061109858372) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 105563317338136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 1130493675550572552) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443580601) (lf 140750776483867) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525703317) (lf 13087703092) (lf 117108525703317) (lf 117108525703317)) (node (lf 864795044384964764) (lf 6641611578635998052380) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305037) (lf 1130494775464869902) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 101164197019656) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3359067) (lf 7305793440084505690132) (lf 1335435)) (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 99135164195684672269221896) (lf 123156980039726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 13959913552) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 684626312694005776) (lf 127557845188696) (lf 2885804043)) (node (lf 26941189349391) (lf 864785696119324688) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329734800) (lf 8265096203806836424750) (lf 123159329734800) (lf 123159329734800)) (node (lf 140753327947984) (lf 127553751547952) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 44533509398543) (lf 94568469520412) (lf 1153055659521900632) (lf 44533509398543)) (node (lf 1107989973884518550) (lf 783709902878392344) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061571270) (lf 1130533257969762312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502318652) (lf 1130531064315183192) (lf 25502318652) (lf 25502318652))) (node (node (lf 17044108140551) (lf 95669054717987) (lf 17044108140551) (lf 17044108140551)) (node (lf 35738222010417) (lf 8265006121918684200988) (lf 35738222010417) (lf 35738222010417)) (node (lf 123710025179345) (lf 698140415546802196) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 140746615554056) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 127553416003606) (lf 9463472261)) (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 747687708499165220) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112709673787531) (lf 864770297587589136) (lf 1153029267752779812) (lf 112709673787531)) (node (lf 35737416622097) (lf 864770298124697616) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 954868679756546112) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662549) (lf 891820483057057819) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 954848888547205148) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516147) (lf 954846689523990552) (lf 516147) (lf 516147)) (node (lf 53332287234073) (lf 16845471756) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 1130537662727225452) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532435) (lf 112163273670732) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 1130517865612050452) (lf 876611) (lf 876611)) (node (lf 3359035) (lf 1153035862943596552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 107763280150566) (lf 2617368583)) (node (lf 125906229436549) (lf 684626313029550096) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707800064226900869260) (lf 954862088592457780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 1098968479434702884) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046280383705464964) (lf 702645109250031640) (lf 140753058463792) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 7822122132363240767512) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 8265105231896812109908) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 1130538759554515012) (lf 2023639) (lf 2023639))) (node (node (lf 15944596496389) (lf 918841536971112478) (lf 15944596496389) (lf 15944596496389)) (node (lf 2056363) (lf 11544002588) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1152999579059339272) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846101) (lf 918841538044854318) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026937276495052932) (lf 7084360459103108497438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 85222217875478) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 1153030365653811212) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 9932505108) (lf 548883)) (node (lf 237595) (lf 1008905283517022260) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 12886310976) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 16845684774) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277830) (lf 3539325) (lf 17181474884) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 8264852992934283558928) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 864786790799114286) (lf 5436448785) (lf 5436448785)) (node (lf 17248936169) (lf 1130537658029604902) (lf 17248936169) (lf 17248936169))) (node (node (lf 6420178585566483398790) (lf 918817891968114712) (lf 8560262136579375169606) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 117657945423896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617969311018801217558) (lf 828747552714588168) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17248755897) (lf 1130522267685158992) (lf 17248755897) (lf 17248755897))) (node (node (lf 99516339626117) (lf 1335368) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 7822203199355556839452) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 1130512367651176462) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 118756383326216) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7674737328758622568468) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 112163272884296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614411) (lf 116560312827956) (lf 614411) (lf 614411)) (node (lf 16040927463) (lf 16846094424) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 711647910458277904) (lf 129757942218856) (lf 13624270987)) (node (lf 61026184060943) (lf 1008900884195442704) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839151123) (lf 7822284277342989189172) (lf 5839151123) (lf 5839151123)) (node (lf 7986896979) (lf 17181925424) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398537) (lf 878297595318222876) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526453) (lf 8264925054926368129048) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25636552814) (lf 1130537661385048152) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256524826167014998022) (lf 98967590559796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187618913452080) (lf 7822338307344378200092) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474265) (lf 16845537300) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326251) (lf 8560117987306438590472) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 972859988790083606) (lf 10000375941)) (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 12249124497688531386380) (lf 123159530176596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 197919140266056) (lf 1130504672546062372) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86321394720901) (lf 79169669586960) (lf 1153035864956862502) (lf 86321394720901)) (node (lf 11289920812058490978322) (lf 918813493921644560) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135043605) (lf 7896125303430559924288) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 936856485035114564) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 8265096191712208519192) (lf 1548467) (lf 1548467)) (node (lf 14564384981) (lf 85221546786828) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1130538762373087342) (lf 3350935) (lf 3350935))) (node (node (lf 14429708439) (lf 117659287601219) (lf 14429708439) (lf 14429708439)) (node (lf 46734412161093) (lf 94568603779102) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1153051256106614792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 13288128560) (lf 4765048839)) (node (lf 1026919682161262724) (lf 5829873768000938803216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436432455) (lf 918839888643194944) (lf 5436432455) (lf 5436432455)) (node (lf 15906726061) (lf 91269867372582) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 10201096216) (lf 8560181064089500958776) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 774706007527112728) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8117540287063797563540) (lf 138001863180315) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 936857584546742342) (lf 16577896665) (lf 16577896665))) (node (node (lf 29139004465157) (lf 963857187447791646) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575925) (lf 10469572636) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1098963530625744908) (lf 1810587) (lf 1810587)) (node (lf 3490065) (lf 7231790284410349322248) (lf 3490065) (lf 3490065))) (node (node (lf 84122774184073) (lf 1008901980485607470) (lf 84122774184073) (lf 84122774184073)) (node (lf 6912925767) (lf 7896017198347805163550) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 891795194289283094) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 1153040261258608652) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 114359142055956) (lf 1204357)) (node (lf 1269907) (lf 107215269199936) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 14362706006) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 16845832248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 684626317392527492) (lf 3441023) (lf 129755660517446) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 105562780467216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 8265006131814288850990) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 107762541953072) (lf 15906709713) (lf 15906709713))) (node (node (lf 783713206245908614) (lf 963853888912908312) (lf 8560262142076933308496) (lf 783713206245908614)) (node (lf 16577405095) (lf 864785696656195608) (lf 16577405095) (lf 16577405095)) (node (lf 122610110881991) (lf 891797947497889800) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153056760913395896) (lf 1071971070926241872) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 6641530511650192507012) (lf 14228414548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581247) (lf 810733699665920028) (lf 1581247) (lf 1581247)) (node (lf 14967038111) (lf 1130522263255973902) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 134149546344456) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 9002983966861419020308) (lf 2483101701)) (node (lf 1288063580369010702) (lf 117653516124227) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1053954476615417994) (lf 112163071557696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 16846258284) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 94567664214032) (lf 17181802604) (lf 42333143932939)) (node (lf 131403384971431) (lf 7527055287578597376016) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 954862082686779444) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1130512370469748792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 878300893853155356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1581241) (lf 7896017195049270280216) (lf 1581241) (lf 1581241)) (node (lf 48934106603593) (lf 140754333794312) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105569) (lf 1130533264412213352) (lf 2105569) (lf 2105569))) (node (node (lf 118207768879251) (lf 105564659540032) (lf 118207768879251) (lf 118207768879251)) (node (lf 140750441922744) (lf 11544018974) (lf 140750441922744) (lf 140750441922744)) (node (lf 1013431976714764496) (lf 1130494775867523092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244337) (lf 8560172030501967134728) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 1153040261929697302) (lf 13221666949)) (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 130306155323589) (lf 95669054930990) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1130512369127571492) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479126669) (lf 954842291477438480) (lf 1044942872669356080) (lf 112710479126669)) (node (lf 1466515) (lf 8265096187314162008080) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 8265105220901695832128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 6420178592157042720796) (lf 1564851) (lf 1564851)) (node (lf 14564384921) (lf 1130511268005314572) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 7305541231908302716936) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 810743593928343587) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1008900885134966814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1098963531162615828) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 9395634188) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 2097200) (lf 13355786375)) (node (lf 1324114368627269666) (lf 6641530507245635469328) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449747471) (lf 112161729380424) (lf 7449747471) (lf 7449747471)) (node (lf 15906480301) (lf 891803996086911014) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080514063) (lf 107213927677976) (lf 8560181070686570725444) (lf 2080514063)) (node (lf 99517816152213) (lf 711652308840333336) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 698136016694919176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001657) (lf 1044943975603830854) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657363) (lf 1409187) (lf 86321931657363) (lf 86321931657363)) (node (lf 499765) (lf 123155772080156) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 140754333827084) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 8559955857719852957704) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507017) (lf 878307492533633076) (lf 119307280507017) (lf 119307280507017)) (node (lf 117661100425350) (lf 7822284265248361283614) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 1130517865746268182) (lf 7852630117) (lf 7852630117)) (node (lf 3375437) (lf 108861181181966) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 17181032462) (lf 286725)) (node (lf 828746454143238280) (lf 918833290969448500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964805) (lf 963857187447832606) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 1098963531296833558) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355901063) (lf 3187075) (lf 127555697705016) (lf 13355901063)) (node (lf 1035923583015338118) (lf 774706006990241808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1504246260973486094) (lf 963886880033259604) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 909359) (lf 1130522264866586662) (lf 909359) (lf 909359))) (node (node (lf 87420906365067) (lf 864774695634100248) (lf 8560262135479863541828) (lf 87420906365067)) (node (lf 134702591025301) (lf 11543969816) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 10402988040) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985305) (lf 1098987171132375110) (lf 17248985305) (lf 17248985305))) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 918828892453175324) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 16845488142) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 1153003977105915912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3211609) (lf 7969732111551181389844) (lf 1335431)) (node (lf 1279055281468424212) (lf 954870336271843392) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 48933703852041) (lf 112161863598126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 13288824902) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572548509828) (lf 98966985793588) (lf 127557308317776) (lf 83572548509828)) (node (lf 1062952877763625100) (lf 123154966773776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556881) (lf 7896125293534955274286) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723298000) (lf 138002668585008) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44531361898509) (lf 10940022812) (lf 1153055658985029712) (lf 44531361898509)) (node (lf 1107989974287270038) (lf 1008900884732313624) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804116164759) (lf 1130522262853320712) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 140751448268880) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 15033720928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 23623114840) (lf 1130534357884059662) (lf 23623114840) (lf 23623114840)) (node (lf 3326245) (lf 891787497708060680) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 108861718052886) (lf 2483200005)) (node (lf 999903581552459926) (lf 963882476215304259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928551710733) (lf 14227767368) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 2097179) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474236461060) (lf 810737552788455440) (lf 8781397866791225835556) (lf 9887797112474236461060)) (node (lf 1071961176664260750) (lf 7527082309176361648144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 1130537659237564472) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697043081) (lf 107212853280796) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526425) (lf 7896071238244798824472) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 698140415009931276) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 1108013062084804712) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879239) (lf 112161729380387) (lf 118207768879239) (lf 118207768879239)) (node (lf 614467) (lf 112160789856286) (lf 614467) (lf 614467)) (node (lf 843877) (lf 891797948303196180) (lf 843877) (lf 843877)) (node (lf 3178809) (lf 1153030365385375752) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 114360215797796) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 6420151563962208682000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 864790096044884020) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1130533259848810532) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 1008885487811190800) (lf 1044953867785797680) (lf 112711552966797)) (node (lf 64325255864371) (lf 7084252369413516525592) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510599237781) (lf 7896161338824648720460) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023667) (lf 1098986071620747332) (lf 2023667) (lf 2023667))) (node (node (lf 15944596496403) (lf 86866250981406) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466523) (lf 7822131141761518780444) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638552) (lf 972862741059141644) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293449) (lf 7231763262812585050120) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846103) (lf 95662344003630) (lf 48932092846103) (lf 48932092846103)) (node (lf 1026937276964839618) (lf 7822203200455068467230) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892515) (lf 738675561106538518) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 127552744914956) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3195219) (lf 82473304375316) (lf 548871)) (node (lf 972878684850667656) (lf 963869287243235380) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729796874311) (lf 8265105202209998159902) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 11007123492) (lf 15638241445) (lf 15638241445))) (node (node (lf 9739988966106397196292) (lf 3416479) (lf 118760409858116) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 711647910793822224) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 810743595270570030) (lf 1712209) (lf 1712209)) (node (lf 16040960233) (lf 1071947981182058534) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938927759) (lf 89620398800920) (lf 7969930297422576746566) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 10201137176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 747682759421771784) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443449529) (lf 140750777180230) (lf 16443449529) (lf 16443449529))) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 85221681004558) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 107761266884616) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3391835) (lf 7674728321559367811092) (lf 1597579)) (node (lf 846763051944411276) (lf 1008911876090257472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99135754491495030974873608) (lf 105565196386356) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7986798663) (lf 16846028880) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 129756868477016) (lf 5033287691)) (node (lf 61026184060971) (lf 94567664254992) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 138004279394352) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 107213927710748) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 7527055291976643887128) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1071941932593037320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25502253116) (lf 1130533263338471512) (lf 25502253116) (lf 25502253116))) (node (node (lf 47830836387863) (lf 95669055676462) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702584) (lf 918820090991411228) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490649) (lf 1130485979774369812) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 7231952413996934955016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 135249997512726) (lf 10000343173)) (node (lf 303139) (lf 963886879429279828) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140266084) (lf 1130494776941264932) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95118293049483) (lf 864780748316999696) (lf 1153030367264423972) (lf 95118293049483)) (node (lf 167130062790702) (lf 7527136352371890192400) (lf 167130062790702) (lf 167130062790702)) (node (lf 64327403610181) (lf 963875879145504832) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 891820488761327684) (lf 16443662517) (lf 16443662517))) (node (node (lf 114358941237388) (lf 954870333855924252) (lf 114358941237388) (lf 114358941237388)) (node (lf 516123) (lf 963853888912949272) (lf 516123) (lf 516123)) (node (lf 12691760790363645214744) (lf 738675560435449868) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 140754334613612) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 116559776604244) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 783720903766032414) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 972862741596012564) (lf 942147) (lf 942147)) (node (lf 3391803) (lf 8560262102494514708488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 17181229094) (lf 4764852231)) (node (lf 810742502000967812) (lf 7526956208386795044880) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132620) (lf 963869287847215156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 1130537657895387172) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980976582794) (lf 711652306357305368) (lf 7305793459875714990136) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 7895909108658213191704) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 137997836312584) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 140750642249755) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 954852741804097566) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056347) (lf 95667980976156) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 5534689829625983565832) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846089) (lf 963865983540813870) (lf 48932092846089) (lf 48932092846089)) (node (lf 8412670172895966150788) (lf 810734799177547806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1130504671606538262) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 7969930265536739541004) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 101165002326036) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1008905279020490804) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 1409096) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1269808) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277828) (lf 3359103) (lf 114362497499206) (lf 9740205143287027277828)) (node (lf 103915460010125) (lf 11543904272) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 7527136368864564609070) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 1107976778201088038) (lf 16040927441) (lf 16040927441))) (node (node (lf 711647915559436422) (lf 954852741401444376) (lf 1153040265150922822) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 123155503644696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 1130504670667014152) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 15638143161) (lf 1044949473161969744) (lf 15638143161) (lf 15638143161))) (node (node (lf 117108525670533) (lf 1597512) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243487) (lf 7895990175650529263644) (lf 4228243487) (lf 4228243487)) (node (lf 1008927826794610844) (lf 936833944174329870) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440927) (lf 127552476479496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3539291) (lf 8560226080294565445652) (lf 1089541)) (node (lf 8117414155484147122316) (lf 116559171977288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772262603) (lf 117659824472116) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 15570526312) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 6641611572038928285712) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 7896071253637961613364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 882806692436803640) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389073414974177288) (lf 810733698323603484) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416622745) (lf 7084360455804573614104) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552766) (lf 1130538760896692312) (lf 25636552766) (lf 25636552766))) (node (node (lf 10256777027746147745798) (lf 98967589773364) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115624304824) (lf 7896125283639350624284) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 738675560972320788) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 7305793433487435923464) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 1107967979624464406) (lf 11074117765)) (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 123159664394326) (lf 114912724082885) (lf 114912724082885)) (node (lf 197919140249672) (lf 882795697320525860) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95117487743109) (lf 107212047974416) (lf 1153040263003439142) (lf 95117487743109)) (node (lf 1482931) (lf 954842291477479440) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623812) (lf 8265060184905422045248) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 1130517868833275972) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 94568940027934) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 8265105198911463276568) (lf 1548459) (lf 1548459)) (node (lf 119311441764505) (lf 137998104920076) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 140754334629998) (lf 3416479) (lf 3416479))) (node (node (lf 14429642887) (lf 123156846370912) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 918828892587393054) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1130533258775068692) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 1153052355618258952) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3162487) (lf 13959299120) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 85771570872336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436432399) (lf 954868685662224448) (lf 5436432399) (lf 5436432399)) (node (lf 130307900154029) (lf 137999849750566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 17043571204107) (lf 13087473688) (lf 1153035866164822072) (lf 17043571204107)) (node (lf 101716973740197) (lf 6420178589958019465240) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 138001997414427) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 1130517868967493702) (lf 16577896633) (lf 16577896633))) (node (node (lf 46731190509573) (lf 963877533244899358) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027)) (node (lf 3522833) (lf 7305577260705321746440) (lf 3522833) (lf 3522833))) (node (node (lf 101715094462613) (lf 864790088797028387) (lf 101715094462613) (lf 101715094462613)) (node (lf 5839052807) (lf 8264952079822667284510) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 891797948437413910) (lf 7852597349) (lf 7852597349)) (node (lf 3375433) (lf 1153003977508569102) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 118757188632596) (lf 1335429)) (node (lf 1269899) (lf 918839882200670272) (lf 1269899) (lf 1269899)) (node (lf 57730333745221) (lf 15033794656) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 13153894427) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3473791) (lf 134153707094086) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 9664266256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 918829986596061230) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248919761) (lf 138001863180336) (lf 17248919761) (lf 17248919761))) (node (node (lf 783713206178758790) (lf 1008889885857701912) (lf 8707836094666878156880) (lf 783713206178758790)) (node (lf 16577405079) (lf 94568201125912) (lf 16577405079) (lf 16577405079)) (node (lf 122610110881943) (lf 1130512367248523272) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019664322756792) (lf 1130534362313244752) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575599) (lf 7527082315773431414812) (lf 12953575599) (lf 12953575599)) (node (lf 123160269340830) (lf 1044920335231418382) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178789) (lf 17180983304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 1153040261795479572) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 117660831105096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 15973179502) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 783705503086960656) (lf 17181818990) (lf 42333143965709)) (node (lf 131403384938639) (lf 7822203192758487072784) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1008905279020531764) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1130517868027969592) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605734408) (lf 864780749122306076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1515673) (lf 8264952076524132401176) (lf 1515673) (lf 1515673)) (node (lf 48934106603545) (lf 698136016963354636) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105537) (lf 1071984265065775208) (lf 2105537) (lf 2105537))) (node (node (lf 87421443301511) (lf 107215270019136) (lf 87421443301511) (lf 87421443301511)) (node (lf 140750441906360) (lf 95668115193886) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942040) (lf 828747553519894548) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 1153029265873731592) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 1153052356557783062) (lf 13221798021)) (node (lf 1351717) (lf 5756068777307456864272) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 918829993038544942) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 972867689868099620) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552868493) (lf 954870333050617872) (lf 972886377069330480) (lf 112711552868493)) (node (lf 1990835) (lf 5829873772398985314328) (lf 1990835) (lf 1990835)) (node (lf 119311307530437) (lf 954875276826345544) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896983) (lf 1130531062973005892) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 6641539521041959993372) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 891797947766325260) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 7969624018563054534664) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301653) (lf 864786790262095907) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115941660810297348) (lf 6641611579735509680158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 107761535320076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 107764488110136) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 7084252365015470014480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449698375) (lf 116559775957064) (lf 7449698375) (lf 7449698375)) (node (lf 1067481769849749676) (lf 1130512369261789222) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3154255887) (lf 783709901133471768) (lf 1153030369411907652) (lf 3154255887)) (node (lf 134702322573477) (lf 7526983234382605828120) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 1130481580922486792) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 1130531063107223622) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190675) (lf 1597612) (lf 99516071190675) (lf 99516071190675)) (node (lf 499741) (lf 783720903631814684) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 698139315632504846) (lf 1728715) (lf 1728715)) (node (lf 3211543) (lf 1153002877594271752) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 98966985834548) (lf 119309428007063) (lf 119309428007063)) (node (lf 126457193447558) (lf 7896071241543333707806) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 1130522263792844822) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 114358739402766) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 7969876223440722624526) (lf 548869)) (node (lf 972861642219094152) (lf 954862082686615587) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259987013) (lf 7822338308443889827870) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733))) (node (node (lf 13356032135) (lf 3219847) (lf 17181376568) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 6420178585559972954128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1504262754050588686) (lf 1008922876307046484) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16040943791) (lf 1044926383417786406) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387275) (lf 864780748853870616) (lf 8707836088069808390212) (lf 96216999387275)) (node (lf 103915996881045) (lf 95667712540696) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 16845438984) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985273) (lf 1130537660177088582) (lf 17248985273) (lf 17248985273))) (node (node (lf 86321931657349) (lf 12080930868) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058205) (lf 954857689472204828) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 90169080578056) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3277145) (lf 8560027921910960783380) (lf 1597575)) (node (lf 1279055281468424204) (lf 963875879145439267) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 16845946950) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 684626310546522128) (lf 130855843250256) (lf 1006739467)) (node (lf 1433647) (lf 783720902826508304) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 8265060175009817395246) (lf 14027432081) (lf 14027432081)) (node (lf 140753462198480) (lf 118757658394672) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 26939175854089) (lf 10469531676) (lf 1153049062452035672) (lf 26939175854089)) (node (lf 1107986675349635222) (lf 6641611576436974796824) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852630077) (lf 140754334384208) (lf 7852630077) (lf 7852630077))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 7822284264148849655836) (lf 1581121) (lf 1581121)) (node (lf 23623114832) (lf 1107970730014720014) (lf 23623114832) (lf 23623114832)) (node (lf 3162407) (lf 972852292208689160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 114359276273686) (lf 4630683653)) (node (lf 999903581552459918) (lf 1008918477656555596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 59928820162629) (lf 14362001480) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 2097307) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 810727102260609040) (lf 1153012775078117412) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 7822230214356251344912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 8265105214304626065460) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852433461) (lf 1130538758749208632) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 918820090991370268) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 8265006119719660945432) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 1130485979237498892) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 140754334580840) (lf 3195139) (lf 3195139))) (node (node (lf 14429659287) (lf 112161730093132) (lf 14429659287) (lf 14429659287)) (node (lf 680003) (lf 116558836432926) (lf 680003) (lf 680003)) (node (lf 827459) (lf 1130512368053829652) (lf 827459) (lf 827459)) (node (lf 3211577) (lf 7969930263337716285448) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 17181212708) (lf 4764803079)) (node (lf 99517413499013) (lf 6641512492847125954576) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 98967589814324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1071946881670430756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 1108004263508508720) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 702645109585575960) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 8265096220299510841420) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 1130537660042870852) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 107212987498526) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 7895918118056491204636) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1130522263121756172) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 7969633025762309292040) (lf 3326217) (lf 3326217))) (node (node (lf 31337759285257) (lf 918829986595848227) (lf 31337759285257) (lf 31337759285257)) (node (lf 954875284410613892) (lf 7895990176750040891422) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925315) (lf 1130493676490096662) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 7674584201973245181964) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3277139) (lf 6789077440436839301140) (lf 548875)) (node (lf 972878684850651272) (lf 963869282075697204) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535120453641) (lf 11678351406) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 16845668388) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205138888510980100) (lf 3441021) (lf 127556503011396) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 7526983229984559317008) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 7527082325669036064814) (lf 5436448841) (lf 5436448841)) (node (lf 17248936173) (lf 1130534359494672422) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911371) (lf 83567716098072) (lf 8560226107782356140102) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 112160387203096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248887001) (lf 140754334302278) (lf 17248887001) (lf 17248887001))) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592303) (lf 783712101901647900) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 882790748645785614) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 108860778528776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3440987) (lf 7969876226739257507860) (lf 1335443)) (node (lf 990878240020267148) (lf 112161125400648) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 630859) (lf 12080185396) (lf 630859) (lf 630859)) (node (lf 7986798631) (lf 14496235547) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 702640711203520528) (lf 130856380121176) (lf 9597722763)) (node (lf 26941189316623) (lf 918828891647868944) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 864790089333997620) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 138004547862576) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 783715955829489692) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953542169) (lf 7822203197156533583896) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914994790460) (lf 1071975468972752984) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47830836371475) (lf 95669054890030) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702576) (lf 954848888547246108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490641) (lf 9932333076) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 7305739390291907379208) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 17181098006) (lf 11074084997)) (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 12249124497688531386436) (lf 123158993305676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621353597059760200) (lf 90170355744804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093899) (lf 864770297789153296) (lf 1153040262869221412) (lf 112710479093899)) (node (lf 167129056133136) (lf 7822284257551779889168) (lf 167129056133136) (lf 167129056133136)) (node (lf 48933972254741) (lf 1008911876090298432) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1130512371275055172) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358941237384) (lf 963856087936163868) (lf 114358941237384) (lf 114358941237384)) (node (lf 11584834534455200006170) (lf 7896125281440327368728) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691792317210438467608) (lf 747682759690207244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 1130537662861443182) (lf 3293443) (lf 3293443))) (node (node (lf 10671546503) (lf 116559775957059) (lf 10671546503) (lf 10671546503)) (node (lf 1728707) (lf 810742501530304542) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 1130522263658627092) (lf 942115) (lf 942115)) (node (lf 3506491) (lf 1153040260990173192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 12348489776) (lf 2617434119)) (node (lf 1026919682631049378) (lf 7822104113566684741648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854107422429315212) (lf 1008905284121002036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 1107975678689460260) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7527046286980775231620) (lf 734173610880778264) (lf 8560172056890246201400) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 8264843990133075312664) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 2056219) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 140750642962500) (lf 17249001717) (lf 17249001717))) (node (node (lf 46731190542357) (lf 954849988058832926) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150015983770) (lf 98966515908636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635)) (node (lf 3326221) (lf 81372987424776) (lf 3326221) (lf 3326221))) (node (node (lf 10330573011789929414664) (lf 1008901980485435427) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 7527082316872943042590) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 882790749182656534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 1153035863212032012) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 107762072190996) (lf 1106053)) (node (lf 1286299) (lf 1008913530995081268) (lf 1286299) (lf 1286299)) (node (lf 48933703852101) (lf 13691617356) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 2056240) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3383707) (lf 118760544075846) (lf 84122371432583)) (node (lf 130304812884133) (lf 95667175669776) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 7822284274044454305838) (lf 5436416017) (lf 5436416017)) (node (lf 17248936145) (lf 1130538757541249062) (lf 17248936145) (lf 17248936145))) (node (node (lf 783705509597364358) (lf 954846689523949592) (lf 1153049061244076102) (lf 783705509597364358)) (node (lf 12416606375) (lf 783720903363379224) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748167) (lf 882790748243132424) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913527000) (lf 1130531063778312272) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 117110136348821) (lf 13691543628) (lf 117110136348821) (lf 117110136348821)) (node (lf 516143) (lf 8264925057125391384604) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 1130517865209397262) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 129751499767816) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3318163) (lf 1153035863748902932) (lf 872488965)) (node (lf 1302559) (lf 116553870278723) (lf 1302559) (lf 1302559)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 16846225512) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 13087408144) (lf 17181769832) (lf 1155085)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1130511270958104632) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429028706310520840) (lf 810737553593761820) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1515701) (lf 810731500642664472) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 25636487230) (lf 140751985139800) (lf 25636487230) (lf 25636487230))) (node (node (lf 87421443301523) (lf 107214464712756) (lf 87421443301523) (lf 87421443301523)) (node (lf 1153027620231151800) (lf 8265096193911231774748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1130493676355878932) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178801) (lf 7674728314962298044424) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 810743601981456430) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908967) (lf 1130511269615927332) (lf 1908967) (lf 1908967))) (node (node (lf 112709673787525) (lf 918813493921603600) (lf 891820483057057840) (lf 112709673787525)) (node (lf 12148170899) (lf 963849490866438160) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 7896161332227578953792) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 134705544077493) (lf 972885282054144068) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5570224147) (lf 94568603738142) (lf 5570224147) (lf 5570224147)) (node (lf 1548443) (lf 86871887822876) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 828747552983023628) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 76974940848136) (lf 3449251) (lf 3449251))) (node (node (lf 7895918115861830975622) (lf 123156845822019) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 46734412128261) (lf 954857689606422558) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1071941933398343700) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 1153055654153191432) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3211639) (lf 14496235568) (lf 10134560903)) (node (lf 1368103) (lf 774704907478597648) (lf 1368103) (lf 1368103)) (node (lf 7449747527) (lf 963875884916981824) (lf 7449747527) (lf 7449747527)) (node (lf 15906676941) (lf 882796796832153638) (lf 15906676941) (lf 15906676941))) (node (node (lf 17043571204103) (lf 94568939978776) (lf 7674737355146901635140) (lf 17043571204103)) (node (lf 101716973740181) (lf 6641539518842936737816) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 698134917183275016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 972886381565771846) (lf 17249001705) (lf 17249001705))) (node (node (lf 46732801187861) (lf 1008893184392323102) (lf 46732801187861) (lf 46732801187861)) (node (lf 532541) (lf 116558702215196) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 1107970729880502284) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 7674512142180183867400) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 864790095440904244) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217821732469624815622) (lf 864777994706092062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181)) (node (lf 3408201) (lf 9529851918) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 127553281785876) (lf 1597573)) (node (lf 1286173) (lf 918841539252813888) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 98967723868206) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 13154607172) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174032212100) (lf 3506559) (lf 135253218738246) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 112159850332176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 954858784151896110) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248886993) (lf 108862053597232) (lf 17248886993) (lf 17248886993))) (node (node (lf 1187857) (lf 711654507528044572) (lf 1153040265822011472) (lf 1187857)) (node (lf 16577257623) (lf 918828892184739864) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415303) (lf 936833943771676680) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760108089528) (lf 1098992668690514000) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7822230220957885309074) (lf 14362632278) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953575583) (lf 7896017197248293535772) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1153011673687425032) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1153055654958497812) (lf 1409392645)) (node (lf 105014031999119) (lf 123151745351747) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535388921925) (lf 117660629778496) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 16846274670) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 783715955024183312) (lf 17181868148) (lf 42333143932933)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 7822338320538517733428) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 1130522266074546232) (lf 7852679253) (lf 7852679253))) (node (node (lf 79724190736521) (lf 864776894858919964) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288703129) (lf 864774696171208728) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 1130481581190922252) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 1130534363923857512) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671562903) (lf 11544059976) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 98966650126366) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 1130504671472320532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326257) (lf 7674737322161552801800) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3178861) (lf 91270471270436) (lf 1105927)) (node (lf 1315079680977813508) (lf 5829855753602429288464) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121510062301325) (lf 954858790057574446) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 1130522264732368932) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 963859940119330832) (lf 1107994367903711280) (lf 95118293049477)) (node (lf 16308920467) (lf 85772107743256) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 963882476215304264) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 1130533261996294212) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 864780749256523806) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 123709622493337) (lf 1130512367516958732) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 8559919828922833928200) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 864786790463569966) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115943859833552900) (lf 7084333437505344225310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130538756333289492) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 108861046964236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 108863999754296) (lf 11208351879)) (node (lf 1324114368157466630) (lf 702640711539064848) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7449698319) (lf 117659287601224) (lf 7449698319) (lf 7449698319)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999))) (node (node (lf 2080497675) (lf 878297595049787416) (lf 7969930296323065118788) (lf 2080497675)) (node (lf 103916265447589) (lf 7822131139562495524888) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 698139315229851656) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577798329) (lf 1130533262130511942) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235091) (lf 11678277678) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559221) (lf 810742501396086812) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 698140415144149006) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 82472499068936) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 98960878886964) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575395639430) (lf 8265006123018195828766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1044920335768289302) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 118756785979406) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p38269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c08e529180a647b2947c3c30c5a140c1fb528d85c20cc242ec85d0f5d4a2e17691f124cd4a26274819ca50f20dc3d652838fe64a0c32552858aee119a28ec5f30ca1146628e85190b0d4a0e41b885aa5031fb4429527f856209f2299c3c10c0213341ee45318a6215d4299527d810e469a93dc55524f312dc2975277899e0f7293ac61509ce47fa8a9c3c922a521763e9885d0c993f9e01d80371fcd49ce316850f07ed49c6926806724df216c048926d906e1d921ffc1fb00ee0282194c64100f60ffa193c32706b60ca28fac24d23e9499e1279266a4d7093c13f920d0ca549a600b81d6a4cf1894037827e87f30f2c1fc5265849e05540ee827f036a1eac3bfc8690efd0c5604083fc86230c541a98310a4c708541cc8735227e08e2930c1c10b3614ba92fc18b0b2213d292ec51f07f1496e1bb8c64a4b3496480a81e9210549660f381ed2039495e85f906705de408a92acf6f1f360bbc7c3525384aa015413652518722478a927c15903354936311865084eb186413a524b89c6161a924c0af01cd091e1ab83510b32091a923c3a10641491639d85c0a4871f4c42e4263849a0104131524182b206823d2c651049a01043d2523f8e7a029291ec197061d48ee0578116a47302bc0895237815e03aa919c1832465170e39f85c18b8615ac2e047d1869e1f7c3e85235879218541f6859109de0eca919c591076508ce10b8232a46302bc074522f843a085c074522d89721aea437c88710dd48ae057811485ef0bdc0cd522984b20a2c0195227804a17ba90bc03b242d21ce4348872a44b0b541b7522386ae0da414d522184ae18fc2f7521f84fe48768a7875ea437057c28c84c2a43318fc03c8284a42f0934207806504c64856047879f8f3e484e443876090f7215c3ddc87b0f754846327920f84fa48368a78852a41722143db5209884e103468e520785120afa902cec505d23772901c4d52403223c40bc883102d47fe1e4805107d5222e2f787230d72161a3aac88b0eaa20ec2d251fd86ea0eb21edc3c107b51fb644287eca3f7093413151f980ee027235bc7230d6d47de1e085f708320f6a35bc6b70b0d47d617485f9008a09928f9c5f7083a19428f8c3310f4e22143e251efa3de04c40918ffca3df3f640958fe0a3db05640ce51eb885e1142078c1c10b360922076c0ed003203c28aac3a322a9478e8f185a4a3d308541ca81030475209e1c78826a3cf0ddc8f2c5a723c70ebc8f0c84110861f6a122c21904890ef62a285a0844b1d5c3ca41a5842616942688224833f067c00d81a4877709540278617060609ca052c3bd06a20eea051c0a5002e028a8efc05b07cd477625f8031004614bc296864107f91d2600a87490e8d476e058845701d510060428400a3b3169c8ebc73723ab225441c478391061e0a200c3cb0a52190420051d38c160f92275c067025a13ac83951bb8bf2098a834c3cb237513ae096806500be469c83444e189c213ac2c351d18c3e194a8e7c2dd06dd47362c7846ca3971b5438e51c985aa0c8a413c377075d1d368df87c68a9b1d34413854c8f9321a43e443fb87960fea8e3c3c904aa017401951c5896e161a231c61108c60f926d2d1c30ca11dde144829a8017002c00087769b4736946d18586a38746fc42a51c18c3201741f447e9906e1fa23bbc1790eee15328dfc8870f3d0fee29083faa37b18dc8da51bb8a420ffa8dcc15b06dd1e9642e82630ea71d4c3d240b5843a02d28dbc3cb07f546d61e583fca36718f48d8c6450581469e1e591a6a35f460c6c6475d8f36169c3ae8844a3470d541624791a3461e428d6c67f058946ae24291a98eb21e5a8a6c8390b4d20268a68808a34f19141fe51338b1a44ca8d2c3890461201640291a3912e20e28d0c195030600ca8cfc17f031e00ca8cec289058908c62c88230a3370f2c200519987961914200518f842e463a8cbc383077146563f2876d90f61db28c6c2172319218e44b88048fcf05e43f3877990d21de2412c87b10c51dde4128776a327221c3f1481d912e20728c8c77310751d663ac88089043451441d47578eae20828c7c593231b0e0c119518b8fd220dc3d15189870245c2412c887104944d62c99134a30f19448c2c7e3110e21528c1c219043a04528c0c7c31106223a8bfc289058145f63c68890a2f702dc3349170a2f306641f184faa2ef2254444517587020ed219fc33f22750b261958363059145ce12c825b06dd45c614482a0a2df01d404f801902291ec68af83ac8f0f1f5c3b9c88d0f0d04e63ed81390eb71d6c3b947458e8a1ec4143516d8222091a8b5c3cd079e161a28ac4af0a2945a607182670545459e0b186bd09e9459616a916385120e141b75161842608928afd1450fad45761c3915b83120eca8acc1031519455e119822f070e06828aac219037e09128a9c61507d545463ce914f910a1e9a08dc0f91fed046608c802102351f763ae87dc908f1d1442385d2a29b21ac44e47b5913a21ac3da514b82b200ca8a4c219048d451e25b84f4a28b223444551438faa450644b8790a27f227c3ccc8430f31225644b8894a27b02dc150513b86fe0ed289cc385053944de44a88970fa944d610b80e522670e24119478d8eb61e32118c217031608c21d9c21704610ec61d98347076144c61098375044944be10a8391047144b633383690b0d) (ReplayFast.packedGroup 6 0x4d968fa9363a37e4d8642a864ca6bf014404f535d865a08229adc189070e164c1d952ef8bf21942238c04907ba099426292ee88d711ac2b78470a6b3453c94b53578cf61a929aac2bd22ad4bde97b9272a6a70e8c19244e590aa464c24991f689bf139426f52db80e24b6a9a8c4af26994d3e19c83b4a69b16949a5c7cd10754d2616a830aa68f190c142534585ba48b29a1c2910bdd4d060b08032a67f0e7c1dc51958bfa029c02180c3232a0f6a99ec44723ed4cee3b99130a6730d541195337873a0eda329c65325b14cd68c9933390aa1712998c85b0b89194e8a78652a65f464c42a91f2a65b06140b0532b8bea1942939c04324e54ca630083dca64f2c3462381ad17854c963e48014a6470d44195532180a24c7e30583e8a63b15dc2df531ba29e09e298cc38307654c5e1cf8240a62b0b5c0b0531380f2027a988c2db02c14c3e2698cdca61b163c279857d08d14c2e2bb85baa6130cf4193465587d20f9c30a84f48ca7214c2e2c6550b8a194a983c5990485454e0aa803f014e1d22277c4ef22a54c1603d91b6a60701ec4465301892a2a9297fc43701694bf672c8e5b0b0d0b261d082c8a5ef461494a52e5a52a17dc023885523260f7296cc06b25b14a6e312827ca52b17dc32752778c7a466a939c44923ed49c62fa8654a42318441f4520f87420c8a8f5c0c7006546ee2cc9148a2f31cfc052516d8b1a08ba8abc63f050944b62fb924c912f17cc32647798ef20052446c63723351ade8b586b6910f01d48da4885882a49c2441c21722ad21f6312921090d7189490748698c4a4a6a428c21925c9213e392912c909b0f2497b484b80c24b62421c06525291fce03987f285ef0f0c939415b82b60bda420c24d237520de24891ea906b163c8bc423b842a08ea130c24d04c1097e126825e84cb093413242278426089a110c2130441088e109822287b30f041ec43df87820f7a11ec215047908e610a823884f3093c13c43f787860fda13ec24f04f909ee127827a90670e948b647df883a49da3cdc7df0f351e3e3ef878e8eeb1f7c3ba47cf90861f3a401c84310811f4e4218802850f1f4c14347518fa61d423dfc7d30f7d1dbe3e9876e8ecf1f4c3b3474f906e1d3a414c8371051200643588008ff321ac3fc477190d61dc23e1c8830f851f3644687cc8e9722343a547fd911a1ff2406c89710191ece43487b2906321a443e47c1910e1f02169c88705a51dae443876a8e8722143a145d390a2174a417c84f0ba520b642685d29057212c2e94569906a15a2408c82f0ad1203e4188568901b20ac2b447cf906615a23e6c82d0ad112d640884b48f83203425a47b3901e12d21a7c7cf069d1d2e3e6834e85a71f0416942878f660a1a00ac74b00291d0e3a180148e9f1d3c00a47518ea2005295ac21725694a5e0399296a553104c954431587960c5213ac25504e9486612b9218a45b1c8c91652fb8bfe098a90dc3cf243503c610c80f0a3bf0f248ef5175873a45d21fdc08507f5118e1e48462a3a70f248e95069810a41a2899c2172265058610d81608d771c8c35d428584ae0a1221dc3cd087508b610b822c845f085c1174235842e08d2139c25504e509be12a826e84e3095413843e787920f9a1f6c3c907d9199e392866689870f3c261426d84aa09b2121c2190485092610c82488483086412052f986fa1caa1f4c3c907d10f961e483e4a3830f248e052f788ba0fa297ac36306ba0c8a973c1b700650a9620e92e684ff1894127920d04fd0a7e14f8355054921d6375871c8e8f058c10445cf90aa214c44388850e8e21d400a85cf0dc149de0239276a5e701ec978c63d23690ca61e5851f06514aae30892aaa2cb0e848b252ef85c20682976c83b0b451ebe3e987aea5d715b4295520f849e4744158920ea423093c1589210a5d301441ff52e7808e47cc8c29276a5374a6c906d20d0ca14b961d18240a5c71abc370887d10d22164326525d8c824972970c83b102b223440a5277878217dc93b52db87864b6a935c62524d51ade35b858702be130a925c087233113b6276924a87bb0f041ee52df849e09fa96ec121011d4b6e28283f6a4ff093c93f52d98c4a4a5296bc0b10b0d4b56040919aa5a717dc30f864ea5a317d492652438ece490c32752c3a4861d9a0ffc1ff25854b3e90e808c8ecb1d9416788370f79137e26f8586a4cb01bc93248498b1e13d23c0c63707fb0f2c03d83fc8023189c32d86e110ee220444387d310921e042e98011036921864438860a59b17f422692b0a5971e9c16752c9823a4b1e15382cea58b0804961c04d01414a6630584e925311f2e44b87cb069d4a561279294a5831f4c3c052bf8402013404e52bd8dd60c9a27dc1f3014113de27b856d09f54aee0838032a5730e0414d52b78dd614c21f5c3c907d54ad62c8822ea56715f42bb852aa4170d8c15f47a7a4161e9a3bdc8850ef54aae1e492aaa563196c33752af860a067a943c5e30bca00ca3f9c3c324e64a5c94387f2a55b0f2c30392ab80ae11941f452a980ce4a3a953c8871092174a952c6e1254721b4317c88510e9025612780650c5d024e049800101294a861e0803d07b94a661e49298a53f1dcc3c9521385220dba3f1d2130fc54a7601e8532a537093c317c62f04fd4a6602d83eaa52f093c318827ea43f093c0f0921f01254a56157827ca527)) (q (ReplayFast.packedGroup 6 0x546c22584471ab1546e6b0844d1da5272e10d821d2a36547c01989cb2a3a270aa8fc9c7137e54762478e2aaa37050c8c1551980ce188ca8bc5f70a35545634a8edaaa274d8c4205511823e460a137c21d0436471c6ac8035009e016467b8d4108424b9432784d310b635cc93686172a1e079c1378d56aa1f087410c809327fe047c08a8d3c8a9b140c2a6928e84df0c0c137550d8d1246d233bc6710cee17baa85c7b10e5954262cd86eb03a614baa83c25904ae0afaa82c591016602bc2c3835904654dce0cc9372aa07072c0e88032aa03084c3e654ff851e0b12a7ec3a30b36074c12254fb874606fc12054f98b36070412154f7890a1d6441154f58b36070412254f38746073c12054f181f6126411d94ef8f2216a2a76c0e1046953ae2be85770a5d53a611d94e78f221692a69c55529a553968808fc90812443aa71c53709b1538605b80f30299537e2bb846d08d2016ca4446638cc610eaa6ec55728fd536e2cb85570b755366257853d09b110fe2ae85c0858f159c21f84d685870b1c1ae82c2a9af062c95a54bb870e52eaa6ac4af1019534e0c584f2a9a34bd416054cf8fba15a2a66c58d22b9532e44d8734a26f44dc39a54c981b608baa63c73b0b7953161ce82c0a98702dc11654c1897e0582a5fc04d013d52b62b6852e911f52b444754bd87321cdaa5dc189045951960b19464a9730e7419f51ad81e646b2a5bc61304dd52d61bf9408a8471624a11518f81b6463aa59c42f08a552c62b185bca95f19fc39b54ad902e1362a55c281248d19ce33c86730bdd52a604c8150a94f1af497c54a587261cd29a7c39b269d528e2ae947ea9431294a0e549f86f61b1c395549d87120364116817b030e025c9149470a93710bc4064747834e1d1aa4ac0d5292952661e884f0a92f158ca3f5495819200caa49c2d5061d52462bb846ca91f12a40a8548da2be1caaa45c43708da11a4a44c61107d5521e3e78890a90b457c396548389ea52062be846ca8ff1ceca2f547d885e113aa3dc19109e951e62c691330766014c066817b00650bc61bd82f10e5551de30a83e8a8e70e24a3954758976058240dc78f103551ce2c6941aa8e3036411682a10536061ca37c61304e551b61be86690e5951ae0c4830ea8d30e04a165467896e14b2a32c6bd061d518e06c822ca8c31cf4a2a5179868a45e2a2fc4a90b8151762cb85590b794c2e985846ca8b7058c188545983220c3aa2bc07f006551561a280a4a8a7224440185a0a8a319ec06e82a0847b040c11e51a9a352121aa27c39b06760ed2a26c59922a9512e1cd833b076d509e1d29426a8930e6439a9447a27e08eaa22c64107f1510e0818685090e201c40587590f9a1e6c44e823d0a1a1ce2a20c809090550fe2179438a87b1a1439b543b82da45828c0d29f22c10bc68c082f0a8731cdc4048486a86f065c1d95435868202923e9c7d3113d50ce3e7889ea863205c26a542f8b2e155c2de542d873a0ee2a15c589285215742ba84f0a847165ca11541fa83e1142a14c55d2849509e08691baa84b16242de54238aa216f2a10c10d0589507e400878a87fb19041fe541d8876161aa0dc0d90465506602d9210a2770e6c199913aa82f01641365415867645e2a09c1a70db60c92a08c7590909503e2c6918ca81b1634119540b810a46daa04c39b06720edaa03c7710f2d50163028262a80729940818a5ea803183402782708e9b4eb4175874ca7ff0184093808ca737079c9cd879f01254ff602493ad231614ca8a5c07d22954fee318827ca7f3098c0969214a7ef00ec096921527ad4fd62cd824489d702442758092a7e7189497753f1811e49b442d924ca7df0204978532989a64ca29f6c61910994d5603f9354a7d7189432853e987060ed29f3c62500c24f963af92dfa29e4b7a9bac039083e4dd29f1c05504e14f1e30c93c6a7c349b404746038c060bbc046879f04c94ede02c93b688e3181423853df8b3645229eec0590c2e0c2413953db903e14429ecc05707cd4f5e2fc826287db186402e83eca7ab4cc404753d38c46105401d93d18bf2146a9e7c03d01214cc69369330a79b17e430f87a4a487490c96ec03700c24b729e5c159060206829e4c52123314f1e02e83ea8a37490c04745178a36145c2c353c5a4da216c8e853c38bee4eea9e0c4e923bd4efe305884ca77b01749b844ef80b613ba426c05710994eee1ee83db095e114c9dcc801101d49fe315927ea76f18349dac30104e54ece04391bca75b0bac9d653b1810a46f29d7c60507b54e9e31b8314824318ac01b8121274d4eb63018264a75710d433353a985aa0c923a6c74d06614e9e15b93a5811e487413e53a38c8a0a129d0c07901414e7e206864ea3f307ec8fc539d8892310a8c3d18707b54e6e02382e904c94e6602783fea72f136440b8810a72b185c1395393a38617129bcc049080e4de4132539185aa0e84192487b859e21ec2e2538f8ad614ba9c6c5d523694e2e2ea8270a7130e148b8538781ba11aa9c2c1bb02c14e0e97886a4a7030abc611537f80ee07e4050537d809e01e49b8537b8c1a09c29bcd1bf10aa49329bbc0490c0a4dd417487eb0ea609929bac4cf07b94dce36a84f69b4b369442053718c7218349b7c28504e64594138536d8c3209ca9b5c1a90e854da61ae82a0a6cf186413847f1a5b614142a6c54d0fe1) (q (ReplayFast.packedGroup 6 0x34361848cf71a2634c431086251a6a0c6c6864d31808617dc10d82170ca20a9442a8cff232646fc1ee8533280a13146988d09060a01640d143098bee086c10b95530ca20a9442a885b232646fc936955119ee33fc021940507ba14cc68484c51a62016418481a2aaa74ccc3128623043608748c991bf0fbe171442d926d2aa233dc68d8d0d19fe501412b8d0900b20f2c0195551807a07b4275950eaa9f1984910554d8436086429081d6aa9717dc2fc8e9b00ba393aaa4c6210ca1551e308954388b60fa2a98c41925ed547e033951b83da0242943c21b043a4a1aa8acd8d09023ac2a86c4811b191e963d28e9ea487177c33e4f0d8d3609ba6edce9f08ee3a8a3d2cea308f23632137ce1504de38e228dc06303b60232137d51f06ae0da4150826f1e1a376c92185810ae6014402684f30b0a11bc28d87a5089a3204a8a8dcd2a1a4bc46e25515899e38c23d2c5810ae6014402684f32a623b5c3d28ed32a3604c463d8c81155e152404c8b1e8f4b4bc476695150bfe188c20887a4aa73029c09180c2aa1b16142b983d1080a11bc63d52439e1a34126edc35706d20a84a8f826f1e1a341428d80511c3e15cc2c2805108de0134027844d2486376a9fcc63f2a1a0a126edc44d0ae61614237835706ca4bc463d8dc5080e374438483131bb5490e9788c7b24864fc671284071c69490e028804f009a1c2410b8b8506ae15cc1b28581062613e463481771901146e01a85850ae633dc028804f009a11bc6ac8d4d248635a428d86952a361c246a08d590ae616046b284f3099e320228dcd411a9a35641ab857306ca16046b9831309f2146a921c5fd108246fc42a92f11aba101c9264f0d9e1a35228cac067043a086408e82bd1a9e18c4a914f0d84de547c01a835706d20a840968f0d27f2019c8ca92431b3a54a415382bd1d0e18c413e95230f5210248df8edb25f60174730524380ce17cc20a93f0a32b019c1e1812d006a029c92191951db6017402d8e611ba2093497d879d0f421e8c3a1876d24da03040b2808ca32b04b42049194a48717cc20a862324854fe601a92f1025a3bec9fc87610f521ee416782a72a72016c6e295291b224b649ff8e7b03b6079c6fa953b86323ae2a9cc5850ae611bc766844d084231ea9fcc5f30b0a086c2bd85730b0208748c991bf25f64bf48e38ecd089a10841ed4f1f9db639dc03286252a453c36096826f2a3e00d41ab83690542161410b857306ca54ec12e824d0bfe098c3ce87a324da54e4aa3846d1e1a0f0c03393f9011a10242078ed31e3e016c1898dc905de2dfc63480bb02ca1d0a786c5850ae611b42ff82630f4649b43d0876d0f3a09340968089006a0d5c1b482a12a860234aa4814b27de1a4c7865549806a085c5578a771176112ca8d80bb00b61d0c0b28dc8aa87002403080c30896550aaa3c69504dd54e62ff82630f421db409680352a72030c00493f90d2a04b4044835706d20a842c2857308da2abc0a593ef0e125516aa28ef3084a3bdaaa2c40f08263c42a9cc0352a72016c225843d0bfe098c3d1926d23a6139c34a8dc91e2207a427593ff0826550e6ca93ef1de5550638484f29bb715cc2c2846f042e160427c953918d22e1464086c702ee376aa9ec7e3011d54ee137835706d20a842c285732a761a5423690650896305aa9dc26f06ae0da41508585043615cc10e91c708de305ca9cc6952a35544610e8219259b0af408e5195889a465228dc4d305de31aa137c36906be09bc16282a72a3e0d5c150821d0432146ca9c80352a224b3467b8051009e35646a685fd059e47eca9bd1bf0f714b3616787b910c246fc96692fb2a6354c402e80511a1154c668b804f1ca954462c285731ade34b4028846f2a61146e1b4835f04de0b0416282a72a3e00d4a9b851b0bfe47ec3d087bb059e0da41af9511058954de1b4835f04de0b04162951f06ae0a842c2821b0ae6087410c91c708de54dca9cc11f022954de02c821d0436471c15380352a6e54e4a9e953b059e1ee43de886124da4b340468dc103b6079ca9fcdef06323ad2a9dcd59081254eaa9ec765011d54e66b79531aa623b82a9bc21d0436471c033953b2a7254dc780553baa6e3572a9cc2cf0f7221849668ecd2a6f191418a451b806a16142bd85730b023534733812d0a360b3c3dc87bd10c249b49668e5500b636d4a96808d00ce54daa96c1e703b6394418c8de484df09bca968e0caa6f0c5497e451b8c3a191431c8e591cc2019c2f984150a3554d6961808eaa5b54b471e92fb0f421eeca99821d043204746c1552d9c7a0d5c1b482a1043a0864a968c0eaa670acc09182ceaa63113460b426f84de38f29bac639050909be2b98585043a086c8e3846f2a3e0164027803506ae0da415095311ab233dc6a085fd26ea353c142861d0c7209bc6b45531aa6211343428c5caa63345ca988e77050a191431c8ecd1db6105460a55318562303a3d3c2b10c56019416787a704f954be28f8324a6eb087410c82b10c56019413e87a90f5a464c93693751aca047469e848127fe35740ed83fb1a8954b6159811d1a7954aea9582b3055e3a32a95c5850af615cc2c08d890562368aa94c21d04320472a93ce77055e363aa92c4031465548e10e8219023a460c153811f2749548690e808eaa3f0d5c1b482a1043608744bd897d006554761c883acaa37) (ReplayFast.packedGroup 6 0x3bbc207841b2a8a35747669299238e371497e80c5259e1a3478052cf843a0864a9982cf25263642062c0370f721ef43b591bf24da030c062825f001205b404652cd88ee35ba8cac479232a34f272ec4771cb94b26766868d1e193bbe777835706d2097492ec29b18293bbe70a8d1703ea3734693826f0b0a15ec2b9858124ba4bf423b8eeea4bb345c2c2821b0ae608748e3846918853f9e7708d8f26aa39da786c4771dc13bbe3468e669a4f35a46938f151df64abc033840f006e087410c808f0ec61eec23c92c91b3937360fa91bd1c6936f66e681ed1b7939763468d6e9ca3023c90e927e9c331a341374d5980ca4b3c93f4d359e36106c7704d1f828e2a5a68bc1f51e1a38d2684c2c12a51340e01b803d1ab133de67b841308123b5a67bcecd083e3bda2e7c03b006e35320fac26f0b9e1a440fa424da5e2093421084151c31093668d84071a2d07d613785cf0cc207d470a836904360d5c10e8d230c22471c14d824d19ee342468f804127ae10343d08d1b0eda4fbc67d9539087a19f2126c35706d2087410d81f51a46471c14d85cf1c2a08642148427082a4abc7888d611fce4194779824d27ae4fbc93b879d0f46052c6ca852124da22ec54280a700c237e49b593fe8b9f07d410d821d0b9e340c8e38d239a4610842138ed29a47347c20c8d169a07173c0fa8e15043a08646818cf71a5a342468f93d702621e843dd9533059e33ec15381510225340e10d821d085210842138415255e3b4c7888d611fce3c6c8328ef307924f5c3d087a30f7649b416782b11cfe095c9e480331bf2016c3a4c51b1b91173e0fa8e1504de0da41ab85cf0536340c2148421082a1d246b28d4d1ab2357401d861108b650641f291b11a82139c7288d3d1ae6018430181d903b650123a4ccff1c7a46c469a87491cba348c6cc4d359caa348c6c74749a3620d5c1b286112a8e116c02d83e509ce0c4c3a48db51afa348e9eb95372a651d261b4835f23620b1409680371a461dac8df93d71b0e029c03082b3018226ac4d78c5702ce1d22691c12d006e1d843dc851b2a660b3c6bf93c92a5533fe2c2857b0ae6160497e8cff1e01340e2e78cf71a5a342467fc61f0bf24d8c9eb45cf83ea086c10e91c71dde33dc6968d170c3e101c20e8d1b1a4646c467d821d043609541e5803300b233fc05391c71a2e010c2fb83c124ba0fec8db8d351a0613f403481550b9e1932777c21d0436471c13784210d3a3bba8d8c36906be087410c811d23620c527a8c4811b1d3cbe03080631b3241a46bf4e19a5e23b326f2d54d1bdd34369f7814a83eb385468281f504de087410c8e19255e4f1401b8d0d1bca3cbc3118067266a419423b84791cce361ca91811d057a392a797c5850af615cc2c092fd27ee4f3403280611e0239ec9aa8d909e3f3b3499a8e549bcb00dc95786490b0a086c2b9821d0432471c2348de51d9a3b4c23b84791dc2363c9668f1e9bcb00dc9ce95191de53436682826f1c2a07d470c93c5006e161410d82170ae6160410e83cb1a1a3c446f28e5d04aa471c0198ed708d20164939844909e637343f58bad19ba05bc3b384ea9bcb4fdc9e6806500c23cbc74195111b3134361378e1503ea341470c93c5255e4f4c7068e1904de385468281f5278a543c95793d30796086c10e8255238e00cc02c8d0d1dc237048e8803710aa216c8c9926d09d6146c0ec954d1bc934361e580371a1a215442d919324da54d493984eb0a360764aa68df89a1b4b4c94a861d0c4234347a8550fa55e4cc4a8755358436087412a91c7006601646e492731b81379610d821d1bca37e48e392731bdd543e01b84eb25ba023c0ec806500c655346f495111afd4f4e01b93d727ee1e843d1806100c61eec93682cf09d60a9c0ec954d2a5235fa9e2d2af1aca4f149e98d4d00764cc4a87808f03b2018ca0253d3a78a0f2c10d821d04aa184c8e380331ab200d402c8d4127a6543c28d81d9280b55346a253d38ec249b48c9885b26524b4c94a8d731ade188431286611aee353c35a9220a78b086c10e8d5d2726188c03391c71ab200f4a8b52af826604b46b04e199a0a385470c92af025a3522957c26f0d2216142bd85730b024abc9c993c525fa4f3478053c5806e019c99a808f278a399a9c9cd4d1aba4cd603393d2a55f09bc348821b043a471c9578d591ade357401e92d300ce54d2957c21d0436471c99a8ee11e02188c9575335843a086c8e3861f1c3e4abe01b929510b649b475ac08f00ce389270cc26f0d22386470a4e51824e04b469e4e1984320da41af821d236a1914160811d2a56308a702c1512305344e039887c9a1b147c8cd41f5843608740fa8d1319ee345c8e38d0d1a11344e70a8d131ab21714096803710b649b4275808f03da078c0328eb51bde0c6473b4d139c2a086c10b821d238e344c6a685f90076171442a885b237e49b4132950f05c207640f181e91a8a3504698c05b249d344e686812d043a086c8e39331006e13ac04781ed03c601947288de50632392a686d39327ad0c2604984eb026635820fac1f51c290c1603383f683eb4cc46868309266a00f42fb87df07ba14cc2628e1903ea04b4275808f03b20c1403282171d224abc6dc43059a2607d610b8d411ae60c140cf81d903ea02440318d449a27085c27581d903c6344c18c819f060a3812689c3191b55)))) (q (q (ReplayFast.packedGroup 6 0x34f424084791ade1a446b04f15818a105402f8dcd27a93c362fb83da9b3b3674aab8e388b9f03141b4835f0b9e3b6e14082be99ff031400b8cff1c33105468fcedb081e3c5267fcefb1aba109c779869119fd173e9118121018a005c0448e390432173c68f8edb1b2238646074edb882a1024aa38eda9a3f3734090955b0b0a15ec04485730b02347caa18f292446031402f8dcd04323c349fb8e191b393ca6a8a8e9e8c571a4471c45cf9b9a558406241219b9a03140448e39010204840a58f411e510486062808702420d7c0408369057e017c00b8e390d22551c2e78e871c9639cc6a7862b1ced173e062805f0b9e3ac479e8e671ade3b84315c42127ed173e2e79223018a017c6e6862b0f5a49b4047921d056e303aab3ceab08423a6a315c62b24fe09f4ab2c2b71b19558e7438e8d25a639da90ecd9d0842363a6a4cd951cfe3524157921caabf557c0474d49a5ba3522aafc75f229e499a090c0c501023734044955f1d560484ab0c14b2ab63ca2090cd53018a02046c680871ce6017c71c95610242556c75855618842557474d555f818a0d7c0408369010e0afc6e680892ab654ac68f555d88b64702aadcf411c71556673f82af1b29555e24084791e7a1a4478a55558d223a8aa9ac0552a69554e43986c89fcf016c7f35551838e0822aa1cd4d25f954de0f9809aaa6b184c14c8270a4bb44b492e84811e3554a6230922eaa4f460ca92c13f0189546600b804b0189545e38a830ea7ff0abc0f093ff243b487413c550f80ae11749175419828a012c04f54058436087412b808700654fe63028049242b48548fd53f183c2024a9e9c30109e94f26213862527a14f1623c8e24a7470204a9453939a46545c769536b9d463c6c93f8e7ea5ef0df439652cfa2860eb2966c15102314b2621084291dad4abe611810317854a4e92e912ca513021c9d1525d88f6469e23c8f00a32b0c6c297512d8b0a15ec2b985811b2a368c23b8d909fcf086c10b92889e831a3c7234f2984322a0c2c283690af60d7c2b98581058a2a5c0818d8d1b2a368ca958477010e3642786d3931ad13bbe9eb8e61aa6e0b3a70cc103177538161578c0e8ef30ac4965927e82f31de40bc4dd18f9620e26e6c0c51c2a3524091812d1b0601d4682426f80e609fa0fac26f03ea101c20e8ef684df3b3476d84111dad07d60fa8efa818b09bc062869d1c8d353673384811b0d236630880512a85221e9f88e1e83eb101479440c5818a221c0fa826e8613101c89640c5818a0c2412b8d271a9a373446c840d08323b3246ccdcd0612221c33f80c504ae349c13b88d91d9a11e47f348d9843a086c18482571ba200cc70a888726aa352409885850ae6031469384690892053446c4dd1818a0da41ab804f24b9373618493f9110d353613783090b0a15cc06282571a4e11a4443868d26aa35241b4821b06ae087476d84491a9a0f2c019804f0536305a6a6cd9d08f23bea443ce2b018a0c2412b821b043a221c027803307961d92443c0c50612221c12b8d2706d20d5c14d91a70b0a15cc23492cd1a9a112463d840308323bea6a6cf0d1d99345e19e81c713d71bac192488786d20d7c1848639018a0a1416288870ecb38ac712863188ee38f2184c30913d60c2431893ef1c490c2631887651c56031470a826f1a2e0c24a95868d0f7a01044d693d70f421e8c3b687e91a9a49cca934d4d8c2201441f4843d2a7236440288d08935b36741578e868f7b392c1578d8686130d7c1b482bf06ae1d9414d89ad1c560d7c1b482bf0c62031410d821d06121ef40194d27843608741e480510065345e1af8369057e18c471580c51c2a35746a78d3d055e1ef4684d28723691ef62c2857300a211a4611848f184918c63188e2b08f2360a318c7bd06ae0da43b2829b1c56031413785850ae618c44f58e191a1211a468b840d08063b6a68bd39d1c3d342610d821d00a200cc4df835706ca103420594891cc23ca427384e91e82374418982ef136527ae1b4835f1a1118c61f78d4f1a9a18c46b4868d259918c63188073043a086420693f310a6453c949827c939721548df88408f7b1ef41ab83690eca0a6c2c28573079211a400f89cb01891ef61b4826f0b0a15cc1e484691c5638541af82bf0f7a27aca95868d1a2e3a1c73b8d1b8c46103497b4d178c620abc6c7840325ee36724f5c9eb089211e46c747bd88f234f23b2ce2b043a086c8e385850ae611a412a80c5009e00cc1848d49043a086c12a804f0066471c70f84492a490c261e58e2483eb1a3c79240c586d20d7c10e82191a2e37340628ef31dde3c6c0fa82c1023a12046ca425f85d630420face151a2e07d46e68d270c723bbc1b4835f050a381416240c59a364dac0628e1503ea345c6e68d2704de123c12f92c9089235748ca92cc84bf031468d936b091e385468b92af03ea3734693826f0b0a0da410d857b06be15cc2c0821d04320f248e3868d259a1d9497e8f01259e11ec3dc87bd1b221dac8df926d023a097c04783090582002412b80c1006605b402d8dc48ecb16142bd85730b02087410c806708ee11e46d1811d011e0a9c3b252cda59a35729b5c21b043a173c8e38d029a5b1dac06140c5818a346e6e68d1b1dde11dc6964eef9c2a09bc0fa8d171b9a1a3469340c584de38540fa8d171b9a349c2c2821b0af615cc2c0821d255e) (q (ReplayFast.packedGroup 6 0x34f63f591930ece2154047929500c2018c3108d7f063e369a68fc17104c9344e7338e6f1cd61ad633086b50c1e488267fc219023e04cc094922b1b191e8e3cf80170f46047c0998129235d1e8e090879f00a6005c32982bd0f46023c049806500c607646dc8de92a9a07a474147a382421e7c02a805300ae007432982bd24da216c3d18cff00ca4f2267fd26d10b61d848c983cb1c7239dcab18db90cc218f499492951d2218843078e950d6a17ba3d1ce551c9617dc9f5479f8ca60af41e581211c72086c10e94050f3e10f42328d130f4633fc04787610ebe464c8a78d4523ee395473b8255109600cc0408d1e99ff086c10e805f00ca00cc12a8e4a8f470484329879f1a260af41e594050f4633fa689ce39042e087408f813301ce34f48c58d448f4738e4232843d0ec249b48c9885b23ee4fcc73b479f857a0f2ca028653024248bc08f879f10821e8c9368cff811e272e0328e108f3f48bc08f8e39043a085c0778299079650147278e4b00ca1894047875f24da453c42d884b25364a543cf4653857a0f2c0908e39042e087401a803d0076344ca0281330b9e119407782991c96194c43d879f9a3e0a9c9d145cfaa6a395215ec1211c72173c4e582bd006a00f401d879f0fdf119470f479f842e087407782992556395215ece39042e087415e87ef0f3e047c074952901ce35bc14c87eb19fe41923cfc7ef057a38e43cf8067011e1d848c98d571adf10f47868d4e9aaf019c0478761237e38e410b821d01de0a64420869120c91e7e71c8217043a3bcc2309529028203bc6c8829900c23964047879f10811fbe15e81330fde1d8475a47ef826602dc71c8585042e15ec2b98581043a464c8df87ef1c3e47dc21e80ef053221046ab92fc8fdf4aac71c42bd9c72005c02b805300aa1fbc6b7843d01ae0af48c98f0d1d9a353c72a813326691fbe02a8053002e035415e91bf1082383215ec2bd043608643b087ef011e024409381d91c4a188c1fb84fd2306075c6be81db1afd0af610e821900ce01940308e7b1b220af40894d6f80aa014c02b80b7042e03b408f8d6f0ec2023c033806500c63b346e28e591cf637d42fb939b2a7535be78f91930bee355c6e28e5927364ca43ef8eb91e0a1c3477b4d578422019c311808f0ebe49b43f6885b1ae60fda4e5ce39042e087474f80671396344c047876124da464c8df885b1a7a3514077954b2499351621e846108ca3a8c8fb8e9a9a7b38e414c88411c9d344e10b821d1a25272e0338e39042e087408f89cb006a00f407484651d35272e08f8e39042e08744e580e92a52039c21e84651d460a6474d91f71c9e1fac67fc7531081272e31180b70422015c02a954b1d36393c420879d0f461fb43f483f707b610bc24993c28b9f048471c85cf023e272c74f8eb100ce34f401a8cfe9a7b3ac4a948dda99ff188c05b821100ae015474d8e4f08ee21043ce87a30fda1fa467f49cb823e38e42c2857b0ae616040938133139634f46d18f1b2a52005c8c14d3d8c4638e469e8d4f245e00d402b80551caa17e46d24d3d8c46019c05b8211007a4b4c42a885323261fb467fc3f708fa4f0a4e5ce391e023bcca94950f006a01547668e5913964b4a2e7c121042e173c12b8d451a7a3c0430f8cff25a617dc42a885b232649b41ee808f0126131403181d91bea0c6475c81e72522371267fce390436087476683c900ae00cc67f805f27a134f605b8e390422019c311808f0ec21d7c9369193237e1fb442d83f71aae35bc6b988411a7935ce31185f7273e35a41ed4d6f8c4602dc108805700aa3b8473385f7275e4e7c6b4c42f2775355e71c848108ee4b4c99a8d5700ae015478f4d579a9e085c10e8d1f01d203bc0a08d53853241926a7c46108ca3b4a6a2c2571c72086c10b821d006a00f401d8d3d19fe120468f807f00660f2478f829901de118423b8ed299ff161410b857b0ae6160410e92fd19fe3b3269ec217043a3b8467f8e669a3f085c10e8d8f19fe361a689c0351a251bd60a091828b9f04841b4835f0582173c74f8eb109021bd46c64d13807a00ec74d8e4f19ff11943f9c29901dd1bd610c8ddb028204622e7c5cf0f4e38f22e7c1211c72085c10e8e7b1d1a4cd4725829900aa03bc23084771cfd048671c80c51b9a005c02f81210b9e01fc3f98cff0dea353c73d8e8d006e11dc0478e7f24da216caa395628deb03142e7807f0fe638e40908cff1a3e01f402f8dcd0c4a34f401b8d531aba35146bb8d6f1a26487c2fa8d570dea35ca69ec0c500be18946e693e5011d347e062805f1b9a3aac6b48e871e7a00dc7284cff818a005c67f8d3d1a3e3bea69ec4151b391fce71c8661018a173c03e807f0242017c00b8dcd0d221fcc6ff8d3d1e2a0a9c70c8dcd018a017c09085cf00fe01f469e8f291ad2353c6bb862325361ad48a78d7310a64caa794c0c500be373401b808f0ebe453c06285cf00fe017c71a929b1c2137fe0628121004a009c71c85ef0c2619e467f8c148fe738e4348863b0fe63bec6ae8e7b1bea3bcc01b84272abd1fce71c8d77006e3ca468f8e871bfe1fcc7a24f29882a4f526bbcd691a8a353c6bb84150fe53c562e78e390d22022410c92cc9a7b3bec6ae8ef3006e109c9ea45cf8242173c69e8efb1b22357471c8d9d26624b726cec4271de61084aae8ecc9a7b367471c8f15006e) (ReplayFast.packedGroup 6 0x18c41af807906d201d415f807700be086495783c31c72101c2068ed31cfe37e430891ff2556093c96c84e91ac21ea48a98dc88ca7456455c463180ea1e92108d519042238e41b4835f11b20fdc062807900ea0afc32986311c29194e03a8d828c6301e444393811c2118ae1088e348c53556475145cf811a34122c2cdcd152d0fde0a295288533012430291fa849b3a7c75880752a19084671c86991c8d039e10b821d01ce024e33d80e8811b38e41b28581011a024c10882990b0a0fdc12b86390d3609341e49211291219dc27386fd0d750fde71c808d0d1a38e4049821105320fdc2c2ccf72a8e55121fbce390126084414c83f706d20d7c1608e15011a02243b2824d25564a640628dcd00be16140a5807d0c521eb493685cf006e00e46a04629a4fe4dac2078e7a8b9f173c2078dc50a3637d22e7c7491bf1161610c8119252644b42408ef287ef3c04204840f1dc2551c78d4299812602342bd8581079618dca028299018a02141fc83f70a5e0d7c1b286ff06410fde1af83650a3e0caa14cc08d274e38e4046868d042238e495587651a6a38ac20d847b1b1d084671c808d0d36084471282991c2a024c0468e3907965014956858507ee460c08f89cb1c3e00f404787630f764b1c9d143f78796024ca0283f700ca01846c443f78796024ca028e15043a086c2c2803304aa0a640468e39255a1a341fb45858532023471c92ad0796024ca028e1500be0204346953507ef1bd41fb8e6727f23b821fbc7791c964fe473b42998422385404980c505320fda230c36506be0c821fbc05f004e3bcca0280811a910a6606280271b9a38540498e39011a02241b4835f0532501404082bf02962ae4346952a8533031402f8dcd042238540468e391aba00dc047875f229e1a3402f8f0124fe39ec03f92928423024c0468e39042200dc1fb82991cba358214cc2110076383471c8093042200f410b821d05321fbc07743f7807600f410b821d2a8e340c72a84610fe5084603380931c72085c10e86b50b9e0844aa384612a520504077811f053235349fc862a8423173c35a83ef1c2a024c2c2925d1c7254d412b80b70436087410c807f245600cc08f83c90c62019c047875f0fda1d848c982111e363b4c8328629275e18146b483f68b0b019c1b4835f04320b042c28119023e023c3af914f0ca516161f7912d2526161473f46f582661bd23d1c027244d1ad60338dcd011e1d7c8a780c51c2a02340448e390d1a1d9435a8dcd02962a723b2ce390d36023235ac07f0ca738f493f8e108c573d4477040939c72023404985cf0d361d922e7c08d0d1a38e22c2c06504ee049c047875f229e49fc8d3936a849b0934204841b1de50936766840f1da504860908a6702de29ea090c17702e22972049c017237a02360448e3906d2085c1af812101264aacab38e35082a109c2108d232592353c7668585002e00d40298055049a370472a8ee123620b142fc8d8f00c2049c1598b6d0b9e02346ac87610ebe39dc8df877b0c8a4664132906909fa059c0da8dee8b9f07640ed8de48b0b0f2c71c8217043a5014a9480ef1cee050414c86251b1e3954421803b22a2210215ec25500aa00ca049ce35024238e410b821d0ca6024c01a803d0076353c2e780ef0f7a354a049c653057a048471c80930b0a1ad43158e390796501402b86911da51ad609082bd0ca6024c2c283cb0d6a501402b805300aa3a6c689811f024e460c6c746b582420af432980930b0a38e410d821d0d6a471c3de90651e363a8c73f85f90f3d1ad673b86b500ca3a6c6c781270f46023a3dec61110991e8e74d952b0f45161671c8d4f002e017c0438081245e212c08f9547011e39dc9f38d8e8127194c15e81211c72085c10e83d10126161400b805f0102212c23086912a5203bc08f8299011e4fe472787bd0f45212e751884b1cfd161604986531c721614315c6911cfe019468f86250c56548c425cd95024e54844254d1faaaa38e22c2c0930bee0f4432982bd02420da41af82c10b0a39cc75891b12aca308a2c2c6b52a56161403087a319ff049c04747a38ebe49b48a7885b2536558a2c2cd890b0a1e7e032887c8d6b022407991830b0a047c0a0861f1cfe01949c940938ca60af41e58121010e50140298093023e385409386b5230635f235ac79f023e0f2ca0280550c8a021c2fb81270b0a1ad430f885510b64b948df926d099e347c04891831e5d1e7e04392f08deb049c6ca409382420af41e5940500aa014c2fb86531c7234f40498dc925a61a446eb4093857a0f2ca02812100a601542fb8d3d0ca6024c3b091bf0dea18ac42090648deb021c1b4835f0dea0b1494446f581e61ad2049c3cb280a014c02a85f71a7a1914043808f012601840f48f2f2a221ad696985858b0a15ec2b985811b461bd478d4653857a0484329879f002e015c02980550f4633fc35a95111a2617dc2e28d3d802e215442d9193237e49b41ee808f0126018c0ec8d1f1b560c64aa68dbc9a3f347ca964d139caa37042fc8ee10c3e193c42a885b237e49b48fa851b2a7d1ad600b805719fe015402983cb1c72344c72a8dc11b1e17e4030808f0ec249b48df885b04ca193c17786210c3e3b9477486b51dc1344e00b8cff00aa014c1e58e391a7a35143b0926d237e216c42092d3252a36d431093291a25351604780611b05))) (q (ReplayFast.packedGroup 6 0x45fc079867f259208ea993c28305810ed61cf83b4a5cf01e49a352c9a27e52f28b1c3a522c5370633c8dc0a5374b2494d89a51352085c19b923ca5bb037c14d45158a7a145215cc68505714b3637581d306494b1e1bb92c69c73164471c52c99ca20ddc61592c7871e0ebc3ea889528794abe225872c857303f415c529ba53639444d289a916f60ddc1c9912d0f261f5c1d6832d247a08647258bcaa47b0b5479791650e4648f294dc33725354a762c79482a5370b541c9838506ee0ebc3eb8d2316f51fbe07d87eea5270cdc948c38505aa348a945c3770e554a1e0518f9ca4bb19fc9ab523d85aa45941d087251bc948be0e08208a44f1b540c88310a44719ec14f521f9d6a18c290ed29f0c6148361ba8630a3ff01d403e8206a3ef386445051efa4fa14c28e3c3af0faa46c68a08e4aa35f0e4472551ad9a6a469e89f8238a33334d4a098238a31715b42be846e81e30e9407851838fae0eba8adc25b1d0d456633d938890670e141d294bb22b6033406f856b0ae220cc7798032a2a752f48d6823aa2a345f46c3512da28a1dcc6c3872d1fb702dc33493889ea315aca484f4586ee0e4c7a0d48d075d3cf6392828d06dd3cbe1c282690da60c32794c67f0d491d6e3ad813a9e3f06f49734f1b80ea027a741c0e51d053c5675a91609e2306dca3a4f05892e0fc42424f01841e082403b809e9df7155425b925e9def45143964ef384360b5c8b14ed786fa3b5c8b04e9582223a52774c19329d93b9607c839504753b8608c8ff69daf45f497c4ed384ce48c2766c08305093ae60c0819300653ad63c383ae9d63450c1d74eab870e48f2753d14304753a8e25787a49d3f540c1224e9b816e361a73fc36306aa0da473f4e95821e00ca748c17d00653a3616c86ba93b30c34187805904e127564ea89d90bdd3a1e16b80329d07164c11a475b8eb61f6a73dc3b31cf608ca73fd17326860dba73dc05301d539de11983b300a648da739c787076139be8f78fdb20ea04947fb4e6b825e3f6a733c2d906dd39761b791731cb30a342f74e5584d20a7a728c2cb1855393e35c85ee9c9703ec11d42f585ea0dba71cc197046938d616588269a8b16446a24e31851a4eaa70cc7dd0759385635e84f69c230e4411d4e0d871203941504dff87460dba6fcc1a7041137d614686669bdf1e6c3d24d67870e359a6f5c19109ed37a614491389bcb17bc6e482830645376e35f92a69b931b946e44dd785aa4d4a6e4c6e90bdd37161c383b29b830e141348289053936f634386890bdd180e4d6949c808b01143014d418b223502314c4070c5136e603293fe9b6b189428e4dab842e54126d3c3772a15368e032951a9b3b104ca8f46058c0a4de267bc59119ed36662fa95489b2b12dca694d91892252ca28dc0390a35363e1c3946a9b1b0de4a1d44eb806e13aa3d9c3c70f651f061e387c0896b0f1c25a42d384a60b4a143c251050d1d1612887449b1307749454d8786fa089a6bfc07b283135f603993fa9aef0214aa64d73883e4a726b7c047265135a61c4941a9acf1644a1b42f780e20bda6b2c39f237520ce10c88329ac30e0c1184d5d80ba4d9a13ac05d04e9355e1cc9141112a353a6a9c39f29e9353e69a82390db6069c297455f8b32157c2de4d4da3823526955829a9a8b0ecc11980af23413506a9a861304e634f60ca82349a6b0e6439a4d2386fa1dcc8a2916128ca4be268fc16f1a270df48b04d098dca1ba433b4d038b16128c2dc4cf7832e278e36a84f493970e24a3c49ad81b252ea442c8390b49212e06d94d69087359c6b285868fe70d4414e47ef8476501c09d4179814e00fc0bc47bd835a08e23d6c5a50f53475439a47a5885e15a23b2c6d528f51d8e0df83a306411d7e16082c5015e515a3a4c35d06a219ec15046f5974602f466446b58b2608ca318c0bd044d18ae307954e8c5300f42fb88850c4617dc926803d10aa214c8c987ed07ba14f418245cf874609122c0c4af29ee144a238c03b0bf222121fbc06525350af68c991bf08e1093625393128423086c10e82bc83eb483413e40e78bee107443e408d811a341407381f500ea54920fac2111c7207d41fb807b049a38e410881f507ee01ec2c08ef71b323b5c46c84791e21160671c821103ea0fdc03c807700f6160446c85848b0315ec2c082110a5a0d7c1b482bf0b9e3bcc3148df90a0a30a22e7ce390816108c6c88efb0d1a11ec78043f7aa32031494383f7255646d42e78ef71de6105c76645cf8b9e3b5c2058ed28b9f10142018f108b0b387c126ce31080a38920fac0e72a32084471c821b043a07d406283f71b0638ac126803307964f12126ce151b060d7c12b950713c60abc70841f586d215ec1af8581043201ec03c8077012e0afc2968c23264e16146f540e7842238e41b4857b06be160407380c51b9a01ec03c807500ee0afc296824d152e173c7558e9f1bd63a9c0fa850515ad173e10880e7018a37341af807906d201d415f8a97049a01ec71c89ad03ea2a722c2cde9055e35fa0fac1f511b218a420684231ded093607380c51c721a342c2807b04991616062807506be01e41b482bf2a561612073ce392a32039a108c5cf042201eca8c8d088423023468282110c56389471584792a4e360a315c2110c5601e403a86310d6a39ec7798d9125b20abc09592ca8d6b01d46c1862b0422) (q (ReplayFast.packedGroup 6 0x58f6309867cac774f1c23556398a9615145375637a8f648dab1ac1a70a6129c629f8a70ac6719a40465385897e4e12b18c2cb18b958be3228676ac5b4d1c9d4562ba3820f948ef8615062158a6b0a86a48c131824306830cac4f58341f356258c160faab11d6231686150466b56238a8e14e45a242fd870a0bf2b10ca5f0a8e2a42b06c3870326015c1164e6bac1a39aa8adc38722b60c3c18682551d71587e1bb951ca65b0fa400e85ee81af035c01942d785ae4cb2b0ec39518414e1616b9384a4871754921561baa5203a2b0cc129024e04ac7c846cf8d9e48b2b0bca9d18460b2c61c4e5d870a3972748c0531d21446e886911b082a3f1ab0ac61107c9584e0268e910141584603d8ff7809e027a094cff7025241d2a73d4e704710bfe0278f1a85eb0bfc17a560f840e0c04106560dac1a3f840968f90ac1b04c40998f569cd741d47358f8880fb01f403f9380abeb57d46094e87870e085c8b98e8706dd582e03d814eac13200c2d355f5abea2a527a0c3771e81581e5418bc105962ef235ac0db0d6958165e682cb1509580e1c896018b4e1e4411d55ff978a127c54155fd825a3562afdc56d02c157e61c894e8abef0b2c58355f58596303aaf9c54715a91d6e2a5808b094210aa1d8c75b076157c61658b16a2a722548a082890742454aaf7c5911ad154ee011801703451b2e365953aa8df0a8402c946ea96f3574a5b925308d557b6062836eab570df43b991451b0e1cb405b95aaabd712dc6ab55e9a2ee1cb2af3c1c305020c9aa0bd253282e08b2af2c18b046936562c88d94abc7164411955e18b2213caaefc0df030e08b2966c019259957760fc8244abb7006400b8114abb3013c04d4e4fa2d6393c2c355b381fa56caaebc213042a2da2aeac60f0db1570e2c981872b85574ea4f84af290d516636a94589d3f166c74f55d180960812741c3891d05573e3349574aad30e041ce9568ab9b44d46614d3d8b220e2406f8d3cab970e04a25559782da565aae4c59b24f1571e1d0956aab8b141c11c55c381c208baae0c1bf041156fe1bb872cab7b015c91b55bb8dc612f4295488b8c82222aadcc17129b156deacc8888a67f0e0c99f55b58cf63832ad9c6852b1d56c61bd872eab5f006401481a09ce70cbc7398d8ca43b4874725549d80560094a4e555faabe4582089c02b004a044aad6c0290046045aad5c669053d56a63c295a7a28255daad2c2dd0645568e1d092c8ab431a4414f54ed872653b2260c4c10d75567e27984f50da20fa2aced5910e6d566eacd813102663d82acdcfef025a3f2aaccd141112a454a178c6c702e20bc290fc375243d55ee8b092f902c655eaacbc171176d0bceaac917d293d0976179825d053956461be9590ab2b0cbc9f38d8cab274f9433755919132228470cd5631c31563e2178493090d563616d8324ab170e7cac4c381077104e609c83b0ab0f1584105558582c6158410455838c6e17baac0c353064955fe079957d87464f7aabdc6bd2825558e1be9562aaf3022c0f75335a9f606fc99a8762aaef0e647255575851245c4ab9c29d00aa55c63068272aadf0b74ab6c6cb245955ae8a0889523320d8c8a955698512555c44c879322a5559e37581c7257a4a249cd55658c1a0a7aab1c773228a4584ab0c2ed25f1557e17792f8aab71b44390555986f205dc8b0555786fa1dcc8a29556a2a70e648a955579b0e45ec39655558db65292aa6c77322c1552ea8c954580ba4db2aa1c075022d54fe00d8023013554ee36885eea72b0a8414e80552729213e015801d01d11e8e42787a2aa5b0f3c1e484f0aa5701648f6552980aa014c185412982523e22a1dd43b0fa9549e00b819caa4b0c3c02c830caa470b14160807f24555486010801701d5547e1cc8238aa370e6411d55198b1e11bc2be84f8aa2b0fc484b529ba53630724f5c1a713d5544614780cf25fd516e35e945aaa1f3574235550d8cfe03cc1615505839e52aaa7bc19304d709ac18854eda3ee1cdaa69c25904ae0b02a59c281295601f41615447a97a0e64a23549d822a541aa48c2d50da61b346f252138e4a484aa46c48d0d49520e0e781c90065399e3918e66a8f7014c02a8310a38b163c8e252cd802e045a774c593070e3ba20f8c7950f0607c2525c3a32599291e5238a4b0065519636a859128c94f8ea3c93e3061546661cc9141112a4662a3cc30b0c2e0c3aa35c7fd102a11442b384d49bff0b546ff5465832e504aa2bc30d0c262762a1dc8951a6950de0e99380a8370e4c1d754138aa6451aa02c59b04914ffe8af92f8a7f7163c23353f98f1a227a9fbc39f067d4cd699a8324a7e715fc2b884f2a7cf1e1c1d653e5904a215a9e8c375279305bc8b053c580ea01e415f53c3838652aa17ec36305fa0a72728ce5118814b761c2826725b90ede1cf83b6a777166c0e88248a35b0e6416a832327021b6c0d391aca75f15dc06680b4a7470df4318529ba53644ec620539f8cae1c7a746c4bd0dc61b3474651a78732469ca5e539b8ab614c29c9c4071f7d4b261cc92c8a25b0df4896538185aa0c829bcc3d32211024e049829aa6d7091403e9148a6cf0e140c980df04594d4e04d9343009a08b29a1c04b01394cd6321807f05091ed603a809f0032044a17dc2fb06dd0ae61cb868505721ed439c53318e6a348c44c532980960a6a964c289057e) (ReplayFast.packedGroup 6 0x144022967d050a148c6e4869b0d2a0a449d586672c9e474a022c6f70dfa5a1c037824d00b6014423286f10dfe01741888057006a005c31a85270d361a5414f826304f2011412f8fd6808b1ab42098067225643a481e8ff3025a0112356d0e121a23facafe91188a4f148c375919a8a47148c2939115081e447a293c413084a4442291cfcf1f96102c7e2446588ca3f3c0f58f7c88cb07b40f3903c84f33e7c86784132199093603780170c6a1bf437b824d236a3c6c88890fd082e4452126c06f049a012c34d804f053e1bc437f804d06221bf400b96870dee098c7278c1105d20bac81f42638c6a46d2126c63500de005c37e86f70ef611948da852280df196431a86f70dfa093403786f104c6119413c8523a1fa107c88a44658dee3f1413cc6eb288901be37b86fd0c6a1bc432c9687049a098c1f4806f1f9e44549d9840121aa416c0f084650a4612340f0806521d21a9c9f7900b055e36e413c803b0f56433c3e4928d2ae1119622d84650d1a447c7f990e9225204bc01b8d5880df19641f486f70dfa18d43789687049a098c037842503da148c22d84650d1a4444871959b1fde448c9d980371ab2434a291c65907d60fa42c796870dfe1bc437b86ad277e1a5425384550a4643847f59119006e04b46ac90d1063e2a54530829f2b0e55c2291c6590c6a51148de86e30a46149c3d146ada222417487186a708024ecc9f7905921a60cc480480630f8a0abc98d406f8dee3f1437b93b31f4210047c2806f0cb20fa47d586ad08b64ab4346959b0ef23f52356c6f71f423eac2008f8500de196435693ef0d2a3dac7e582af02564b2c13c46ad9f563e843538fd5109a4e9c25382b11ec23dac1618123152d098e3bd83c907d60fa4262843d1e6e102c2098fd71f964efcaa386951ec23f4c7ea85fb0cb619bc432886710e61d4c1318f9f04aa55c413882e1070a1b2415086ad1cb13cde3bd8fcf1e723cdc2078067223e4efcaa38695094e3fcc8749129025a2a543bc8481053e4354805807f27791dee3bd8fcf081244223bdc40508263ef2126c6fd0dee09343bd90b11e4b10148494f1b9e364424201911e9e370fbc20591029c9f432c8674dcd81b611aa126c24d0ef71bdc85086eb2605093637b824d0ef6102c9df90a88ef71bf437b90b0849b1bdc37e865907d21dec7f98dcd049a0f248748f1b21aa01cc727868d0ef244a2727c6f70dfa447c32c83e907d6163c1e4846d0aee10d46818e4e9e37095c03c93470dca34246de86a69c9f196431a849507e231544d286e30bdd0936126869521d2435489480730ef1373608f8f1b2016048c874477b8cb20fa41f586350dfe1bc437e86f708163c943bd811f26264d7c0518f1b004a42a446c869508aa37341618e4f032209cc052829f2bea41ea727c58f109215d42bf8e4f27560d8c1ae83209e4b19641f486f700ee4d7c25390a88ef75a1c37b8ff520b2079428286f70de21bfc32c905d20b24494b4380711e4a3c9c19887c70f8a46fc8a7877b252e06d4869800326fa4eb4832505d85c209cc87a4ff58cb20fa437b8695094e3c6cb46905d09023fd2b46c5050dd62a8ab45c07501395a26032808ead0f1bdc37f9086a207440c2029110ad0b344c5d156838a72169289bc393226e506ab04d609294945de8bb94a4ad0315f42b784f0aa7715d42dc54bfaa7652fab3fc58f09e143d6832912505d643d2b3ec6eb249559ee54a808b1609549e0119526a3030df48c056798b1259e2942c58b250a16e2b3cc4f10aea16f2865d0cd080a432aa6cd4d925c2168a74fc39f1d3d59de2c68234a28f16242a89146aceb168441092f8ace7158c2e1529f9a264a7c11c56719b1a4a7c3de566f86ee0e4c2d388391076211444a91450fba529439583ad0db61af4196871cacdb18dc1fc488fa93e1b1c447566b86f24582b34c07f26e9599e1cb87aca87b21dc3704d9d807636721dbc383076d3c460bf8f108abf0e5ca1e44c18b12157a16fc2df09810da61b4808d0cd20d5c150475fa9a61d7aa21c399288551c61c49470accb59946658547167d59962a5854516854f9e1ba93e6acc72b7c2a08b78a3af475c2d256618a82152c2a38ce0acbf597c2a585471889597e5888545161958be1e582572c5d59760e392b6acb74fe48984a5194a228f429c8a389def0ddc77b52278686489a528c53f0a8a29429f3d3e7044d596694f9130a70b05f49c2565787221ef2b2ac7731b0e02dc1c282a106c6348ab29c163040944f66918d8706c644f28fec39123f958e641d85a6ac3302148cd50f38c8a17ba7d7c7850ee6450441d823b0256169a56bc05707d129c65388a6b0a822b5a4c1d639130504a609496191ec604cc7fe4fad9f5a101c7d750efa1de1024879563fac7e311429c8c46ac7f151429f8c509f7343e47dc963f1f9959460428242ac9f15f42b784f483ef07dc8f65609ac12227a3d4c7a90b4d59361ad83510619592e032926aac9300a400d80eaac8f05740ce564184aa5902769c385053a3b4c150564587264762538c54b14e157ce03f962cab0f0644ac34e39870e38e2367c42727990b5e25d82d685b30b643674dff843237fa4c1d5f314d522de4c88983059622dab21ceb907651d763ae951aa20b0dd411350f9a1f244142049112ac83096414e563f880e3f0287cc415084243e2a0dc3772835))))) (q (q (q (ReplayFast.packedGroup 6 0x95419f827d1b3d0cfe71387250e46095471b860d0bde18cc2408e3e80df0d84035807700f2009c02f87250e460d9c12a806f04d23bf413ec60d0bde18d4195426980d601dc02f807906c20d9c1008ebb040609f2100c32d064101be03581d905c201e41348411080e3aa4196806f06b20d9c7428e7904020cfa754c35906ce09f410182011d6e0cfe93a830e84fb017c2b8857f1fde40f49e383bb27a509a6035807700f209a471b863506c20d9c195427186ce0c82134c36106d601ac03a8079057e025c01387250e4609542f7860d04d23ab419f95f480d7013c02f836b06b2028403583c90bb609c41398ea928320a8413e8fef0d363cac77e84051db909f6050835906ce09f43848fa19c6e3fdc1e48e209d530d641b384e71fea09f43848ea59dfa147e76e84031e2d01ae027809f01420dac2c1835906ce01ac7758ea51d52147caa24ea58b060dac027809f00d63bac01480a100be0d641b3825509ce4b141018ea5292a4f8c1364ea5809e028402f858306d6027c0358eeb09ce080c96283ff1fea047c392872306b20d841b38255016a041c043962d28f217bc7528e210806389a752cf171d4a3a047d086330ef23c72775d419028602d2035c04f01420d9c2bf8255006601ac7549419010e584c0dc81609d53013c050805f0ae215fc27395450eca4f1a273c4e71d523be42018f129d53105c2028ef489cf3b3c76a840b1db1021e1b5835904da09cc30982a080d70ffc962816080bf017c710808700d658441b5835909cd147e93a827c89cf3574a2891c0810f017c95680871dba0ade95682550c3243cc8688e88801f21b443888470eda003c061408780be109c21482b7010d025643286af2aa5021e1e587250b060db42bc857104aa021c30c95451f0a47049e390f311160b8430e863d087a131404a851f1e623d4c2738f4f0d5e1b24436914f24ce0fec701451f9f0a18743268065238210f442a885310c2453c95883ef22325574796926707f6380204ad05d1d1e196cac98896810f3b6404a8ee71d5239e4043924b25e213f428f8ee31dd6187c9714ea98c4a019432687afa5be214a04ac3cb07de1c9439182550c2e43cc2f790cb1cf2187404a42b780be0f2c392858306da15e41b0857106ce09542f890f311160adc76c8e4f0e1a0c8a15bd545278e1b54881406b80be4ab46948d192a8a4f1c03585f50daa34ca035c25500be346430c8579079615c4392858306da222c69b8d5d255a34a41b5835900d63484aae8fd680d74f1c2628f850c3a551417084231a4a139c69986af0d9221bc9b0405f87961c942c1836d0af20d842b8836704aa017c879888b00d60214195406ba596108412a805f21e6107420c806b0e4a0f2c2bc85710b060db44458d2506c20d9c1fd832a80d709543918725079617bc31e861d21e60dac2c183670afe013cb0880a104e201ac1ff92c5040605840199495016a050c9828e811bf6372c75e84fd24c901ae08f8f131e62050c6cd8ea91d0a01ac3bc427da58a080c187405fa596107421086170c2617542fb83c106c20d9c18a938d00be0214043807b1a1e34946958d3319fa189486a8d2f0cb60adc13e8d370e020c8213ec24f0d5e174c3d7827ca5974ab471b4153849e0b8405081d907820dac2c183670afe050c0a28d9f1ad602d403580332c26054c0b08dd302f20ffc2678f2aa55b095430690cca51b54bc925505980c6078482c5271a30a35ba937c03d267943ce3928723079643ca8f8cec12172171442d926d27e2474618f8e0099df1a1464c40058cd6001495345158612114e8c29122824f0784096812719de10bc2fa86bd102220343e687570ff620e4403851508a6168cac786db0d5e196c38c88470e764a6c3638a10a25701649e551259a42108c69251238bee108495051199d4a4b6493f8f1d1dea4fbc6cb50d380ba0dac1ac90d2a20717cc2fa8f4b2aba3c8287ac7251f3d43a632792c32d11438e31e8efca1ab1c941b583610c7a4fbc15f868aa1a74fb4aa382a0a1a33e1430c80651d5a18f479f90d11ad6213478b81330ef143467c2863d1e7e0194756812d0ef1433639287230796560a865c7250b060db42bc85711dd63b3c1e5888a812b217404a505d9d0239e4aae8e8aa0b70194434505988424f3a81fc41508423b3a804d0091db21064789503d9d7e104475d500b86ce0d841905009883a108c76a4feb9fd6389a7fbc4071c4d3fd67fa840d08323b3a7facef5080e3b527f7cfef080e104476c4fef9df210747674feb882238ca7ebc84d05413f5646c8f4a84f70ac413d4fd388020c8a7d0ce8100e63bd27cfc63d0d153e16392872304aa0f2430c85ee9efb17ec266844707b13dae153868a9e730f2c392872304aa3ce42f7861d0c7a4a548e88ee29ec33d249698ede9e73184c30b8f390c4a49c47494f398a3a4cac7a54f378c46189473e4f1b9dfe236477a4e599d0a3aa496c8d9a9c9f17dc2fa8ee69b7301ac15781f49ab301e47fb47c58b62145a3d5c615228d1e8e39e8341266d1dee1c1822c83eb18940fa4753894e19ec35346ad87224792293c0fb0932580a291c7d70fb613ee3b99145100611960d292f8852305bc68991912d0509e62cc839f0489098e01e862324de4a52126c077009a13ea037d1f1252d011632c86f10c6a1bf437b806f003e005c00e824d00b6) (ReplayFast.packedGroup 6 0x1b6438486f10e160b847898f231d7a133c005427f82c615c42bf84f90e623c82137c26d0bfa19a40388047000a017c13786230c9e4b9442a84cf09a6464c355933d1e261c14790426f84da001413e805f0f923c5a136c071000a017c12a826f1e32184c1368f170c464b9426784d31e263c843828f2684db1c94391826c84df01c40b1805f04aa09bc9f9827f0c2e0c2422984cf1889114e392872304da3caa184c5830af215c42bf8623054a346c180cf2d2a6a210a13fc07102c609bc9f9805f188a133c2698f3284df01c4002827d00be09bc13f8309060221a42698c448603058c1ac8571016e112411a8c4b16ea134c0bb816f1e8630c4587834306010c26038827f00be346c184927110d109fe38287091e8e346c7a695351af509be002827d00be310c02f84910aba3122038c00504fa017c393939d0e4e09bc9ee857f0ae209fc278800504fa017c3e493dd10d2139442c84c500e2114c69585151e75114e02f953519f2114c6b548699e9654d46ba48598bee18047a144e5898a4f7442c898d09ca21a4a9a86011e9526369db836106ce4e6437e832490d3017c27295351a563abc033803d254204cca9e485980be1f262238c4288a7114c9684731988a1334789870f1e4d09fe13f8727800a38b213fc26f0e4e111c224827f0c1a017c392872304aa1394a9a84771e9218cc4ca85ee89cb35b434684771ae109fe224844700be31141ea83d700e21f246b58cf900ce0c2442d84e527c101c602f824d0f9235ac6a3807104fe11dc3988d5126aa35c23e4d5351c751cc623c8d3e8e4f00141ecc27d00be310a180c9990e4a1c8c1b0836704aa18342f786390c6a0c8a137c00504fa017c6e58c43088e1124131cdd52a6a350a002c05f000a098c311830127ba38842fb91f3054a214c3f692db1b5a0f646ef831f04de36ea1ecc53707de15e42bf86db0a060c162958c468603098c31180050a6e017c2b8857f09e2393c3988ee70ca2214c42c87ed0f924b6c6f8872709a2370c1ec8d1903fa0c1417083010a7a0cc475b473184c6001431485370afe15c4278862300be1cc426684cf1a6637741ec91f31c0e214c3f692da8e630014393c5370afe15c4278805f1889153618193f30db1002e0f58503001615321ecc077009e0d642b881f32bb247b40a28232800b38cc002848d00be39242db8c490b4220e444a94a50e7a30e2048c1e7012107f662286c7185d049ea9f81a0800b049c3938e210e1a147c39881fd000a13148958e4109a636ca002c8690a3e1cc49cc870d0c5a0f0c02f85710afe00146e884f9188900162fb805f0c260c640028d331e963a4c95091851b6900162fb86af0c9621548c9912307ba0f640028d2a90d3147c39881fd27321c3431683c300be15c42bf8f431a52180435788690fc2263462284f91ba2184c18c8f3b1d12093c423865b1e7e268e34b8f46931b1314269912b1ba521a6300805f1ade4a846e984c522551cc671b805f0c5a17dc32588530fda0bdc6f147278c5a147c02f8f2b1db217dc3938dfd25060bda393ced90a3e3cac093805f0c5a4a54429914f252e0c6474241279c66049c131447d88fa2032131c51f1c6d049e679851f0bee18b424683c300be4a5442a885323261fb417b812719e237b49cc8d15007a0c147868509085e203441c85a30dba3b2434e86970b6e3b0476189a30cb64a9a093ce490c5a017c94a885b24da214c3f682f70bee21a467f8727091a0f0c34e85b7024e098a393d3991bc5098e02f929510aa17dc6768d2b0e4e1c1469941278e6218b494a885b24da214c3f68855232617dc1e18067007a098c18291231e1a023c0f385090dba1a04953873d13462634a6c812723cd33fe67f86971c7d33fe02f8f551c123a649cc93551d6634ec6d48d81007a33fa679cef10a3e3b7476c8cf30c5a12341e1805f0d3a1a5c2db8edf1dc617cc28e88550e4e1c1477347278cb61abc953825104a6268c398872690d301cc4344d8180ce01c40368d9b19fa4e646c04dd180b24ed2393c7271ba216826eccf4f27ba376228fc60d00be1c94391825504db26546cb42019c2601ae1588c2280bf080428f9545278e01ac02f826d2532389c68384131c65147e035805f1c4e341c2048e2084fb160c2b884692a6a119a136c3590ae20d9c2bf86d52a2e13d2100c2011c6d09a681f8d1d080e3462100c05f00d6021e71384151a0d01be9048d21082a3bd2035c05f06d60d64027806b00de55c4136954504e6184c0438efd1fea3fbc10080a3028a0a82100c07900ee0d841b3820304023aea043c06f2a8a013cab8806b00ee01e402f8269010e05140518e21080e10147958203201509a67fa851e80df01ac03a805f00de009c392872304aa09a47fa8ea91dea364c77e860d04fa17ba754c06b00be01bc1348ff5004e1c9439182550a3e18346cbc6570bdd09a6035807900de35748e08fd704d201d403b8ea901460d841b38d970816366c10183209d5309a4035806f1aba3e148e08fd701460f441b0807900ee0d9c23c84811e3a18cc71b82011d5109a602f806b00de35747c291c11fae028c03a8ef51b2609a477e827d8c6609f27ebc36b06b2514213ec47b1e0501be02f836b06b201bc05181451c4e09f42038e211aba2364150433fa1a6357213ec05f00d601d403c8077004e0d84392872306ce)) (q (ReplayFast.packedGroup 6 0x2460028037008e3e1402f8d2b1a3a54d4956863d19f234446948d2f02620bdc43d408f806e001430c83c90e4a160c1b6857906c215c41b3825501223474879808e812300dc0028f8501221914713409180d600dc0028f8501220adc77e8ea11cfa18cc03287791e05024601b805f0122592c73e4091800a18641e487250b060db42bc83610ae20d9c12a808f91160c8a01bc0051f0a18641e487250e4600dc31c9221000a35742469357238100de0028f85006e011c6ae80910c66023c79d4091808e00146ae84771e92023e33d91c080d7011c099812f1d5e54d46aa40378c92011c02f806b00ce023c7458e752a6a04cc01b93d4811f019c031c05f24d500de02f803700c501ae02f8d0f00e649aa023c669008d018e6b5964b1aa1011e0028f850cae00146ae836b06b20a8405b848d1f0a017c35291c10d1238345b98c2306fa089c01ed3f90abd002e77e84771e7d0016048927d00160244956800500c6017c01e85f3008e3a7473c806507ee21f415390f51dc5011e031800b00be001404892ad007a49bc8c988551b6a384a01ecedd1d5a3a2401e85fd088e04cc06083da80170244956800500c6017c0058edf1e7600f42fb80471d163abc030c625026643a2023c00b04aa1c8c39280910796011c7a4863d0bde185c7a580051dbe00f49568f3b00c6017c9aa8eaf1b4204cc030808f0ec249b48c9885b1ae6366479690b90e0247c2023c00b01224ab4035400b8016024495683cb000a018c246827d00be1c8c12a95350c26011c33990f30c7a039c2248d6b1ae235546a885f70f3d039e12a80910c2643cc956800500be3b740738e9d1cf20194435409b856209ba005c063091a0f62002c063091a09f4002805f06d60d6412a809b0c1a4ab47678d1d009e5004ab883011dfe0a8422383291e06002c13143298e4a1c8c3198a330bdd0c0600292ad0d323c3a04dc09b0121098e23d8d9282a71c4c77c409b80c6054c267809b1a563464a9a826319f2187ca98409b8136039c71d82638796018c392872304aa54d430985ef0c3a18f4a988d7081cf0f2c392872304aa3b7c77186130c7a17ba04dc06300be095404d8edf2a6a184c6ad90f31d3a39e409882b110f5026e30f806300be17dc194864b10aa464c93980e70fbe026c43493dd04c5039e2c185790ae215fc180409b80be187c03185f70c9621548c9927300f6013c1e5848d04fa09542998001013654d430990f31aaa039c6a8409b86b215c46b6809b08f63682194c04f06c20d9c19444cf82a60f2c031848d04fa017c392836b0e460d8412a8f3b1dba54d43098d6b21e617bc75684491d1218f479f82c1056232720a9c1531c6e3884027836106ce133c194c07b065202841ff82030649133e267807b04aa43cc30b8645233621d42bc857f06324652267c063088e19a41e5848d04fa017c39287230ae215fc12a86a50c7a17bc30b84cf1d26139474284f1099a312a272ce9300f615c42bf92c51b7613e4987445388a63df2267c6250c7a17cc392864f10aa464c99e80011ed607d20a9c063091a09f402f87c91a31026e09f80af2462026c019817b076501ae33f948d00c7018c002806b0a3e3bf2035c063255a3ab40a98f3f00be0dac1b0927d00d63a220a9c063255a268c7164063800a054c0318ecf00e309b4771406382a6018c038427f80ee54da038c0051c4e01c41368d2e80e34bcc71f406382a638b403180051e061a5c787406382a638b403185f300be09fc03884cf1e9e17cc2728e8f0c4a01943d78db489cb0c6c7a986210d5e192c429862f0dc213f492544cf8e4a18f434582a724fa017c70983f780ca07d213fc1531c5a018c2f9827f04da017c1b0836707ee41a4946832087ef19143208e8f20b63d4a13fc1531c5a017c1fb86250c42133c8c985c510b649b413f8ebf1d0a3cd482c831f1bf9133e02f933287ef018c02f83f708a7464c42a851c87ef018c2f9805f0c9e216c936827f04da3cc213fc05f007a35cc3ef83f71b46390412a861727ba09fa1fbceb71d7e3b143ef93dd1b7d01c6391861727ba01c2184c2b107ed0bde15382b12512343a0a9c05f02a6024213fd0f31b75054e1b583610cfe1a1493e82c1184502460028e2680c700140488ecf1dfe54d46af869b1dfa3a843488f0300c6347402f92d310ae1eeca998d9302860bfa031d5351abe1a6c77e8ea100be04b403192d30d223c0a060c7e32d11018e2fb95351abe010c02f885510b6464c3b5926d07ba13ac04784c503b2002403180c11bee087c0b7952b1b8d024602f87250e4609541e592ad01223b7479d95350c2635ac87985ef1d5a010c744861d0c7a3cfc158826f1a52013c03d961102a609ca137c12d00ca4e92048c09104db49f486a4201a65e14ca048c09100be0dac1b082551dbe3b8c74e861321e639e4035c2c100d5024602f825501223d8430990f31e7102460488eaf0d3a3aca048c853229e21548c9805f04aa02447a495350c2635c487980431d1e499c70183fb1e621f7c2998dd8812349f41b583610582017c10040718e1a1532023c7252c79002e03a804f0ae204fc918915d2bb10016710800504fa017c13687c904de183413685fd00e2011c0b1800500be09fc00584c527e60f7438687e10fd63af43f687670122348402783ff0dfa37ec17b8f228123019c048400b8e46) (q (ReplayFast.packedGroup 6 0xf341e4867b01c9239e363902091ab00c400f838911a911a61e683c90b26129c06d846891ab0364af781a1045909be2b0826e876b0cec91f437f86fe0d041da488b842a12bc6f7965690fb164c06d823490f70f241e795e090eb0e1ca49485786fe215a435c593299121a67d68415084243b242cc4091f291e1e3c3916090af0b54199830e8fd70f2c850876b080e42da3f3c83b0ffa51f23f2d58f10c61e1220bc3d904de518450d426f84de105a072c59301ca11ba20bc41707b2280220bc00507b20f241e78a4100861ebc4a284170f6228e43f1c83b0fbf4514a4f47c986ee146a3d8ca510b4909be16a83430f5e010c00283d9079e29044a28cf71b1e294435e826e8f5f0f2cb2e47a3893e169a3cfc1a7225d1db621795008ecf47542d047618af616f23a6c42f0926510a18dc31b21b918061cf93de8bcf070429645af873a481a20bc18b2bc10f661ec86010816105c2f3876b0b5d179e1ec86010822105c2f383c90d3e423a300c3c9082e0f2c844441787b2101420e841707961dac84c45e787b20f2c85083c91e49178e79290a08bb716642d9c58d0b7916be1e583c90b5e43ec21190f68b5f104420591008b5b0e94a7a45858ad60eca1ecc3cb212e007c01383d901420f2c1f8965d134114ce97084d68a2b43e42098429083e43ea1edc40508223eea1ecc3c907b20f6c20984cf880a3e321efc41d1f850f6e1ec83db07960f2420f908887b70f2c7c743d987960f24194d08d212e10247c9426f8b4a208494541fb874a4522002c1fb008600142c68944800b001439d90a907964284137804303f60ca41e683cf0b0e16644b3847908ee511a137c73b1c91001602181fb06520f244a289c3071244cc137836b000a392434e829c84df07ec25488d50b1a0f6401383cd079e0f7c2c3826f0b32401407d89668653085c4a241fb87960f240fd404387960f244ca804303f707ec26783290b0a389420183da899f0f2c713840708061dac71b4329865207ec1e683cf07be133c2d685b30b0d133e1e587610ed6026a1efc3cd079e16bc2da8586865307ec1e590a10e6210141ed90b083f70ca41e583c91c42424c8448e1f081614cc8464043932a178c2ed83cb004e007c1e487670ed6221c0218e212112423c20a84111f1a42341ef89a90b5220ec3b991451a264be401f84cf03b2080c0fd907d20863624835936f0e9a418a267c027003e02821efc04307920f2c84489950ece1dac8478411211a10547c6908b004e007c6c38fdd0ee61e3c0a2883b11264afc04e85a925f2405c101851505da41f2021c9950ece1dac013879f0812101420390a521563e543d19085008602dc0a28d87257e1dcc3c7901f1076224c2d492f905da1452021c9950f3e101c3b3876b214a101485584091f2a1e8c84290b70062009c00f802d1fca010c3d78601257e47e404e901f209607640aa83df107616a428a8a4705e6179c52b43df899e558c3f383de8c0326543cf84070ece1dac2048f95214a050c8009079216e3f943d78043080a00c4013801f005a54e43b687e507be20ec2d484a7148d0f7e8a284cf25f218041ef47af889a1a7485947a3804e007c10180a08f3f26541e587670ed6426485084211f1e107484b83cb004e007c382909d01424b142b0901909a626723b5c3cb0ed6425434f90a08ed71dac1df8027003e1024202879f215242c47ce80450e12430485f86010d5e1a5434d809f01420ffc85e90bb02860764827900500d2143c008479f8ed61014387869f21451dae1e490930d3e422a3b3c99507960f24398874b0e1e1d84844840b21191d8620b8403212d1d2e1e583c90e964224206908e8e97100c20c90988e630f2c1e49093080642822f5c4212725179e2c785e70bc6176c1e685eb079211bc33d89d489cb139468947278a9a4e8a327c25104a61d2a325c37f0f450f6e1ed8e2b1c5a14cc8544645874a091230bc37f05aa0ccc691454d817a507a194c54d06520f242d785b51c42387c8b5454d8792422a299c5b30b5a45aa28fc789102e135a28ec37f0771146e1c983ac8a2b239c94d8a1689d70df43b99145255e361a272d17d25ed133e3b991451a26134c97c43f78d7a058c76b43db8b6e391c1ecc5b70b5616c4724916a877715ac8aa433fa2a24bda194c3c921250c6e873850f20a50c0e0b8816d16ed0c066198b6f02de2c2215bc07903fd019e033803b242909f61c1942c84df163491582638b3216f204dc09b2156428c2069096811f04fc0fc8203028a49f418d8531011e311c13190450a0e427a131c5050a064132097c5ff23f5039e19e82088183158427b409b8136429420890948137108c2059098812316242dd408fa12e3ffc23c90a280d701241ee4063aa8a1b549e3405f8c861c72023d2db1bd900de02380371c59011e19f800480730df43d892f6806f00dc00295451aba47049e3804706d60d6402f81910071017e1ac83670daa0c3a023c005278e470401b86191aba0dac1ac857f077637444248203007351440514037808e001430c8037011e37440488063056e00147c2861d00be3bfc77e8dc72a6a18cc31c80391abe3a84781809b1cf9018e04880050c32023c6e89545060600dc7c2861d00be018c7838dc70bea00e40358ea100c2193473e885b24da146c18c8df680c70954002861921e6384c048806500c5) (ReplayFast.packedGroup 6 0x4e249b640d7800a032c06b4417800a034c8f543d9a0823e2c0ed90148607031c0cd430186060c021e5c3cb07b2314c2a08c5087b3151c29e8c5487972c4458a85391625010eb11804287930014309954e8423001410880c4877f006c93440e581ca0efc7f684471fd10efe225844d21fd039688e8ff10892441a021ccd919b614f45a340278abe44fc8f4401f866a4e42002c01f1072009c00289a901ca010c4a2881b0b4a1ec429b87ae877744c474c816326b9007e1e580e508fa00144d48895294a1b6c8a0801f225e069c9cd83930476085439b8027147a141c137c50d005b11fc9a6401f803e259c013c01f01ca0f642ad8561004e00b441c826f12ea34fc00f897108d20f244b5426f81ca11f40168839112a52941c98737107645148a081d9077e085411d912f00d20ddc945872d0d5e17ec23f80110a1a20320d1c33d2b8d00b607283d90ac2156c00287b11351009e00289a9092a068c13780e507b2156c00f89750796009c016811507e23fea137c01f01ca0f642b089710ab625d42578005135211f41c985370b5220e444a873710760f2c2ce847f09020f24406950112d633d450b8920834700144d483d90a6e16a441c80e50ac2156c23e8393228200144d4823b042a225439b94f108fe2374a6a88e2803f007c23e826f01c900c61d181bf066a4ea200fc0e50776179c00289a9037e53ec1d1847d0062009c00f87b1067a20e444a8933294a043436d93a90346027c10243bb81ca105c07291550ad60eec6b4897c877700144d485370b4a20ec8a283bb0e621c3c3a584ab226a25f21ddc0e514020eec8ae43c9895e0f2c1e483d307e23b2ca4d48b7821a53ea23ec92d13210f3625785a11072225440e87350e6614441a6847c81cb36b402180e50a6e0f644a280e50a6e0f346888a3901c90f361e680e50daa28e21e6c6bd07991fae3ea951c879b039429b83d912221fac1bb928b1122224c40187dd0fd60f342d38393075a0cbc46447eb81ca14dc021892d121625042a0854714562894a328d1113f61af41bd872b1122200c46885a681cb010c49688b71282085c2d28839107622548a280e50ae21644512949f13f626f449691650fd523461e6892d1385039649688b7079a234448583cb004e007c072809d143628cc0458f8e81cb24b42d2883b0ffa20e48a0804312820f3446888f5137a085c8b5892d0712039450f8dbb1a8e02dc6c848f5925a166cabb8962916f25f41e6892d134624a410b83890b4a22dc42287dd107645141c988f506ee1cb41d68669065e351c8b2898a93470e4c67b49959072256644a855e929b16948f08e9892774cec41d48ff821a0e948ce48fb86e60cbc1d648d5866e4662451c47b23ad221e34291d68ed70e94a1045958fba14d61d0951d065a55aa28cc37724a10f3eafc92510566475a1e6c92d132200144d4899507b2165423489a30a6e168441c88950e621dac3a5869d079a23ec43d88fe879b265400289a913c20f642b2859508d2268c29b85a110722254a5283930e6e20ec8a284fd079e0f3431383bf06ee1cac39686af0cb617ec370855f10ee228c95343cf800a26a44ca83d90b2a11a44d185370b4221143ee839311aa0ddc4db83ac879b265400289a907b227842b2859508d2268c3b58d430a6e168441c8895294a1b6c8a0821707960f3c1e6856b0a6a07ec0d3912f22ca25621e6c995000a26a41ec89e10aca165423489a30ed6350c39887130a6e168441c8895294a1b6c10b83cd0a324e422cac0051352010c4f0899507b2159429b83cb079a0f244a687310b4a1c4c37c870f107220ec443874b1a8622548a284a712661654a4f8519272224ea4f0c9292bde25f24dbc32f136d24a602189288fd7157c4f047318e621faa74cc3750a3524ce2af89329cf33ff48538481212936463348d9086670e6c1994e75873a45fa727c0d9053524b64968e478702513a496c0431c4a24b251cc53707b228e2199c333275138961c1944e9c3f0e643de43b78e7a0eda706d599229923fe2af88fe9c131d543964e03900637ee24c85a69be30e0c9a74def8e7a4cfa6f6c3970d0a03f4a1c4d4786d6351a6f5c40d084e3ed26ecc73b0b7d04aea8d812b075d37462578171111d372e74d814c9b77009c062916b06b20dac01b829a9b6b1c5435542c782de12bc163880c9b5b00144d4434f84260d3a51cca390a8e244213ec73d04f936a6086957c9b430d149f44339867245d26cdc1a1046936661c1944a9b13167c2554d8184e60a726adcfbd1ab63f122fbc5f70092461a6bdc0f3288d07ee08681fa9ae757a4a5e4d6f816e05326adc4071fa135561c783ae9a8f00dc14e4d4387963e8269fc043124134ee26487cc9a3700dc1b58359053934462c8952c99ff079c8084cf786ee478a679d65722865472500ca01293e28e23a5c74b07960f248459095080e4292678c3750d591fc61f987f08fd70f243f5909290f70e2443d4933808624ca676c4151f6d312e9a585a294af200441f4a518a8253bcb2b4a47a3c20eb2520c4910b4d28ce51583f11435285e10b859322d5275637f86aa9193126446449c3893223424d1c491092a28ca4d0c03726dd267636d8999874606fc9d4498d8daa15846f5487b81b245c240dc18b0ac221ea2f3c3cb079e156c2cd85e689b3556440d84d890d321a48778fb281cb)))) (q (q (ReplayFast.packedGroup 6 0xdac1ac8037053601ec033826d10aa214c8df914f24ce1a7404780ef27ae47ec6b8800124fd03be12780371cd239b4158865b0d5e26bc953408f806e380473281f927ae1ec46b6406580ce0dac1b082c11a1e34dc6978d33049e189417b86af0c9a260442a92a70d3a196c69540499c2e01cc0048e49009203bc383871300ce023c7f78f37006e01440328e5b1cfa193442a8853237e453c9eb92d91abe364c0a2845d246d01967f780511e6e00dc2c185790ae215fc2088e5f1d0a193442a8853237e453c9eb8d7d1cb2210c153807500c903be10080ee8093385c03980091c921c1c37d871300ce0124429914f02a63a5c94b8f0882a715fc2bc852b040615fc2bc852b006e012442a8853237e453c0a98e5b1cfa4f5c96c92671abe364c6fb8145009601d40fc809c82a7054c9ac8e8484f74f5c6a842039a3a34940a9c503188d01ce00488d11c9200dc37d807324fa054c6858d371a3a17e4310808f0e0e1c4c9268d331a4a214c357850303eb18bc37041539c9249f40998e490df61c4c01b8e0f1c86389c71985f925524a04aa4408f811e3472099c429082a054a047c41111e901ce37d82b7011e01cc05182031c8638cc6d98e210c420a92039c0792832023c1b5836102860284944921900e603be3898fee81431a5c162408f800a0adc03c825706d6160c1b3857f00a24d7c18c8eeb2681019e01b85f90bea39b2024d3eb0ca2188474b4041a24a109c2148f128013002470b400b9fea3a92004c8d11c9215c42bf80490016014403392ab2912484421e868f011e002403c82b70142080c38384f48013160c2bc85710afe00246b58d630846242a004c03701de00248328e6308462442004c04102663c5c744813105621de416780091a5a1ee2099ce1327ae1e748a7861f04f503be01b8f3f1cd23a3c2fc809ba7ae18949b1408f91a2012403392ab1c921a3c039c92d1c7e38dc9e68d4a80cf012400580510b0615c404d813301de01cc98982b70142080c047846d00cd03be028857906c2577404e9149000a0144100857906c2041412289bf290501ce04d804904020dac1b0807305820afc33f80f3288e2f4a039c8d10092002c49681330136014410081f500e603bc9c183ef055e316a1f7c4791cf901ce9c1807283eb160c2b8806508da31ec71d8e2d0896352a039cd9f1b16364c2fc807303ea009c5e941338136002c1b5857906c201e403b807504920afc3d740ef9e2e3a042fc8db88137392446880490016026c03d807901de0dac1b08075057e15e403b82010afe1c4c2968c0f11920abc6c9409b9c922344389809a81df3a2473e840d1d01026e9c1809a80cf15c42bf865480cb15e41b0813f0bf9002e024820111a2392401b80650016019c8328e631a16109c60a406780de3c5c79d8d291dfa04cc2ff840f00cd002e100868f00de002c78b406f80de3052032c04911a2392401b806501de419469085f9007621048df88550c9a18844a040ef888e03bc9f786a481df0194100844701de49f467e836b06c20afc7028d0e81df109c0998aad0d4a4fbc0a7406580ca111c01b87251cc63c5c79d8d290bfe04cc01d91fb0f4220943dd82cf054e03bc21e92b11f3e3cfa077c00500ae08041ac83e907ce17741f78d9f010202bc6a280ee87df0a9c15792891d11019622382010b0615c423680651e2e3cec6948d6b089604cc5578d0d0d490196223820100ca0fbc2298cf887df109c09983ee88a704c41f78427084623d21f7c6a51a1a2ab2032c3ef006e41946908d63025a4f5c777879d054e453c03292891d0101960329118888f080401b87250e461844955867d0d1e58bc223845320ca34846b18f1d1d0204b41588eee88a70dac1b082c108a600dc6878e4d1d1e1b3c6a84453982a303c21382b11a5d111e78b8d291e7e3a2409987a6840300dc1b5835905364aac6a3404991a238dc2238e49006e1c9449490651daa01243478f1d0c3e237422985f7087a19f43078f21040224ca46ec03720ca3b54024836b06b20a6c42087a1237e1eec42a92d31fea40242108d21009601ec10188dd013a3a0408f82b1059d250637d8f2292671c4c7894929888e3924710868f1c7e24a4496c0371c1d24a630f841925de248642a8299a37e0a62485c713108523d63898d2491bb001402583670afe095c15b807926264dfc0b094948bfb0274aee9238888f234472484471dba114c01b836b06b20a7460a44538e264022223c5710b06119c4688e49006e23742fe890b0c3623d4223845320ca0124a894453888e00dc20c88e31cda114c488c7131cbd111e002803706d60d6414e87250e463c5c2238c7b138e100c35290e30bdd23d600285710b06119c01b836b06b20a7439287230c3a17bc47a8f17088e271a47ac2570c42189447a8e81088e28ba485c7071c9123d620c90090e023c8a471c5fd0092369246ecf191e76106438380051e7600dc39287230c363d2c46e861d0c4a17bc12b8e8a91bb00dc732804904021c4c79648d18e223922464cc1507e2306a132c049232646fc03586c704c9206e30a90f28f6305149a147af9846009c5e1474b86c20d9c36d83228e630e441ba82270ee63ebc8c145e7865e33ca2cec4b70aa213c2111c16f044511f671a91431dc901f600283a105120b548b28ef3043a0da4a94803300fa3b6a234c05d1aba) (q (ReplayFast.packedGroup 6 0x40c5e74047806e00240008e490e0a011c039804924fa0192024ce4900e6000438280670df21a5c024864d10aa46fc01b82611c1d0196713840d1c59002e724807324fa002c035806480df12bc447406580e6392400086f9009200241ac870500ce00dc1b3830d0c9a21548c9806504d230bc7208e210d8e448c1328d0a80cb3924039864900120d841ac803706ce0004382830d0df215c4037806509d2016c8ef94890d4a1174192823303ed01be0398087185d002e0028361001200dc1b380011c921c1403982570c921c941b587230afe01e4962806f058a002c974805102c24aec04f400b86b215c403c8001258a0024032803706ce0c34724857f09f201c434e8283001501c61ac857100e6192401b836b0b060a74352941908de31ac6338c6907a63882037c0050e0a1be4910832525d21a3c30d406b806e0dac1ac868f0d2e0a74037400b800a01cc93e87230e4a095c2f786490d4a1844339800b18cd017e02883e68093188430f8f5280834d1c1924001808249f4000404781de383a000c00500d601c4020825700e600dc39285830e4615e42b8857f00024bf431180490c8617bc2f8924d10a61fb496d8046809315fc2c180370af215c497e8305006e140c2828e71008f0c7c6f340018012011c038803706b20d9c02f84ef061630bc00280730bf2002402080710e461c9412b804700be18542f7861d0ca2214c3f68855237e13bc321806b0092023c94780011081026e4ac8888811f3aec1748dc680930124763405f800a01cc0048041008e095c32487250e46023c308805f0bdd023e00480730bf2010403580710c92023c77f8623249a214c3f6871d25b64742047c03706ce0d64004830d00e617e4020806b008e01c4047809b00ca188c926805b10aa214c42d91bf0fda49b497d92db1c36001412b82eb1b3a35d47038d33010605640f9803306060272047c03706ce0d64004830d00e2351c633406b808e01c40398009006e397c75f85f902a63be49268855237e47d46e784ef02660982023c071008201cc0238ed924fa00dc72f85f903fa3be2023c07100e600247248153125a38840358ebb0c4617e4314924d054a345442a88531b7e07e43f6804680d717e49fe806b040218a47838299011d08062fc8d1d03fb2484926406b80d6389a047c8552a921bbc784406ba6ee4ff42fc87230c46181492682e110aa214c8c987ed00d64b6c26281fd1bba1bbc36c860f011d07f66f181f982b207cc02682bc82a749f4020408f9baa377c31088e280e3010403982011c920024039804100e21af401b85f5011e397c099927d1df2188c9b1803704c2397a047c0710d7a00dc2fa84290822108c93e8e5b02a6347477a88d91dfe1a5c781861f112e21548df826080e3095c0388ebf207a3b1420e90f30c2a3ada038c1f9011e095c0fe8411084610740388203049a093c8798f1b1fdd093e30a860f1dbd09367908fd51dcd01c620e841104ae093487980710c2a09b47a7424d800a1c943918fef1e0e3c0c30a9220840707f420880370c3e49f47f78f071cb613bc6e38897238647d20fecf3303fa080693e8fee83fb001401b8e5f0bf2095c39287230c2a13bc2f78dcf0c3a4d920fcc257085210542108f331df2206c76c408f84ae34946998411083a347440d8d18808301cc0048e49006e0dac1ac8367040607e402081fd0402023c1278d0b1a4a34cc20e8d190c2a13bc34e884d06160934680424f806e0dac1ac83670852108472f8f331db21854277869d109a0c2c6e7824d85460ba460842019d7e10a468a41fd9a1e10a4742408f86ce0d840fe8d250822023c68e8401064107f601b8429082a397c77c803b275a023c3ce8401229e499c6fe41f980e6002401b820306b215c41b3857f03f20c3412681fd09e2080460a424d80ce00dc7628d331cda3ccc749803b27d64b0c6d141f980120d9c1b081f91c91080e039800906c20d9c101900b1fa63faa101c36100120d9c101824d0641080e0048e49006e0d641b08367061630bc03281f98dde0c8a0a9c1330822026a099cebf05d63cca077ce1b05d6390204dcf0705d63aea047c36106ce0c8a039ce371c9201cc3878e490012023c381803706d60d64077860b0c0e0a742bf857109e200dc099809b02a6397c7368e57083e07f204dc57f0ae213c4762809b03f9054e60a8c1105d63b9c20f8f32826700dc68a8d0b04be34ca077c6f706c20d9c0778257064503be00287230e4a365a04dcebf1d6e107c68a408f806e0d641b3808e80e738dc0048e49006e0d641b38073011f1c0c18640739c92002471b808f0e1e01dc38183590ae215fc039860b00a24c841f584f503e6027435a924e80e70d6404d803706d61a6434f8659053a01ca047ce4900121bdc047409b8e1e0b843818065009a0d642b8857f0dee023c03b81f302b2493c04e81a10d6a4c84278408f86ce0d841924065806e01947298e6d05da36da039cc67136643342734065a40a0bac1778dbe809300dc73882e91bbd002600488d11c6d00260398e170092392438386fb0e26019c004842902663cd4742826d0c423cc442e8308801339240048359182a1a746a3404980e6385c0048e49009209b401b87070df6019c0328d7f011e35e474b809b1ce1023e136806706d60d8416080370c42193442a808f237e09ec726408f8c42) (ReplayFast.packedGroup 6 0x237c4c382f311ce024a474c25704b60cf43b1409381262454898861d0ee60e4441d896d08ee238c52648e785e6095c19e88e72ac620ec0ce8a4d0b4a14fc51a48e785e60dd412b825b11ce54743b1896c91cf0dd412a89450fad237e004892514260bcc52948d9874650da2dcd4ad0b71233612c825b1c7a38fc1b748b9ab561e4a458c98712f622a61c288b88ec30dd43ee878f2a3a344c477816d12b51c362b987608de70c4c386830a82371c04379831080130e9c00488a9065a22c408d838512f522c649288a9065a22c446648c58e561af446248cd874e002445c8385289a2eea458c32d074e22c400448c58e761c6a45cc25b04aa0c341fb830a91630e4c1ba825704b646b445883510db64cc2458c25704b609541938323034e0d4411c830b0f26058caa648a9874e002419b83a70012249412a839306ea2154a2d862e90bb1f548a088950bd9216e39d8d02869719a4adf42f191b20d2c1784855a7fe0eb22f6d51b2a1a52f22f4c1a70a25179e2cb85510b710fbe12b8259074a0fba2f2c5470b49177670187da8127177404989148bbb216c42a8a0889b322543e582ad0e6d0fbe08682be8653096412d83812c8258cc1b74115895e1362049c90102ee23a2015c381003a096412a802b01265902004c11500120fbc46694a3120e27dc2ee801d005e17b436c81a1065228821f7c1150bba007401785ed0bca16342f483ef0db206841d983890bce23dc0b889cc8bcf408436389cc87df17a42f28377001204542ae94a311520fbc197951d0bce1f5446f85972bd517a62f28009118a51cc4d945e5822a177400e802f0bda066c2f286d910ba17a449b8a0902de22b639d90228bd317a40b8885582da25222f4d0210d8e242a2f2c009022a528c46288a90c4222b21f7c58d003a00bc08a85e50aba06841d983891172255439d859907dd1796a3f88b109a71cec2ed43ef8b1a50bc10b8115003a00bc2f694290b7a16fc0d084c310aa0d641d940098bba007408a80090aba0fac01781a10bda1b6408f8025013a1cec12a83ef09a6022c92b890089a709547c68f6f24aa3e6c2698a0887df007401781a10bba17b436c890d13fa28d4194c17111cd002608f801d004a027439d85e90bca17742f685c1094623d41f7899300120ca2496d091211212047fc485d822a217448a48d18b164c2a08ac92d04aa261c08a89250e76258c4999067210e0ba446849638ac61cec2f2802521620bcc4cd84c12846254c4cf87911a6a466c28190a0822b24b439d85630b1a047c012802b04c6254c08a895981f640124a2c773228a558caaf90609283095c12d920e92670d144c7492da92e22d2494c1a7064e248636d8d34922337e4a8f490b8c42252247ac5e5004a46d2471c25704b60e8c0e986eb065523761c988d9a93e457c47d48d185d63b5a464c5890aba16e242ec90105e623a242dc16f02e224da42ac5e9005616aca5041f1835a07c2426c84d10aa40cc20d902a90ab1024207902c909b3dd47b984031eed06760e392bc82370074017825b04aa0c3418586d50339044e4bf811f0226046c4a943c987420a24162821707120dbc16d82dd0792033406f803284070b1410182be90874a6c552484187b63ed2419c2c529a609b2100c2d500fa1c8c01b8d4704020c32074c021002e03a240dd2cf04711fce4c691c1244d1fb616a94aa8e9b008400b874c8fcb0b5419a830e8f6302f49f3456788a2159c26b47af8b3211ba3d3c39105963ac477247a1874a46ea3cec7e50c61122624b83f109111e461c883751132227c45087730f321f74113951b02460eba3c3c1ad0a82539a3bcc3a5021a09023afc3a50c351d560d3867f234d1d362cc82990212090a3a5d5770f2237ea377c09b293d1b3e10a874c8d9745249b5825e8cfb12fc0e5852e8cef00a4011830488ef15042d2447388e611dc3e688990e6519ce1bb9485075d19563aa949e87930a241e44651851246741e4c2bf22e20f2414d464d86860822317c3750f0e3a62315c773228a55ea314c4f51a6213c2312c68523b1188e16592c68c430e4c30ec3732b29186e2cc91bb000a09120f8c39103e208e2307c773228a344c8b3872a8c0b0e4c3d644d982ee13620fad3ad0d5e07d43ce46038dd6071c9cd45fd815e014c00245f7a29217d61a882328be3177c19b82d50bc217540fb45ef85121fcc8bf44e7810246da267c889112245043c6823b02f3344c0bc8d8688f312bc289446f8b1612942df44538372070c06b4005800a452a223c0051d3d0fbe002932c86130014b214305800a456a181c0051cb90bde0028e86857b001474842b7800a584a157c0051d710a9600286ca85470014a414299800a3c7a13dc005292109b60028e9484d3001473f4265800a20ca130c0052479097e0028d44849f00143af424d800a3422101c0052a9d0806002862a83fb00144e541f9800a19ca0fbc0051bc907ce0028dbc82a700146e44133800a540a077c005233d023e0028676810f00148d04073800a5252038c0050c0501ae002922880cf00149104065800a17ba019c0050065011e8da85df0875003e00786c88017013c13940098012133c7c74009883e104c84440018012002c0008e490e961be4721400b80160194766863f008e308c3428e3e80cb0024023800b0af20d841b3804100fe09243d7404998ae))) (q (ReplayFast.packedGroup 6 0x80414086510cfe0e448d394bd2332227cac887850faa1e644c289891b0e344c74c951b014e055401f81dd066201a499249378742541c14482bf0502019c1e4919d04022d5c5df83a1233a19fc499c3932b3924be14f8919aa8a11aa48ac17700dd24061d0919d0512541c15f82810ca2019c039821b06de0e0406e83c9040219fc4808b7116ea2dbc1c98737113e228440187dd148223ec5bd949715bd240614483a12a0e467433f82bf0502019c05b865100e6086c1b78381052a361cad5878511320e84ae387330e6e1b6c1c9832503922f02033c3a105120afc8ce87230e4a346c33c80668ca30e841a982db05ba01cc3284201870a08022f7c1a7234d14062f78b0f067a0ddc4808c4d122a20e42d2853f188511d623a85010f9924561c89141112a08ec89794a5297a141c92882b32b8e3092480c5ef161e180e301819da4fa06722f7c391074e240448a85a529ce20ec42287730fba23ec61882d512320ac41ba85ef16e9246619681dd1d5644c45ba491587221e1c626890b186251945ba890d86ea2434a8e81e503d65964897490d86ea1f543eb91410ee644bc0ef916092170e4447d87d50fb6450444a8803120f08ec2d3847b2979240635e86d5186223ec3eb9145251523de81481db1f6123362538dcc84f70cdc13d48bf935a51c223cc53908f1225e10c916287b7104c1ed45f38be64ac22f5c4190bd5187e30f88968cfb00dc9b845e78b12179a0cec33d033909fe026827e8cef166c33e460d803619da2cec5890b3909a61ae82688017183400546758cea38c2458c37d2af507de1d081f691530de4aaf427b874209ea184c3870611098619b82608ecb15843b2484f9ace589a17ac03705e91e761a1945884d30dac13445ff85ba1aea2f7cc3b072223ec6b38c308b5f571c3ea43ef83163a0a174c2892b690b069138d5d13190ac652385a4855b0e44b0e42a985b606e492342578e824cfa049c0dd244500e604d95be804b25ec723802480570dec3964025804a25ec12c82550056590414f913906e20e2401c898e80770f4441b4039812602dc4928039071e4f9c10980b704ae09546c387850f1e224c97c82e505d61f2c154905e80730024156402b804a25ec4c7802b06a2096412a829b016e19a401c897f059622d201cc25904aa17e419f8924805719a412c8255005617e44928009007227c419f80b705360e1400e403984b209542fc8038805719a433d803b00560e2401c403b84b6096404689e9000200ec1b78389125d0ab600e89f080730e3c4928375042619a412b825525ee00e44448891065a1e344548d1301260b8c17487cb05520ab4863868f218900ee45f80bd067d00ae334808d22e6095c7098e4905621a3c4664025858225ec12b825904aa00940158e75114a0e042d78d1b05361a3c01d402b84aa09642fc83ef127a257c12b82552b5622643c985ec804b25ec12b8259004a09542f78e75114a0e042d78d1b053648ac015868f267d17be160898e87530e4c9f342c192f6095c12a82c107de0ea41c985ef065a254c45888b92b2217b22f7c37504aa17fc1d643a984aa09642fc892485830ea412b825500120b0433d85ef0cfe22d44d284992c890b0612a892506ea095c12c884f05360d4416082bf0cfe03cc45a879d132d0ea61bb83892c820ea411b83a129390ea61d4866910bb0e4ca85468d9dee1f5a1d4c66907521a3477b88988d1b095c12c87370cfe0b041d289528bff56ac3eb45f98712393a09fc85d2a390186a8d82b3297900ee12b906d04aa419c08f8025028204fc8548f9d007642dc34690bb0bfe485c9f790a0807700ec2fc8061082a4bc48504329865225ea477c77311d320ec6fd48e386ea0e4467883af024a3a9a452c39d06511d861c991e48ba70de431844cf89865072191c4dd24350ad62ac922e84970cf4ab34093849627da017c6c50d82174a00ec92504961d8400e861d0722254a00ec7610496024c492837504aa0ad41c9801d128a1f5c452401d8726154c25b8375003a00bc196833d075a21540cd88ef0faa1af4a09856b1aad0ad612589250ec20e4cac883750426095c12c825b04aa529439b86db114a1f543eb91410ee64514ab191311b0e557c94582e7016e133c3e5833d06460c9c4a090c306a2069c14d82b5225e2f32452d591294a1b6c1ba8257075a0cb4ab183270f26069c89789528ec3092c49288e90746238c26787610db60e4cac894a48f3f1dcc41d84768ec3095c12d8323065a3a62267c7d70fb61dcc4018d8d1232169429f890c8497024c2628009124a284c2678839107621148a088950ee645143ee91312516058c35e879f141a092c480965712b60e8c12b825b294a3a6436d832d0645092e452824b03b223a44ad8391047644bc03481af02f1133e26288f70ec21af476b84cf251523de12b801d005e058c0cd9131067a23a43c2819d12b6450444a8a0d225e239e2d288df8a0e34d23b0c3750ec2237c11347618ec2237e3c2914111ce1e7e47184b70aa6504c375895b0ad61e7c2974761898a0dd489884cf11be4bda267c8a504ae092c44491410ec2076419e88e9033a256c5068391047644bc03481af099d1d8644491411126240423b8a0d11c6256c3b081dd225d237e46f88e791ce283247ac53f0b49239e2d2853f13f9237eabd858f140a112c2d34093924a) (q (ReplayFast.packedGroup 6 0x203c4008451091e2702460ca2b144223023a3c32d0e8d28ae4fe891f128651fc10a83c5078e203c40087cd0f261f3c3ed83c1115e127451548c187260f1c1e28213142e27ec4d987cf0f9a15a419681a7113e22443ed87930f1e52f469a92f92836546c90691310db60acc17688c12722231a512d57711e11e6e504854d093a0e4c3cd89bf11e11e6e045873b0f35287e1c889be8f37047c50f8d6707260f1c3d2879b0fba55dc47d895c943f0f041e18f0b1dda27dc69c46418c820c5250dc7dd1d3128262cc854d0b1227f4a6349e1878e0f144f0461b871244cc06683b301be186a2a6c54d13fa10f439d83c10786442488a83e707ca005c9c6454f87820f1ca4f86c7240515362a78a1b0a9a14ec2a48a210b3227f439d85db0b7a15b45128a0911c2287c4554a2591d6253c50fd4f90382498429686e70629153651088d30e7627f42ed85c1128612342a64a1b8a9e27f450d947f11b5286e51b89fd1412134c4a5454f9436153c4b78a37072627f4a3f8a1e8a9f153c5124a2baa361144091941a8a9f0f141e38a2b042a20343fd858d13fa167c1e0873b0b8250bc2468451016e44cc4e9853b0a7a153a515c58d12ca14ec39d942f12e528964fe8a21144a28ac50bca1712c928ae1ba821307260f1c1e2880d13661e140d3955922624f2490688c702c619344554a25878e0f1448f88af042a1f343c99576944327f4a3f4a1f91b612744dfc0fb137d286e39d89fd2161285e50488b29427253c11288ea941b261c9ed49eb923e27ac4784a09893a1532502c3c10786022c2154a018e76270a4fec55d0aae10f439d894987820f0c8508949212527ee10a83c7078a533cb0f49f780a227c603d809c844b265c1129656929325241f3451f8a92147a4f5c96f0a3f0f041e3816f0a3e4f424f4c2d514952786a19855e939b261c40f85129397205426b49c78b1625b24e1c5990b1a16fa2a6c3c1078a153490649bf87860f148d5823a937b0f0c1e28493090926de9dc8450935308541e383c50a7a1f344d449b3842a0f1c1e285690f3608e23cac7950eae265a4d4c81f132d153e1c88215078e0f143e6854f11321e4cae294a48a9f08541e383c50f9a153c4d2c5cd0b9222643708d34824b08541e383c50ad21e6c3c7823b024a089a4cfd411101d266ea188810932f0f1c1e181ad0a25264e2cd94669087210c54d887f184126461328248931f0444124405585120d4c16d829d22e20154019498d931a442c2049116931b108420a90fc9317164404384f8840308045ae4061a282225403049898f4646442e94987878a0f1c3e6497fa93e224440185e492fb10bc11d87930f2e1ff43b8875908a204d4204848492f70ca499c80b492a705ec19449258b3222d614c824488b7116cb0a48a59d6a089a43fc39709321892433c0330336068406695e290530e24119475f8ac6098a2a7c54f105221fa3a6c74d0ebe2b9c0bb8b4a8ebf05b40b88bae8e9b2e6c59b816f197517f635d922d0ada15f423683ec801300242fe46cb80121d32229c00908a5186e004875e8be3002430d43c980120f22223c0090be1105e00486ca80fb002403e43298012105a06bc00901ad001600480048613002422342bd80120c2215bc00905790abe00482b6854b002415742a380120a9214cc009054509ee004829884db002413d4265801209b2130c00904c9097e004826084b7002412f424d801209320fcc00903f107de00481f683e700240f941538012054a12cc0091a4d04ce004813281df0024077408f8012023a043c009010d01ce004807283fb00240fe406580120192019c009006509563348f28822708b41178351004b15ac122401d8952053a004c25b022609544c780251c2e0ca40048259134a0e3c4bf897b112e0072194c0251c2e09641c6897d12f5096612a8987131d0956089839f0652009470b411392a6096412a8989131e25ec4338381016e0a743348025067e385c49288a501b2044c45a49898722261e4bd837704aa009433983af0cd21f5cb2095ab07122492433c25904aa4ae44bd476f8ede219a4c2c3870d6926062cb855710b525f610b838922e525d6a29949e92e3486c2c3496d8b32128c6ec4929a2822254494951e92d7016427b46618d52198435549678e7650ba142c25500660a3c035938b05091d0e0aa80690e8516162c2824492c70b6ca60495f80b64c7a097ce61025d21c6412887092b71b9416e832492ab1964aad4949802e46da4a2c71b008a1c8249ec4a32489240625b95088beb090c120856b0be91e7e1f483eb08b2115426e85868ca305540ee81b488eb013c9d04201a93e2d92033c3a12a0e0a2415f828100ce0f248ce82010ca219fc480836906de0e0423a94272afa53ec49e879f161624cc584493d96e22dec1c9966323ad1e7e3cf8c2d186e30d41c9854123ad1e7e3108d8d18821e7c61f49378f3e363223ac3a12a0e0a2415f82810ca2019c480836906de0e041e4919d040219fc23a8bc1185a2dc48d3893716160e640d383250db61ce444c87732ab2344cac28c3c926f0e640b69671253e27ac61f4475926e0e4410a83a12a0e0a2415f82810ca2019c1e4919d040219fc49e8b6f234e52f48cc81a71132227c3ea83250f3223ec36d86eb2a362b7c5bc84751283525c5bd4475ac8a11d4302493d8742541c14482bf233a) (ReplayFast.packedGroup 6 0x4c640b1940f016e170c2a6843f07820f1c1e28811101e205c40084d708a214dc2968a448b9f170c2a6809104c60f0c1e28213130e201c242848301e619fc34289ed073a468ca1645c38e7e02422a6c0910e7e1234131854d14761e6c1318a3b0b8214dc2c685cf12851536246854d0b7e16643cd85c28fef02441c194088f3716fc2cc85c10a6e0244b3985cf1b321e5648f879511d5173e048821309a608941cd833b28961b6c0d395808b871234048826312e6125c24788e1148a463c4a785c30f35153624685c10a6e1532199c091087e23ac0bb8333120515362c6858b0a9a1234048843f04c60f041e383c51022205c26b85cf034e09e43fb894f123e59cc0d688ea8fef10fc1e383c1078a204440b84d50d7a135c0b1809102de05dcb39885712051e6eb39891a8b9f024421f8263044a253cb39816f12351536109848f128d0246048854d1212173ca2689608b9f02442a689090f3608541318a29087e286429d83c1078e0f0c1e287cd044a1d043fb85ce8f3702442a689091432125c3cd45cf834e204c21584d701120cf4b294581834e03cc2c0454d8122098c514854d127e084c21f816f0782286429d83c709ae173c4094741878e173e1e2880c8a9b10fc13180911452286429d83c1078e15342e789cb103d173e1318091145210fc50c853b078e0f0c4cb851312c2069c2cc85ce8a9b163421f809102c605c46e289f889a70f1c1e18a0c887f1d04048843f144624fc04882631452157450c83c509a6258410a947f119e03ec4908f0489a71574269443f8e821cfc21f859904ae50a44a5443f8e821cfc21f8d99123d10fe39f843f2ce63664246874107860f144b6848501f615324b6c2151243261c403443f8e821cfc4908949087e252a4a4c73f1b3124862468399137e12a410a892111a622ac2a181ad0449248639f874104c6253c52782570aba25cc2e08399091a26fca2f88e08e8324848bc874092431d0410982631242293c51b891713fa1e544b78279034e08923cac3990f2a1ef2490c73f0aba50a42cc945f0426098c1e083c707860f14490897312ca23c4459808b0a861f343fb84970855248613183c7078a0e643e687932aee23843de88aa8e83084c13180911432288c514874112c2166449089090a8608940d385ce924316243afc73b0ebd1d061098263012228a41e283c70e8228742b4878f0f9a1e4c1cc87bd12124e8c3cd4741812215743a089610732098c0488a2904260f1c1e2837d0f9a15a43c9878f0f7a2424a8f9161034e058c073479ba92e233a3a0c55d0b32216a2e1c39904260f1c1e287cd0ad226cc44c878f034e363450789210665098e2ab82628b670f1c1e183c501f6267a28fd4bd08b311eca8d426384c6165c048845904c6165ca6380911432163449f947f119e127428f445990b62872131c3c108b210f4131873f2162424ca1191d307ce42dc02884291f39098e2d983c51382098c1c0874111a650b46f689e48b6712342e1454d895222ba28fc3c1078a1c9a22cc73f0b2e0f0485890930b7a508c2e0845907ca477c52186152046134485f44a5873226fa237c0b708a1098e39f945e844b0f1c1e189cc824b0414043886a81230494a4b812508de12a411280910b16536c25282630b66147c26289ea8a3f129425480910b16536c11285b3294625ba252c9c7012312a4112854d1462251c25289690b32024428f8a428123157404844a5844a153425289468b67284c252c215078e0f144068a2f0f0a4f42237c1250a9a244c252858b044a23ac10983c7078a25b4478880d0f9a1e143c9910529c2546a112c54d078e0894489886b0d6a058c1c3890328fe14dc2ae888f122d089611282638a6e51fa112d4a30b1a12a4a6d854d04c611bc522822512d111be2c684a901b621ac39d94df08dd098e2548a00824b0494131873b0aae15744a442638b1625b40928557024a14dc2b18263115622cc11288e084c704942b1873b094616cc1318a39147516ce29b83c7078a098c10a82250f9a1e4c512426387862594478808b092e44449828fca824b1e6c092873b04c614b625185c084c7153451888d7122629141318589148614ec51a42638a9a28c439d875f147225a2092c54d024a165c39d885b0b66251a092c54d0f36098c2cb885b07260ddc46b8969024a287a131c5970e76216c4898263038215b4297852d0c824c1a3cdc9f70b32153439d885b14622884522879b0a922404521479b8a9a235c518808b03b21e6a510c54d0b32216c46b8a3101161cec0ec85430f3527de2a689f711a6235c459885b0b2e288447049f78a9a27dc49e8a3093ef07642a6808b092e287c4b484a310b627dc2cb854312e51e6e1e083c30f3527de1e083c313ed291e0008586947b218c2414a398722125c4df4a058ff228124fbcfc7221a27dc87f4a3587820f0c84b908d14670fe48db85d5002e0fa250bc3e90b39282604291b493fb27f42a48543149d27f648b853b123523068ef93d92ced1e6e7e7910913ee44522a6c54d098a282446089fd091a12a45198965142e22cc3cd891e94670f1c1e183c5042a1f344038a2f115603ec2424a2f86ee0f141e382150f9e224439583930f9a1e4c3ed85cd0b8e1ef447d89a514574a8c36449fd93fa4912510c54304492306504854d1182535c8d280b712ae0f041e383c5042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22aa299c3c1078e14cc2d247fb8e7a465a3e9c091065e455448e479b8122269a3bec59b07820f0c300839f0ef602bc122830900ae423429090888b0312dc2a9950888f30024122443f87860f1424143ef8382156c0c4864c8667166c1994313897e072c0c0931485ef02444a881b3129e0f1c1e2831307de10fc17b891e887f22bc49f83c3078a166c1cf91491b5203cc131893087df02444a881b3078e0f149a685a51072218c4a78215123e02444a884992afe0892189c09112a2105c48f81b3129e14b4196831311d615344f489388627166c8aa42638d0a157c404848a844b0f0c1e284848367249c13183ef08f20c4c112843f0366235c24883c1078a168441d8581117506ce0ec83c1078a06cc50e849f0b4220ec4dd85818ffa0e24a6184508367004c00683c70b8e172c1e183c506ee105c2d2934d107220ec1a68863103a45148f185130e5a06cc3be88610cde127c2278123090910fe04888e513ae02448d28a550122153c94d8a14844b0c4c04883c1078a1dec05b822511ca292421f846f8926114221fc0911ac229541e083c70ffe205c26a86bd0d8e215c50a422586261dec05b8d6107820f14237822511ae124421f42258fa612641e383c5044a1e6c4b44225a63215ac1e183c5044a0e7c2c091488fa71dec05b844e88df02dc1e083c707860f1446d8a43093e11443fd881d101a144c10a81a708dd0c4e0c4818b01220c4c0c5818707820f1c1e2934d07ce3872189c31314a91e6e10a8c4a88f30fbc1318479234a535c04889d7082e1f4a2e7c1b903860ca223cc26307de173c408817b030e058c1e083c7111e135c409881d08f21f4c40f447982f6061c04884790fee25e223cc18902f6061c0b183c308f2069c3cd85f58fea17d2447c7f712dd2046048881114aa1f4c1168389139d2046408881f012220f611688238712275a40fc091103303644eb4811878e0f0c3e994bb045a0e24408881f0a26069c089854f12b920461e083c7102a135436389b48fa702dc06980c701b2255c13d877913920f044d788370fa6157a402c27b0449173e13180910b9e26b420b89d68b9f085420b809114aa173c50a47f7a9f61fd6269810500651e6e1e3896f111e25721f7c2630f36105c3fa83ef12ae1e560c582312b861e523fac7f5226a273a3fad13526b6153c4da47afa36220e23cdc0910f3625e410a87af14aa173c9ad8a148f5f02441f789d68f3702449ad95c3142a153c52a818b04621e56a6b8353019e3c4413d803306a215848ff82408bd30e9413282408b9f0f041e383c50d8e266a131c26311e5170e20b88f08b47134c1d18591048245240e48577065225ec21544d3821253ca20bc3c7078a0bde10a934c84c7105c0d685a304c6134c36d82f689a70f1c1e1851109a61d5c1a694ca85ef24fc48f833b0746069c1928353289d098e20b82f709fa098a296c3770a59168e27e82f7082e06b471285a304c70f041e383c506ee4d3429682631c3a38bc0ee84e91b5d168e0d38961074609041e383c3078a4d342738e228a9b0dcc197852d878e0f14158834d269911be112896e889f0f041e2849f087f169452b8450882f0bdc1e183c70a261d5c41e85a485ef0bdc0488951082e2952215c087256904960848124882f024420b913513ad105e0488d67142a16441e083c5149210fc472842b0926105c516918d016e11443fd874109563b4221fc0912bde275a215c0911492359c50a859107820f142498417145a463498c80b709d211443fd8e2f0e81105e04883c1078a0e4c47d89d70fae20a43fe846e86670e0c1cf841685ef02444d4842b12a225e421f82f7089e239217bc0910a5a15342b5857105ee0c4e2a78a1485ef13141f683c1078e0e1cb0692350666204c26b8163062608b41ad8363018e4dac17b433389fa0cca2a6c0911ad2275a296c091089e239435a83871ba22852227c4c509fa02441e083c704c64a6c3a08a15102605c426b443f89fa131404883c10aca4232215c42b098a13f4131442b878e0f149a643338e82098e04885651c5d08961cf80252631087e1e183c5093203f42d1880509090246048843f07820f1c131844f04261d04409821f066614ec11284d709aa069c0b181770d7a09e442b895c8667024421f896504f2069c112853d289a243a10fc263087e113c10989870f261d043c285c301220e643de821f121e5564a5a89fe843f113c1cc8263087e084c4c387930f7a1d0440987f5043e153404883c1078e0f0c29d842b044a134c26b8089034e1b6c0b18333068a0812227c2630b86024421f844f0a5a250c29d85cf046e1e5425196728b9f250c04883c5123e173c6b287af104603cc45787591e0914b6227858b04c6170c2a68091087e0f041e382572632463c0b1852d12ca22cc29d87f709ae23c450288188a5b0244227858b2632058c8c782630a9a10fc1e083c7042a1d0440984d70a7616cc469444f84c6170c048843f089e251c12b87f712d226a4489444f84c6024421f83c1078e113c10a852d0ff61ffc40e88170b9e163412b931912ca058c29d84d68b9f024421f83c70786250c48f853b0bd209e2296c5c30a9a02441e083c508a202dca07892b2b16247a227c5c30a9a02441e083c50e821fec22784510cd202dca07892b07024da4ac4426384c6173c4a782630122095c4b982150b1a) (ReplayFast.packedGroup 6 0x6cc29b833325362392025c091001a04cc48e8091001a065c52a802512f208540d98537078e0f1402587cd11122264a2a8a2d06ee527c3958d35142a1af436d83430e3504ce0068091004a25e40cb8a55036604cc50a8159286a28b20acc3c5078e08543e687932a3e07944fd413387820f1c0b886c709b6204c025c2150e810096048800d12a2009441e8091001a2544012819714aa06cc0b1804b06a20d74119856b0ade0e3450a81890302064c48e82250a7a08fc52d80b50265012e0b18091001a012c516819714aa2544012838d142a0e1c0c48181032608cc48e856b22920c243fa88e4809700340488951004a065c52a839f0ef646342b59149048a05640b18091001a25441c68a150326098a012c091001a065c52a8951036600940b1822b009628b41148a5b0a7a24748ae838d142908a61cf859b08f21802025c091001a012c48e800d0122065c52a81b30a7a296c2cd89510612207c472422584c6090a025c091001a2544012822b22ba28540b18197071a2952012c00d012225440cb8a55036614dc112856d0ad6275c06c80df019a23941148a2d0612247413d802504860d6c0b0804a86130244006819714aa4a6c50a87d305e108a6048800d12a2033406f81b30612201452d853d12390896006809112a2208c1d94197812200344a88197123a208c1184197801a02440d98197089e296a0cbc091001a065c4bc81b30a6e24020cbc00d012225441e18197123a08a4a6b822511c9065e0068091078e08541e18a490f4a1f740cb89510b224c646b38a2d142a0e4447d43c3832e00340488951078621ac47243c3894a02440068497147d08a610a80911492124c2d942258122003440c8950832f0244006819712f225441128229031624742628a2f289e28b20cbc091001a25441128229032e062c0ca818304c653cc43389d684c702441e183c501e6099413189f2882f08a40ca84170012096c0408992889f150c51f443f8b3604cc1244225812200344a885911052275a078c68d11f5003600680f1092a250a078c00d087e253c2d3883910c608940798895089e00341e383c50abe2034498821501e2247a21fc5a71072218c21f867f044a03cc44a800d089e06cc1e184fd08b20d3410a891f0abe1cd449886db0a0e06fc16482830502466c6f94459930e20ea227c00d11d606cc2a5894281c3033c070803287df24242a58a1882570ddc1c8812b0b4d0e361e083c70d8e527c90084da822f18541f2400d8366003408b838d0a7e0fbc8d289c087df045c29f8539146d0e362a0853f121d07d629f8964822f045c0fa8a4f0a8a28ea0fac8571235045e2a58a3a822720e46fd400d83ea0f1c1e2800d0462469477d835106e21af4a7a872b1112203410a8956801b07d40d98537001a113c0e094f529f2044c1a8838d074a0fbc22c8081022e02bc119856d24c21b6c39a8899113e4514401949f1bf6231a22cc3c707860f1429886db0e6a226471187cc809702bc10391ff009600ca227c5450a6e113c8ae856b0ada25941e383c5042a0e643e688990f26353a227c44f042a2592227c3c7078a2034444949f13fd0cce0c4938529760ca40e28097040d06d619e820e8227044ca7c818702f61fd2006c1f5078e0f1451b800d1446354c4b78215101a20e4009c4950b4d00360ec84fd002600341c994fd12de26cc1998881258206d21a4c68529d90cce1e383c5042a1f344d241f5836614dc0fa854b0a8e0ccca7e896f145e38945114333878e0f141998215073220343e6883911321e4c483433386660e4ca7e8e2512c10cce1a4833312c90d2625b8591078e0f1422787d50fae225440691450e6a0d2439586db0d7a13d40ca8965096e166cae484171b5604ca227cd6713fe23ec50c44178b3612dc2c88217048645242fb813306c24b5a17bc4590e6d07d647c81b303ea22acaf782ef922e151448741f58a6e0f1c1e284990b4e20e44068e451c521a7c39e966f121106ce0d982f70f3620440fa82ef29fa170a177c3c7078a4d342ad8e2e843f0e24a314113838253d4a7c811306b60d4408483b32bf60ca20fac81107820f1c1e2841703ea4d342d2834910764514395821f231e3874717884f2382382c9e0877d1b5e0bbc4ae421f8b4a20fc3fc83c10786087c3be88b30eb6259210fc1630a660f041e18e1d1c5e13a446d875b146d07d610f854f098a0f041e383c3078a4d342d28533107e058c3fc81f513f20e1c22788cf0eb62862227c3c10d6a38749ec822c83eb0f1c1e085a51076205426a86bd108a1f741e2934d069238241a687ad23ae14cc0b184c503b2173400385c90a5a268c19681f50dc221dc43c88610f761ffc227854c8fff169441d87fd1072218c1e085c70b9619bc4de9533106d153643a87fe889f21ac70e83ed1c15087e10f854d1445087e2c8841710220f041e383c3078a4d342d28349107e38243fc854d12c2166c10f8a1d14321d6c46780db024a17da10fc66913760e2410f95ef119d087e22780b722e2087c4ef454d878e0f149a683490b4a20ec8a2872b069a1eb42e685c90b8e153495286c890232044507854f149e105c4b989d3071208c46f7891b0a9a28a242bd1a513a520461e383c5082e4d342d28973069220ec8a2872b0d7a20446b38a4e90230e1c29981631bde28a4296832d29251ffe1c988c711f6)) (q (ReplayFast.packedGroup 6 0x1746003882e8a9b001c9534459800e20b21f7c007108d0f76003874e87a30a2c14c400380062d147238b228007000ca0a809480571b1cad84003805602545518ba900062ff41e88cd3004e326463b867b051214cc3c28d8d1b0e32d405b938887a32ff49d1878518ee45041e8915319310f468f48bfc82af0e9410c867b070a0a246e093891cce346c07181f31de620ca001c00309462ea42cc8aa30e7624f41a0853719ae333468f816f01161e143c488950f0607bc0d3855f092e326481b8fcb074a263c95f400397522a8c669800727461e3c44992f90d7a02f419f866b0cda1e243c1878b10021e1443188950426289c249842f0f4a16cc22884ad0d6220b442383d109921f8466b87b30b1213c4001816502ae14dcabc83dc85e305bc94f42578c921c5a015c095129200aa09ad51b280e04d2015c09500562a8c2518ccd092e0bc2015c257012a0fbc5fe8cd3154600ac24982f195461cec66680a301163f2a015c39919a6123466680fb1c960bc44be8c770f2602dc1c4914522e238e4334802b19690fbe6698aa304ae2ff464c80f923d21e5c3ac8cef2b1d0bc66668cd319ae15241e982f107634f648ef916c85e3424c2db908c84af025412b8c77059b0e241f74095954615341da809516aa336c94d8cc7059a0bc43108bb885e3336c644929b198e0cbc1788ceb074a0ddc1c4828905d234f46748493085e0e4c07894ed11f619a433f87d722e220cc3fe9145016e033401184bb08a24a2c1e886bd13150b3604a83b519b632b45518b55059a125c67142cda536331c19782cb01fa0ec40458ce2812b025458942bd969a15145a84095812a153455182cd09322a8c22c8c1b057a37ec42287dd072623ec61a45cd86ee1d8222cc3771546172c3b042cd812a0ed42a68aa308b231dc6fd883f0ee220ec8a287fd1072218c44a8389054e126451382e919a610bc15e8cb506f6527c396872b0cd219ac3369171016e20dc2d980070d8200bc41787bf0fd20b3409e808b254116ce34187330c5a120a15ec28907120e9410c8dc11cce4b740f982c51066044408782bd1de50a96774838705aa0cdca4995050c1a0a94132951088b3172455142bd8ae20af204ac3b5154602545a28aed164611645988dfb10762114aab87dd070a3a64ab18b3a88b30ddc165876109422d3204ac3b51546306c5bc809508b218846fd883b2aae0e1461a445988b237ec6c685b3107502562e485cb1ce60df41c98f451346506c78a8673243e151c3ea81eb0bf62254a7692b1012a52922e5c2cb1851172643f8c9888b31dcc41d84590b49171ead988090abd170eaab88e88a9b153462a45b3a25a32d22a7d2b110e21b222a6caa30e962f22299c3a12b3114b607c82cb1dc1129639888e308f3048c098960288b3152c666444f8e7a51a21f7c58d281a0ecc02980ae83270e1ca06858d1b8a064c057c3a3124a02bc8dd43c7874a06fc19e895b05060c941e2c1f900a90f0e3428491287d0f0624883bb885e47a4081868523510e362c6875e8683157442d43099c1209548eb42f783e60b12177c4910d0a5912131ca710b4908ae4108a40844b464452041f58d7a1c720d9c3a105aa23520d2c89505ed065e1ae9198826720e4520400f8f0a20e44448d87255e169a006c73d2b15001e00683c7078a084c3e78891294e065c003800f068a00343cd83c7078a084c9a685370f9e2244099878f2a0220ec39e8945146e0df42324197800e003c1a2879b001a0f1c1e295011076169c2468213269a14dc3e7889102661e3c0cb9161044e058c05b92f90e5a4abc35e86692c9e06948e695c112d106960068213078a0f1c3cd8197000e003c1a281330f1e45840b19501269a14dc3c98910832f0df4006400f801a003c1be8196801f0f1c1e2879b001a003c10982ef2699065e006879b02661e3c11380b722c2058c00783c7078a540441d85a7091a084c9a685370f9e224497c872d255e1af4334929d1225003e3cd800d078e0f14109934d0a96151ca80883b08ee14dc0078399146e28ec4808964801f0f1c1e2800d2a02226439a86db04261f3c44894a7001d056641d8a40801f1e6c00683c7078a084c9a6854b02661e3c6c680070a6e1cf438d834113fd001e3cd800d078e0f14109934d02b20fbc3cd800d078e0f14a80883b0b4e084c3e7889102661e3c3eb85d10b9a001c2e485c70b960dd41c983ad226244141d7813125f24abc0d282ed001d05660ac81970f3600341e383c52a0220ec2d387931132147c4b041978f3600341e383c52a02084c9a68793032e069c0e3912f03ea25ca0cbc3c7078a1e6c0069501072604cc3c7913102c61f5c1ba83ad065a084c9a6853704110566006879b078e0f14109934d0a6e04cc3c795010fae06fc0cb8779077600341098158832f0e8c0df879b001a0f1c1e295011076065c6fd88ce832f1e6c00683c7078a540441d85a704261f3c44881330f1e1f5c44c8375072652941d69131220a0ebc36d832d02624ea446382ed251505664f089de8267003410983c7078a15a2048c7190cb217fc032404b85461c6432c956f00c9009637386e300c90036048800d0366065c52a802514b614ec51f4025801a02440d98133123a012c012897902b21cf45164133812200340cb8a55004a25e410a83c7078a04cc50a9487293d04ce048800d12a2) (q (ReplayFast.packedGroup 6 0x126c2d3883b228a20bc39585530d7a3bec534854b0956428a423c2170076097c410483f866e27a241eca91293e2a2241bc49114d920c623d85a6905f2b3ca4f8ac0905b14c44168081067e20a2412c8251b2920b62b6938e9057199c0324825a8ee3bea411c39311f5208654b8a9b153a1a1424a96448e0b1c14389830e86073cbc18142fb806e0bea40fd4e50bd633b487b44bf8ada12fc6cd4819874a2642408c4bd0a5d20264c68d5a8db3175436c42a3896e0a8c012880587c259fa3ffc56f01691fa693e93ef22fd1ebe16d83208d7712f435d4029805212fca0e41c5838e007a095d49f11122244449914110061f7409541bb838a06ea3cdc87f17c90cfe066833e80771d2c01d40f7ac8a169cb018839107603dc8a28791912a34d48a0912f251656fc35787318bf60042118c7af0b4d00ee01d823129fa44d41c487911ace154c1c98af10f361cc45f7479b893e1e8c41d91450eb659bcae795be8f2344d457885cb042e1e446038bef0bca097c3ad47918f461d6c24f96450f4620ec8a2867f07120a24adf866922e21dfe1d095228eb721143ee96072835172e1c9837311f60cbc3ed82b11006151c2e5403b846253f489a8bf90f4620ec8a287fd0eb612dc2c88d670aa620a45f580b706f61cac35e803b09e11d6e89a8bfb0cfa2fac89a8bf915f2213c5fb808b07a6028c7c647318bba23ea393c59b074a452412281cb04c9172e3d18c06846353f42e58bbf071208c489a95ff178e1ae63f185a68cfb2fec5fc949f10421e8a326c49b077906ee0dd80328b974d9c0c493852976033401981c50ab619321e1c3970785105e1c485910aa620a420b83b28b93020401944c18046005c0d04127809a049a23cc67d058511a61ba88a4867f037c01940158efe005214bc6b902be130a017c3372721000e60d8297000645e4017829700062a8c23c83770ac61cec19f839309822de45e48e4b243a1e4c45c8c4d2aae128c33d829508d24a12299c7911a69130619f85630e7644d489985c1016e12345e48c470a66313219fc5630e7616642c284c10b82216c2468b7918a2311c19f8c4c88f30a5c01780031546158c23c8bfd073255dc2e4879317521dcc1be921d1b0e334c05b84a30cf623422e4c73b0ac644d489985c119a602dc2468ccd0a6703ec4be44798e76158c2cc85850982170442d8ba919ae12346668cd3067f10bc1e98726805f2a8c01785cb187d04c61cc8faf1b0e04c4091875c852f1d6c0178aa30b920cfc14b8c7717122f6423c8c88852f172419f802f154614cc14b87311772303494d8391198e392c3cbc79322821f543bec3772ac65472398c52717910a5e66d8ba91bf620ec3b991452aae56ac9d18d1325f20e1414a829719a6058c35e8cb52ab2552c66b4533954630fc1658b95195a2f9c23cc4790e610cfe2e48aa3067e14cc3cb8cda8a672f642938c88867f3154551833f05120ba42e48bc9189a1e8c29988388b9300bc0018aa30f3617243be8c77171232244e883930f4a12646fd91d9107220ec3418681112a4514a52928b2b7e1abc2e8c5fb0ba11df63be8c5516f2170c61a87e19bf61f4e41d88452ac6286a3e7c6830f7f1a042e845c3870a170a3beccdb175237ec41d877327461df22e4c5cb0b911e969d191910f451df63be8cd28f37000c19f8c1b0b0b0e9414483890e8216142f4826504f64ebc8a44585836e05ec2c2433f805e2a8c2e58aa3193231dc89a85c719a50a1e1bc822684c319a48c5402f867e00ba05cc18f041100be3cd82610f4a000c551839314b20ddc153929b2836331c3ea87d7112a1dcc8a28737293e1a0c3408ceb0f7e2ee41098d871a264be405c82e7005e0a1c3e547bfa34a32223ddc1bf22aa570c3d9c5e90aea05ec98847a58f3609849638cac8f37098455185dd28351d061c495de8c2b123423645d18c2a4ac21dbc345076d0986001946104c10f761ee85d084c3336c3a08003154609843be87978e962ff23becdfb107631dc8a28773074a0ba433d8157175256acaab8cb51a264be414a835305e6058c35e8cd70ac25464788884907c20f8c13284b903e64672130c7410006336c5518cd304c22ff424f85a71072569c55142618f4620ec3b9914527462ea463b838904c208c465a949f19ad1d063ad87408ec31dcc89e475ba8c2000a3a0caa30b93172466d468d81f603f45f3400380062c4a228c39106ee471a001c00318350cfe39d907a80072a8c04a80030d1a0cfc89a83770e820e4c3ad867f08a21d843c287d5220a0ebc09884a30e7642a23b0c8950e6d1146228913f0e6d1d6e1c983a1226a0a245bc861d2a46456461a4741a26a08643ad867f0e82055c3108c348e830e4c39b88a10fba1d023adc4a30cf61cec35347518bf61166364887308b11d3e39191ce88a3392c5b3433f80061144346874f07262a8c19f8b788e9f2a8c10b8393179246c43ea88fb04be30d23a1c6af09931b84418845888a31a340018aa3012a186c5bc8393067f313430e8213241a02f421784930f0a1e2c3c7833f112a218c4068801112619b42d994a50d66114497c86e1099228aa3a0c8fb04be2e7a30dc58d0c351a36001868d18511ac63378615904a1852346c6231545001e0038742805f001c0174179800e05e2324c0071bb5005600380148c5b001c3a84011800e004230ac0071055) (ReplayFast.packedGroup 6 0x3a3436a855303e6170c0228025105603141c2803b01a204c453e8acd08bf555c0ac4131893204c2068c5530512166c1d291490e4e1e6c7694025905601140628025159e00ec53e83852aae20ec2d28545159500960628045105621640ab803b0cf6346c14484a5271237041c28e8d03e619d4a91806506b60d7c32b86a509320fac22f84570b4e20ec3b980250eb6145c382867702c65a12012c0c510b220ac0228dc11d1a07cc33a8499004a19ec9c480d1051244e4252843d0be606ecb0796110a6117ceb3285f290b31264022882b0b3e00042558e2b22c9210e0c88842908f06441c288438daa1f9227dc89909f6227a41ec9950b4920b62f291911a3d20ae022859f018a210a2f9c5f32145208607d80fd17bd11e6246960284cf0a241c29389053a3b4c35180e904ce11e2402c67b0cea1a8c32b80648fd33a346e081f31b121dfe35486a70cae07e2252c38522d1031625280451b820a2474681f3018a19ec0ab877f2711031625280451b823a340f983850076097c16a833729660874b0d80c48f370e141338d4926e50c3e16a86eb07420cdc0e293a9061e54948f6476985aa0cdc691475b8ab6028a252c4a510411d3634c86571055172e36b8804810b12dc295808524f1170e33d967f0cea4e24032845d0cae1a92252c4a50b96170c02244a58aaa172c252861f8eb637ea2e5c03b0a4e2d5c2aac83f0089067642287dd1c6903de1658d5481530e4c3cd40458076167c07b804515962b0453e84950b4e20ec3b995591b1a2b3c53485550ee65564567966b02c645141bc88a90e5618ac35e858f09ee12ac8e09064808b00ec07b8045025602a40ce83ab0722187424a860314d50eae24a8a8c833b03dc022803b092a1604416412b892a29fa054c4951585011601d80f7008a169c41c9141225e21143ee883b0ee602a43be8a748153069c53d8375226254740b1819d065a07741048a66808b00ec07b812b008a04ac2d3883b0ee644c46c68163033a02a452f833d2aa106762a9855b024102a648081210382067495b404584262a242d3883b0ee644148988163016e169c41d914515864a2cadf86bd0bf619a402280a9096e154c424820189ee470414f40a9807e230c5618ac709961afc9a6842f086202a406188a50ed21a0c1f740458b3614dc2a2854b158e299c0e0927b008a59ba095d4fd14e503de24c80f70b3e00eca7e8131025612ac2c785270b4e20ec8a2877311622d5a098c5a710761d2c8a2877316be1e94458858f17f104ae29385a7108a1f7441d87732c8a19fc5ab920d220a3a6405b8e6f02320eacab18bee81ef126401d94fd01ee14dc2ad812b10b216a441d91450ee6591409889a30cfe149c165859f095619ec1009105226202dc096829f278e172c144917106a20b148bf87e91ab23e7434f86768b972f740b68af48257156c42c90a90e1e04ac92e9644825742a438990810ab6067c80d85370b5220ec8a28773107245042e5904703ba149c57840f78076167ca7e84fd0e9a076409584ab087a19ec07b8879107a151430f483d8e962fea07bc61f0726169c41d88450fba04c42a280f706ee2fc45b2879baac60eb2095c1d921461e6c09583ab0cfe591443c854523b20e645fd43ab8cf6038c1449357116655c4a91829e8257428c41e90752146219c4389081075604ac2a28527178d1e6e42388790a8a1d2c3cd48478262151407b879a907b21e42a288808e9b00eca7e84fd108e10f433d874d107a21663a5867c907b187c42c852710ad187e85885f3a15a1a5c34f90af215617cc9f2861e8e9b067c851883d203621643a648478076067c2cf94fd0956428c41e901b108e1d32373c5532b920a8e2a986e7054520f6b32883c916719ec1ae83510cb2038c6c048afaac620ea455cccb1746556465748a587261cdc8eb854515025644563488f907621143ee877c82630ddc095c393111e04ac179852317da04c41d7412b973604ac5b0488f975e1294601488199a21e945d3487999962e8c43ac2f3195d21c619687c890cf1f6c40185a70f4612845d6837d0a46337233ecbeb17f625fc57c45cb834e547c10085cb0cfa2faa2e5caf1241a172c5f740e381c624ba430d095214a101c20a908b00a23e4242cc4a10a8a152c07b8afe90af300c2a38afa908f15142a5852715fd20f60cf901d214612843a6482d94fe2b541798ac28cef19dc416840710b120b684c84211f1d19de844908f082a3e32090c121150229bc0b68ac68ccb0e24019833f030e08d2329c2a1053e016403544bf87120eca20bc665059302cc21d403b908e00ec89a838910ae105c25f85911a7a209491983b310ce0e249198d3d104a154c2c884b707260ddc33b883d0dd60754298882d24fa4af419683ad29da1f5433f91410592546c329854b280520f6546854b14bd19de1bb83930b4a1814158883b0db60cb48a2928b0d7a13c498f871c897f13f430183931306169430291d7107220ec4228627228a1f74a0d83771c124a2c41e80610562196c2fd86af065a1b84ae38877117a153220bc4170b36215c423803b07120ddc43086eb2afa4554a8481d3256e19dc4c1856d0102382419f8669097e0a7c02c823490c30ddc1c983890a6e181470482b10db619a4196957d03a6292c193807f06c60b6c19f82a090af211c01d91350b3e2b2c5608acd06f6)))) (q (q (ReplayFast.packedGroup 6 0x1c5a0cac373155104cea7e81a90266065457c84fd09220ddc47696092c8a169c313883b228a1cac264872c832b00540d48133089e2bca0c1c1950306231a1cec65904d104ce09981a9092200542d38839108a1f748a995c710e22c6a099c1a9002a0e7439e919702662b8446a800e82670e74144813283530f5c0d4861317751f061d0922487af290400a81a911e620e442287dd22820f5c1bb853487af55dc1eb45f9851217e20d4c1a910aa00545dd867d842e0e2414480d904be17e4062822d00b209ca22fc21717a20e24144887b04be17e46a0867c8307060c0d9c107021600ca0d4c85508be00540d486eb03662902370c037042106ce1c88839108a45043ee912f047623ec0d380f3005e241c60841a9948220e40d9883909fa454c6328839112a52f469a86272282547c0d48215085e203435986e110ee25fc3e049078742085c1c4828901b221ec3a780c50405231e1d082c329fe0a040434727874216448a088952b3217b41aa828f0502021c393823490ab005422f88551776290441c884522821f74463912f06ee54740f287fb865a1fea463c8392b8e0cdc4638b8092070cdc0124855802a117c4818a411076241c5ab91450ee64f446c69105226202dc0b1836904be21545f895ab0d7a154c8e084f6920f1dcc5af912d1179240e5208901a2a620e2463c8450fba20ec3b98839228222e4463912e8ff716943bdd5c71071117e00a839d0ff6117a17ac2890ef6036417a48fd8d2e0b0a47ccd8d179d04ceacc8132801f0df4007445f802a117c22788f316b1117e325845f11e62f3c1128d8c91e71cf452088d51071117e1c0845e91e303cc1e148eb8a8a25d2472c54b14fd238e8cb835d22761dea470d27d0a424af23bdc38301b217e4a37877a91b3126c24f8aac915321fc54740159152005446c8b2d11c253f45f148e18e7a0e6c46a9435232e1e146478d8d17212366a7e88a9072e009c60088d78d0a12548ec48a98922005445488d711b1236e57a854b17c12366a7e8e471799235e2d388390e7a23561cd833b28960d4c8cc48d38db647ba468d27d2c691b5e33c8e5484d71b5c0cc826a90ab4be4395837b16b904c6098854b0a8e327a419d16103ba539c5e2430783ba24ea01dc06b00750bee18382fa90371634a5847918a7a37423a1c6130005111e1d0844685eb45d4144839d06d20e0417a462b86fa18aa394c37510a9148e1c8881a879b14e41e6430186fa148a169c3a5106501f60ec8300804b0e1403e4015804a0054169849516923274394802718011ca664e838f0abe22843ee88fb107e32e212ac32f04aa03c2361c37505610c261bb83088ca30cbc1b982b085a700540d5c491092a3322012c491002b53f427e88a9004a00540d58bbd0722169c41d8845228a1f7447d96452c12189c16989db191e1926adf928b099319ac336874285a75824b2286270b4e20ec8a284fd28ca0b4c4f38ca32b7e4a2c32d86c30d5e1924a1e42d3ac12591431383910b4e20e48a08239035221143ee88fb1076451410a84fd06ee56fc945866b0cda1abc370887705a6153412887ca83572bd41c996452c06169c41c883b2282451411c80690f21005600a81ab0722169c41c883b108a45043b987dd0472231c5b641ab96b60e4c30e85a7179a2f7441d88450fba233a00ac01515e902ee197837329d900561c88b2d11fa2b8c2d39603107220ec42291410ee61f7411c9131220a3a640aa80690ca200fc05d8014804b22a4a7e84fd192a27745948bdf073247643d485a70c4e20e441d91410ee6451411c81ab03520f745c6802519160dec396872b0cd61322012cc9518b20e2401280d90732169c41c91410472069c41d91450ffa1ea436d821528ca0cdc64b93a906ba0a84334842f28fa34ec39443dda5f21abc05fcd8725ee02fc05d866b0cda0f72467c38511663a62463c37522620774a8e44c98cda1b0426443d78c262aaa1eac3d707aa0f72393c727065122f65af8d8d17d522ee06a829f238225aa45ccd8d18c922ce196876091530e5c31248a5932a29023b3c7670abd1ffe8a4835d0ffe17da12ac25529d922061bd925a90f31bec389853090cf0ddc15842118512084242cc83b0ec345143b0482b91b2074caf9957c900b1a1454b4613804a184cae546d98db21c623b0d46d0ec10f168e08d4d0539084614083c504220dba1e2c2dd05060f1217ac2f50535181e30395648fd32b7c3d28b0e813b12dc3cd875b01390a2e14580b48f37014402684f28eb701dc03d94668ddb34d457a44bd897a1bb21fed27d07fa0c9a393c1cd12c51bb637685fe8a5714ac2974705aae60a82295d3b10a5519860f08f6e8c271cf401245f3a4b23dbc7c581eb1f25027e14493c5013e013c99444658f2645043b99145107211922e1c21b2371155607493428a2f1aa4330868a84cf309ca4f8c1e82632cbc2a28b2a818b0a84309829a808b0a040ea92bc807700cc19f80b4804b00ec0628025026229f41be80450b1e2b2c24a85a70c5620ea022c131018a2b34022803b14fa0df41c28a41107220ec44a8773228a157c6c3872d22f62ada098c025018a00ec2aa813081a307cc1334025804a011474680d11b8207cc40287e881a3031401d80d114fa2adc56784fb8abe12961be84fa81a300940628555023220848024025905601146e08025096e) (q (ReplayFast.packedGroup 6 0x39614787c0817f03641c49367105208b42698571030201ac6ff408387ea0fcc25880be800b005400280e501ee0674041811f0006127c17782d5070e085cb0486db14a20cdc5dd83a31bae47240e481cf0446303a041c11f0006127c52885410266085cb0486db066e097c5de8dd70392073c19f8082833b001407b87a310761dcc9068b6b000a03dc3d1883b0ee64834072813309922db2099c19d0f4503de07b81331529088e909826d061a524ca92828505f504ce072800501ee088c099852904fa0d1c5dd427d85de303a099c2ef05aa15042d288450fba0e4c8eb867f107614a417083770a360ebc19682cf0f7221bc0998bbb16d61dac1aa8d2282670ddc2a085a51076451430286dd16fa4a2c39681330cda1b22111c0f70423005460d415987a2375a041c5a51076451430286db0726020a07bc0e5000a005407b854102b2084417782d50a82169441d91450726475c33f86050db614a41c2837725160ac435e832d01061834a92830d05262a5c1698a828423169441d8393228a0ddc39682b10cd20cb4b2a8a7482b303dc2a085a5107645141c986050dbe1b7436d815901b2020e1c2837725161cb415886bd0cd20cb4a49860d0542194c1ae92f501064ea20acc5a5108a1f7441d82ef0f920cb48a2838506ee506c3968761059e19ac33687b91246153207bcaa305de084407b8158842319f461440f7870a2de419b876081cb001407287a3108a1f744118c11000a0ddc00280e50f4621143ee882310761dcc906849f002a047c001854114a203dc5b78bbf183e3824334821081cb001400a82230a82169442287dd1046181436f86dd01ca230c1bb89a31c1219ac336834e81cb001400a82230a82169442287dd104630440028015044615042d288450fba208c41d91450726475c33f86050dbe1b7413e80d906ee382439583ed0cd219ac336848d08861a9435384c50e1e474c07243ed81b2169441d91450726475c33f86050db600541bb8e090e560ac4334866b0cda1af4196829f088613141f6845f0d4a1a9c38780e488bf167c2b2966f0d3e1c6a221c6c910da0fbcaf78a0684fb15042d288450fba208c1c988030c0a1b7c36e837713463824335866d04fa0d3e1f787b705de0b3a13ec25104a60d3c49a4223892258242d396450c4e20ec42291450fba208c5058648800b0ed46098005076a088c00a827d0712085c1d1844308b30a24108874f0cf207e40f993268887110c61041a18b860682221c0151066000a13ec0030a522f02108c28907460e2410b9171053a346c066821106de0afc08880548447005400283b5000615042d2883b04461e945b842238ee629f46c69293158104ce40a87730a8212bc0b782232a02110c26b406d89221d9a002c01500da0014099827d068f04340fd87790ad6134c2d181c90652220c0a3804d045d09f613e852908bd04ce13e867d18ed001603680151c4a04cc1a385410b4a20e444a80050abe3162002c5410b3e0e2406c95ef1ad208b42b583a309a645241228105000a0724026865302a21a741a6c56521610d1e63b8c99072e57bcb118cef23ad04ce09985410a5216944ca8bde82672ff41e08c9880db005422c806d076a2ea42ca85410b4a20e45c08863112a04341d2919d0cfe10bc24887370e66120c1a68509101901b61da813300da31dc23b8541107220ec3b988b9066e0b543b98863112a084c1be82271c1213ac691844506aa20343b5867f0e661424241406d826604341d282190512467433f806d08ee150441c883b23ae22544318773068e1ccc6c691610dbe059442a91450ee627d41ee84eb085e0fd4241406d944e003c21784911482225443185b30906121c41d873300da1dcc8a283dd02ca344a099c13318ee11dc41c91411c3e2f42099c87708ee20e441d9153026521de5fe8871a2a6003a42acdc1070a20f673381f288b3005422c83b517522e34419c541107916565d48b5f0a530e643c34459802a0ed429484770a8220e441d88950ee645146c6859506fa26e462c82911c121cacb33866b0cda1b7436f84588b2b0ed42af9293191514a61da88a5193104ce3b9813317a24a4c45e41338e7a391ca1a88f8802b04cc00a8b0e8993097c1b6890288f71af4945401588f604cc2ca85290c26005426481cd10660e4c42a83ad05621f6c2a388031bf62b6223dc1330b2a14a430980150992073441984b70aa654241c9847b065e2b142938bee88f70eb4a7687d50fb6450440185a7093211eca8d8a8e90ab0cbc6184529802a132429481cd8dd60e8410b8387066e111c16a8e8d005e01149098065039a09b4a3c94f700660c3414782fa8a5304cc2ca8377002a36a4294832f104653b43ea87db2282200c42a88319062546a42ac5a50a963002294cda917de14a42d2854b197120ce1b98c688b2b0ed40998c3a8993132409985950c262e1238bd141235d165626481330b2a0c1ca7e861317a916561da84c90c2604cc639430786ea0e4448685a505620c1ca7345219b1a32c2264c0151b520ed400a81330a420ddc2648b630a5216942a58bac8a5320e42ca8844899314a426485a48a530e4c41d88450ee61f748988e9903d620ca290cba517f220b466885210356169a290c553096e20e441d8d570ad618aa264c54b121a3002227c399114653a21ebcb631b1a2fba0d4c5290a42) (ReplayFast.packedGroup 6 0x7d4945430581ba0dd41c294510dae0d8c146846b0cfe0c1439b446b81ba129c33d846b01261d4c9ab86570dee1c0c2fe80648a9f0dd415b83850abe1a14182435b8a7e2b9a0c6c55b03190ade04a854f06b64574a5d80d3018e0ada1adc54f06b61f1c1778b848f8f157c17784a50fe632021adc09506ee0e3c1ad868523b212545c1435b8abe1a1444c94ed0ee645141969131220a56fc9458163016e19a435e87c9062106361ad818d0f8d1f26253950e8f8f0d6c0e08099040d153e04a854f070e1ad43e3454f871e153c570868523ae152c5c1454f86ee153a3e3c00505de2c7a2a7c38f0a9e1a148ec84951639153e1c786850487475ca76873703d6596a04ac0950486307c2a787b9870a0d0c10c83a305aa26647978f3d02a5153e553834313321b6cb0484a118b5090e3dc87430486153c54c47bf8dca55ba2a7c2cb071e0ddc8f391e3093e14e42a7424390fe1ee404a83430e86090c29c899d2ccd090e04a834304860e143a1884715021d8441d88f515a9153e1bb83af1e8219cc3ea88950a9d090e0c494bb1b8a037c066856b04f6090caa182048a9f17ec89b87370dba153a3dcc87f071e1a148ec8263892a2ab204ac7b90b3e098c5938a65107e02543df883b108a45143ee928b28361af40ac95f08f7f16943dbc53f1655098e43f8a6704c620ec42291450fba4a2c41386bd02b21eda131c83f04c51ee63dc8005087a0ddc3df89db07261f1c23b8541107638243d691d7228a1b7c36e865b0ba24a2a3e3c74318ad1efe002843d0b3e20fc04a84770a8220ec8a295bf25161af42fd815907261eb48eb89ab0dbe1b743df47b9871e1ee43e38aa90e86150444347c78b3e20fc41980948f73167c71a87db100611dca7e80948f6f0b2c53147b18b1e18aa3d1c4a701ba19ec48c80928c2f570c43586b502f60d4c9e18616872b129c06d814c847b0e5411e476b894e52da399c1b92b191a0e3348f508c93158419e820a8c2f00cc08395108c1f0e8c45a45f586a64c8a2e7d01d201a078c7b745c79f92446c2088fbe8643016c1f4404180820c822d7c01703350d6ea7c93850fe90ade13d856d0ad60914121835b02121fd415b81608b47041ca7f459585b605fca3a4521a8763a62285c4a70a1113ae25384ea8a13035c25844eb8746134c12084eb0299071e19e81c689d7072406b44b188d611b41f184370065122e905832a890b16bc1d6445f87464cd222cc289117d00ee06c87f50bea06f401d442b830e08ba0e3c1c70855110e0e0842b8ab608320cbc363032d0fd62b094d70316173c1044253812e00ca0bec17d031a00ca128c25104a61f2a1e8c50b09150f262c6896686631f1c19842fb85f6505458a42fb962a2c1417d8b0b161e0f441e4873b05120e8426483f508560cb45308adf241a1e143c7889511262c24a52928b05e61b6c35e8b110aba1c6a215c42f06ee0e4c39d83ad29da1f543eb867f0d021a0c44a8863228a0b14a5295bf251603cc35786690cda1a9c246848508561ec456f442b914e29ac2a683f128790fd60c08af087930f4411b839305120e841bb92c92b320a0444495bf0cd20f24530921d15bd0f2668d8389079248ac8b843d1a84e2bc4254873b06ee0fcc1d083d122a60cb444495bf0cd21a9c33f81f3234e069c4ad43d1a2a61faa17dcb1507a22d0459682fb0c4629b217dcb2d09521ceca3f855716921a145a783f1217a428431e82fa87e7196433c86aa87db0df430743d187a22c1c2e38a6087af04644ac43d1962a1cec25490a9091e2c321e7c355051e39ea149c29307f10d761948232869f56442af4305a9da22cc44c42fd85fa4e5217dd1b5062a582a149c4e705250b3e7dc851510810b1e29d937885432b945a1817716690a4e31e927d058505e653180bd15c105560aa8178850b5924a9081d684fb09f45ce8171176509f60b6816f197d00161508285000a005414982c7059e150423b883b108a45143ee86050db60e4c002837725160ac435e832d070e085c1d182d51bae0564a499525061a073c14c82fb04fa0a3c5578e3518b90b3e00180bf19050b1e1498005002a0b1c2948bc4858f0e4c6048377066e359c67285470b4a0f3c41c95c719490a4e1c980050526150423b860523ae20ec42286dd0dbe45143ee882314064a2cadf85fb0f7d0a4e00a8005072633041bb832f05260ac2150c285000a389461d4285850a001400a8b7505420ddc23b883b0ee636349e885410c0a1b7436f91450726475c16392930726475c704872b0cb627143a842c794063824395865b0ea10a863108cc1105a339436a8307181205646414285854211dc41d9145050a0014163837f174a4be435e815918e50b1e150847710761dcc00283b50a422e92150c285000a00546698015000a2ed41508d8d06fe3302150c77310761694149c54b19bd0a16142800508ee0a4c41c883b22821dcc15085290c2e2fe2150ce1f07ad0a4e2948b62850b00540028bb519a600540028c090e7a0a14a1a8cc0850b363446a878484471e14111878884fb0e1ca92860d060a0ca43fa82330ad61ffa12dc4d30b46041412d842b010e0d4c0698329053251d2111c81704260b1a0cec6c72b7106061d18389043211620acc38504320e8c19b82d5292654941868f3d1e5e0bec0a981588107020c2414133885e4d4207bc42f0f99))) (q (ReplayFast.packedGroup 6 0x89632b808e819f004404a8225019e0f045e440cf819e08946264305800a2d3a112c0cf0022025411282ef0609089618283c1002a089419987f316be11965fd8213092210bc2af8767113245143e684c725f10c16013801506860c145b1855f17aa4a4444c4305802a0ccc45442258c262f420ddc37d08c9033e0088027019d06c60138010819f02545e480950022033c36a8553106a057c0dd858f28ca06c20ddc3850e8619eca2880dd00d6129c7a8875b02a106c62af8b590c5622620c6c8570a8a152c57f40f797ae15145e940cf812a004407b80cf0362129c0c6855f16b212945eb41b18c26581496340cf930a033a0cbc4a70319033e7748593070e03dc3099605104e1f543ed88951006065c9c283430ab6062411a80cf01c206ec105807b2aaa4e6a0cbc5a51bf6588207bcbfb01ee065c27d8b5e832f0ccc57c89950bc903de43f8a8a81eb00145a24011802200b42398095005a2f744ed801103b20e440d88225032e2e2c1ba80f5191e003c8a08895225e08ec07b81550ee620ec47340f7842a5a0c25780f7107503d601682250f4603d2112c095005a2f742938ab4836302540168bdd072203d44ed801103b21d0c0cb8b8b06ea1e8c647800f228244bc11d81b1044a05520d8c095005a2f7407a8743032e2e2c3d18c8f042a32342a2864d093620ecb3a8773085e344c26587cc832f03d404a802d17ba004406c8071028e0544079847881eb315c016c01128c200441a1809509060e1407a8393036200b40cb89ad04960b543ce8b9319520c143b088990f2634d4283912e832f00b41c282d50f3a065a016c4d5135a00b418285390a8a15361258ca0805b0854125802d172913561a187430a725a0c16a83051076451494586bd1b1e2db20d8c0950022120c07a83850362210c5f241b1868606c44d68b5b0a9a15145f041b18c3e2a1a07ac38517be03d44218c9681eb03d44d68b8d094a52f41c283430ec21e4c41d883081eb0e6410a89dd070a0d0c55b87430a725a0c25787ad23ae539ca74883b269a0b5436e86df0cbe06c40d780f5102a1da45c681891d06363c64a83d58d7a0f5426a454d870a21642d2448380220b04241801118b2092c62f8391042a3184016c5390059120e04a8bcc86631534198402d895e57e401691d68667156c1994305870a0e442d286c3116620ea0aac06902aa45820cbc5271579004660f913b012a065c5948af509062b8c0088305002a2cb4598800f2282225489785070dd90c1657a852714ca0e441824483812a065c59480111ace04c2008caf5042a0e442d295f929ce20e441d8069112a4514adf928b0bf61bb48eb86af04de00420cbc095032e120c2fe830716d918662a58b8e8bfb00145c6882d192e163c2948c99192618ac0fa4483832e2f7c5ad88db0b4a20ec42287dd119e2f320cbcd670262001489a8bbd000a359c2d2883b228a0e1c0cb8ee905aa0cdc1bb95bf2516494433486bd061a57d4466861907d5065e64b8399066e151c2f294e91072065c241945118b1174624c8ab68907208455b4473a8c2322a1bfc62b107502561da837f012a30821bfc4730bfa0dfc04a85d10f4600eca308cb109062e622e8c5fd28c21742241c633196a157c342842f0922226444e95010ece1d64241463391e253e22fec3b506fe025459a80050ba20e5c34291d70a8232d489a8b990abe20b444c87b1196517461bf809518c9168697c8b7e8a9f4b34b45451187e24432239c09506fe11cc19d837f012a48fc239407f80fe53ca239c87f158109866c392f7016e09821bfc44b06fd0f3610984af0a720f34239851089ff14e4258c53f19950dfe04a84ff09620dfc2a78ae5017e2c6a2a7c005130a20fc5d485410abe227c40185a10a1312545d142298b264c64114823289ff02542a7837f0d0a157c44c889d113e1d644018509002a2d045a28491085e1684a80848389fe120a284c0950962153c1bf837d0abe22648a2872d113e200c2848495167d1426334859f0b421744253858f056e134c284454f8b3e00141bf83970d0a157c8eb88990a82152c2a785d1907e010a2a7c58f0c563332258c09510fe1a14258837f14d112c61cb91d70a960dfc565434b8b4a20ec8a291d704260df4704872b0c9e17420acc6d502b106162fd86b0812b02540c28c1e8077087c6b4874102f615bc01d4095830a0254a7e838f05de1a1466091d70a7e32e204ac185012a1e8c60842d7892a2cda0fac83b0a9616920c6c0dd0cf658ec049418583ea02540c2844b031a001457180bf162d06360c6800506960b5c2d2883b25262c5a1a5c6d502b22c5a0c6c18d00290616225809503ea06144c28b6c830b07d404a883f094e061416b85a510761dcc898834b02de0e4c182c305162d0d2e1c9830518bd06161ba81850b4a20ec3b99145044e02dc15b834b056e163c1d195bf0cd23d4428481cf04910d2e1ba85a510761dcc11380b7228a163c084834b09610b5e2a785410a8e32a20c2c1850f6e2cc20c2c5410a9632820afc2d7030a057c424454f965e14e4598446b87c24fea234c4952c71112e1d182d5066a4cd215bc1c905ad07d615b87b903e90a361ba84690ce6112c8f241f5856e02542a780bf03ea00141778ae883eb0e3c06e8377070a514436b8363051a11ac33f868b0e6e475ca76863b0c66226429b832d228a) (q (ReplayFast.packedGroup 6 0x21fc74c8c59037e2062147cc650d921abcb04426f838a29dc13781c504c509be0e2826f28c22aaa137c01f155208be1bc82118b4e20ec42287dd015105fe2f4817f0411063e0c783e3018107160708561038322dc19e81c4836f14fc19940e1836e070407082bc836f03840db8ab0838306f415b40e1836e038411782110382126429c8975012908be0db85ad0006090c14741bda2aa06fc19e81bd0ad6061cae8822e83830704248849515a507ee19e95c0838314e44ba826e81c306dc15b801f0b261eec0fd94f929ea56b41a8823301c201d404094f506a207046a981d908864e6c43c86ff2bea505c87590c91f5611c487041fb856e06dc00185390f7602543268974837b45540df87b2836f0adc0db915509a60e8c19e856b266a0d4c16d835c836f07ec3bc810d0ad615dc0de81b7065225ec2158032857b21fc62f42b798322dac179828f803e3042137c01f153107161d181c484871f8cb41423187862e4a113c8b701290846a7e8002838b06fc106933501320b6c3fb41bb85b61fd2037c53900dd05d629c897482ab152c29f8b44825309a433340cf8196131c08580d7295200ca00fc12905c2007c0678095005a00bc0aa82c117ad05564ca968282530b8400f8027005903de444889122821e3411c80a7a282085411d825102a9007e01782c1003e00bc018c189070e085c16a83a10c761f9200fc031005e007c5eb8b5929722f441c984a50e6e529431380f716b2129439b837d0b4a382441d865b0ee645148b082270252132c35f9501088a0d2a00fc02f003e2e1c1a1877b038a169200fc2e1005e076400f8007014e31f429f817d1909029e00f84a503760c04897961f034e0cb469a86db2721007e01794b918ea12940dd8d352a3e1b6c0d3801e800f0e441be82150b4a57e4a73883b0ee645143279161044e0554395872d02ea029c2fd84cb000e1f3442f8431085e19ba0fbd263289213ec69a41cd9a6a547c2f686db11a107162a28b8282fb1bac0e2416196ca15145b04129a5f22d6208dc499046103962878fc4808b08740724031805e0b540df8031066a4f0c8aa94fb0aea043c0be8209040a05842f4804f023500be01782e109921352017c045042200bc29f80051639024600a8b22808b011401781290daa024417084d503ee14dc13783a105aa0cdc22391991072169c246824307c20734372956c84df17f458041f785c21354094802f0a6e3a3425b85cb039b07cc16a8337088e07dc047817984d24eaa094c02f008a04a43b082bc82530b8426a81cd005e14dc17084d51d1a0cdc22381290dd60c3c047871b0e3a0d5432c869308f1057e10a85a5107245041cc91d70f5a546c137951e808b0b8426a802f0a82151c2a580451ace0734670404582f200bc2a585470a8214dc17084d5051e0c1c5d786d502be2ec42c78e8d0e960cdc2238a7f008a023c285428f8122152c5e14179805e05e41478d672cc90a3e0bc802f0a82152c0488bf705c21354b32858f07420b5419b91990f0a22245d188b1199900be14785a51072450417084d507321eb4a8f81a7005d0a3e0488bba81970a3c0838437019602d2135c2d50f8200dc186417985c2192c26a4129888e1b4c366826d04d2023c0f993aa81230b8426a80910432097a048c3370252024400282e109aa1b542cf826b021a58dc3a98e39095605e2135c2e109aa0d343bc82d505c21354a828129056e111c048834d1ace001436a83a5043209ac019828f0b460afc343831f00961a4c34b91cb0a6e0ffc2d28001029620ec3e080b70ee60dc41138ae084d709ac3db82bf058a0c7c16c434d825202440028d670dad0b6616c81f281230cdc04842438b1e59fcb4083cb08cd024617084d5012204a20ccc3930485024636a83a505aa111c15b819904ca45242ba85e9074a0a64147843729fe0afc343831f0bfe024404781f70d2e11aa0ccc58f07c606641a684f9079712e404742cf9f720b3c28a83db07bd0d361f1819928f654620bcc00502f100be36d802e86271bec4ea412982520b8426a80050432097c582412985c2135409482d3821a13aa152c40f222504a615281290b3e0f2c1a642a582520b8426a81570c960c4c0518f9d2cbe19342d4883b0ee659ec358412985c2135415282e109aa055c16a83370252196437b86930d321a7c381802f0f7207249d582d303ee51ec2ff87c78ada5202094c2e109aa20fc0ab81288e8315043b0412985c21354325859f07961d040518a950f8e04a49248e6a8e83167c2b287408f8f167c1e585a510761dcc17084d50c961594149864d0d621d0443042a585aa0e9410c8387054a18ee909826c887f04341d2940503a2072c21f80d70c751ee61b183550c111ede1b183552a490c469bd83108c1318244ec466183ba19823d8cae7129a2cfa3b0c5390a7e2d2a3adc3a504320a246e08385107a23fa0bcc0ed163e05e47f04753893220da3a0c48d0d3e16a414980a3215620ec84b8f93082a1dcc35846ed89322b2a36bc7e914c11ac65868c39188a4f445b9464d8b3e12649808a9c8c770a3c97f4313874a0c4c77482652a2210fa319ccff1f051356008802709aa187e04a8af08bfb14fc57d44fba7f2055226ac0cf10660042263c14f029a025c06b44838aa63ffa23cd3ab00c911ce04c82528013002410640cfa276033a199c4950ecd) (ReplayFast.packedGroup 6 0x51ac26589b685db126c1de83d30fcd0bae33d809304ea03749c441c797ca01bc0e38be681eb005407a42b187425342156c36305f902ae32c80aa8557005418242758f461daa137c8b7068d08ae39e88e284531d4c17d4211870608a2105c8b7089506560088c908267076401740ef85c21352016c2e1005900160ec800481571a4c3a64029843600a2009d46100250026004820e802702ac077801301c2007c6398bd118ca08540998aab093e169c41c883b228a0deca4f872b18ea1af42b0925f095a526a099c0ab01de31cc00f8c65002604cc1088c750456527a099c0ab003e31940098c770486065463a40ab826609bc07782ad148209bc09982b10156000c009883b228a0c3423d8efa815709bc09980ef055a02ac46c85a68157007c1bb826f026603bc15682b1072208540098839107621148a091450fba44bc11d951d075e069c196830d03161584105928b2b7e1af417282ed05d619ac27b87d104ea4c8405582ab0e8a409481388530a7e1712186d49f18310ac600f852715510ab62938aae8267180c009826f055a04cc1588c7f093623ac0ca8c848563004c13782ad026606541bb8391061a126c29f82b1065a0ddc2d3883904860124ae38c5e861b090c63e4133803e31b4633801f042a14fc0ca813318d50ab600f80ef002631a46418243032a3202131c49b07a6151497682538ffa20542b342118316365495a80571049065619e83f48227022432440ef832a03bc5558113032a03845e8839901de46c455541f79112224440182d90b4d06560fb8dfb032907de41c9141032a03848d78bba832b03bc0708a85032a098c2d341958722007c0ca8839108a1f7428d83af065a0184ae38aa682c30e4c158411d8c06000a083c49511d503be009884b020e038435a835510d605ecae180db003e129c07780f3036604745e08161004e325a0b0d49f11124504156823a823b06c45f5410780261ad41aa886b02f6570c06d884b0b260384083839102c203cc0d99601091a054404b948b0239058697f8033012e051a083c0130d6a0d441a9884b01c2007c5e78bd7293e22444018d172d062f62077d2ff04a60522009c0e1061a03bc5e8801301e60e640d5960081df03bc18683cb042207da077c30d079607dc0b0837f00260f2c0fb81610b1e129c0798107021603bc1cc951b29d21e4c29b87731b0e02dc98683e3006612ec1f641f7861a07da1edc0112ab2325a1e5c0e1061a2d7c00980f307321424b0043ab8756169a186cb6b002609bc079839104761e4c8a087d52c061df400f849518cd0ace24a8491180109be0708bba834b06e42ca41a391321e4c41d81a50b49004e070801303462f443a58aaa84231d2c0708bd1003e2b041ef9559159e163c2b08211092a1bb2108c3990619068e070801303462eec293801f1552098c10841a381c2004c53b874b16b1004e00980e103460f2c5e841a384de004c15981ab0b4e068c41c43cb804e31621bfc58f004e324c24a83090b4e0dfc64c437197ee0d761cb88d68567004c0b0826f05660e642c7856118e21254186c5a72c02476441d847f07da12b4a8043098a7e057a159c01316e109be00981f781c22f42024d6030d5a0accb22401383ee09bc070801f11020dc407083cb00260f041ae4013861a004c070801f061201221e5cbd505de2f321b8cb59057a2e0c24d96030d5a59141598b7c861b009c64e42bd804e2e420fbc26f02c2131415e8b6b03ee0c344478a40861b004c63d41f786ea0e4410a81d9003e31a463389b109360c3421781f7001e03dcb0196450a7e20348a085a10e5a04043598731225d0c2665c853f0c06330215ec0e1003e0af45e78bd5056f1f4c5204049803e0124afc426f856e09bc184802706bb0d742a6801300210d7662d8011111e23d2184c161094e15845c1839307b614fc27e83712cda0c22137c0e1057a09bc3018bd884df09bc1c98bd306ea14fc47a88af05610ade1ae83cb094e0adc1efc7731076169c16c878487970584253856107960f7c3018b7887bf14fc5b943cb87960f6e3018b88879713f41498b8306e31254288435d894e038415e82b70ee620ec2d3835d092a180c602435d91ea2f0a1a6c53f0c062d9a1a5c33d0386082a18fc375063d004e4478012863f148c283852086032fb429f8bf282c30584180831f0962180c66b431f860205842a2831f003e21d218fc3010a8a05845d1430182c231d40b085a510761dcc00f83010b4a20ec8a2801f293e2e62160d141112a069646f951e82c305845b582c118320e440d29558861f1e5c8f442c1803e0b04635430d87221fec36142c183b2007c003854518cd06963c28773228220ec0d285a682c30b0418680e102c20bcc5eb416181c20582186c0e1003e2fc42a28bec85830b04070826e8603556463242d9a282225428f42c1857a1694457894c857b03845ac42b79ade4412147c01f16fd09be00f8bce83f70cf4af383a10e6600ca0e2c5610316164492f84f30da22b5a070c0e1038a062c2b081fa838b09bc1478499038a1244557428fa8c22dac13781c5003e0a3c1088989182d08461bc821115550a3e63487a5155109be137849928c22dac13785a7108a1f7441d91451072084c070858f087a131400f856111024bdc39583ed0bf61af425685750976063c406865d0cde2194439828f2ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x9340c48519159a232c1ea87e4849b1464417423180222ca44bf8c96845f00441218b92845b03fc6fd41b183622a42078c32f06e60e44a8e852301e2219c3ed81a70cd214dc40194eb0c2a169a115d1a50025089e534897f159d080689a8012838f090c5674015802a184c00941c580262c6a0ddd18f00d9012e338824d273e012a0dbc5912bc906c607e8be4829f0fe4a2285e10db105261cf93f4810346dca0580810481049629c891481bb1b1c9cb4083838a535a037c06f01060374092806f01060374099852917d6391c5e741258a82169441c91410266595c5df40dd80da020c04a806f0a82169441d8773021a129c6e5808300da025404882eb051d020e03785410f22169442287dd01ba020c036918f05c214a441187a317a1020e411808281bb0dec03785410b4a20ec8a2872d0cd201b425380dd0e7a42c46da80a481bb01bc2a085a5108a1f7449b882316e1029e1978160810701b48c7809104b6325c1998cca80df0ed4003806f005e01b404182eb1631020e003806f0362187a037c06f000e020c1848b0c8107001c5798007005e1e8c036406f80da129c0378082812304341ca408380da0b4c041800716362b840d58b168107001c017806d094e037433d80e3029a3d443a487f503920912037c06d0d6a0d541a8886b02c644d406d800700de020c97f82410292013414c4083824a2c82036c08300da001c00a8005029e029c59881b705ea02420dbcb232ad22bb2053c00700da029c0a7c0831c4a001c002806d029e0c245a4414f810601b400280070736391ca27833b06a646640078ae0814f0f041554083800e00140538b1b000e0014053806d1682020c8a9867d001e2b92053c083000e00bc0368015000a029c59c8b4f06e603d441c85a50a7e2d22053c007000a020c0538091000e0054002814f0cfa2bb20a7c87100d903d616095c7065a0582053c06d09220e6410a814e8107001c002806d01ea001c002806d010601b41cc8027000e01b4002801516620854053814f8b4e1ea42178839101a4504286912e81eb009c5944083804e2cb2036c3b5000e020c00280f515ea01b433e8af281eb001c002808315fa0bbc57c408380da09bc036825b029d01b6003800500da2be4003800515ba2bf4003802f056e2bda036c007005e00140db806d166a2ce458c88ff0cfe1244b22406d80da001c0028b0480db001c00288ff0cfe01b45a0890501ea2b942488a41085e003c41d950110c61dcc8a284b3010501b6002893300da59120dbc007000a187c00380050152169c03680a714822d040d5c393069d02a641c88950abe21143ee883b06f62ca40548ae2829f001c002861f002a053c59886ef16a1053e00380050c3e053c0038005163e001c00281b7092206aa0dbc0070e8106ae4ba8b20829f001c0778015043e03646b483890ad6001c260859f0746091492081c900b2013402d865302a21a4434e869b0e821594a0591291012449c7f993cd219d0426084931700ee053a053c491165901b62488ae8800f518400980a705d6001a016c289036d001e05380130512001c016806d035606de2d3883b2aae0d4470640a7836e06ec05341b78026029c25381c6814f001c016806d0356169c41c883b22821dcc05391e907b5029e03680070356169c41d91450ee6004c2b0837d25f21cb46898d870d7a19a40b180b70401001e0db802d0c06001cb1f85a4800f0764036883b0ee644c441c9141225e45141c8837501fe4be400384d1014d001e1c880ff000d06ee0cb8012836f00b40dd848d036e004c0e3c58f01ba19ec3d191cd0afa1d920dbc02d036e06ee2b0806d0b4e20e441d884522821dcc3ee912f22621d1c8fe41b789221402083c3750426041c04981918f0a2224ab09130820f0b8c1728ed6805b004c01688b705d6041c5fc8491085e01b41098bf703222fec47582ed04c63f6c5f54191802600b417588b7020e2fe403687f317d6290441d8773228a56acb3592f92382058c35e80c0820f00b40368013116e0acc2d3883b0ee6451489881072aae4be41c287d317de2fc4265876c820f01b43b9913102c6451400985612b564be48e08e14805b004c0838385005a51441b1879d032d00b61708227005a01b43f9819108ca2fe20c8c2ef1789041e00987a3020d051e1ae8bec820f041c30181ab028e0704a7d85370ac203cc0c88975044d051e5fb8bdf036e2ff2083c06d0c0606ec1598147020d06ee036833d038253ec0df85370b4a20ec3b9913102c6081404c81bb08bd051e159822e820f0044180876681ff0de441d8e19108901c623f810101fe2034316850d0d6612d2036c01300da01c406c8151028e1234079875d020d064664b83c319a1041e009806d00e203640a8848d234a26b401d810718061ae45f641078322004c03691a5135a00ec1158beb020e2fea0c8c01300da00ec4d680d9071208b48d286b500e20544246814701e6580c22c816303222f841778c00832306445f783c3002106460e388eb0786301a049c39709b101b617e801300c6024c03682bd07822db2036cb5b16c62d841a6806c81272dcc17e8013044e018c5ba810729f6070407985610461018e33d809304ea065c06e84a7270e473403181910ac2593a17ecb7300260bac5ba849b05fa24042d342fd916e2d5a131c49b0a8a0ef41e982631076) (ReplayFast.packedGroup 6 0x200ca5286db10ce4a2c23b85370d7a000cae484b703a2021c424408580d2029c017837300220cbc00280ef01b601bc2538393104653b43ea867f112a529436d88671b4e14dc2a58669239a3d443528c05256602148de40ef805e004441187db100637ec017801110461f6c40180a7075501a60078011000a00bc077809110461f6c4018dfb07260e9c0ec898300d103be053802f06e6004419781d9031a0582062c10f2a21029e017890b002100be7128011001e00141748c1280230044582800f07420044017811f05120ba40c082290b4e20e4acc80a71c8e2be2008c02f01de0804008800f00261614053c393001e0a241c4811f042e0e84aff91d90cfe45fc053952305020a0c00c8777018a2682008c00f002600442c282890712085c6f88beb03120cd49a480370f8100461708013001e1614144838901520e846f881a3031606dc0d2856100220cfa077c74b005d038606680ad85120e843a781f3014f0a241d0874f22fe0a0c37081f90539025619c8012805f003c04a8007005e01b40488af0805f0254003802f06ee08541c980a7161a12543d496452c06169c23f8101107220ec4069141228a1acca8f872d0e621caa017c0a7012a06ec003800f168a36a457c802f167e12542d38727107100be003802f166a2d0c0fb949e814f01bc04aca61042e003c0098585012a029c12f8a88814f08ac054800f042e004c04a825f158e14e40af4095845602a41218aa080c316440c581b70ac203341d081a50cca00469e2834a801f0ed4030800f0022025405380ad065e0e4c41187d70ee6363430c8866815b029c030800f002202545c68d8d0ee620ec2d384951925029e00880ad01de038412d806103b2003c09880a681df018400880950bba208a070c39300220254030832f001e219c2a58ab8815b02b40078c58814f01840ec800f002202541188373014d02b60568061801e01840548b3129fa0042054c013000e1d0a030c00f00c251847238b1680c30044037800f012a01840708a65015237ea070c061002201bc04a80e1072603bc116800f16d903be0078011012a29e407f88f5157103860708061002201bc0078095171a2adc6fd883b0ee659ac64981630a7e0fc40df95630ac20cf432483fd21e10386030801100de003c04a80e1045e1f84077406180de003c030822b14ca2ca424c95f70b990186037800f0022025417080611bf620ec8a2826681df17440ba8c9681c3003c008809500de29e40928abc801f21fc00740bb907621143b987dd1b1a208c4bf8ba6801f003c0028011012a02ec07080ef00de129c08480f10b1e26542af88990ee636342d2835d0a6e2ec40a484b70c02072c3fa80d70f360542078c9950bca16942a5855f11321dcc6c68bae81df26542d3855f11321dcc6c6812a81c3003c05d8011000a08448c78833154502ee0078011012a038405d89950b4a152c2af88990ee636345d140e18022038412d800f002202544ca85a50a96157c45087dd10462b2a070c00f03b2004404a89950b4a157c45087dd10465992034c1d90ca2089a007c3b510fe01a4008809501c203bc00780f1020e06ac57041078022025417087a281e306ac52e40ef8022025400381ab06ba29fa070c0e106ba2cfa070c00706ba2b2a049c1bf2611003e1bd839700da29b452e8a69001e0a341098107012618bc173872880d321fc03481bb01c201a400881bb073e0e5c6d082290c4901a6008809500d2001c036913504b6157c44c87df164101a603480e184020d74535406980220254034824301c208ac53482ef14d903860e382ef15b101a63a180e114c501264778d8c80230124003806901de004457a80f116b636343b9883b11b61692078c06901de01240038af5002206ec5ef8393065e236c43340ef80d2012400380ef028e03c408d826300d20d745b0426380d2012400380ef028e01240dd80f100d20dec1b8832f0691046e01e8d8c81771a1405d40f18092001c034835d15f501a60248027002209d408d8049004e0a3c1cc82750f0e00440348b9501e2242c5c640f180da129c2a9873d171e152c24a911e80d301240368027051e163c13a80110376036c13184a700d212dc008837b1926154c2a58e090b4a19a4078883884c701240dd8027073209d43c3801106f632641978262851f0e6413a8787002225fc0368ca907be36345c981bb01b6164c0348c9684eb001c077806d0f462c5a131cca10a960582078cf511aad01a637580f0809301a40248bbc849b297c5448d8d0ee620ec2d2854b151908d657c893717d506be0d1929316bd01a643f806883472fac1218bfa80d301241ae8a8c80931d2c0248069004e004453c8a6502370f7c6c640498e96004c3a180690092009c0088a790346558c2b0833d1c8e2adc18f908280d3009c034874b154d01a6024802700d21d0c3a5852914c902b689a800480d30e6408d8013071215842c8818b046a1d0c19e81a5067e0d2c03c8ab9125214fc44240498e9601240138011157a0bcc53c40498e960124100802700222af44bf8a6480930054001806100d251840244069802a000c00280ef14de090c53340618022090c55e404980c22b6456783770092126c56a406180260e2400a800307320854b4184af0a7220e441d934d29d2539cb3391d700c220548a280ad0cbe01a40d786df0dba)) (q (ReplayFast.packedGroup 6 0x3ffa00ac4af042a00543c98ee4805f1b3c668402d95962b34567802b8a7610bc25780dc803f51840028bff15a231e40028c9b226a1b3c66a40158d8e20548a287cd09b61104015401387a614ec803400f8ac201a2003c35104890016002800f0992007a002c3b50026003c0038da90026003c03682eb00de00146364011811e019432c86a4800f004c037801100da001c0028015005a20b4017830717e2163c31581f517d900be0088005005a20b41be821317d60f7c8b08caf02d605942a58071110900b6008801300da001400384a715ee2cd41ef8d87016e053407982d72c0500565f98b3b060e32d2009c3b5000a3044008837d042600143a1801500260e4c01682910a8211dc0cc86051c1220e441d865b0dbe1b7412891450ea24be2016c0050109004e3a18011002a00bc33d800f06fa004c0028b35052211dc659883b0ee64514aab95ab22c24be414a81630d7a552a00ac0051531004e00780130672004405481d9000a0054016808589320e4c1be82132c8a58242d386270dba20e441d884504a245143ee92f925ee3a642fd865b066100b6009800f015200b41d2837d000a37ec41c883b103a1dcc8a295ab2aae458497c835302c61af419e81bf2a8a0c9406086db079a32ca016c005005a149c5df402d802600140078beb005a1284657402f8f4a001461840158152001400a883911ea2b0a00ac00500222b041c9837d0152003c0098289112a529439b86db0cfe0e8419e80f505620b14af380a7151100460088b6f000b0044007802f0a6e0014003806d002a129c042858f010e152c6c6816d0c421e143c78ed72282225444986bd25ee19a404884b7039a13d4278862900b610fc0cd8bf700461cf435586a7237a1a1c1518530812301bc1da8ccc810f01b429b858f001e001c04384b707da22643c9883b0b4e073424a8da915f5021e0378379000e2d3424a85a710762114ab187dd076a146c0aa4085800a003c00a82f3000e00bc04380911b1a0f7c0424091800a01b400a82f3000e065c590408780de001cb308b50810b36a40c64015805e004400a854b16e501261bd839304a90056017800506f601b400385370022003c0378aed002a1caca4f86bd15d6163c25b8ae7282659fc314849500b6169c21f883915ba450444a85ed11a634d200ac8891122200c2d382d9010900160178087000a00540488095000601242c7862b11d1012604a874305e6012459040958a8214fc58e853f0a8237ec1bc800f10762114ab195570fba146c1c08b3e812300540178087000a0bcc29b8011001e024400180950a9636340b686210ee61e3c76b883b11261af42d392f7091a19a44c18acb0b1e12dc39e86290d4e0f7c34386e704990256537858f0c5611a4535409189fa29c200ac005010e00bc29b801106f600540488003000202e42a3854b175e163c25b8dfb0e9620ec04a8b608173000429b801115ce15142508aeb0b4e1d2c2c784b710762b7404ad1450432166c39591c50d7a10d431486e6812300442a0835a802b00bc043801111ca2972002c087005e001400a80030a7e024404a898916910256043802f002a29c2048c00500222b9a043c01301220d140434091805e024405c80bb001e004c144867b012a0e4c499959101fe1cd433f85a70db619d424686a701c64d5c32b86590e061c14ab8806506a20a7c16f824e812b004c007802f015214fc1448537018a163c3a5809517ed031627f80a8817702a429f85390026003c19c801315960e4c499959101fe19fca5285a70cea1b6c246867b26ae1a9c32b86590e0601949a28ad48173004c0078339012202e43f0802f012202e44c480a90a7e332205cc013001e0ce40178091015214fc56982b7159502561d28dfb10761dcc8a283ed04c212ec25c83e307c2099417b4091805e02a429f801116e501a619e8090805f00bc03485a5076a003c1098379107220ec3b995592cd605cc0b380711b1a001c04a806f1b521f4c5a240958fa62be2038c89522820e64a8d951f297a34d4128807080d30ed40344085800e00440078add00de36a45764069805e001c008800f010a01a46d480b880d301a40428553005e01b4253844f2145021604a802f000e00440428ba880d300bc003808500d2169205cc08516bd0256037802f876a00ba043d175001d00be00783a1005e021c2d287d30b4a20ec3b98d8d00220714ab187430c26057c11a87b101020fc485090970e2641fa043c02f010a00445b8402f805e021c0078013051200441d0833d012a0e4c2d2860523ae20e436d867f2b8e0ac4af382c516ae029e08783c6812b00bc2b0833d001e00442d288392b8e2d7c048c1bf017205fa043c5a510760cf42b09563210501a600880bb15c900be008800f0b4a20ec42287730fba01a41bc8d8d050e59acaac80b7005e3824ab186691d322c848c482a0805f1694034802f0fa6004c00885a510761dcc0348287016e021c27e8379001e0e8470495630cd2057c0d7833d037e45c4ad583532a8a1d8c192924b2d0e22ac6ac886880d3004403480850caa0ed45d3406980d202a2043c7430152169441d87731b1a5564590408586e600440b0832f15bd01a6008824316ed00be04a800e80230044002800f05d200bc0998c10805f0044002800f005e0cbc0348085012203141c988230faa1f5c3ed8895228a) (q (ReplayFast.packedGroup 6 0x6ba0f4cf731eee10647bd41db80e218bc04a41cd8b9e07340ed81e9209107367c981df1efd072e40f81cb0836100c7e141cb9f76103c87d41c78e0e50a20e2c56f2639070ea7a82b507ee59320ded5910e6a189c1be82131e8a0ebc33986c50fae196c1f7877307da217c6c384ad0cde11143e641878d9616642c68953030e1fd42fb41bb87223ac411d41718a7a05c20d6c1ad253d05c6197817103e106de1ec8f7f03ce40320d9c1b30c6607b40f58f6c83673e0482b81e9201d06be6d88d0503b637820d5c367006e0c2a0a3c147005e0bcc0a741a582ea040c0c541a38c16184435540ab84d202aa0ccc1ad05e100160029596832f001417d418d800a39420c5c005160506260028b2482ff00146314175800a2cca0b9c00513dd05ae0028c0a82d300145a94167800a33620b2c005191105860028cda82bf00144bb4155800a2da20a7c00517e905260028bfe828f00145494133800a2d1a098c00519a904ae0028cce824b0014637411d800a330a08dc005167904260028cc4820f00146634101800a32da07fc00515dd03e60028c8681ef001458a40f5800a2eaa078c005174103be0028c4e81d7001455240e3800a329a06ec005172d033e0028cac818b001464d40c18cd219e404680ac817703a4a0c40b983e609a416240a98e461c9403240a796d602f460b40a186a24da204fc11f006102660318070811f19fc8ce4067800a314a031d49700ce018c047809505e6001467387a3190d019ea4b8063087a019c26994fb067a06fc45b81c108be041416d803309ce026410291df00c219dc37e93750125019e00283932bae02840538067000a303404f8c0a814f00145dc809f176d028600295d706ee28445d08cc717ea331421784af29aa1f343c2888911321e4c4038d131b0e4abca528e110b6605a408083dc813f10bcae9408f800a330c3d18c6e80c715840e08005292e0e4c047809500c62f2c033d5910e6e1a1419e80670135018e0028cc300c631ba04ac00516f5019e1ba80670909023ea4b8561012a07041c9807f034a0cf42b081d9000a13140478c5506ea0c3c04d829300ce41fc291908307e21fc2033c0052ac61e4c60e806701e6384204dc0051855023e0028375087a131466380f7197a023c97b92f9091e0fc40ca86690d7a31bc1d082931176251414490950366028204ac0051281024639980ce811f0854217855f1132227444f87cd0eb21e6411e868502060f4200fc013000653e400f94f4810f02c40754085800a31e2041c45d27b101fe0028bca80e300146204061800a3122018c013023900566fa8064802700540188012802b01c4030873b103615d42b185c10946020c1d884fd067a005403f8c7d0bc642c203fcc150a765452038c0610ac6004c1c481fd07420cf40e1809f041901be37285fe80c30184036c005186d0186009806100d3001460e4061800a06f41d0828900c201a45e5406185120e240304069800a314cadb949e805b00145ed401587f218dc0a74013805a005400994cd183d004ea30802d0b1a1d7c0098069005a533400a806d08fa2f3a036d4cd18c9004e19e8069072e00b42b1858d299a00541c481fd226644d48d283b3038602dc0b191df041a1ed403c83270db6004c5f78bf117da0f4c29d849d0e6a094c44c401381f211f46598cb1002632ba034c02d299a0054554802d0ac6533400a8389226a46945628ac711822b0c1e9853b0e764422016c005002a00b40ca8abf005f001494d402d9c4a001400a806922aa00b42b586db22ba32dc1c7802e80d3001400a8069070e06243f286bd25360014568837701361caa034c00515922fd423e8cb6805f001456486850e7222743ac95b32b9a31ba015d307048a007e1a88e76802b00541c68005003e318c0178014803f00ac00a802f003e1e5401686db000a01a4643402da2aa15ac19e94fb037e0e8c016401f802a00ac01791550ad60cf4a7d81bf0746007c1658e7706a61d8c19282770db60ae2034d177293d00be8aa856b29f656b419e81bf226a20a419f807f00ea024c10686e90df21bf42558516803f00142af8899156645148d2801e8057001400a83b715a206fca7d9155067a15acad6802b18f100b6049832500fe0d4c91d8232805700141c49135234a20a41d98cd519b20cfc0b195b3095e1b1c03a8807041a2054a71401fa93e2b6a00ac01f0056158c39d881b0b8215d42518083076200545f28be1058e2f8a00ac015003e00ac39d881b0aea158c2e084a3010600b41d882cb0726046480290b121263d0426681b0805b206c2ba80830762158c5488a8d058e2a3a015c0050056007c8d28bda8057007c0028c0b0dde2fa200fc01f0ac200b4002802b002a2afc00283a71ca21142015c01f0ac20054015802d8e76206c2e085750946020a015c47d000a4694559401f803e00ac39d83d68057001400a801f074e00ac65586c71ca23d12015c0150a5a007e10a801f0ac6009c55e84af293e2224406873b085e17042518aba803f001456d86ef157d005600f9179003e1cec2b1881b0b8204642ba84a301060ec4015802d002a31643678c72802b128c1d8802b0b1a0e241d98163002900b655b8acb159a2b3c29d83d30206401a015c11915162fdc5fc8bfb1042004a00ac119042a00b44108015192e324c0158c94802b00bc00a8cc90a76) (ReplayFast.packedGroup 6 0x886292829683570d640d5416b87321212049c3c7012505561d086e08047008c2d7414782aa051c0b54215829e062c30e815483ab2374036410b83aa042c140822c840f152401242038dc620420f1c31b0a0a140c82a41e1a0a20c6c28390de83bf165c113408b811600920eec497004906de2448024836706cc0ee81b6839b081c0e641b3836623dc0ef81e31ee10026004815083bb07740f281e11ef107a601281e9111a21320bec17d049507de92592d5057d07b61f8802481830a2433c80c1021e080a0e5c3a5236608ec14983152775070e0388069012a188412f806c835b1b4c36680b8834703c407b419983da0092095c1a307d5023e1da808e821b19dc012408fa84e023c3ad8068811f509c0389427116e0434275819701e209bc12683a5025653b4047812482570e4c45b9427021a13ac0cb826f0c3a0252068c1cb004902ce167802480c300bc075404b87a6009201ec0b30b91009601283b5025600f42ae804b0d7a00f41da8025035a2b2c095806116e606641a085750b3221240688163230106660308b7300961af401283b5025600f42c481ad1596084c66486f5274610bc3c5878f0ad22004256949903ed012e025806116e60df401e83b5004a06b4565812b0682128c2cc80d10f261dcc8a28d870e5e02dc341404b876a00940308cc916e60df41da8025025600f40d6806116e61ceca14859917ee0e6414a403d876a0094095819917ee51340308b73076a00941be804b007a04ac0cc8bf70b32332c1098b3f27921e3c42d828e80970ed4012803d03322fdc0308b73199604ac109804b167e271c68f878f051d012e1da80250ac604aa01ec3b5004a31c40308b73076a00940cc8bf70432332c0d6812b007a0e94a7a8b3f02de0bcc2728caf0cd2260401283b50256018439d804a807b0ed40128c9300c22dcc1be819917ee332c0d682f3195e070c01e8b3e838700941da812b00c22dcca7c834303860bfc2214199876a00940cc8ccd00c22dcc1be8025076a04ac1cc81ad15960854a17858b243a332210ac3b5004a1cec0954199873201845b983b5004a332c10a8199167d08561da8025035a2b2c11b82150f26034210ac3b5004a31c40308025076a1dcc4558385066a0b546918b72835b0ed4012821517ee0e64095806116e612a4a4b873b035a2cfc66686eb0aae09dc2f381a705e2332a0d6c4fd00c22dcc01283b5025612a4a4b873b167e06b4b38819902c632bc1438cca842b00941da812b00c22dcc109944d0b32509c1d194fd167e452464984a9199a03cc342837d28fe1cec4e388c90a6e3324665842f02de0a3c25794d5101e1e3c40987590442135c224848682e314ac38f40d1804a55dc5fb406180c2009461c406192920094712812a8097370474680d0804b30540258c2f00c20e9c0128b7302e2085c000821503264594b0b845117850096111838506ee00040b88393074e0cdc3b487d7075e0094b0b4223985e012e025821502e200c45b983932b220b8411182911885088e146806080970dcc111804b16e60a8410a82a3054a188c5f042a586e6088c0258b73054223741518c03072623ec3eb9145071201841748289078a4a2c35e873b28550a8e1c988fb0faa4504abb8214854308540cb8afb05d21e9c595404b84460e4c03086210542065c57d84a30095088e030859907260b345b9861d04460a8630e82f31695088e1a08196842b2a740b8c17129ba0182025c0610e760e4c2c488c90aba15d41f688990f261f5ca5e8d350472587c33f86db065a1c6c35386bd00963b5c0ee819682e30184a3f8061054205c46238215032e271c57d421580c2157439d853709522f0c62289c713860ddc6218b732152088c9e44171842a05c4623421585422c320b8c0610aba0e4c622819902e208545b942a1a92e018201ec03d27910a5690e8aca85230dd431887730fae0e4c1d783ad065a1e141d38c2f0c3a065c030811f289a585cae38bc2851f33247518ccc842b0a3c08f821500050a3e1488a9c842b08541cc87bd0f260ddc3278799113e45141478c1518860a36251867b05190a1e2c4855d050e278a148d47318290a3e1c883770e6e34d4adf872b0c4e196c36e866d07de21b444586c8851b1ceca5786a6850f15b4a9d42778b2e16e2102c3f90bc2177c10241e983d209dc8168427206109de210841b206909d61008c80840b46dc0108023099d07360e6819682ef0f6433081b6822b01b404a811500cd03fe2bb85bc81e301c4197806c800b001407f811b02ee05a2002c005040a03c2134c6570dd21a24141864684cf098c1c887170faa23ea131c02f00d90986a39803084ab0fa43d583e684a7180c031424f86ee0212126c24d02020dd4078424d86e60de407a424387e607cc3bf423d81fa0312118c2990f5e00ca0fec02f0ba604020fbc42f08dd07d601781fc83e308c40cb41ed83da07d40f881f71f8108ee8d991b4846b067c26f94248463067c2f941d78d760b7c0eb422f85764bd2116c3a1091508ae8e996288453285c2ce805b228d089e97585bc84230e4c1cb80c48153195c32c80a8840b05bc0844201817a2daa06ec3a901b907f608080f505e6059a0d6cccd035a2e8a0fbc1f5081a3f320fac1ed03e2108c2058fc283e3109c21282a483db171c88d84290826443a0e5c1cb103e17ac6f541eb9aee)))) (q (q (ReplayFast.packedGroup 6 0xc4201dc565033206cc1704035874620aa016c3a329ea00d4003802c806b082c9fb801a805b0ed404c801a803f157c44c9145251656fc2fd87730426344c6c3803f09961f342188433085e19bc3b780c28037006c13180ea803700b400d801f000e059c04a94fd0006010c48a401f805a006c00f81690c42001c04a401f805a006c46e82f3032e025400f8188805b00b403080eb013e09341c980950426063c7a2941b243e1f543eb889504a24514a5287370d5e0612016c06101d6027c04a810102ce180c07b800280370184075801b005a03ac04f810f026500b6075809f005a053c133811a805b00b45e388dd031500b60758267032e44d4016401b812a006c0808167025a052200dc0eb04c6093404a80eb0c42051c1798169031e03ec0dd40078036001c89a80688057054c195401f81d637bc09982e90c4605d200ec1e303c1006e4e380078036007413085990b1a007c0bd916d0766034c063827b000d007600d803b00d1006e00e802b00360182015c193003b065c00e802b0116047c03a8def01823e22015cdef00e237bc1d1819701e20074060804d016e01a406f80cd0532090407980ef092604e200ec04d017e0074026819701d616642c68075006a037c02b8053005601dc39d85bd07f61c540864077a0de3e240f39012806b03ac057804c803b013400e80eb015e007402680df1529007602680d900d2007403b8246803b013406c80350112034c03480c7003a01dc983401d8b1a0ecc2f8823f003900d60268035017f036403480d3015d00d607582cd01d601d42c6804d1bde494ca9096492bea3e1c3d083a5030e0994ade80351f1a0a9c11d810d1f1e08dc7c8869b025e3e5a026c04d017e44cc54a80bf009a01d40cb8def0182022c7c440bf9bde013407580c10956077483a404d809a006e00d8068809b16642c6940d22da17dc1a881050be20134a47407782822802015c58d0b3200aa03ac07500ee09fc9a1916c80eb1664983824500ea0d449a9403b8062006e1c495ef043e35a406c803b0ad602fc26095af074653f4307801b009a016c32981510d36159404080b284970a44147824b1f1241e4990907084bb58c4639419183220ad41489088841b083487f8fb7052243da106c20d056a09dc886420d9f7e092c7e3416f82de43720edc5b5148d008619084ed0baa076c01091b484133e341518f9483fb0a9484741ef855e0e2c2e141db8bae0f8421d4115822a3e420eacf93051e3e3a0e9cf9503fa3e4a0d0d093215208dc850418d831a068484782372131068615182872111067603f8027804e026a0b8c56b0ada05c2016c0eb005a099c0c4418da12a422c13790a4830b189c34092f9030a4bda0c0c289074245940d0416f9f4e09dc86c41578522092c7d1410f80e2099c03f401583f2005207bc2971229039660980e5160a083403440e580d20ddc060811f177657d4087809f16d614cc36d833d2b8e222446240c182ae03dc0c0818d023e03940f782890c362dc40b78d1f0f121f0c40b80c103b60e14616819d0006074c0ea41db85120e8c10c81db06dd03061be828907460b441a982d505ba30b436380c104b907be60980e582ae03dc0c0818d00aa08240728b6b0326237460840e58726047c0b793d10f0a1e2444a87830e76237460882d5107e111c19b80032a0a14f4051808b23361cd407281ee8413063410c825f01ee063430d81570302131402a819f0c36131403e88ac83ab155c0e592b682af03dc0c0818d00aa065c582861b02ae2b7c1798b0881ef015407b811f00c206040ea807083b70e8c1ac8723041106060c68055023e09a4034806101ee03c4036818105ae076a134c18d00aa166413482e30b02047c001855d01460a4c150808b05c90b8e02a859904d2063410c8c3d1832186c12f8b770c4230ca134c19706822c42104c0c11a35063602a818d0412083608f873b01164a1a104d5f7161507f61568f8c83eb1ddc1a8919c83233e3c1258f8c831f518407ac18d01ea0cf408f8061013e093402a807f00da02540b595c7032103d608f809f01ea01540a4833d021e07d4ae38785111207f468992f90262058c35e818f1e0104b6ad495588027004c00140b181620b8a08ad0a50566422a088cffb052a4002087c563023e018404f85370ab61584001810f00ce1b1c036410f823e018408a4055a89a0152049cf93025a3f8a01ec589096e519c01e858680ab51840c6944d067a047c030809f00aa06fc007820d297e082202ad4fb021e04440df85ad074a0cf4034808112b6024c13486fd0df207e4351805526aa491a172c1ed1f810b8e22b843a85c3129c0cb42df802e0faa16dc55d29110b5e04a816d01ed0b4e04580f6859f1634009945d00050b1e0ec80a301163d5a160c63d2c310afe050919c857b16f434b85ba85730ae484c90ab0496423a15cc2b9051e0ab484442b9a12e09bc84642b780a20f9c2c4959e81ff15bc07f4025885a009215ac41f00490ace2108024855b107401242ab891e0092152c41b00490a8e20c80248543150c01242978a76009214ac41500490a462098024851f1044012428d881e0092143c40d004909de204802484df101c012424b880a009211bc403004908c62148024845b109c01241f7a36607da113c3a3046107f690681fc830f0a241e7417b82f6061a111c3530559) (q (ReplayFast.packedGroup 6 0x114caf64023807600b4075800b000e0024149833d0c2e032c17583a10332025c239800103720aa415d81ef01cd002601680eb0036065c01d829300e200240b281ed00460aac0774023805a03ac00590948013132433e8062800f00b4075800b000a0e8435386a50b461bdc38787110cb2195c003873308e6008c00480b8804700b4075800500161a9401386a70dee1c4415882810742001c39980350b4611cc0fd803b2cda1c3c3df806f045615b4106802f00460ca42154023805a03ac003802300c500d6005801101ae1f1c0374007805a03ac00580050d4a1a9c37b871105620a0401383a10036001c0cb8035002100ee01680eb00160014375810b007619fc00d8007007e180c0c5813303460e4ca5e837723ed00fe375801b000e05f419b93910bde062a01dc6a5237a195c32c802d01d6002c00286eb0d4e009c38784bd256602aa00dc01b00471324034401b876a07640788023005a03ac1da800707260ddc1d6801b0faa19f48a98214803700b4075800b0726093c1d687d52282001c00d80f31c2201fa013c02d01d6002c35387030d49001601180050cd2009cadf403585ba075c4ad4027800e2224ae3807e80470ed4038400580461c4419b833d065a0ed43348027005a03ac00582430cfa1efc0024023866e0cf4196802d01d60ed43348023004e19f4002c095000a1392013c24f10ba01c2011c02d01d60e84013868f0b461c1c389802306320c5c14082830cd2002c01a84f728ea00cc02891b5033100d601680eb02c6060c2728094804f008c01680eb00161aa49aa833d076a006c0384023876a00d4013867f067a00b4075800b000e01c4011807e806b00d43748689056100d61d08039006a009a01cc6e52b4900d633f83b50cd2001c0fc824f1ae601fa013c3a122fe01a2011cd7b0037001c03f801b004d007e003819c803700d400f802307420e4c1bb83ad0faa56641bb802d01d605ac1aa813f0502241c00d80db10fa07fc0a5401b86ee05ac19b813f0506065c09288dd0092006c07c4023805a03ac48383a1042e0cb40d1838705aa111c01187c1008a06b430694570f6e182401986a50eaa1fb201ac00700fe025401680eb1b960ddc3c287730fae14d401680eb000e00d40a680b707261e148a082391c2247a444a81a51c3e03740f282d9297a033c19690a30cfe238473c40358f0a45048f4809b067a571c3c240118cb2195c11281f302f20042017c2ab026100b61da8071005e001c01680f5006a11440a74035805a027c04a8393000e03d401a815f1e8a487cac886730e6e1b1436087ce806b00b404f80950f2e46ba016c007021e00b4003818a805b0ed40998377023e01841cc87170faa068c1d640238e4a0dac1b68359066e09b4135401d953e012c550401b8f7e0e72005c00b095201a2007d375002e55c419b800e8017007400d800a803b002c00e80230286051423a95a103e9008e2548e47005a0d5c01184a7032e070c005402d894e002c144801d24fa0f14086869b22e255d489c80c902a9008e0058289003a49f4253838910f617e422c83c50d3611d4086400b8952002c0ce401d894e12a4077842f003a026c2468685072e50e4081801f800e01fa00ec4a9011e568c03f401b8952518403884590992094a007c2d506d21a6c31c80a901423b344ad8302801712a4003c3b500d2003c0038159003603ac047825b012a00740cb800b0cd2007c080816d09c9007e04a82110c3a00e40ca400b801e001c00d80eb003a065c12d8095011e08440ac85810016123400f8621032a041c08e868503da10bca208736803f058408080c5026207b46c68685085e28f43c2400b801e001c00d80eb003a065c12d809502b21604005801701aa0a7c02e8059009e07a40b6806c8017006c075808f000e056400f81cf03920a6403580730fea02d414f814b0872002c352868b0baa09ca00fc01b01d60e8c00f8105019209242bb828a803f006c07583a3000e007412d808f02b2003c2c0801f004617d4193832b06c6088c0ad8705053a1aacaa2871309ed008e92580230d4a455c31f868b0bae01e41f480d0804759a49ba931f0492008c2ba856b2a8213e200fc01b01d6023c189801f09a64d1a00fc4d3044d00760ac87a28037003c08f80070b02000c1d1808103da028c1698f8e801f001c2c083a3037e15840e080eb0006063c007801b051207dc00e86db00e203ac0c791368037001c2b081c10b02004c04a80eb037e007c05e8013012a018400180eb003600b431180e2805b0254108818f0ac2163c311819502e63d14ac887370d8206f200dc0eb031e031411e868503ba06dc403880b0ee61dd4689801b0275007e003856103821604009809501d6000c6c3878510c6007c062823d0d0a06da00fc0070b0215840e08013012a361c3b987d701d6063ca0d400f801e001c2b081c101d60214311817e801f003c003401b82c6044a003c3b5006a00b40038167020204cc3c894fd02c1001e00d808f0422047c0038035012a00ec30e8109003e065201dc01b011e00d4016816902ea1bbc08d4035800e0254016913b0036047c04794fd066e00d40d3803b00ce007c04d403b82ce03140218161095e157c44d875703da144a01ac02d2276006c047803505aa001c1d1821927024ea4020895b2496190c97380172a4e06ac181803b0de2) (ReplayFast.packedGroup 6 0x257c0da400fa8c20144007801700821a5434d86030016004c026804b017600e40258603002e002c009804d01760104b3686950d362a7c035916f006500e602a80e522de0afa007c01700821a7c04f86950d36002c021833d28c20144afa8607053e028432b800f00720052028c603002e0104b36804d20e6092c83b404b8c060104b3680088087180c00b80412cda002c009804d01760022020c6030046010419e871f0e42511405c80b280830cf40118017009a1c84020805128ed01063019305057100ee07e8be2806f029c54a403383da24b47ef844d2135007e002804a802f02bc002c0590066001402187150e26005c00f807b00b9005e0218715002e00ce002803a803f045406e8208802f0634002c059006e00bc031804100360014982804d236e005c102821d042e086c06495270065001600580430e2a00dc00f8057021a3f9c002401f80160164001802f00861c5402b810d010601a401b833703da007c80c4057806e028a021c05700b2010ca22924b064d015e1fd804380b2015c00580430196000a03ec00b0145015e02b818d0e1e068202bc09500b200dc017803b000a015c03e804d032e017c0bb407d8036010403183bf07d60f9c2ec845512e1015e01d801b0082018c021809500b200bc1d1824501b6035c22a80e08093015c02d8068807700bc011808f00fa1c2437e962523a6015c01d804908da15d42ff822480fb008c06a807d00a2034a03ec023005e04aa00fc07d003d025610c802f00b200dc07583bf2c4a0f9c026809481d700dc7f3857b06be15cc1b2802f08c20c9437e86f90c8603ac12c8049035e007a075c01705020faca4483e70bae1a2c02686a081cf2a843638a9881c702fc7ca40df81f606c2056c68d1545025602c80950582037c974802301a5025601b8023005e037c35080ad08c60252070c5870d6e088438c40df87f6063206ec115045a07f2043c053042e4ad425f858700ae021a069c0df01a603741468fd081bf448488882951f95037614380d2812b0efc027804880bb49dc35440058036010403193c100b613a422e84550f3e00142ec809502ba017426140db8c1600bc02683e481b30104031858701a20c8c2ec83e481af010403183e707ca00642ec85d7064610ec002409580b605744419646804328cc0338021012e006400b91b5008e17541f284e10129035602c80d4804300848ef40d5805e46dc1fc85d505bd031e063954681a7445c1168fc481a3014c03184dd0009033e7fd826f200103360338053096e0012061c1d301860acc118908c819707b48504005800a161c022801b86b2006a064c1eb032d031e00c86628187030c0e94035806a436c87282b51f5103161df81cc818742ac15a908e817f07541188295212d02f685a90af04623e6204ec06700a6027205cc4ef041d02d67fc8fff055a4002032c06503e604a2057c023009500160ed8004815b0b6c00240ab857a0012054c2b7000900f601e8004813f03fc002409b8e1a001204cc1df0009025e12a8004812b08a40024091846a0012047c1c5000902161e4800481030ec4002407f8bb6001203cc279000901de3e2800480eb35940024073a81a0012038d42f000901bea11800480db50a4002406ba89a0012034d16d0009019e2cb800480c716ac00240618aa2001202ec559000901662ab800480a71624002404f8b320012026c4a30009012e2e08004809316fc00240458b7a0012021c5b7000901062d88004807f1634002403b8b16001201bc563000900d601a90d905663e9a01ac231055a3e8a018c63724fa0c54161402f8aba0012016c73f000900ae00285790ae2006c2de858306da15fc0ed401b803600ac017802d000a158c2ae819f0aae128c05484a900be4c140908dd31b8609bc6e3402d800a00bc015801b0ac615740cf803706d6047c25181970aaa0a6c6d9802d04f900be002802f0ac6128c0cb808b1a0d00be002802b0036158c2ae819f095204846d9402d8402352a015c005003600dc1b386f3095200142b1855d2a4e001495f8557094602a49e0802c803700142b882330036359c04180a9095200aa016d1b7021900ae00294cd0146388468382b31c6d007e00f8004803700142ae80050ae20ecc2db800b059e13042ab91b7000a15c411980830766014c2db800b059e490426092bf0036043200fc4a3032d006e1b083670dfa1c541924011800a16341c483b300220e2414483a10002170c19f802680230a0400283890b1a0ecc002801b000a0e84a3980310712085c00f8011000a007c011855d042e0e244aa80e1004f44cc00240238e76001200fc0050e760014a39821700620e2401181810aba007c2c682332cf2033436880ac8047001400f83a128e600c42c6857f0af2008c2ae81c709e1008e3928367024e1304920802b0656175432c87010dd6466c059401fa26a085c14483a107121d3c00f81f905120e24aa2829c803f17541f4401b81be44ca008c181248209c2003c16f000e055c86b400983223e4c84b82772119001e0b78157056a3e92002c01f076a00b4075801b00120bac0c48009005a03ac005800507420cf400380110d561be40484011867a0e8400580110e1201bc4ad84530f8d001e004802d01d6002c19e861705d6001c34383a1004602a432c86930022054c38d82dd0d9a256caf3822f0716))) (q (ReplayFast.packedGroup 5 0xab47ad80211eb1000600280010072009400c86950062002200cc0050185004603380050d2a00c432c86572b760192000c001042e00e4012804d001e002c0248081109e0fa400885d70032006c271802700ce033401491db00e500a61ac83510016013401f8187042e02ac2c382c90589009e01c80010016003c02681970032012498f803a8037012404b8069050a073200cc04d0102002c00d80632782137404340018072013400086692422116c04680190066198c06840018016003c02691c1007200940cb8027006a0f9c1f48053005e175c01d8067012e0004014819b1bd203b401b82c7152900ee0018a33054202fc855403580720014019c00b2bb6016c012800f009a065c0e685f3077e0c6418e88fd00ce026c04c80450ae20082013c04d001e1a7c8e9895f263e00bc03780c4804b009c0058025076a581a012c3b5004e003c0268197006a022c019848d004a20845fc8bdf17a256cc1c4880b0eea010409b4025808e013401380350076003c0cb808b091a001401183932836010c7a287d50fb204f433986bd112a1fe422687370e6a120436d82570049011e01a800f009a065c045848d0276010e3b887d92835009e01a80270065010605b8072804f0e64007804d032e022c01f848d01f6392c3f78135228202dc3ea8027059620a4039838711f6315a013c3b50732003c02681970116123407d8135016e1fbc0138c590776097201ac00b1506002c0268033001e065c01a800b009a2a7c1da80472a3645043ea8793228a5124b0f86db065a4a2c35e800500461c6a01ac0050046021485882a1015900ce019803500860102023c00b091a0eec55b40438016040c54b4041806a002c53983b51516003c0268a87032e2a14310855f15124a4c44c40358016003c0268197006600d404580051f2615547f1812320ed00d61508207015a037c011806e8067002c08c800f009a065c01a8033011636146c18f63004227c4982807b0f02006405a804700ed00ce01a800b023201340078d851b0600847fc80411fb203a42aa91bd00660acc80040419b0601346c280211ff2002c54f844d20061a6c00280b4806b00d4020800b0232003c026819700862a8c15080051ffd010e7fd80431ec60444148848323a5010e02f806101390106020800b023201340078fd91ff63fe42aa82771ec501060058119008200d601c8034808301340058a9f1ff21134067869b200500e6007807c806b003c02681970116002c08c8f62806733ec67e804d004246d48db91bd1eca177c7b480b1055a01dc7b340178bc2282410140138d3600d2007c005002e002c3018003002e0104026800f2642) (q (ReplayFast.packedGroup 4 0xe002804d000e002400193051466030a001c00f009a002c0048003000e0014000804f0022014c01180448023065c150801505c90026003800500120004027804d004601b40088013002b017c15c40138012001400380e30023008c000804f00da01c4007800b001a086402680170022005401081a90d46074420095d5236a05c492182f90146004c06080bd112e201200ac00d0002013c10c804d001e002c428864523ba19042a792cd007a14bcb2381cc8023000402793ef2ca24bc2006c3590055001e0028001009e0024026869f008a027c02991d3001a005404c86350d36002c34a8001009e19640088006802b00049d893a710a1001e00780a32b76001c00a95f4801b0134002800f032e002c001966d0542028c1724009800201340058009000a0e7c01683b906b21474006804f0432003c0cb8045013e014c048812101463de41038ab0801300041cf802d07720d54026800b00ea01e4052800f00321a549d88319298a153c966931f000a002200cc001073e00b41dc835906aa1474026800b001a01d403c800f00320fec00d80a30219006e000839f005a0ee41ac807500f2086402680d9018e105c351401981da013c10c8197008a027c2b680530122006c00c8275040e024c7d3401b8a9e02a40e582b880333d7c7ae8cf9051e) (ReplayFast.packedGroup 2 0x23003e0014005804d0002000c003804f001e065c045802300da0cdcb15801d2125001e000804f001a001c007804d032e000c04580890432002c011806d013e02440f8812100220024385811720720acc81740118116081c550400981ce40ea001c003000f0014000802300fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38269 : (runProg 6 (evenMask 217) (s38269,get4 s38269 0) p38269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h39 h46 h62 h63 h64 h80 h84 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R Z7076 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z606,(R Z4432 u100 100),Z606,Z606⟩,⟨(R Z1817 u103 103),(R Z5268 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3857,(R (R Z7436 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z4761,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u39 Z1996 39),(R Z5474 u22 22),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6420,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u39 Z318 39),Z4070,Z7742,(R u39 Z318 39)⟩,⟨Z1347,Z4931,Z1347,Z1347⟩,⟨Z2193,Z5964,Z2193,Z2193⟩,⟨(R u124 Z3088 124),Z6586,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z491,(R (R Z4259 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1528 93),(R Z5091 u22 22),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6108,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3430,Z6768,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7199 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),Z4526,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1834,(R (R Z5329 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3886,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1145 u88 88),(R (R Z4792 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R Z5545 u100 100),Z2048,Z2048⟩,⟨(R u120 Z2887 120),(R Z6460 u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z354,Z4124,(R Z7807 u64 64),Z354⟩,⟨(R u91 Z1407 91),(R Z4959 u22 22),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2224,Z6000,Z2224,Z2224⟩,⟨(R u124 Z3104 124),Z6620,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z509,(R (R Z4292 u20 20) u84 84),Z509,Z509⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5122,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6152,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3491,(R Z6817 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7296 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),(R Z4572 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1930,(R (R Z5368 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3995,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z268 u22 22)⟩,⟨(R Z1196 u88 88),Z4827,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z5619,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2953 62),Z6516,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z383,Z4148,Z383,Z383⟩,⟨(R u124 Z1452 124),Z5003,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u120 Z3310 120),Z6662,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z545,(R (R Z4331 u22 22) u100 100),Z545,Z545⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5197 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),Z6194,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3555,Z6849,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R (R Z7400 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z4735 u20 20) u84 84),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1966,(R Z5425 u22 22),Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z4027,(R (R Z7659 u64 64) u88 88),Z291⟩,⟨Z1307,(R Z4906 u22 22),Z1307,Z1307⟩,⟨Z2170,(R Z5768 u100 100),Z2170,Z2170⟩,⟨(R (R Z3023 u27 27) u60 60),Z6554,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨(R u93 Z1492 93),(R Z5063 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2284 124),Z6070,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3352,(R Z6730 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z573,Z4380,Z573,Z573⟩,⟨Z1755,(R Z5225 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R (R Z6938 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7151 u64 64),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),Z4442,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1822,Z5279,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z6292 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3873,(R (R Z7444 u16 16) u80 80),Z141⟩,⟨(R u93 Z1070 93),Z4771,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5494 u22 22),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 Z2820 120),Z6428,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z331,Z4079,(R Z7753 u64 64),Z331⟩,⟨Z1353,(R (R Z4939 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2203,Z5974,Z2203,Z2203⟩,⟨(R u124 Z3092 124),Z6596,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z497,(R (R Z4263 u20 20) u84 84),Z497,Z497⟩,⟨(R u93 Z1534 93),(R Z5096 u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6118,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,Z7241,(R u65 Z28 65)⟩,⟨Z714,Z4531,Z714,Z714⟩,⟨Z1838,(R (R Z5334 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R (R Z6317 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3974,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨Z1149,(R Z4800 u22 22),Z1149,Z1149⟩,⟨(R u120 Z2076 120),Z5566,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6468 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z360,(R (R Z4128 u20 20) u84 84),(R Z7829 u64 64),Z360⟩,⟨(R u91 Z1411 91),Z4968,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6630,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4296 u20 20) u84 84),Z513,Z513⟩,⟨Z1611,Z5142,Z1611,Z1611⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6168 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3500,(R Z6823 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R (R Z7300 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z776,Z4603,Z776,Z776⟩,⟨Z1937,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1937,Z1937⟩,⟨Z2628,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z276,Z4000,(R (R Z7511 u64 64) u88 88),Z276⟩,⟨Z1200,Z4833,Z1200,Z1200⟩,⟨Z2144,(R Z5708 u100 100),Z2144,Z2144⟩,⟨(R Z2970 u60 60),(R Z6532 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4162,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5012 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2257,(R (R Z6042 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3320,Z6676,Z3320,Z3320⟩⟩,⟨⟨(R u91 Z550 91),(R Z4335 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5202 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6202,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3585,Z6857,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z927,Z4740,Z927,Z927⟩,⟨Z1972,(R Z5434 u22 22),Z1972,Z1972⟩,⟨Z2734,Z6388,Z2734,Z2734⟩⟩,⟨⟨Z295,Z4050,(R (R Z7672 u64 64) u88 88),Z295⟩,⟨Z1321,Z4912,Z1321,Z1321⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6562,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z466,Z4219,Z466,Z466⟩,⟨(R u93 Z1496 93),Z5068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6078,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3372,Z6742,Z3372,Z3372⟩⟩,⟨⟨Z580,Z4386,Z580,Z580⟩,⟨(R Z1761 u100 100),Z5230,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2517 113),Z6242,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,Z6994,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,Z7181,(R u1 Z15 1)⟩,⟨Z618,Z4449,Z618,Z618⟩,⟨Z1826,(R (R (R Z5314 u20 20) u22 22) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3878,(R (R Z7449 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z4777,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2032 39),Z5516,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2869 120),Z6438,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z343,(R Z4084 u100 100),(R Z7775 u64 64),Z343⟩,⟨Z1357,(R (R Z4945 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2210 u47 47),(R Z5984 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3096 124),Z6602,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z501,(R (R Z4272 u20 20) u84 84),Z501,Z501⟩,⟨(R u29 Z1556 29),Z5106,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6134,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R Z6785 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7251,(R u65 Z32 65)⟩,⟨(R Z720 u80 80),(R Z4555 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5343 u20 20) u84 84),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2591 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3982,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1155,(R Z4806 u22 22),Z1155,Z1155⟩,⟨(R u45 Z2095 45),Z5599,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2901 49),(R Z6478 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z369,Z4135,Z369,Z369⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),Z4973,(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R u63 Z3229 63),Z6640,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z530,(R Z4317 u22 22),Z530,Z530⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5151 u100 100),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2472,(R (R Z6174 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3517,Z6832,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7334 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1946 u46 46),(R (R Z5397 u20 20) u84 84),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6358,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z283,Z4008,(R Z7604 u64 64),Z283⟩,⟨Z1254,Z4854,Z1254,Z1254⟩,⟨Z2152,Z5718,Z2152,Z2152⟩,⟨(R u124 Z2986 124),Z6537,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4171,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z5036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z6052,Z2269,Z2269⟩,⟨Z3327,Z6694,Z3327,Z3327⟩⟩,⟨⟨Z556,(R Z4345 u22 22),Z556,Z556⟩,⟨Z1712,(R Z5211 u22 22),Z1712,Z1712⟩,⟨(R u49 Z2504 49),Z6210,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3596,(R Z6873 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4745,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1976,(R (R Z5454 u22 22) u100 100),Z1976,Z1976⟩,⟨(R u120 Z2763 120),Z6396,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z299,Z4055,Z7698,Z299⟩,⟨Z1330,(R (R Z4921 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2183,Z5910,Z2183,Z2183⟩,⟨(R u124 Z3080 124),(R Z6568 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z475,Z4228,Z475,Z475⟩,⟨Z1500,(R (R Z5077 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,Z6753,Z3395,Z3395⟩⟩,⟨⟨(R Z588 u16 16),Z4402,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u39 Z1770 39),Z5240,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6256,Z2522,Z2522⟩,⟨Z3647,Z7017,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R (R Z7193 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4515 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1830,(R (R (R Z5320 u20 20) u22 22) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z3882,(R (R Z7455 u16 16) u80 80),Z178⟩,⟨Z1140,(R (R Z4786 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u39 Z2039 39),Z5536,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2877 120),(R Z6448 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4098,(R Z7793 u64 64),(R Z350 u103 103)⟩,⟨(R u91 Z1394 91),(R Z4953 u22 22),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨(R u124 Z3100 124),Z6612,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z505,(R (R Z4280 u20 20) u84 84),Z505,Z505⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5116,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2412 109),Z6142,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R Z6789 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7272,(R u1 Z37 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4564 u100 100),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u109 Z1917 109),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2605 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,(R Z3990 u22 22),(R (R Z7481 u16 16) u80 80),Z249⟩,⟨Z1173,(R Z4816 u100 100),Z1173,Z1173⟩,⟨(R u109 Z2115 109),(R Z5608 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z6498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4139,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1445 91),Z4982,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2243,(R Z6025 u64 64),Z2243,Z2243⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6652 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4325 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5178,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2482,Z6182,Z2482,Z2482⟩,⟨Z3546,Z6841,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R Z7376 u64 64),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4673,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1961,(R Z5420 u22 22),Z1961,Z1961⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6366,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z287,Z4016,(R Z7645 u88 88),Z287⟩,⟨(R u93 Z1287 93),Z4869,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u46 46),Z5733,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2997 u126 126),Z6544,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),(R Z5058 u22 22),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2275,Z6062,Z2275,Z2275⟩,⟨Z3335,Z6721,Z3335,Z3335⟩⟩,⟨⟨Z565,(R Z4352 u22 22),Z565,Z565⟩,⟨Z1733,(R Z5216 u22 22),Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R (R Z6886 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3853,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R (R Z957 u20 20) u27 27),Z4754,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u39 Z1984 39),(R Z5459 u22 22),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2773 120),Z6412,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z308,(R Z4063 u22 22),Z7734,Z308⟩,⟨Z1337,Z4926,Z1337,Z1337⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨(R u124 Z3084 124),Z6576,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z483,Z4235,Z483,Z483⟩,⟨(R u29 Z1506 29),(R (R Z5082 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6096,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,Z6757,Z3417,Z3417⟩⟩,⟨⟨Z599,Z4427,Z599,Z599⟩,⟨(R (R Z1812 u100 100) u103 103),Z5259,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6262,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3656,(R (R Z7072 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z7077 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z611,Z4433,Z611,Z611⟩,⟨Z1819,(R Z5270 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6280,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3861,(R (R Z7437 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u91 Z980 91),(R (R Z4768 u20 20) u84 84),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5475 u22 22),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6422,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4071,(R Z7747 u64 64),(R u39 Z320 39)⟩,⟨Z1348,Z4932,Z1348,Z1348⟩,⟨Z2197,Z5966,Z2197,Z2197⟩,⟨(R u124 Z3089 124),Z6588,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z492,(R (R Z4260 u20 20) u84 84),Z492,Z492⟩,⟨(R u93 Z1529 93),(R (R Z5092 u22 22) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z6772,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3721,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4527,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1835,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1835,Z1835⟩,⟨(R u49 Z2578 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3918,(R (R Z7461 u16 16) u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨Z1146,(R (R Z4793 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u120 Z2070 120),Z5552,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6462 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z356,(R (R Z4125 u20 20) u84 84),(R Z7814 u64 64),Z356⟩,⟨(R u91 Z1408 91),(R Z4960 u22 22),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2229,Z6002,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6624,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,(R (R Z4293 u20 20) u84 84),Z510,Z510⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5138 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6154,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3495,(R Z6819 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7297 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4595,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1931,(R (R (R Z5373 u20 20) u84 84) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3997,Z7490,(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),(R Z4828 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,Z5620,Z2133,Z2133⟩,⟨(R u62 Z2963 62),Z6520,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z386,(R Z4151 u100 100),Z386,Z386⟩,⟨(R u124 Z1455 124),Z5005,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2251,Z6036,Z2251,Z2251⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4332 u22 22) u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z6196,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3566,Z6850,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R (R Z7401 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4736 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1967,(R Z5426 u22 22),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6380,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z4028,(R (R Z7666 u64 64) u88 88),Z292⟩,⟨Z1310,Z4907,Z1310,Z1310⟩,⟨Z2171,(R Z5774 u100 100),Z2171,Z2171⟩,⟨(R u124 Z3028 124),Z6556,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R u93 Z1493 93),Z5064,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2287 124),Z6072,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3353,(R (R Z6733 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4382 u100 100),Z574,Z574⟩,⟨Z1756,Z5226,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,(R (R Z6939 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R Z7157 u64 64),(R u1 Z9 1)⟩,⟨Z615,Z4445,Z615,Z615⟩,⟨Z1823,Z5293,Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z159,Z3874,(R (R Z7445 u16 16) u80 80),Z159⟩,⟨(R u93 Z1076 93),Z4773,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u39 Z2003 39) u47 47),Z5510,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6432,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z332,Z4080,(R Z7758 u64 64),Z332⟩,⟨Z1354,(R (R Z4941 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨(R u124 Z3093 124),(R Z6597 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z498,(R (R Z4264 u20 20) u84 84),Z498,Z498⟩,⟨(R Z1552 u126 126),Z5102,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2357 109),Z6120,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R (R Z6782 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7248,(R u65 Z29 65)⟩,⟨Z715,Z4532,Z715,Z715⟩,⟨Z1840,(R (R Z5335 u20 20) u84 84),Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3975,(R (R Z7468 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1151,(R Z4802 u22 22),Z1151,Z1151⟩,⟨(R (R Z2078 u100 100) u103 103),Z5567,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6470 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z363,(R Z4131 u22 22),(R Z7831 u64 64),Z363⟩,⟨(R u91 Z1412 91),(R Z4969 u100 100),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6632,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z517,(R Z4313 u22 22),Z517,Z517⟩,⟨Z1617,Z5143,Z1617,Z1617⟩,⟨Z2466,Z6170,Z2466,Z2466⟩,⟨Z3503,(R (R Z6828 u64 64) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R (R Z7301 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z830,Z4604,Z830,Z830⟩,⟨Z1940,(R (R Z5383 u20 20) u84 84),Z1940,Z1940⟩,⟨(R (R Z2649 u56 56) u60 60),Z6350,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z277,Z4005,(R Z7530 u64 64),Z277⟩,⟨Z1209,(R Z4849 u100 100),Z1209,Z1209⟩,⟨Z2146,(R Z5710 u100 100),Z2146,Z2146⟩,⟨(R u124 Z2975 124),Z6533,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4163,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1473 29),(R Z5014 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2260,(R (R Z6044 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩,⟨⟨Z551,(R Z4336 u22 22),Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5203 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2500 49),Z6204,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3589,(R Z6862 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z7413 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z929,(R Z4741 u100 100),Z929,Z929⟩,⟨Z1973,(R Z5436 u22 22),Z1973,Z1973⟩,⟨(R u62 Z2742 62),Z6390,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z296,Z4051,(R (R Z7677 u64 64) u88 88),Z296⟩,⟨Z1322,Z4914,Z1322,Z1322⟩,⟨Z2179,Z5838,Z2179,Z2179⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6564,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z470,Z4220,Z470,Z470⟩,⟨(R u93 Z1497 93),(R (R (R Z5073 u20 20) u22 22) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z6747 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z581,Z4388,Z581,Z581⟩,⟨(R Z1762 u100 100),Z5236,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2518 113),(R Z6246 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R Z7008 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4450,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,(R (R (R Z5316 u20 20) u22 22) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3879,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z166 u20 20)⟩,⟨Z1127,Z4779,Z1127,Z1127⟩,⟨(R u39 Z2034 39),(R Z5532 u100 100),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2871 120),Z6440,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z347,Z4087,Z7776,Z347⟩,⟨Z1358,(R (R Z4946 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2211 u47 47),Z5986,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3097 124),Z6604,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z502,(R (R (R Z4274 u20 20) u84 84) u100 100),Z502,Z502⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5108,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2364 109),Z6136,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,(R (R Z6786 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7257,(R u65 Z34 65)⟩,⟨(R Z721 u80 80),(R Z4556 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5345 u20 20) u84 84),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2602 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3983,(R (R Z7474 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1158,(R Z4808 u22 22),Z1158,Z1158⟩,⟨(R u45 Z2096 45),Z5601,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2907 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,⟨(R u91 Z1440 91),Z4974,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6644,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4318 u22 22),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5158,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2473,(R (R Z6176 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3525,Z6833,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7336 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4654,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1948 u46 46),(R (R Z5398 u20 20) u84 84),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6360,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z284,(R Z4011 u100 100),(R Z7611 u64 64),Z284⟩,⟨(R Z1278 u27 27),(R Z4859 u100 100),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2156,Z5719,Z2156,Z2156⟩,⟨(R u124 Z2987 124),Z6538,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z406,(R (R Z4190 u20 20) u84 84),Z406,Z406⟩,⟨(R u93 Z1485 93),Z5037,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2271 124),(R Z6054 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3328,Z6696,Z3328,Z3328⟩⟩,⟨⟨(R u91 Z557 91),(R Z4347 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1723,(R (R Z5212 u22 22) u100 100),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R Z6877 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4751,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1978 39),(R Z5455 u22 22),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2764 120),(R Z6402 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,(R (R Z4059 u20 20) u84 84),Z7699,Z300⟩,⟨Z1332,(R Z4922 u22 22),Z1332,Z1332⟩,⟨Z2184,Z5914,Z2184,Z2184⟩,⟨(R u124 Z3081 124),Z6570,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z476,Z4231,Z476,Z476⟩,⟨(R u29 Z1501 29),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6090,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3397,Z6754,Z3397,Z3397⟩⟩,⟨⟨Z593,Z4403,Z593,Z593⟩,⟨(R u39 Z1782 39),Z5241,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),Z6257,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,(R Z7021 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R Z7194 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4516 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1831,(R (R (R Z5321 u20 20) u22 22) u84 84),Z1831,Z1831⟩,⟨Z2574,(R (R Z6308 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z188 u84 84),Z3883,(R (R Z7456 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R Z1142 u88 88),(R (R Z4788 u20 20) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,Z5537,Z2041,Z2041⟩,⟨(R u120 Z2878 120),(R Z6454 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4099,Z7797,(R Z351 u103 103)⟩,⟨(R u91 Z1395 91),(R Z4955 u22 22),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨(R u124 Z3101 124),Z6614,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z506,(R (R Z4286 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5117 u100 100),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2421 109),Z6144,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,(R (R Z6790 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7275,(R u1 Z38 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4567 u100 100),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1920 u103 103),(R (R Z5364 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,(R Z3991 u22 22),(R (R (R Z7482 u16 16) u64 64) u80 80),Z256⟩,⟨Z1187,Z4817,Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z5610 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6500,Z2942,Z2942⟩⟩,⟨⟨(R Z378 u16 16),Z4140,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z4985,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2244,(R Z6028 u64 64),Z2244,Z2244⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6656,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z542,(R Z4327 u22 22),Z542,Z542⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5193 u20 20) u22 22) u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z6184,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3547,Z6842,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7382 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R (R Z5421 u22 22) u100 100),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6368,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z288,Z4023,(R Z7646 u88 88),Z288⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4884,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2161 u46 46),Z5738,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5059,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2278 124),Z6064,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,Z6722,Z3337,Z3337⟩⟩,⟨⟨Z567,Z4369,Z567,Z567⟩,⟨Z1735,(R Z5217 u22 22),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6222,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R (R Z958 u20 20) u27 27),Z4755,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u39 Z1987 39),(R (R Z5464 u22 22) u100 100),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2776 120),Z6414,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4064 u22 22),Z7735,(R u39 Z309 39)⟩,⟨Z1341,(R Z4927 u100 100),Z1341,Z1341⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R u124 Z3085 124),Z6578,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z486,(R (R (R Z4254 u20 20) u22 22) u84 84),Z486,Z486⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5083 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),(R Z6100 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,Z6758,Z3422,Z3422⟩⟩,⟨⟨Z600,Z4428,Z600,Z600⟩,⟨(R (R Z1813 u100 100) u103 103),Z5261,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6264,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3671,(R (R Z7073 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R Z612 u80 80),Z4434,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1820,(R Z5271 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6282,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3866,(R (R Z7438 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R Z4769 u22 22),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5488 u22 22),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6424,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z328,Z4077,Z7748,Z328⟩,⟨Z1349,(R (R (R Z4937 u20 20) u22 22) u84 84),Z1349,Z1349⟩,⟨Z2198,(R (R Z5970 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3090 124),Z6590,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z495,(R (R Z4261 u20 20) u84 84),Z495,Z495⟩,⟨(R u93 Z1531 93),(R Z5093 u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z6778 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,Z7208,(R u65 Z26 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4528,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1836,(R (R Z5331 u20 20) u84 84),Z1836,Z1836⟩,⟨(R u49 Z2579 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3923,(R (R Z7462 u16 16) u80 80),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1147 u88 88),(R (R Z4794 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2071,Z5553,Z2071,Z2071⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6464 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z357,(R (R Z4126 u20 20) u84 84),(R Z7816 u64 64),Z357⟩,⟨(R u91 Z1409 91),(R Z4961 u22 22),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2231,Z6004,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6626 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z511,(R (R Z4294 u20 20) u84 84),Z511,Z511⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6156,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3496,(R Z6820 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R (R Z7298 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4599,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1934,(R (R (R Z5375 u20 20) u84 84) u100 100),Z1934,Z1934⟩,⟨(R u113 Z2617 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3998,Z7497,(R Z273 u22 22)⟩,⟨(R Z1198 u88 88),Z4829,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u62 Z2964 62),Z6524,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z392,(R Z4152 u100 100),Z392,Z392⟩,⟨(R u124 Z1458 124),Z5006,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨Z3318,Z6666,Z3318,Z3318⟩⟩,⟨⟨Z547,(R Z4333 u22 22),Z547,Z547⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5199 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3581,(R Z6855 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R (R Z7403 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4737,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1969,(R Z5432 u22 22),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6384,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z4031,(R Z7667 u88 88),Z293⟩,⟨Z1311,Z4910,Z1311,Z1311⟩,⟨Z2175,Z5796,Z2175,Z2175⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6558,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z460,(R Z4215 u100 100),Z460,Z460⟩,⟨(R u93 Z1494 93),Z5066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2290 u100 100),Z6074,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3357,Z6738,Z3357,Z3357⟩⟩,⟨⟨Z575,(R Z4383 u100 100),Z575,Z575⟩,⟨(R Z1759 u100 100),Z5228,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2514 113),Z6238,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R (R Z6940 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3699,(R (R Z7173 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z616 u80 80),Z4446,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1824,Z5298,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3875,(R (R Z7446 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),(R Z4774 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R Z5511 u100 100),Z2030,Z2030⟩,⟨(R u120 Z2867 120),Z6434,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z334,(R Z4082 u100 100),Z7769,Z334⟩,⟨Z1355,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨(R u124 Z3094 124),(R Z6598 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z499,(R (R Z4269 u20 20) u84 84),Z499,Z499⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z6122 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R (R Z6783 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7249,(R u65 Z30 65)⟩,⟨(R Z718 u80 80),Z4535,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1841,(R (R Z5341 u20 20) u84 84),Z1841,Z1841⟩,⟨(R u49 Z2589 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3978,(R (R Z7469 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1152,(R (R Z4803 u22 22) u100 100),Z1152,Z1152⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨Z2893,(R Z6472 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z365,(R Z4132 u22 22),Z365,Z365⟩,⟨Z1413,Z4970,Z1413,Z1413⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6636,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,(R Z4314 u22 22),Z519,Z519⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5148 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2467,Z6172,Z2467,Z2467⟩,⟨Z3505,Z6829,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R (R Z7305 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R (R Z5384 u20 20) u84 84),Z1943,Z1943⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6352,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z281,Z4006,(R Z7538 u64 64),Z281⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z4850,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2150,(R Z5711 u100 100),Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z6534,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4164,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1475 29),(R Z5015 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u60 60),Z6046,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3324,(R Z6688 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u91 Z554 91),(R Z4342 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5208 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6206,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3591,Z6863,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4742,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1974,(R Z5437 u22 22),Z1974,Z1974⟩,⟨(R u62 Z2751 62),Z6392,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z297,Z4053,Z7688,Z297⟩,⟨Z1323,Z4915,Z1323,Z1323⟩,⟨Z2180,Z5874,Z2180,Z2180⟩,⟨(R u91 Z3041 91),(R Z6565 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z471,Z4226,Z471,Z471⟩,⟨(R u93 Z1498 93),(R (R Z5074 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z6748,Z3375,Z3375⟩⟩,⟨⟨Z585,Z4399,Z585,Z585⟩,⟨Z1763,(R Z5237 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6252,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,Z7009,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7191 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4451,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,(R (R (R (R Z5317 u20 20) u22 22) u84 84) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3880,(R (R Z7453 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1138,(R (R (R Z4784 u20 20) u22 22) u84 84),Z1138,Z1138⟩,⟨(R u39 Z2035 39),Z5533,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2872 120),Z6442,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4094,(R Z7781 u64 64),(R Z348 u103 103)⟩,⟨Z1359,(R (R Z4947 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2212 u47 47),Z5988,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3098 124),Z6606,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z503,(R (R (R Z4276 u20 20) u84 84) u100 100),Z503,Z503⟩,⟨(R u29 Z1567 29),Z5109,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u126 126),Z6138,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3463,(R (R Z6787 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7266,Z35⟩,⟨Z722,(R Z4562 u100 100),Z722,Z722⟩,⟨(R u109 Z1905 109),(R (R Z5346 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R (R Z3986 u20 20) u84 84),(R (R Z7475 u16 16) u80 80),Z244⟩,⟨Z1161,Z4813,Z1161,Z1161⟩,⟨Z2107,Z5602,Z2107,Z2107⟩,⟨(R u113 Z2921 113),Z6494,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4137,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1442 91),Z4980,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6648,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4319 u22 22),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5159,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,Z6178,Z2475,Z2475⟩,⟨Z3540,Z6839,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7341 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1951,(R (R Z5403 u20 20) u84 84),Z1951,Z1951⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6362,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z285,(R Z4012 u100 100),(R Z7617 u64 64),Z285⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4861 u100 100),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2157 u46 46),Z5720,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z2988 124),Z6540,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4194 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5042,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2272,(R Z6056 u88 88),Z2272,Z2272⟩,⟨Z3331,(R Z6700 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z558 91),(R Z4350 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1729,(R Z5213 u22 22),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R Z6880 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z934,(R (R Z4752 u20 20) u84 84),Z934,Z934⟩,⟨(R u39 Z1981 39),(R Z5457 u22 22),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2770,(R Z6404 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z302,(R (R Z4060 u20 20) u84 84),(R Z7711 u64 64),Z302⟩,⟨Z1335,Z4923,Z1335,Z1335⟩,⟨Z2185,Z5918,Z2185,Z2185⟩,⟨(R u124 Z3082 124),Z6572,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z477,Z4232,Z477,Z477⟩,⟨(R u29 Z1503 29),(R (R Z5079 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3399,Z6755,Z3399,Z3399⟩⟩,⟨⟨Z594,Z4425,Z594,Z594⟩,⟨(R u39 Z1783 39),Z5242,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),Z6258,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3652,(R Z7067 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7195 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4519,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1832,(R (R (R Z5322 u20 20) u22 22) u84 84),Z1832,Z1832⟩,⟨Z2575,(R (R Z6309 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z189 u100 100),Z3884,(R (R Z7458 u16 16) u80 80),(R Z189 u100 100)⟩,⟨(R Z1143 u88 88),(R (R (R Z4789 u20 20) u84 84) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R Z5542 u100 100),Z2043,Z2043⟩,⟨(R u120 Z2880 120),(R Z6456 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4103,Z7798,(R Z352 u103 103)⟩,⟨(R u91 Z1396 91),(R (R Z4956 u22 22) u100 100),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2222,Z5996,Z2222,Z2222⟩,⟨(R u124 Z3102 124),Z6616,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z507,(R (R Z4288 u20 20) u84 84),Z507,Z507⟩,⟨(R u93 Z1581 93),Z5118,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6146,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3488,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7277 u64 64),(R u1 Z39 1)⟩,⟨(R Z750 u47 47),(R Z4568 u100 100),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1924,(R (R Z5366 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3993,(R (R (R Z7485 u16 16) u64 64) u80 80),Z262⟩,⟨Z1193,Z4819,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z5612 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6504,Z2946,Z2946⟩⟩,⟨⟨(R Z379 u16 16),Z4146,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z4986,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2246,Z6030,Z2246,Z2246⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6658,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z543,(R Z4328 u22 22),Z543,Z543⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5194 u20 20) u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6190,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3550,(R Z6847 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z7394 u64 64),(R u65 Z71 65)⟩,⟨Z883,Z4733,Z883,Z883⟩,⟨Z1963,(R Z5422 u22 22),Z1963,Z1963⟩,⟨(R u49 Z2687 49),Z6374,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z289,Z4024,(R Z7653 u88 88),Z289⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4904,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2164,(R Z5754 u100 100),Z2164,Z2164⟩,⟨(R u63 Z3011 63),Z6548,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2280 124),Z6066,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3339,Z6724,Z3339,Z3339⟩⟩,⟨⟨Z568,Z4377,Z568,Z568⟩,⟨Z1736,Z5222,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R (R Z6936 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R (R Z7434 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z959 u20 20),Z4757,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1989 39),(R (R Z5466 u22 22) u100 100),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2785 u126 126),Z6416,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u39 Z310 39),Z4065,(R Z7740 u64 64),(R u39 Z310 39)⟩,⟨Z1342,Z4928,Z1342,Z1342⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨(R u124 Z3086 124),Z6580,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z488,(R (R (R Z4256 u20 20) u22 22) u84 84),Z488,Z488⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5088 u22 22),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2322 109),Z6102,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3424,(R Z6763 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z601,(R Z4430 u100 100),Z601,Z601⟩,⟨(R (R Z1814 u100 100) u103 103),Z5262,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6268,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R (R Z7074 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,Z7130,(R u1 Z7 1)⟩,⟨(R Z613 u80 80),Z4441,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1821,Z5278,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3868,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R Z1065 u22 22),Z4770,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5489 u22 22),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2817 120),Z6426,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z329,Z4078,Z7749,Z329⟩,⟨Z1350,(R (R Z4938 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2199,(R (R Z5972 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3091 124),Z6592,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z496,(R (R Z4262 u20 20) u84 84),Z496,Z496⟩,⟨(R u93 Z1532 93),(R Z5095 u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R Z6779 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,Z7209,(R u65 Z27 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4529,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1837,(R (R Z5333 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3973,(R (R Z7464 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1148,(R Z4799 u22 22),Z1148,Z1148⟩,⟨(R u120 Z2072 120),Z5554,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6466 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z359,(R (R Z4127 u20 20) u84 84),(R Z7822 u64 64),Z359⟩,⟨(R u91 Z1410 91),Z4966,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨(R u62 Z3176 62),(R Z6628 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z512,(R (R Z4295 u20 20) u84 84),Z512,Z512⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6162,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3498,(R Z6822 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z7299 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4602,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1936,(R (R (R Z5376 u20 20) u84 84) u100 100),Z1936,Z1936⟩,⟨Z2626,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z275,Z3999,(R Z7500 u64 64),Z275⟩,⟨(R Z1199 u88 88),Z4831,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2139,Z5638,Z2139,Z2139⟩,⟨(R u62 Z2965 62),Z6528,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4155,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1468 29),Z5007,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,Z6040,Z2255,Z2255⟩,⟨Z3319,(R Z6672 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z548 91),(R Z4334 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5201 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6200,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3582,Z6856,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z926,Z4738,Z926,Z926⟩,⟨Z1971,(R (R Z5433 u22 22) u100 100),Z1971,Z1971⟩,⟨Z2731,Z6386,Z2731,Z2731⟩⟩,⟨⟨Z294,Z4032,(R Z7671 u88 88),Z294⟩,⟨Z1317,(R Z4911 u100 100),Z1317,Z1317⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨(R u124 Z3033 124),Z6560,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z465,(R Z4216 u100 100),Z465,Z465⟩,⟨(R u93 Z1495 93),Z5067,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6076,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩,⟨⟨Z579,Z4385,Z579,Z579⟩,⟨(R Z1760 u100 100),Z5229,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2516 113),Z6240,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,Z6951,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3703,Z7177,(R u1 Z14 1)⟩,⟨(R Z617 u80 80),Z4447,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1825,(R (R (R Z5313 u20 20) u22 22) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3876,(R (R Z7447 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u93 Z1082 93),Z4775,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2031 39),Z5512,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2868 120),Z6436,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z340,(R Z4083 u100 100),Z7770,Z340⟩,⟨Z1356,(R (R Z4943 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u124 Z3095 124),(R Z6600 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z500,(R (R Z4270 u20 20) u84 84),Z500,Z500⟩,⟨(R u29 Z1555 29),(R Z5105 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6130,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,(R (R Z6784 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7250,(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R Z4554 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5342 u20 20) u84 84) u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2590 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3979,(R (R Z7470 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1154,(R Z4804 u22 22),Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z5598 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6476 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z366,Z4134,Z366,Z366⟩,⟨Z1425,Z4972,Z1425,Z1425⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6638,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z525,(R Z4315 u22 22),Z525,Z525⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5150 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2469,(R (R Z6173 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3506,Z6830,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1945 u46 46),(R (R Z5385 u20 20) u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6354 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z282,Z4007,(R Z7551 u64 64),Z282⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z4852,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2151,(R Z5712 u100 100),Z2151,Z2151⟩,⟨Z2982,Z6536,Z2982,Z2982⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4167,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5023,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2267 u60 60),Z6050,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3325,Z6692,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z555 91),(R Z4343 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5209 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2503 49),Z6208,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3595,(R Z6868 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4744,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1975,(R Z5438 u22 22),Z1975,Z1975⟩,⟨(R (R Z2757 u22 22) u56 56),Z6394,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z298,Z4054,Z7691,Z298⟩,⟨Z1327,Z4916,Z1327,Z1327⟩,⟨Z2182,(R (R Z5894 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R Z6566 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z472,Z4227,Z472,Z472⟩,⟨(R u93 Z1499 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3380,(R (R Z6749 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z587 u16 16),Z4401,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1765,Z5238,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6254,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,(R Z7015 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7192 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4452,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1829,(R (R (R Z5318 u20 20) u22 22) u84 84),Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z3881,(R (R Z7454 u16 16) u80 80),Z172⟩,⟨Z1139,(R (R Z4785 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u39 Z2037 39),Z5535,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2874 120),Z6444,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4095,(R Z7786 u64 64),(R Z349 u103 103)⟩,⟨(R u91 Z1388 91),(R Z4952 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u124 Z3099 124),Z6608,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z504,(R (R Z4278 u20 20) u84 84),Z504,Z504⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5110,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2409 109),Z6140,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R (R Z6788 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7271 u64 64),(R u1 Z36 1)⟩,⟨Z724,(R Z4563 u100 100),Z724,Z724⟩,⟨(R u109 Z1906 109),(R (R Z5347 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R (R Z3988 u20 20) u84 84),(R (R (R Z7478 u16 16) u64 64) u80 80),Z247⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z5603,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6496,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z376,Z4138,Z376,Z376⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z4981 u100 100),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6650 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z539,(R Z4320 u22 22),Z539,Z539⟩,⟨(R Z1655 u80 80),Z5173,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,Z6180,Z2478,Z2478⟩,⟨Z3545,Z6840,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z7346,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1954,(R Z5418 u22 22),Z1954,Z1954⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6364,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z286,Z4015,(R Z7643 u88 88),Z286⟩,⟨(R u93 Z1286 93),(R Z4862 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u46 46),Z5732,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2992,Z6542,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),(R Z4195 u22 22),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1487 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),Z6058,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3333,(R (R Z6716 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z560,(R Z4351 u22 22),Z560,Z560⟩,⟨Z1730,(R Z5215 u22 22),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z6882 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3852,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z936,(R Z4753 u22 22),Z936,Z936⟩,⟨(R u39 Z1983 39),(R Z5458 u22 22),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2772 120),Z6410,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z305,(R Z4062 u22 22),Z7733,Z305⟩,⟨Z1336,Z4924,Z1336,Z1336⟩,⟨Z2186,Z5954,Z2186,Z2186⟩,⟨(R u124 Z3083 124),Z6574,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z478,Z4233,Z478,Z478⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5081 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2319 109),Z6094,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,Z6756,Z3413,Z3413⟩⟩,⟨⟨Z595,Z4426,Z595,Z595⟩,⟨Z1789,(R Z5258 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3653,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7196 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z671,Z4520,Z671,Z671⟩,⟨Z1833,(R (R Z5327 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R (R Z7459 u16 16) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1144 u88 88),(R (R Z4790 u20 20) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,(R Z5544 u100 100),Z2045,Z2045⟩,⟨(R u120 Z2883 120),(R Z6458 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z353,Z4123,(R Z7802 u64 64),Z353⟩,⟨(R u91 Z1406 91),(R Z4957 u22 22),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨(R u124 Z3103 124),Z6618,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z508,(R (R Z4290 u20 20) u84 84),Z508,Z508⟩,⟨(R u93 Z1582 93),Z5121,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3489,(R Z6805 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7291 u64 64),(R u1 Z40 1)⟩,⟨Z767,(R Z4571 u100 100),Z767,Z767⟩,⟨Z1925,(R (R Z5367 u20 20) u84 84),Z1925,Z1925⟩,⟨(R u113 Z2614 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z3994,(R (R (R Z7487 u16 16) u64 64) u80 80),Z265⟩,⟨(R Z1195 u88 88),Z4821,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z5618,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2952 62),Z6508,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨Z1451,(R Z5002 u100 100),Z1451,Z1451⟩,⟨Z2247,Z6032,Z2247,Z2247⟩,⟨(R u124 Z3309 124),Z6660,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4330 u22 22) u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1659,(R (R Z5195 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2485 u80 80),Z6192,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3551,Z6848,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R (R Z7398 u16 16) u80 80),Z88⟩,⟨(R (R Z904 u20 20) u22 22),Z4734,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1965,(R Z5424 u22 22),Z1965,Z1965⟩,⟨(R u49 Z2693 49),Z6376,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z4026,(R Z7658 u88 88),Z290⟩,⟨(R u93 Z1299 93),(R (R Z4905 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R Z5755 u100 100),Z2166,Z2166⟩,⟨(R u63 Z3016 63),Z6552,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2281,Z6068,Z2281,Z2281⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩,⟨⟨Z569,Z4379,Z569,Z569⟩,⟨Z1737,Z5224,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6228,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z6937 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R (R Z7435 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4758 u100 100),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u39 Z1993 39),(R (R Z5467 u22 22) u100 100),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z315 39),Z4068,Z7741,(R u39 Z315 39)⟩,⟨Z1344,Z4930,Z1344,Z1344⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨(R u124 Z3087 124),Z6584,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z489,(R (R Z4258 u20 20) u84 84),Z489,Z489⟩,⟨(R u93 Z1527 93),(R Z5089 u22 22),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6106,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R (R Z6764 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z605,(R Z4431 u100 100),Z605,Z605⟩,⟨(R Z1815 u100 100),Z5263,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6270,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,(R (R Z7075 u16 16) u80 80),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38269 ok38269)
