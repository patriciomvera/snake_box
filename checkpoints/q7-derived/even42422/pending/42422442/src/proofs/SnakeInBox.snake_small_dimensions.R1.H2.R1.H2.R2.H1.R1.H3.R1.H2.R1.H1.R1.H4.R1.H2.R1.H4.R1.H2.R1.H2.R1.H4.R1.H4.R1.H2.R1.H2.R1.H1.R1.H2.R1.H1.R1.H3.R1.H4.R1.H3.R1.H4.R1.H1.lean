import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s30549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 9002947965552190685254) (lf 57349)) (node (lf 3020251173) (lf 7084369463003828371480) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906709733) (lf 114358605185036) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 918817891968114712) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002839869819446395028) (lf 7379562415175108132908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 1135037413527748780) (lf 1153040261795479572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147925139) (lf 963869282075697204) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 7896125293534955274286) (lf 4362575925) (lf 4362575925)) (node (lf 122609976533143) (lf 1130522267014070342) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913385) (lf 134152767569976) (lf 7986913385) (lf 7986913385))) (node (node (lf 12617678988) (lf 112163273179212) (lf 12617678988) (lf 12617678988)) (node (lf 118210990497927) (lf 918834387058524214) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389369933) (lf 127552476479496) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 8781532975879558823974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1153056757825585222) (lf 1597579)) (node (lf 3154468903) (lf 900803495874592792) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301381) (lf 1135024762163953750) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986864231) (lf 91268994875406) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988683) (lf 878297596391964716) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 16845930564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211053) (lf 7969822184643240591382) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832446984211) (lf 100063074869302) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575607) (lf 1008901981559586862) (lf 12953575607) (lf 12953575607)) (node (lf 48934106505241) (lf 1130534362850115672) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 135253218738246) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 116559172206676) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 900825486107148352) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401323098192) (lf 8707610875103090622472) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 8707908156658962727000) (lf 13221568645)) (node (lf 925743) (lf 963853890657894424) (lf 925743) (lf 925743)) (node (lf 61028331806735) (lf 1130538755527983112) (lf 61028331806735) (lf 61028331806735)) (node (lf 9076870068535266164902) (lf 9076689875064563744782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597698182) (lf 94568939651116) (lf 9597698182) (lf 9597698182)) (node (lf 35737953558553) (lf 1135001672419770412) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 1130538757407031332) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679253) (lf 9076770944255903072278) (lf 7852679253) (lf 7852679253))) (node (node (lf 1253401) (lf 963877535526600768) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 864790092018352180) (lf 680003) (lf 680003)) (node (lf 123709622509721) (lf 5239505895649074839560) (lf 123709622509721) (lf 123709622509721)) (node (lf 3129462) (lf 130857453863016) (lf 3129462) (lf 3129462))) (node (node (lf 10847144912192639614982) (lf 138546787516483) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 9298113881832055013440) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153045214430691536) (lf 7969885227341442498568) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522875) (lf 9076843020541638803512) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 1153056760509939822) (lf 9597689991)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 1130517865209397262) (lf 7583965263) (lf 7583965263)) (node (lf 68726792478765) (lf 82473304375316) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 1008901980485607470) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 7527136368864564609070) (lf 12953526425) (lf 12953526425)) (node (lf 65426781003799) (lf 1130531062167699512) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 17181212708) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101715094462613) (lf 963880277192015939) (lf 101715094462613) (lf 101715094462613)) (node (lf 125908377215173) (lf 1008905280094470196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810643) (lf 1153002877594271752) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 9076689887159191650340) (lf 3416479) (lf 3416479))) (node (node (lf 15637717129) (lf 7379481339386699038744) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769540) (lf 1135017065582280776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 9076770936559321677832) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 9002947964452679057476) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 8707836089169320017990) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 8264961083723387158552) (lf 7315234829) (lf 7315234829)) (node (lf 51132458639373) (lf 116555749425230) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443613413) (lf 17181016076) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490135177) (lf 954870333587488792) (lf 13490135177) (lf 13490135177)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1130511268676403222) (lf 16309199059) (lf 16309199059)) (node (lf 7584211023) (lf 108861718052886) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295441557) (lf 1135006073083625524) (lf 14295441557) (lf 14295441557)) (node (lf 8389107765) (lf 954858784151945262) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 1130537660177088582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 114362363281476) (lf 7986815033) (lf 7986815033))) (node (node (lf 120958896734348) (lf 116553870327875) (lf 120958896734348) (lf 120958896734348)) (node (lf 8486466154191170060422) (lf 100063074959414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843421) (lf 17180983304) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 1153030367398641702) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9002983999846767853648) (lf 872488965)) (node (lf 61026049777679) (lf 7896125281440327368728) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1130485978969063432) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798631) (lf 114358739402766) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758734477) (lf 878301994438541356) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322663) (lf 963864884029276204) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 16846225512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194665) (lf 7969876227838769135638) (lf 7584194665) (lf 7584194665))) (node (node (lf 118207768879251) (lf 900825483422752832) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 53332287332377) (lf 1130533264412213352) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585662906428) (lf 129756331606096) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10773348927598900822020) (lf 1135023662652096579) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 7896125303430559924288) (lf 57730333745221) (lf 57730333745221)) (node (lf 123710025179345) (lf 7674674271766769500168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 7969885253729721565240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 9076897081329353392216) (lf 11074183301)) (node (lf 925761) (lf 1134990677303492632) (lf 925761) (lf 925761)) (node (lf 12322920481182758551566) (lf 1130511268005314572) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15638257865) (lf 8707800029585975410702) (lf 15638257865) (lf 15638257865))) (node (node (lf 95667109314694) (lf 1135014320024813612) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 810743595673223214) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 1130517866820010022) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 9076870023447705403414) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301641) (lf 105564055928896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 900818889037381684) (lf 1728707) (lf 1728707)) (node (lf 119311307448473) (lf 78074452492296) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249042656) (lf 135255768875116) (lf 17249042656) (lf 17249042656))) (node (node (lf 12282290311) (lf 7084324427007554584600) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906183) (lf 1008911877164236864) (lf 128107668906183) (lf 128107668906183)) (node (lf 876611) (lf 1153030365385375752) (lf 876611) (lf 876611)) (node (lf 3440961) (lf 7674737355146901635140) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 7822230229749414133804) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965261) (lf 1130534357884059662) (lf 7583965261) (lf 7583965261)) (node (lf 68726792233005) (lf 101165002326036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 1135014320159031342) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 12618104419557713788950) (lf 1130538758749208632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974935) (lf 114360350015526) (lf 974935) (lf 974935))) (node (node (lf 119309428007063) (lf 109964249923656) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412670172896167502018) (lf 864791189248278582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827019) (lf 7305586267904576503816) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 127554490237064) (lf 7895990173451506008088) (lf 127554490237064) (lf 127554490237064)) (node (lf 8560262142083443769480) (lf 9298122893429356281928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8929278100447367282850) (lf 8781713103371979554824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375437) (lf 8707836088069808390212) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1153040265150922822) (lf 1335429)) (node (lf 130303739076749) (lf 864774696573861912) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1135024762163740750) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547813) (lf 8707908114877520871436) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1130531059885998102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 135249997512726) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 900827140072210486) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 1135002771931119662) (lf 1581245) (lf 1581245)) (node (lf 1777753) (lf 1130531063778312272) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 130855037943876) (lf 7852466233) (lf 7852466233))) (node (node (lf 19193315342) (lf 123158389325902) (lf 19193315342) (lf 19193315342)) (node (lf 48933166964805) (lf 963870383332311094) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353229) (lf 8707601867903835865096) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 9002947947960004640806) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 1153049061915164752) (lf 2483134469)) (node (lf 1071961176664260774) (lf 954846689524039704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863))) (node (node (lf 122887) (lf 900827139401121836) (lf 122887) (lf 122887)) (node (lf 9076653869361651925142) (lf 7896161321232462676012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 16846340214) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 9002902903167637831702) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 105564055650368) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231151800) (lf 819754095744565300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288969) (lf 1130534364192292972) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719069) (lf 17181573200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12148056197) (lf 117660831318102) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 954868679756595264) (lf 48933703852041) (lf 48933703852041)) (node (lf 141302345474265) (lf 7305793433487435923464) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244337) (lf 8707800052675719594040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1153051262549065832) (lf 1543577607)) (node (lf 12282405043) (lf 7379481350381815316524) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1130533258238197772) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960523) (lf 8707836058382994440206) (lf 7449960523) (lf 7449960523))) (node (node (lf 122889) (lf 819750794189783086) (lf 122889) (lf 122889)) (node (lf 12416639157) (lf 810743597954924590) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1130534359494672422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 107763145932836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945329673) (lf 1135012667535679552) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 98963563331636) (lf 55531042086981) (lf 55531042086981)) (node (lf 977398781112287384) (lf 5534689829625983565832) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17248813248) (lf 135256305746036) (lf 17248813248) (lf 17248813248))) (node (node (lf 12416508069) (lf 7822194189957278826520) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035269) (lf 7822338331533634011208) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 8781587002582412951560) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 8781541999571487998020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 774708756306296856) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096337) (lf 1130494775867523092) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 17181081620) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 900818886352986164) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 900815588220796974) (lf 1564851) (lf 1564851)) (node (lf 122610110881943) (lf 1130522266879852612) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 135251071254566) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007049) (lf 112163272900684) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670172895966150788) (lf 9298023804341949300790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056395) (lf 1153003977105915912) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 7674674288259443916838) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 963882476215320652) (lf 5302214667) (lf 5302214667)) (node (lf 7047258181) (lf 1153052355618258952) (lf 7047258181) (lf 7047258181)) (node (lf 3490125) (lf 1153049061109858372) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 9076870049835984470086) (lf 1335431)) (node (lf 1062944631225090188) (lf 864774698855563288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1008922872280514644) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944167) (lf 7305586271203111387150) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 107212585173016) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130538756467507222) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040935598) (lf 9076536757075279380502) (lf 16040935598) (lf 16040935598))) (node (node (lf 30238247673875) (lf 963870381587324982) (lf 30238247673875) (lf 30238247673875)) (node (lf 16980091061) (lf 9298113871936450363438) (lf 16980091061) (lf 16980091061)) (node (lf 48934106603545) (lf 1130538760359821392) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338057388088) (lf 118760544075846) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 417827) (lf 138551552344142) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 7527172407557188288576) (lf 57729796874311) (lf 57729796874311)) (node (lf 15034212566) (lf 7231871349203642138632) (lf 15034212566) (lf 15034212566)) (node (lf 3195173) (lf 1153040263003439142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 9076870055333542608976) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1134990677303214104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911015) (lf 7674728318260832927758) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 94563235029036) (lf 5301723147) (lf 5301723147)) (node (lf 1515577) (lf 963864885774172204) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 1130531060825522212) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 9076734915458884042774) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386017198226) (lf 954868679756505152) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 140750441906360) (lf 864790089736650804) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709622509781) (lf 140754334629998) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 134154915053656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 123152819290179) (lf 1368103) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 1135012667535769664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1013431976714764496) (lf 8707745983091911983112) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506487) (lf 9002983986652628320312) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 1153056760107286632) (lf 4764852231)) (node (lf 16308953267) (lf 7895990184446622285868) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 1130485979371716622) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435924489) (lf 918829992434565166) (lf 5435924489) (lf 5435924489)) (node (lf 12416639129) (lf 8264961095818015064110) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 1130511270958104632) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 129753378816036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573028832560988180) (lf 109956397858883) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681079912863791333380) (lf 954862084565925940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761931) (lf 7305577260705321746440) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847))) (node (node (lf 15637880999) (lf 9297933715856727310360) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 954873077803106376) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990887) (lf 8560262102494514708488) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209159) (lf 878301993096364056) (lf 40133852209159) (lf 40133852209159)) (node (lf 134702322458773) (lf 7896026213243641315372) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027423944) (lf 1130531059751780372) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930598572) (lf 1153030366190682132) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840614172431630340) (lf 107214463942708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056371) (lf 900815590502498350) (lf 2056371) (lf 2056371)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 114361557975096) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 972878684850667656) (lf 963882476215304259) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 98531217785703672605851654) (lf 900819988549009462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321741) (lf 107761266884616) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 7305793449980110340134) (lf 3457297) (lf 3457297))) (node (node (lf 15772016811) (lf 810731501045317656) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7896161338824648720460) (lf 15772246155) (lf 15772246155)) (node (lf 7315693605) (lf 7674485122781442850828) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 7969930297422576746566) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 9076734941847163109446) (lf 548869)) (node (lf 4094009381) (lf 7379517368183718068248) (lf 4094009381) (lf 4094009381)) (node (lf 59928820162629) (lf 963882477960216652) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 118756651761676) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 83568118751256) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 7527136367765052981292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8707908119275567382548) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1008905279020490804) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 8265060175009817395246) (lf 4362575917) (lf 4362575917)) (node (lf 135804116066455) (lf 1130531063107223622) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 135252279214136) (lf 7986913369) (lf 7986913369))) (node (node (lf 14765162636) (lf 1135019267223158860) (lf 14765162636) (lf 14765162636)) (node (lf 1035945575462789314) (lf 9298077847537477845046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 1153029267886997542) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3490145) (lf 8560262142076933308496) (lf 1335443)) (node (lf 3154436111) (lf 9298059816646293913624) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 1135030259722092640) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 101164599672846) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472331) (lf 810742501865848876) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 7896125292435443646508) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 16845946950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 9076626829067826954262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838921751) (lf 107214598438966) (lf 5838921751) (lf 5838921751)) (node (lf 12953575599) (lf 9298167915131978907694) (lf 12953575599) (lf 12953575599)) (node (lf 5973401625) (lf 1130537661385048152) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 17181491270) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 116555749425219) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 9298059838636526469184) (lf 48933703852101) (lf 48933703852101)) (node (lf 193520556802136) (lf 9002758780282980319240) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 9003056061838852423768) (lf 10000375941)) (node (lf 532525) (lf 9298122867041077215256) (lf 532525) (lf 532525)) (node (lf 61028197523471) (lf 140754333794312) (lf 61028197523471) (lf 61028197523471)) (node (lf 1908841) (lf 1153030365788028942) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 94565516730412) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1130504672680280102) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 1153040261929697302) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 13745439023113) (lf 1008911880586788928) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 119311441666201) (lf 76974940848136) (lf 119311441666201) (lf 119311441666201)) (node (lf 3129454) (lf 135255500439656) (lf 3129454) (lf 3129454))) (node (node (lf 12282355879) (lf 138551552344176) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013063) (lf 8265105220901695832128) (lf 119311039013063) (lf 119311039013063)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1153049060304551992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 1153056760912593012) (lf 10134560903)) (node (lf 64324987297813) (lf 7379508371979579588652) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 1130522263255973902) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930637) (lf 6789077440436839301140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 95668451278894) (lf 1543675923) (lf 1543675923)) (node (lf 864792845495992472) (lf 864786791201767470) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 101166210285606) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 963880284506996808) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111478853765) (lf 9298167918430513791028) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810635) (lf 82472499068936) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 1153030367264423972) (lf 3449251) (lf 3449251))) (node (node (lf 15637880969) (lf 7527055291976643887128) (lf 15637880969) (lf 15637880969)) (node (lf 7969930299079227113608) (lf 8265096218100487585864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925283) (lf 1153040260990173192) (lf 1925283) (lf 1925283)) (node (lf 3408201) (lf 9076734940747651481668) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 8781623065464292442182) (lf 1106053)) (node (lf 59926403915789) (lf 819738702581776408) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1135023662652096590) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 7674737324360576057356) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803497552822404) (lf 963853888912908312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 65424767508519) (lf 8265006130714777223212) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 1130512368188047382) (lf 16309215443) (lf 16309215443)) (node (lf 7584210991) (lf 114359276273686) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108257235077) (lf 1135006070465912884) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389107757) (lf 963865983540903982) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 1130538759688732742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986683961) (lf 118760409858116) (lf 7986683961) (lf 7986683961))) (node (node (lf 19193315342) (lf 117653516173379) (lf 19193315342) (lf 19193315342)) (node (lf 1035945575395639430) (lf 1135007169977630774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 7969930279830390702118) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 9076770976141740277840) (lf 1409359877)) (node (lf 105015105872015) (lf 8265060162915189489688) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 16845438984) (lf 121509793800333) (lf 121509793800333)) (node (lf 6912794663) (lf 118756785979406) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 864785697394393132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1008900880974069804) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 16846258284) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194641) (lf 9076680872263355498518) (lf 7584194641) (lf 7584194641))) (node (node (lf 100615582834823) (lf 900827140743299136) (lf 100615582834823) (lf 100615582834823)) (node (lf 175926223011896) (lf 819754093462863924) (lf 175926223011896) (lf 175926223011896)) (node (lf 5973385289) (lf 1130534363923857512) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585126035516) (lf 130855843250256) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 141302345490649) (lf 7969822176946659196936) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 9076689898154307928120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1153055659521900632) (lf 13221666949)) (node (lf 1369155863667130412) (lf 6641611587432091074604) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12322920481182758518798) (lf 1130512367516958732) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15638241481) (lf 8781587005880947834894) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739465) (lf 810743601377476654) (lf 1006739465) (lf 1006739465)) (node (lf 3825639449) (lf 7822230230848925761582) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 1130522264866586662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 9076897045045469675542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 105560633008192) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 123709622395033) (lf 6051171642093026263048) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249042624) (lf 17181802604) (lf 17249042624) (lf 17249042624))) (node (node (lf 100617059360903) (lf 7379472332187444281368) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 9298167925027583557696) (lf 119310502125705) (lf 119310502125705)) (node (lf 106994141370981130044981282) (lf 7969930263337716285448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 7969885260326791331908) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 7896017206044386557996) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 1130538755930636302) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630956) (lf 129752305074196) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 878301994975412276) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 864786793483468846) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 140754334187576) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 118758396592166) (lf 974903) (lf 974903))) (node (node (lf 101715094446217) (lf 1135017065582231619) (lf 101715094446217) (lf 101715094446217)) (node (lf 7822338331541218279556) (lf 7896071254737473241142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056415) (lf 7969669054559328321544) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 1153049058962374692) (lf 3383707) (lf 3383707))) (node (node (lf 1044936279761125512) (lf 8264925054926368129048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560262142083443753096) (lf 9298167929425630068808) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 9076770969544670511172) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 8707908146763358076998) (lf 1597573)) (node (lf 130304812884109) (lf 7822284261949826400280) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 123152819290190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 1153049057351761932) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 83570400190488) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245968695334) (lf 900814488709169196) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1744981) (lf 1130533258909286422) (lf 1744981) (lf 1744981)) (node (lf 16040935654) (lf 17181098006) (lf 16040935654) (lf 16040935654))) (node (node (lf 14295670933) (lf 107214598160438) (lf 14295670933) (lf 14295670933)) (node (lf 16980123837) (lf 7896161322331974303790) (lf 16980123837) (lf 16980123837)) (node (lf 53332287348821) (lf 1130533262801600592) (lf 53332287348821) (lf 53332287348821)) (node (lf 7047159865) (lf 135253084520516) (lf 7047159865) (lf 7047159865))) (node (node (lf 303139) (lf 7516831811) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1008906379606097974) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810637) (lf 8781388844198808289288) (lf 1810637) (lf 1810637)) (node (lf 3490079) (lf 1153035864956862502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 8781713142954398154832) (lf 4630618117)) (node (lf 1071952929991475342) (lf 963853888912998424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 1130512367248523272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831))) (node (node (lf 385039) (lf 918828892922937388) (lf 385039) (lf 385039)) (node (lf 9076626847213796245654) (lf 954857686519414828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 2097403) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1153030366324899862) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 105558351306816) (lf 118209782145159) (lf 118209782145159)) (node (lf 1153027620231151800) (lf 9297978767246163886132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332287234073) (lf 1130537662727225452) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224653533) (lf 127557845188696) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412773) (lf 1135024762163740739) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 963875879145553984) (lf 57729796874249) (lf 57729796874249)) (node (lf 141302345474257) (lf 7674728314962298044424) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 8781587028970692018232) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 1153052362060709992) (lf 2617319431)) (node (lf 12148170899) (lf 7527055302971760164908) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1130534357749841932) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 9076770939857856561166) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940873) (lf 878301994572759086) (lf 5435940873) (lf 5435940873)) (node (lf 101717107974297) (lf 819750794927980590) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834291348) (lf 1130537658029604902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 108862657576996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846101) (lf 1135014321366990912) (lf 48932092846101) (lf 48932092846101)) (node (lf 46734412128261) (lf 1135006070466002996) (lf 46734412128261) (lf 46734412128261)) (node (lf 1008925627905540248) (lf 6051198663690790535176) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304157438144) (lf 17181868148) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 11208532105) (lf 7895981166252251250712) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 8265060189303468556360) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 9002947931467330224136) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 9002902928456405270596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 878296495538143256) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 7084369473998944649260) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1130511268542185492) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590573) (lf 7969822183543728963604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801122323) (lf 900827139937992756) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564843) (lf 7822320302841473335342) (lf 1564843) (lf 1564843)) (node (lf 135804250415303) (lf 1130531062973005892) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 17181229094) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 828746454143238280) (lf 954875282128011340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 900819986267308086) (lf 1630279) (lf 1630279)) (node (lf 1126021967398977738) (lf 90169080578056) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3326217) (lf 7969822193439333613606) (lf 3326217) (lf 3326217))) (node (node (lf 11745468587) (lf 7084360455804573614104) (lf 11745468587) (lf 11745468587)) (node (lf 99740291179273090748661770) (lf 1008918473160114252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258149) (lf 1153055654153191432) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 1153051260133146692) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1153052359779008582) (lf 1597575)) (node (lf 1062952877763674252) (lf 9298023787849274884120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 9298167936022699835476) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986815079) (lf 7969669057857863204878) (lf 7986815079) (lf 7986815079))) (node (node (lf 909820592747806859) (lf 1134990677303123992) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802102669491) (lf 900814490990870572) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 16845668388) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040902830) (lf 7305658333195195957270) (lf 16040902830) (lf 16040902830))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 3691192343) (lf 3691192343)) (node (lf 1548461) (lf 8265105211006091182126) (lf 1548461) (lf 1548461)) (node (lf 6510288983) (lf 140754334384208) (lf 6510288983) (lf 6510288983)) (node (lf 1693417238545760312) (lf 127556637229126) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1351843) (lf 963886874261880899) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 900825483825446976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 8707908129171172032550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 1153052360450097232) (lf 9463472261)) (node (lf 4362461229) (lf 7896161310237346398232) (lf 4362461229) (lf 4362461229)) (node (lf 8707854109071898083468) (lf 1130533257969762312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781959) (lf 7674737325460087685134) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 107213927071788) (lf 43433863536651) (lf 43433863536651)) (node (lf 35737953558581) (lf 9298122878036193493036) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1130533259848810532) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 1153035863883120662) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026202252887867526) (lf 954870336271843392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 119311441764553) (lf 1130538762775740532) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513899808129212) (lf 135254426697816) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10846928735012479320070) (lf 123158389456992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 7896161332227578953792) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214564942040) (lf 9002893888271801679880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522871) (lf 9076770962947600744504) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 1153052362329145452) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 16845488142) (lf 5436465225) (lf 5436465225)) (node (lf 15772246187) (lf 9003083042754686468110) (lf 15772246187) (lf 15772246187))) (node (node (lf 663565) (lf 95668451000366) (lf 663565) (lf 663565)) (node (lf 12953526453) (lf 819750797209681966) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254295) (lf 1130512370469748792) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513849524) (lf 130852890460196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330573028832560988168) (lf 109964249645128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115941660810297348) (lf 9298113875234985246772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 7969660047360073564168) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 1153029267752779812) (lf 3260675) (lf 3260675))) (node (node (lf 15637733513) (lf 6641611576436974796824) (lf 15637733513) (lf 15637733513)) (node (lf 128107668971721) (lf 963880277192065096) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892547) (lf 8707836055084459556872) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 864780748853870616) (lf 4899151881) (lf 4899151881)) (node (lf 6936804533563976614036) (lf 8264961094718503436332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034097868) (lf 1130534358286712852) (lf 15034097868) (lf 15034097868)) (node (lf 1067481769849749676) (lf 8707800032884510294036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 954862087988478004) (lf 10268876947) (lf 10268876947)) (node (lf 2056363) (lf 9298059828740921819182) (lf 2056363) (lf 2056363)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 118759604551736) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850651272) (lf 1008918473160097859) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 98531217821732469624815622) (lf 918834384776822838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389402717) (lf 108860778528776) (lf 8389402717) (lf 8389402717)) (node (lf 3522835) (lf 7674728331454972461094) (lf 3522835) (lf 3522835))) (node (node (lf 15771984011) (lf 7822230218754297856024) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 8265096220299510841420) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852564549) (lf 7969669056758351577100) (lf 7852564549) (lf 7852564549)) (node (lf 3375445) (lf 8560226107782356140102) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 1153035867104346182) (lf 548871)) (node (lf 3020201997) (lf 819738700300075032) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1008918474234003532) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 107212584894488) (lf 10268778629) (lf 10268778629)) (node (lf 1499191) (lf 864785691690139692) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 1130494776001740822) (lf 5704933395) (lf 5704933395)) (node (lf 7584211051) (lf 1153049057888632852) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268876933) (lf 98966986162228) (lf 10268876933) (lf 10268876933)) (node (lf 8389140541) (lf 918829989012013102) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061571270) (lf 1130533262130511942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 17181376568) (lf 7986913337) (lf 7986913337))) (node (node (lf 14765490324) (lf 1135019264605519939) (lf 14765490324) (lf 14765490324)) (node (lf 963880284776317062) (lf 963870381587415094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305037) (lf 134149546344456) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 7674737338654227218470) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8707836094666878156880) (lf 1597587)) (node (lf 7449468967) (lf 918817892102406168) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1130480481410842632) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 107761669537806) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 878300894926897196) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 918828889500385324) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 16846028880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 1153022669743390742) (lf 7584211049) (lf 7584211049))) (node (node (lf 84023517546404981246148614) (lf 1135007169977540662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292335) (lf 1135002771931398190) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332425) (lf 1130538760896692312) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436585663037532) (lf 118761215164496) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10773348927599370608674) (lf 116561319690324) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 918839882334961728) (lf 57729796874309) (lf 57729796874309)) (node (lf 193520556802128) (lf 1153012773199069192) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 1153029269094957112) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 9076843038133824847960) (lf 11074117765)) (node (lf 7583834157) (lf 1008889886931681304) (lf 7583834157) (lf 7583834157)) (node (lf 12322920481182758551622) (lf 16845471756) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584161865) (lf 7969930266636251168782) (lf 7584161865) (lf 7584161865))) (node (node (lf 11678113930) (lf 107213927350316) (lf 11678113930) (lf 11678113930)) (node (lf 3825655833) (lf 7379508373079091216430) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206549) (lf 1130511269750145062) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 8707908120375079010326) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301653) (lf 1008911876090257472) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630403) (lf 7822320306140008218676) (lf 1630403) (lf 1630403)) (node (lf 123709622493385) (lf 7674476113383164837896) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636552814) (lf 17181769832) (lf 25636552814) (lf 25636552814))) (node (node (lf 11745419399) (lf 6420241640352802766872) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 963875880890449984) (lf 128107132035271) (lf 128107132035271)) (node (lf 827427) (lf 8707754990291166740488) (lf 827427) (lf 827427)) (node (lf 3375425) (lf 9076897063737167347768) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1130531059349127182) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 7969669061156398088212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10109185075051545919507) (lf 95665028358190) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 12618104419557713788998) (lf 1130534360702631992) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974963) (lf 107763280150566) (lf 974963) (lf 974963))) (node (node (lf 101715094462601) (lf 109962102440008) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 1135006070466281524) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056413) (lf 6124994647185017716744) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 9076770951952484466724) (lf 3482023) (lf 3482023))) (node (node (lf 101166211170440) (lf 783709903281045528) (lf 101166211170440) (lf 101166211170440)) (node (lf 8560226109437932765320) (lf 9298113886230101524552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 1153035866970128452) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 9002983994349209714758) (lf 1138821)) (node (lf 95119232770189) (lf 7379562404179991855128) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1008923970718318670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 8707836057283482812428) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 963877532842246168) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 864785693971841068) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130517865746268182) (lf 14430134419) (lf 14430134419)) (node (lf 7449960527) (lf 118757322850326) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559221) (lf 1008901980485697582) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061472918) (lf 140754334302278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597337) (lf 127556503011396) (lf 7852597337) (lf 7852597337))) (node (node (lf 2342934) (lf 117660831105102) (lf 2342934) (lf 2342934)) (node (lf 1646665) (lf 954863184077553718) (lf 1646665) (lf 1646665)) (node (lf 16980353237) (lf 7305649318299359805448) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 8707800042780114944038) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 1153040265822011472) (lf 2483101701)) (node (lf 131403384938639) (lf 918817894384107544) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 94565516820524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 16846274670) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161873) (lf 7674737329858134196246) (lf 7584161873) (lf 7584161873))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 141300197744825) (lf 7896026217641687826484) (lf 141300197744825) (lf 141300197744825)) (node (lf 48933972287513) (lf 1130537662458789992) (lf 48933972287513) (lf 48933972287513)) (node (lf 14020088509751603462204) (lf 134154378182736) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12148121765) (lf 1008923970718318659) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 918839884616663104) (lf 57729259970569) (lf 57729259970569)) (node (lf 141302345490641) (lf 8560117987306438590472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 1153030368606601272) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 1153056759033544792) (lf 13221798021)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 128108541542600) (lf 1153035863346249742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 122893) (lf 878300895061114926) (lf 122893) (lf 122893)) (node (lf 4362543129) (lf 7896017207143898185774) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406036) (lf 1130531060959739942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 1153056754604359702) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846103) (lf 107215269527616) (lf 48932092846103) (lf 48932092846103)) (node (lf 46734412161093) (lf 918833285265195060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008925627905638600) (lf 7674485120582419595272) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304157438144) (lf 135255903092846) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 127005875364007) (lf 7527046284777389129752) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1135012667536048192) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 1130485979774369812) (lf 6510223433) (lf 6510223433)) (node (lf 110016382146554406048989228) (lf 134150351650836) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 119311441748119) (lf 1130512371275055172) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 130853024677926) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280490633) (lf 1135017070347386952) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412634141899923931268) (lf 8265006136212335362102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728715) (lf 8707538817509052563464) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 1153052357497307172) (lf 3178761) (lf 3178761))) (node (node (lf 127555698213000) (lf 783709905562746904) (lf 127555698213000) (lf 127555698213000)) (node (lf 5302231115) (lf 1135017065582559304) (lf 5302231115) (lf 5302231115)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (node (lf 3440973) (lf 1153040265016705092) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1153049061244076102) (lf 1138823)) (node (lf 846771849111306380) (lf 7896071238244798824472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1135030259721961550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9003074085041038983332) (lf 1153002877996924942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 89620399128600) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695318) (lf 7822320301741961707564) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 64327135158341) (lf 1130534358420930582) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 7305649325995941199894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 954863182198366262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 8265096203806836424750) (lf 12685058221) (lf 12685058221)) (node (lf 48934106603593) (lf 1130534362313244752) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862825560) (lf 17181474884) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 319523) (lf 13087146062) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 2072797) (lf 9002749773083725561864) (lf 2072797) (lf 2072797)) (node (lf 3522847) (lf 8707836071577133973542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 9003074071839315427408) (lf 2483200005)) (node (lf 1071961176664260750) (lf 1008889885857792024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 1130517864806744072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577847527) (lf 17181032462) (lf 16577847527) (lf 16577847527))) (node (node (lf 647183) (lf 918841537910636588) (lf 647183) (lf 647183)) (node (lf 9076653869361651826838) (lf 9298113870836938735660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 1130494776941264932) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 7969930271034297679894) (lf 16443662515) (lf 16443662515))) (node (node (lf 819738705199775878) (lf 107215269249088) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140750441922748) (lf 7379562419573154644020) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510288921) (lf 1130537662861443182) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653501) (lf 129756868477016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1008911876090347584) (lf 57730333745161) (lf 57730333745161)) (node (lf 141302345441489) (lf 7969876220142187741192) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 1153035866164822072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 9076897090125446414440) (lf 4764803079)) (node (lf 16308936883) (lf 783720898397323308) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 1130537656284774412) (lf 5436465229) (lf 5436465229)) (node (lf 15906726091) (lf 1153040261392826382) (lf 15906726091) (lf 15906726091))) (node (node (lf 663567) (lf 864786796906020910) (lf 663567) (lf 663567)) (node (lf 12953526455) (lf 7822239238048180518958) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 114360215797796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48932092846089) (lf 918844286085726280) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115943860034904130) (lf 7896161325630509187124) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1008925627771322520) (lf 6124985639985762959368) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3187075) (lf 17181884534) (lf 3187075) (lf 3187075))) (node (node (lf 15637733541) (lf 8264916047727113371672) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906181) (lf 918844282663174216) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876131) (lf 9076734907762302648328) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 9076689904751377694788) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 783715955561054232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 7379517379178834346028) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1130512368053829652) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127393965) (lf 1153022669609173012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 918833290969448500) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056383) (lf 7896107279136445759534) (lf 2056383) (lf 2056383)) (node (lf 119311441649815) (lf 1130533261996294212) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 107764488110136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 972861642219094152) (lf 954875276826345539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 47834058006599) (lf 7896107283534492270646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810525) (lf 91268592222216) (lf 1810525) (lf 1810525)) (node (lf 3457291) (lf 9076626837863919976486) (lf 3457291) (lf 3457291))) (node (node (lf 11611234443) (lf 7379508360984463310872) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 112157702864972) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 1153056753664835592) (lf 7852630117) (lf 7852630117)) (node (lf 3408207) (lf 1153052359644790852) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 9076897071433748742214) (lf 1204363)) (node (lf 1062952877763625100) (lf 7822320290746845429784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 1135023662652325972) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274567) (lf 9076473702282449567758) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 1135014318682636312) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 9298059827641410191404) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 16845684774) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 7969741119849947774998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838675991) (lf 1008906378532118582) (lf 5838675991) (lf 5838675991)) (node (lf 16980091053) (lf 963865985285799982) (lf 16980091053) (lf 16980091053)) (node (lf 53332287348761) (lf 1130531064315183192) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072827) (lf 129755660517446) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 7896107289032050409536) (lf 57730333745223) (lf 57730333745223)) (node (lf 53332555800657) (lf 7674593206973476683784) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260709) (lf 1153049059096592422) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 1153055658985029712) (lf 10000343173)) (node (lf 385069) (lf 954846691403137048) (lf 385069) (lf 385069)) (node (lf 61028331806791) (lf 1130534357481406472) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781927) (lf 7969885230639977381902) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 954857684640227372) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813337) (lf 1008900882047959084) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 8707836062781040951318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386017198214) (lf 963875884313002048) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 119311441764505) (lf 140754334679156) (lf 119311441764505) (lf 119311441764505)) (node (lf 9335178535360133824700) (lf 17181638744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912193109418018) (lf 1135030259721961539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119310502125765) (lf 8265096213702441074752) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153045214564942032) (lf 1153029265873731592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 1153040264211398712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 1153055660864077932) (lf 4764917767)) (node (lf 1482805) (lf 783720900679024684) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 1130494775464869902) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 1153052356020912142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663561) (lf 95662746656814) (lf 663561) (lf 663561)) (node (lf 106115288703129) (lf 9297978763947629002798) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426781003847) (lf 1130517868027969592) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 134151425392676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560971784) (lf 954873077803057219) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115943859833552900) (lf 8265105214304626065460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 190221686292554) (lf 8707529810309797806088) (lf 190221686292554) (lf 190221686292554)) (node (lf 3293443) (lf 7969885242734605287460) (lf 3293443) (lf 3293443))) (node (node (lf 12416491657) (lf 6715398552731947221016) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013001) (lf 1008916274136858696) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892515) (lf 8781623031379431981064) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 8707800059272789360708) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143286557491204) (lf 878307490654584856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759972) (lf 819749697698054188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097864) (lf 1130537656821645332) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930401964) (lf 1153035863748902932) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 954862082686738484) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004373065187498) (lf 918829986730311726) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 135804116164759) (lf 140754334285892) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805122822326) (lf 127555697705016) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12684796045) (lf 112161125695564) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768159698950) (lf 7896125297933001785398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241820749) (lf 114358336749576) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 7969876236634862157862) (lf 3195157) (lf 3195157))) (node (node (lf 8633859947400709554314) (lf 8264952076524132401176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 954875278705459276) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 9076473701182937939980) (lf 7852564517) (lf 7852564517)) (node (lf 3391829) (lf 8707800060372300988486) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 8560262136579375169606) (lf 548883)) (node (lf 7315234853) (lf 7896026202248525037592) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 1135019264605814860) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 135249326424076) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 954846689523949592) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772796967) (lf 7822284272944942678060) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 1130504671606538262) (lf 14430150867) (lf 14430150867)) (node (lf 7584211047) (lf 101165136543766) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 98963563241524) (lf 12147957909) (lf 12147957909)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 108864805060676) (lf 7986815065) (lf 7986815065))) (node (node (lf 14765490316) (lf 1135019269370642508) (lf 14765490316) (lf 14765490316)) (node (lf 1035937878814244998) (lf 1008906378532208694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980386013) (lf 135249057988616) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 7969885243834116915238) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8781623070961850581072) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 7822338305145354944536) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323533) (lf 1130481580922486792) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798663) (lf 108861181181966) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 819749701120606252) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418983) (lf 954857684640317484) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 16846094424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 7305793441184017317910) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615582834835) (lf 1135014320695902262) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565935550638) (lf 7084369478396991160372) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510288981) (lf 140754334449752) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585663037500) (lf 127557308317776) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10773348923200854310916) (lf 1135023665269669972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 7822338327135587500096) (lf 44535120437257) (lf 44535120437257)) (node (lf 193520556769360) (lf 7231952413996934955016) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227943) (lf 7674737348549831868472) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 1153049062452035672) (lf 13221601413)) (node (lf 925741) (lf 9298167903037351002136) (lf 925741) (lf 925741)) (node (lf 12322785372643846045710) (lf 1130493675819008012) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13282160193960349040712) (lf 8560226076996030562318) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11678113926) (lf 1135001675037114412) (lf 11678113926) (lf 11678113926)) (node (lf 35737953542169) (lf 7527082325669036064814) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 1153049058022850582) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945346069) (lf 1008913531800387648) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 123709622493337) (lf 8707493781512778776584) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224555201) (lf 134156257230956) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503581351) (lf 6715389545532692463640) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 9298122889031309770816) (lf 114912455614601) (lf 114912455614601)) (node (lf 876647) (lf 9002902895471056437256) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 1153055657374416952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 810742496161595436) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 1130533258372415502) (lf 6510223437) (lf 6510223437)) (node (lf 62129722466349) (lf 1153003977911222292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 107214061568046) (lf 10134659219) (lf 10134659219)) (node (lf 172627352502314) (lf 7896071250339426730030) (lf 172627352502314) (lf 172627352502314)) (node (lf 12617969311018801217558) (lf 1130537659237564472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 974951) (lf 108862791794726) (lf 974951) (lf 974951))) (node (node (lf 119307280507017) (lf 109958679560259) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827027) (lf 6789077433839769534472) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 1153040262869221412) (lf 3514795) (lf 3514795))) (node (node (lf 127555698213028) (lf 7822203197156533583896) (lf 127555698213028) (lf 127555698213028)) (node (lf 8560262138234951729288) (lf 963880278936961096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990819) (lf 1153049057083326472) (lf 1990819) (lf 1990819)) (node (lf 3293515) (lf 8560262135479863541828) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 9076770970644182138950) (lf 1204357)) (node (lf 130303739125901) (lf 7527136356769936703512) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 117655261069390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 1153040261258608652) (lf 16443547845) (lf 16443547845))) (node (node (lf 9814001136676590682123) (lf 1008889885857701912) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 30239992635415) (lf 9298023798844391161900) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 1130522263792844822) (lf 16309182611) (lf 16309182611)) (node (lf 7449731119) (lf 129752439291926) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925125) (lf 864791194952532022) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 95665028448302) (lf 12953559213) (lf 12953559213)) (node (lf 9076798001593970114710) (lf 1130522267685158992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597305) (lf 129755526299716) (lf 7852597305) (lf 7852597305))) (node (node (lf 2342926) (lf 123151745400899) (lf 2342926) (lf 2342926)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810645) (lf 7969732104954111623176) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 8781587019075087368230) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 8707908152260916215888) (lf 4630585349)) (node (lf 855780147877691534) (lf 9298077831044803428376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629901) (lf 1130494775062216712) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577798375) (lf 130851414065166) (lf 16577798375) (lf 16577798375))) (node (node (lf 122891) (lf 900814488306475052) (lf 122891) (lf 122891)) (node (lf 9076653869361651925158) (lf 1135001672419491884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 16846323828) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 7969885235038023893014) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 918841539252813888) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115624304824) (lf 8264961099116549947444) (lf 106115624304824) (lf 106115624304824)) (node (lf 5973385241) (lf 1130538761970434152) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719085) (lf 135253889826896) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611185285) (lf 117655261069379) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 9298077853035035983936) (lf 57730333810761) (lf 57730333810761)) (node (lf 123709890961617) (lf 1153022668803866632) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 8560226100085774745656) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9003074085033454960744) (lf 1105927)) (node (lf 3691421747) (lf 7084333445201925619756) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 1130522263121756172) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 8560262105793049591822) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 819750800632234030) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719541) (lf 8264952088618760306734) (lf 106115288719541) (lf 106115288719541)) (node (lf 9002984002601856041108) (lf 1130533259983028262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 101166076067876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734143692805) (lf 7822338320538517733428) (lf 46734143692805) (lf 46734143692805)) (node (lf 1008925627905638552) (lf 8707502788712033533960) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 17181818990) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322024707295297670) (lf 774702704026288152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 918844280381472840) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 810742498443296812) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 1130493676355878932) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639725) (lf 135249863294996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 945853788350218387) (lf 878307492533633076) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056381) (lf 7527172397661583638574) (lf 2056381) (lf 2056381)) (node (lf 122610110881991) (lf 1130517868833275972) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 134151559610406) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007061) (lf 112155421147203) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670170696942895236) (lf 864791191529979958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056403) (lf 9076473698983914684424) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 1153055656032239652) (lf 3211529) (lf 3211529))) (node (node (lf 127555698196616) (lf 9297942723055982067736) (lf 127555698196616) (lf 127555698196616)) (node (lf 7181279307) (lf 954875276826361932) (lf 7181279307) (lf 7181279307)) (node (lf 7852597349) (lf 9003083039456151584776) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 8707908145663846449220) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1153051260267364422) (lf 1204359)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 138546787516494) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 82472901722126) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 83570400452632) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 7896107278036934131756) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1130537656955863062) (lf 64327403610181) (lf 64327403610181)) (node (lf 131407344877742) (lf 7969732112650693017622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 954858786031042606) (lf 1548469) (lf 1548469)) (node (lf 5973401685) (lf 1130537660848177232) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862694456) (lf 114362497499206) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 138546787237955) (lf 352291) (lf 352291)) (node (lf 48933703852103) (lf 1135007169977909302) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321431) (lf 1153011673687425032) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 9076770953051996094502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1153051260938453072) (lf 4630683653)) (node (lf 1071961176664227982) (lf 83570400542744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 1130522262853320712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911047) (lf 7674593210272011567118) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 94563234840611) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237829) (lf 1130511269615927332) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 8707800033984021921814) (lf 16577880275) (lf 16577880275))) (node (node (lf 963853893275631750) (lf 954868685058244672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140750441922744) (lf 7527136372163099492404) (lf 140750441922744) (lf 140750441922744)) (node (lf 5973286937) (lf 1130538762373087342) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527037) (lf 130856380121176) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 123156241973344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 105560633098304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445746397716005191888) (lf 8560172030501967134728) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 8560262128882793775160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 1153055660595642472) (lf 2617368583)) (node (lf 12282388627) (lf 7822203208151649861676) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1130538755796418572) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 106505) (lf 900827139535339566) (lf 106505) (lf 106505)) (node (lf 106115288719513) (lf 7896026214343152943150) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254343) (lf 140754334040102) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980628) (lf 118758262374436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330573011789929414664) (lf 918844280247222339) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926090784102505085681668) (lf 8265096207105371308084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761939) (lf 6789068426640514777096) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 1153012775078117412) (lf 3195139) (lf 3195139))) (node (node (lf 12416508041) (lf 774702706307989528) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 9298077857433082495048) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925351) (lf 1153035862943596552) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 1153030369411907652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 878300893584719896) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 819749695416352812) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130522263658627092) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598604) (lf 7674737328758622568468) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182836929063844724740) (lf 98961281540148) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 108863999754296) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667668) (lf 954875284275494988) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 56630687899719) (lf 8265042165009354391606) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510321749) (lf 101164197019656) (lf 6510321749) (lf 6510321749)) (node (lf 3490059) (lf 1153022670817132582) (lf 3490059) (lf 3490059))) (node (node (lf 11745452171) (lf 7527082313574408159256) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1135019264605536332) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 1153055658179723332) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1153055658313941062) (lf 1335435)) (node (lf 1433647) (lf 8265042148516679974936) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1008923971792142422) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 783720904101576748) (lf 5167751181) (lf 5167751181)) (node (lf 135802505339063) (lf 918828887218683948) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 16845832248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 7305739397988488773654) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447000599) (lf 100066497790006) (lf 47832447000599) (lf 47832447000599)) (node (lf 2072765) (lf 9298122879135705120814) (lf 2072765) (lf 2072765)) (node (lf 5973401673) (lf 1130533263338471512) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 130855172161606) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1008922871206674499) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 8265042170506912530496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401323098192) (lf 7969741112153366380552) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309861) (lf 1153056755678101542) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 1153056758496673872) (lf 11074084997)) (node (lf 532527) (lf 8265105198911463276568) (lf 532527) (lf 532527)) (node (lf 44535523106831) (lf 1130537656016338952) (lf 44535523106831) (lf 44535523106831)) (node (lf 15503777959) (lf 8560181040999756775438) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 1008913530458210348) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 1130537657895387172) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 9002983967960930648086) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 963875879145463872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 123709622509769) (lf 140754334695542) (lf 123709622509769) (lf 123709622509769)) (node (lf 25636552814) (lf 129757942218856) (lf 25636552814) (lf 25636552814))) (node (node (lf 10847144907794593103878) (lf 138549404860528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 954868681635692608) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153045214564909264) (lf 7674737322161552801800) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473723) (lf 9003056044246666379320) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 1153055660998295662) (lf 4765048839)) (node (lf 31339638464533) (lf 9297942734051098345516) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 1130512367651176462) (lf 6510223439) (lf 6510223439)) (node (lf 1941613) (lf 1153056754067488782) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080049508360) (lf 107214061289518) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416622745) (lf 7379562416274619760686) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1130522266074546232) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 135250937036836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84122774184073) (lf 954873085252239432) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 963869283820683316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 8781316786604770230280) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935))) (node (node (lf 15637880997) (lf 7084333434206809341976) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 109958679609416) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 9002983960264349253640) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 8781587035567761784900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778631) (lf 900803493190197272) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424759956) (lf 9297978762848117375020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 1130538756333289492) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298226494919463764140) (lf 8707836061681529323540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 954870335466537012) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 1130517868967493702) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 129754720993336) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14832279693) (lf 112157702848579) (lf 14832279693) (lf 14832279693)) (node (lf 127008023060679) (lf 8265060179407863906358) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389369941) (lf 118756383326216) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 8707745999584586399782) (lf 3277077) (lf 3277077))) (node (node (lf 1417261) (lf 810731503327019032) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9298113888429124780108) (lf 59928551710789) (lf 59928551710789)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 8781587036667273412678) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p30549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa8dbc09101551bf638e874c8df31be42ec86fca36b091c4ea51b38cea1d22081c1032351073e0ce863d039d443e191910ea36316242dc51af85e6085a2e0cae904822f222dfc5c10abe16fa3e0c86f05ce1f3c3e051ad852a21a43dbc84f0f6d123e1a185d1091e0dc42c78103099946ae1a1860f06e2163c2638184a353163c0c251a78b9a1a528d2c6f70dea0aac28351a3812203028d0c19f03ea009a8cfc62d0d25467614581c0a3370c8c1975199803217a28cbc62b06f30cf41bc4fc59f8a1c3c3868fba9f8b3f143899048a32b18dc3495193867a017c1bd519180a6017c6e3518f84a20bf27dbc7050e063eda8c6c19d0c7217a28c5c6390d251e663cc88550edd1ec642587b0a313191c0df91878ece20c23d7c8530f5d218e43188650ff546163808d18a3070ecc1cc8c32a30307cc117517f893e21743ffc84f0ffd45f61a183d722f701041b751678bd21c7c35b857284d71824397867704d610b48b38678a2f30f543265177859a0b145b74859858a0b345b341ab832643c40d5476190b21d8440e85a2909b217438b87638ec621328bac57b0e490d6619d8358a2e7214c3ec51718326069a8b7c063011545b61178696a2d70c2439344ad8c5a1932135d16b0c121cbc33c86770e5e1d242d885ab0e960c3c30484ad086615c434c90e5211e435c0f9826a895b182420f90ef0dae1b64256857305ea41da8b5c6090e5e19e433b874b0e920c3c2c291670b72083c2b5869921ca423c86b826b8db209ac17e5169867617c41d28358a2cf1d2c187869921ca423c86b81f30db209cc10a516584be17cc01a81a89c03380406d80cd1c5138066fb80d51c01458e36a8738a2c30fb42bc840ea2bf046c0c6515d817a063a8adc6d10d9a17a239fc6e90e7d456618586690e55105641188250f95104620885590829455e87b878e8e77164439d43398e3a1ce439d86b10c1217a219bc33905d20cda8aac04b06d51d6600e801701811d5e00487590ead454e04a841901550e2e038838aa2a316948a7c743229b41e440d4787909e1e1a1c5c3450a0618ec1c5514b8c0a0da2260c5f3034d12c625884c10ae544de15591369eeb096417e4f739ee61c1c7ba51498e261c247cb514784a20aba8a2c04b0229450e073813aa283121c2b9513f83e608523bec8550ef920f6429883ca27b31a42b9513b8c2601341b647d590321f5289cc8550f3144de35886faa26b0f14899c631225144c607482fca25f039c896c04904f204523d0c4f30df51d7e3af87a0a257025c0604385868a0e12894c345070d447e31b863f0461444e1a2911e8ed31e542d28769104d1e2e889878aa24f1a0c11a5125888e448e3b28790a133007409a47f7a1321fda890c6530d25447e31f8386a23b06740e7511b81ce04d288cc4730b71445e2c4906ca22b0c6c833511390ca206a085c1110206009a07fc0ff0216009a888c5df0db1443e0f98234a0cf163c833510d8b16132a885c63b22130d141c55107a1f21692882c3450c7e0e2a881c19d0c7e073a880c311066943fe2c2847308651fce43287f28eff210c3bf483b909620ea87ec587063243ee38e873a8fa721543e947658eca1fda87cd0891039202e412880aa1ef1d8c40350f58b2643ce1888186a1e31f5440c879ea1db0c3c865506f8b2641ba84ec595213943863e988551065427618f81868f671b1c18487288d371a6c2398585213a1d1c3d94a7586220cba531c6530cf11ece188832f057243b483b82d5048e41bc0c290e114c61ecc53a50ed86220cbc15c907705aa43b2877c71f0d6615ca876cbed16922de40c287b38d8e0c24375824f01e21d04132886310ca1eca875c1f3046143a6317864ca1cf173437b50e58bb2177c34950e38b9a173c34950e1848e2a7286fc6350ded43763a090dba0f2215a86cc6890e7d435e187832ea1ab0b8419750c585ba41d284ec4730b0a431484e50d3856e434617b8238a18b41bc86250cf814e061a866c19f03420bf2864d0c90655432e0f9821aa19341c43a150c78f46214c3e850c58492430e1218a9aa1831c143818efaa17f0fdc2b950bd8e3a0c7433a873ca1771c0c3808f32a17342ac19550b7835a0c5410a50b5860a0c0c54e50b3868e0d242b950b18a2e120c25150af890613a2856c25103e60c5417e50aba1121f1a4fac2cd059227d2854c317214f041c0c250a5830e060c18b8114a147093c14a50a185b205e284fc6030c994246307836e8f271e5c3b3c8530f451a6e239909104921d9a34cc6990bae1a6a3b3cbdf016a063c3c9876710da1d0c3a0868f0dd62be41928b78a12342445d08bdf06420c8c5bc80c515f21a3c05a86eb1c5e38cc31a869aa123420c19180c72121420e5cd80c7816a420a062c0c5002a031a84ecba120de091c54047cd8ed21f3284dc6890dd61cfa414c24115bd1d563aa88290b954266424886aa12f08f454d50958d161d0a849c6890e8542461208af0a11f0c8c3a5508d81ce009a845c4870999422642d8858a10f1f14842c8650f15420e34490818e8641fe0c7907d90da41ee4128792a0f32194431476b90c621ac3b5876510ae1fdc3958559089141de16d9075861a0cba839c315042d41c643188650f8941be054906d8636061a835c45d0b4941a62ef85cf063e16540c290670e7a041c36e506782120612832c08902f5) (ReplayFast.packedGroup 6 0x48d28c3d187246949be30e8378a483015c111923b8c3e06fa91ac5f10c8d489e8cb9203a40248328f9c40522d141a68349196a34b182c1b651898d5a1aac7b45179864629d28b1d2730c56088c8345161a1c612b28a4d0e524c1433e2c48182a0d31f7c3d681be871318fc1c44fb78c7a46927b9c61f231121962f69240891f003c247426b8ca609aa42dd1491ee5213e390906890930d0c937482f82de480a416c6a12475209602992088b8b016c2e2482380be489a40cc33d23e5205e02f9234902b1c047db44c183261302409c71d22c520462289160901f18148bc47cf8b26433a0d2c193034906a60c981a886ab0cec1aa435786760d5a1aec33b06b906ee0ca81ba86f70cf41bd41bf832a06fa0dec19503790df619e837c81cb1f3c07247bb8f9e1eea3cac7cf0f291dde4128776811f20940474803904a208a3f8c82510051f0e41287f08f1320943c447738f861dca1f9c81907e51d7640c875c8fbb20643ee475b90921d6a3f7c8490fdd1f9642487e48ef321243bc47b5909e1ed23bac85b0ee91fae42d87ea8ef721943bd45cb905e172a406c82d0b95157640b855c8fcf20442ae47bf902615723bdc80d0ab91dde40a855c8eeb203c2ae43f38fce0fca173c7bf05cd03963bd80e4811f1ddc047475b8eea023a004c75b00111d763ae8008a3f71cbc30491faa4eb177c33c52738c56017c21f8378a4e318dc1c1523780b248da8eec53923b9483602f920ca4430e7c9104283868a0a0a8e6c19b2399069e2fc81a6a32f017c8cb473b8e3a1cea8aac34322a9435e19190d6a2970d0c8a546bd8e3e1af20fec19f03f90fee1a383fa836f066c0db436b86860daa1b8c34306e11976390865c8e731c7439c4389868a0e2212dc1a104b512461a484908e7b1c7439e436d86860db21b4c34306d120fe31d883ea20701cc881513b868644ea85ec591217949be212836ca4db0bdc17982ae843b121c282421984320bb410e523f878244a28f3c0672211210e02d8195247e210c8f3526b8c7644a2934c06724cf18dc89442b587960d1427982b4a4cb194c33b52258c164892856c3252159498e12e81148f5b1f0c3d64297852e0bf2930c6350de946260ca82250d4a462292fd1870c8d201e2ae880709d1497600680c2a4b747fc3235259851a138c5ba46818b261a028eac63b23a9495e40e87fd90b61ff2928c33d24a144160399104898703ac2b944b3898612ca92ac195045206fa1adc33b06b507060ca81c0a4a700ac0a8807ca4a313641bd51fd832a47f2927c4bd02de1542926c55d100f201c4278810a49702542b9524980da4422923c5f10c321a94323521f8c1e487a922c63d0de9490e32a8572906f20dc3b952418d52191a91fc0e3028e049227cc4ff09f10f2603883c8895f12bc2b9485580da468a41fc34500e2140c1c4482b8d22172c41f88551055479602d91e4a47b162c266484b8c620e1e1a28067070d20e642a88389083212c420523b841217dc205922aa3c701540a180e30522138c8f1920c908f1eb43e18846a417181490552398082022a905c4bd24151ef643287bd05cd0efe31883bea413065490452378c46110c1bc523585124832919c16d007a022a269c6b10ded133e267856109a5481e02f920686df0d0c1b752318b1e060a3d7c31103011e8e3d787a2a45f0bb411745c58b8a170c14481c0a44b0d0c0239224a45b09d425f86dc84df09bc13482fca40f481c900919c8427084c33c519d832a4672915c64f0cd947ae0718124879318c41a283c923d548a610f80c2a44f0cf414891f3241a480690087dca44b10b41b6442b885610742b943bf8c0a0efa27cc4f90ae5488e0978178a443015490342a98e5e1d2a153c2a705520bf290fc4c704ea1b7290ec19500a64676314919ca437194c33d43bf877e193290cc33b005e0d6a8a1c1612285485e3168696a4170d0c9055215a3f219da909c5010ae545ee0fc82fc8e6300bc8bd44c5898a1cc436b5211832a18a414881c0a41f1ac437a520b8096482a906c1950c560702905c3d506dd482611181bea40f0cf431384d706f5214e005801b0c1e12ec1b747d98fb20524429876d00f948163e987daa40712fc13a8114a40320643d544f18c6a1bfc2ef869c89db13c42768572a3ff45cc41851fd844a06fa8fdc67923f3177c36b517b867617ec24b835a8a1b0d141e0917a8a17142c2b3850ca22701cc88951f7890e14228bec60f097645f2848c343212147d614891eca3e7189c271837aa3e301f43b8c8190ee10ad631d806707110ace15982f1056947be01d91b6a2cb064c8b251ed832a479a8f5c4f5071147a60058136a3cf187c02d81c087070d141c151e5832a038c0a282890382478e09288438f521e0e4218782850701b41c3428185060bac14051e18e82477e83e818ca3bb160c8edc5970b71476608491d78b1e13328eac4f3070529c61e886e18c0a193209ec30506020c0c5384139827a005c09c46db8dc2174436d4681803a028c852467d8d02173c33e51d38d8e1b245e051d18306039c85251cf8e9616fa8e6c613036d472e0778026896712cc2b951c98d621b628e3c6b10c1e1b628e2c5870e95470e14f829b05f9470619282aca37f039c09b51bd8b9a173c34a4bf388c211c42348bf2906f1f0c41b41a7832600c410581a6a377039c08a51b98122)) (q (ReplayFast.packedGroup 6 0x16549e453db8c2206da9e5c595279508de0e281e4846708dc1798232a7b3042491853b3862e4eca9ebc1c305652ca616482c316514f5608484caa7a749b411853d1825a05e29e7c7cd0ab94f362c490a8a797041c9e4c31f03094f1e18f909d084e1cea9e2c74b0b754f0e2cb85410b712f9636386c917c94ebe2c393aea78315ec3d953bf81f603be24680eea1ab0c8c86a476b816a11843b5475b86261d1c3ad53bd862643ea9ddc3130e8e0cd29dcc2e114e94ede1709178a71f0c44953485da71e21729dac749066d1dae344876b21254ece0838180a7630c8c86253018c124c0433d53af8e8e43ea9d6c321065d4eae2c0872a8f831bac12787c10e814ea6150806f22350cce1868332a74f1c5c9978740a74b41f40c85127815a449a9d1c32114e94c662c19318a3530c448d453a1838608c29cfc311066545ae363916aa73b15dc293859ea7371844306873ca733149c251472d8cd216043965397863e43ea8acc58122b14e5618f906688270fb420953938b2e16f29c8c60924354e3e3ff84a2a71b072c8e0538b8eba2032953c321254d4e261908334a70f0b5419748638906145c37484a310c61d029c2d07926d94e0e83c9092a70309449bfc1ad04f54df6305836ea6f71b8c08b82b2a62f15fc38b93170e514de62c49117030a010c05080fb004d4dde0dc829284cb0c2413253758a8216fa9b9c60f06d94dc62c48184a6df1f34428536d8dd21d023dac8570f65099613287b510ba1ca29b5c2e100fe05e29b4c10704fd4d9e0d693650e5e085a9b2c1ad04f94d8e1879326a6c3121c283535f835a085a9aec2930f6e21a498f535b8dd21bac5ba53598b2e15042dd535787da11229aac06b004d4c462e89310a6a711e42df4b458d8a1b1c5a2535185aa435a9a7c85f1006167a9a6c6eb26624c7a8bad31f0d8a219c8449174a69715fc3d9534984ea1b6a9a3c313264d4d1628d85a6a0ff41fc3a053438c760e0a270c0bd0d1e11243fa87f90eca1dd43ca886b032213843a253418fee111299fc3ed26714cf63478742a67742243d953398e861fdc22451afa35e0cba99bc57f0d8a1ca299ac11303094cce86d8728a6631c5c997c76310d14cb686d931ea6571ddc43653298ffe127a993c32306694c9607893238b12489a990c6f10e814c7e3758740a63b159c26453198b2e4c6298dc2e1066d4c6629c85baa1bb1bac86e87b2a62f1d8c42e53158c760e1a3e1c7c310bd4c4e1fd8572a623177c33b5075859e41d2957c1170dc60ac274dc1c3045d366e3b284469ad316248794d658b12061a3bcc07107091d6e19082d706650fc63bc8790852f0c9414b823885cf0b9c1f8805f00ba35921f8c2e71b36016c6b442e780a2014c02a8e9a851f17fc968420382be46fa100c0e702c6010c957417f82fe15ca090c193067a1dbc3b691390ece45cc8b8920d06f20dec1018201051e0484173875707e21d6a846c06921194c3e31581be894f1dec3fd84a6a61b03a412d4f6580d63d92985c4bf22594c2611680c2a60f01b4933528f893a4a3a946c4d5050a4a32982c7650f7d4c0e30983cf10914c062ef86dca5e7184c97952638bfe498a97fca3708a2291297ec04706d54a261de92888a03140488452fb8be64b4297cc613009a0dc297bc02f00f94bd62ef85cf0db94bce026836ea5e30ff487052ef89de13ac2b940f981f206a2976c3bb1091496e25e91548d471864351843d24b54bae2ff835922e20ff40ff91b6a5d318141e88848a123012c8484849808e2122973c4130fde1efa8fec62523f94b8e13092e2a5cb17fc1ac52df8c624b7a971c5fd03514b8612882b08eff01a48f940f98efe03e296fc3c505054b7692e808aa5b71ab41cc8646a5b3059c8b752d7864241da96ac0570f26482292dd25b06f143861ac90e10c8d4b4e030809123e54b46018820522e14b3e01b825f03514b3602d828903814b2e27a9278a5931ffc3f352c784a20c9415852c58abe1422961c5cd22514b0609480eea57f0c8c83b52bda27220cc32352bb8c7e48fa95cc5670b714ade01c85ff0932097c95ac7d70ebe06a2959c05f0c5647f224cc49906b54ac61d4879ca42713ec909479d8bfe45c4878835a8eff1dfc3ce52af897e0452956c10725570c5c2c98184a55300e42f9864710661f4c89c835922e20ff40ff91eea4c700e41ad81a90926498a8c3c61f230d10ee0299252886b10d42b1843aa5231d9c8f9920d003a4a42939c62b00be089421e9068a3e718ac02f8767245206fa7b2c22d0c72447274cce9909b23d9225cd27323e512be25c84aea4a3017492851378c7a44da953c2d7065d07f617e820f0cae07f2952c5a325471dd440e52a184a209ea94fc1f90bd14a761138690898f131c1b84f618bae19da0fec09303f93a567b08e94a537132408a52998b26489a8b4c40322d14a5e31b9108a52b160c265516380ae458a8c3d2410d5a461a949c58f09954a46142813aa3e700cc8f9528f8bf60d6a946c1c124020dea945c11f06f54a2625e836ea50f18141b652859c3e035476a5227862206127b2c4e31ec93a6674b84d71d311e0614492268efb1df43c052839616048c56952818c5e483a93fc59303054816902837a9ec3136426d8f60a4fb060c2c9836aa4f71e542ae5091898e424293cc067070949de1fb809aa1a70c948695273a1c2) (ReplayFast.packedGroup 6 0x1bac5bf54bd842a085c054865f297a1caa857c0a50429146628c90ae852b046c14a4bfb97f608fc5914bfb860a421c5fd88610f9a08fca62832a97f70c148438bfb29960cac3e29079047e4c7c56c54ef80f614dc0ae4bfb85a20c540d6825104f6044c9b286bf0e521c9c2c0857f0cbe2fec05494eea923163ca4854f7860a1ca2a7ac6fd1965421e08393c9210d53cea558a5aa7031b8c3a05087a10e4e04a78c243157d4e0616f90870e9a0c5c0838f0505864e045ca54ef835a0862a76c455182553ae2348c00a9d30c649b354dfa1660ce2a10c1b104f5421e16f9086a14f016ca105087a9be1af418b8107210e0944192827b03624ecc95690a7015615940fb82fca917522c43754e7a63e29ea843d4df210d539609694e38702142a957c741255e0632843c243210d53860d094bea9bf0c541828107049206b4a6a827b04a2536c5c951278e86449c0c754dd8aea42a2a6dc85710c25366a34948aa9ab0c540d694d4a9af02cc59054b9815252e2a6ac27b05024d7c35f94d38cbe1c9aa47c53d090e476298bc6c50a5e4c5a3e1d1590f86523aa68c0b51769533e1af9400a99b1b5c13f54c98202043c0135087860a29ec161832b210e5322a65c2cd05862822a4bc58b292d5326a438aaaa91f1604334948ea98f008406054c5859a27aa35ec23f04922c8212ac2550d79530e3c487caa98329ec16089d4a97f094c01354bd8b0215fc5fd54bba66a2ef2a5cc593031152ce0c294b3030d4a7e866929f05f952de11f824314b552d603683e6a967010c05554b1830e061402191b6a95f02d471454ad835a07a2a55c0b3031d38b67168e330e0e38aa133c31504cd52a605980b51619529ea14915ea94b01a406154a3808e0dc2a50c5931e62109c0c3549f8d6e17a2a4ec47b1e61479e1f591e707c1526e0548c04a9330c5ca2c549786be10c2a4ac24904862af2a49c35f0a92133a133c21704ce0bf2a48c113031151d62c79474a91f027c209c4550825523624484c8a9171f3419553d58a924f52a44c31b0152432aa43c0b5031d4cd618b9334a90b0c5408980a903114eae33193aaa90707cc8395481820e0c5c0c4547f862e0612a3ec1f3042d44961c99124a857187ca15540f80a6503a9ccc57727314ac601c92b08d470e6435152db8c3a4b6a25cc3a50971461e1d291868d03003434053ef8c1e4fbaa26c5fd28990de602a8378a7cb121c9f25369862e4da29b2c31526c910ee1da843a8f3b00e43ce4499806e1262904c05724110fce19f83f2a5cb00e4972530f80be4c3a398c3ab0e614a3e01b928e8a0318dc28053a982c24ea2101c06304051cb6185872ca66b163c99a513789ee44da944c04b251147561a291d49033017440c4fc588861a8431182270c9e1a427dccfc50e021c243838fb8a8f70c4483352058c1a4812263c60f098d4ebe18993aea7bb16549ee438980e60e228e6c04d239951e684290790e82063437181170a1151de0c39403015551d60c281870122042aa39c1c900c207a2a38c111031151be42b946da10a41e40c782270e8551ae0e191c0a7df0da42c993eea8d3421483c818d051a1d029bcc31b26f1519e6278572a8cb0c5c8335463823a0632a30c5a328bf45343a04e9b864a3a6a2aec3ed0afa15729afc2f705d64d7a9aac231046a02449aa545d860a4cdaa2dc4d71c3551662c981868e7719d439d5205808a08440db4429883610a42b95125805e17c430e912500fa1dbc3b687d322e60d6c28b9416a24b187401785f10a5e148c902835a831744940c5523b80a648ea931c7d32272498a263c04b098d515e1ec884aa8ab00e42ff835aa8a7018c073815f0275514627986f8a42b182490a544f8e5e16d43a4544d84c606a2a25c25d0db551260059128a88f214c894525fa4be06faa22c4230ced510e2f883a91ee550ee2ff943aa883022c0b881e6a0d3017c834543b807250eaa1fc0390bfe45c28ccc01b233150f60e2822ea8770d648789170a82b0f44a0a51f1a59e053c8f8879ea0d318ac8345439884e11e2967c5ff259d50de2f88358904b18ac4125433877650caa1ac6530d2f18dc34b5107a20e1caaa19c42322754a0e1148443250503e62fe826301f150c63c9917086f30e541bc542f89c62632a16c54b0a820e0aa15c5ed0c8d50a6843832aa84f4c7c83e915e906f20dc432428f807217fca13828ea823182c02083d32821509e8788358a57b4bec2f992bca84b0f0498352178ca6485aa11c2150cf944468888678a0d741ac9c1881aa8431e4c0df53db80924f6aa0cc60b2831507e15081eea83b017c7b9541b8c6e4482a0cc4232435505e02a837aa82b182ca0842a385461bdaa09c60b079e5046211836ca81f055403e44758b6a11d28f5c051028647aaa06c2252279502e95e84c0a81304740c548138b1a0c6440954078c16182426447c98f6e1f22a02c19f033a08baa01d09d00864f22a00c4870a76132a9edc27927b54ffe0fb8234a7fb0d0c1a38430a7f71b3c36985e8a7f34c7c8a685a2a7ef17642e686dca7eb0fac1f1863122114fce05a845f031e4fc63c585a6a7df183c848836f27db029c0c453eb8ada15a428453e9831e4f9e3c585a2a7cb14f49ea53e39fb637341ca8ffaa7c317642ed85dd0dba040c01353df83920aca9eec31f0e71128e241851909454e5e2ca9396a793))) (q (q (ReplayFast.packedGroup 6 0x70ca3591e1055d1b4e369936306224e244a1833705c20904a8f494386224e24a7f94d72a191b4e18893270da6250aac7ca630ca6469aac6d0e324c91cee18e873aab17074410a47c9849e0cac3e48292ab13007c00c954aab0f15248325585863a0bf2ac1c60f0db9560610a86530c1a19daabfc01f003202faabec6ed0a2e1c5a60dc6c918351aee35d848d04b55586abe9561167d55f616482bf16d955ee12c82aeaaf3070c19294d4aaef070c19290eaaaeb0f1c0455573a0621c3c81e535d857e4d72ab8d08520f2449aab7c3012a8d4e1e1909386a7570c249d5556d833606740f3444987da115422454fda9fa2c84ab5c689161953f634594fca35b047c8d6556984ae0ac2ab3d0850f8a551aa04d3850f8907c637581f0a6ef118422247c1816a50220f8c2bf049e1d0483f87c110d202b40f887b726ee08baab2c323270d1b4e12386d31641558e31885e8aac30b0c597555f8d624fdc37b555b8386434a9e9c32503860b54aad907b10da1d043a186e30d064f4aaadc2d5031e063405681172aaf3a6c17b946aaa8f0b2419554f984ae51aaa78c23105da0cbaa76c47d1e5946b637891ad264144463049110a997421483c92af05ee449a5cad0db26d9251e3038218912311f476a472d890e1b8c28446cf8c061b622e0c72d172a170415c82cf299517062e0872d06321b3c5ca832504a21c7417e81f722f64334a3581c325ae0abc3a893c90202500c9e5859506324f749ed94ed128e224478254ed8672009c317806303d5532e3a8952b1e092e56a6594ed0e5a4f2407893350b82555c5ca82432a8d2e565ca8b6d177a53c48af852f26d153c650b811b16d953b616d955aa9974f2c39654698ca6462a9dac235046201ac8d14bf397e653b460253ad802a002c055531786321b542c6873ca10f11bc5ee4bab93761a244c84b95a99651a2396c72d172a2f2c2e094f0972b2e54396c72d05a21cb4367832503864ed2396d3170b824eb498b85c129f24cd498b85c1210e4ab45458bbd17561b14996872ca9f3509caab531785b64c5aa65d4cb29f151a6a658b6ca62f556c2e09317275b29ec1218b6ca62f51a4aad85c1275a4cd498b555da236061298bc30b04864c5a9d6ca8b275a275418294a6a3370c348cd54698b824ab4aad908715162db45d5874d1e0a51a48ac555b862e466c367527783ee028c93b5559865641c6838931eaaaf285c12189d4aaab1a0c0568232aaa71e1c3c7555186be4432428c6090cf11eee3dd88508df718f437d531796da285c98b8bbcaa9f02d483f554d833e0674118554b81825012aa4c0612345551e4ea942714f555163068678a2f71c848bd5543890e14ec2c5835f099155062eb8678aa632dfc11942818086011414046cf8b8254c436751418b164502a9fc00b018554aea9593dcaa630b6ca5b551d8d62439c36b54c18dd63c0aa10c48d0ae5043e18b810f28414eb6a608a8a8d9f1b3c2e094b68d9f1b3c2e086d28d9f1b3c2ca90a9062e54749d68ad882af03c40ab53698f1e1e1c0ac53178dd64c5a367d5310e9a4da418b85c10d9e0cba957d08520f24aba367c3210d9e08f4a8f5369a55a51ec08383170b820cbc96b82f10d9e4da4a9e823d0dae2c8c5818ad90bbe1ac433486eb0cfe3d22a9ec27b0c2209faa9dc45508c62f72a98c5c1066e52da2adc7eb0ffa103c2ad849ea96f52dc574d53115d14c5e16293169287250c52d553986164cda3a2c86d0e8954de0f381ef00ca4472a9ac6eb2a6702cc83f5531847e08f4545552f90da41eca31552d80d204d2a79c58b0861539e31d86f6a6cf1bb42418517024613a25bfc63d0ded250e5fd8abc8da7090411e8abc8d9f53cc83d886d29cd17065bf85c12a5a4f722e0cb7f2a562dfc18a81ad0b8251f439786750cde1c7485686d30d9e4d9c4a1908729963c124a1c94712862eac5e48b6d0bd211a40e381e70dd61924317847f207d170635e85c091230b34448552da6ce1d422e0d3670b8154ae13a93c8aa53190c0f555278ea243eaa92c595279209d439e552380c20194117538d82564e329b3c31516fe0b6c19782db062a0bc41799367066d099e38e8266836b0c540da90aeaa0b176c2f08692a76b0944157951523c31b8c08b91e096ff2dfca8293b506460c94a68cb6d0dd6534483f5469a8d2215aa90c6e920fd4ed65bf85c105b64ed2a8fcad92a3b509c4f55505aa0a2dfc5dacbc9018e2ed28efd1df0e85546e3448f4eaa0b0b6ca825519872636faa82d0d72a09545612882acaa0b54145bf951505be0b4450b942716d9545e0a38d60aa2b0b6ca825513862a043c0528180aa2308947a6550f80c604d2a86c6eb20fd54165bf9504aa171d3479e55098d1e3d32a83c03b0115541618a832f0b8152162c79484aa0718bc37b54ffa9fe2b62a80d3210246477aa7fcbfb172553f63478c1284db09b417e54fb862a06d4087827a8277018c09d54f9858a285aa6ac1f3045e43ac60ac0ad0d0642025cad2d7172a1bac83f80b5182953160f781e700ca073aa5ec03d05012dfe1948b7f0492308a5fdc68b295641f43a14b7f97f607cc1828315297a0ae419587c50f8e41e484481ad05a2085ca62865f16fd52f65fd8305210e52f443087cd065609241668a44a97b06b40f9831529aa044ca5e54c5862a52e4054827104292dfe39585810e82) (ReplayFast.packedGroup 6 0x21943878d3299c71c8469c96392c7a1a6410f8ce32c8258d431a8692ac831c3c43296411a0a33b468492350e261ab46808d0d289e33fab20c71f261e1eac3ee919309aa5904384926119f5590638788650be21c4c96d870922923d246928d191a7e513c69d4ce3ac7a1c8438e8cdb19b217c491a92db0d52438c66e8ceb19c658fe3a4869b0ced58f630e861f198d58ee31a8694ac731c8438f819b0686184c2f486352c5558de66196358e123352b15d62b2c671c4c3838ce8ac5758ac66f8ce922fa58c63808ce6ac571c3cb15962d8e123492b15d17d0e1234ea69cc2fb05ea08c469c8cdb1a0e491c387871319da34248be8d009a731874b158ce510ca1c3c6988d351a7233dc8be87131a4134e62f8871325b6348468a944f1a7158ae30e86a5248e191c2f685ef2c56589466c8cc519ea1c4c9398cf119fa513c677562b8d4a58ac93982252c5e1c4cb1683d715f158be671941119b958b668f94111a1d58ae6618cd30e2645f46655629844a41a291bd1730ece49046689237198d589e6818cf3072a30e2b12c5f10bde33e2b11d2f308e64be2b10c62b24121e4ca1f54078626501ab0fc20722e1587602b822324bd586e2d792eeac33183c845510788ca198c883405d80ba138c1be48478882211a92fc61f24bd585e8ae868f20f61d12af6c57b2bd9585629396138aee168ab08c68b22a1583e1858665220d583605a845f2b55582e161832aac13046c8af82bd26d1581e01785f706b506ae2ff81aa8f33081c3cc44ff89fe4d0ab02c28524194a7694e8de302a6358294ec155029e3a02423c2270c4a06fc423929c8f471e8c125560380c2022a8c9c62b232558061308fe0abff0d3477a55fd956619a45fe55fb8b2e4d82afcc5670b6d57de236846717a957d651e8a450a4a2882af9c58b099106ae0d5835cabe33b5481e82611f6943c6878835cabdf14d42d354078e8e1ce2921c5890311422e2c18539211546b6a0386770e42490a127c24f235957b618285a328c2207441390890f9a57aea7b87050655213642694f687ff149c362858109064e7440d881d0ffa422424f872507fe1deaaf4c6310705579e2d384152a8d579628d85a290bb4d2c365885caa77119ca9d53d58b1e4f52892c0552249526e16c949aa89b00d4a26450180e21402aa6c02d1da9048602f8120a7c317349f0529180d24a42975c03925d54d56aa69354a20f15ec883514fa29e168aaf1cdb5074a3762960c30b0e5129ce9fc8a7281fb03f496055c181664fa26a2c0d1019a03546a24327864e0bf26a0c0dd01b635026fbc63f0bd1350e6a18d4901ae37daa51c42d29451976ae08d4901ba38a20fdc1fb0cb95746ae78db52ba23762af0c3190e79517ea2f85a4abbf0bc4174827cabbb007400780aaaba7066cae955db8b2a1cf2a48c317292157661d68fd8abaf0d242f285db0dee1412aead4c90309573eae78fe7072a401aae9c19f042d57461c98dc0ab9f0e841d68fca974f15e42bb8ba685030a048db52c1891a4b02627cc4f01ae30daae6c595213a0244a3b51f98c1247e433f55cb8c0a0dbaa92c3192a49572616d874cab8f15ec2bb8bc08fe31fc43e549778af215dc4bb55c58b2210c2a70c31729c209fc13e819b2991561e16f810d2b0d56ee0cd95baab87090c11f889ea583094c96055bfa27656faae0c0d101aa35f2adfc4cb04f21322adecf251dd63ccc71591871e1556ee0ce81e4ab733fe481183a11b9556de3058368a947182ca514d4381a203346a14a3b8a6a28ea8e5c16b02ca472aadad10303d14f9e9f3818c9477146c2938a3aab67176424855b1847a2b9aad7c57b0af22ebaa5fc317219a52fc17e454d89ea1532776c22704463bb2ad6c5d90b9a1b5aad5c5a50f16063a509c535142556a6a14818eab4f15ec2bc857717fd284e2938a12aa7b09fc35894cdaa7a5332299c53300f611b41db55a5949e0c2c5765127a0f242140f98325224d06460918190ab4717942e986dca7234f749c89396ab43148c08e936928c5567e2439478ab3b04ac0e582b29837419c36e4b638c221b62393c72718362d8a393c6c70e4d4f962c793e4a3e300bc8f8479980fa1e648b8559b8b1e061aaccc2d505b6096a8ccd57f233217a296ec06125b9565e0348136aa5b47340db860d086142be05f952c835f06bc8574181814a04140c0553f801a54faa8fc00d0016030205fc01d002e02faa4fd0b3293e15ca8ccd199004202faa7fc25b05f953f60f381e501121932a7cc6b904b5532e05b94fea973164c0829596a937049ca7c532fa65e1c62a4ac2d7066d0cce16d8332a8e304b40308178a2470c6ca5c4bf38b1e0c6c05294708893448c2244b57864a532a393c6c516ad1b4e332951e8d7b1b4c2e08727292a1af45f9824916c22e4c99fc30120e2551a5f9c1f30e7655dc74d80ad04921a0c6028c1317e64cfa35ec6bd0da51c9e369949504920c6c2e08b6118460c04aa386c70f8a1f1c83c90890f661c9c2c0865f0e86526c86594fca92b52543695597814e060aacac3050e55564e84e940328ee46dc9ff5591a75a541a8b3c63b22cd54be36d8f52852b457c3c787b70dd60a52a8fc6c70e4d0a5612782bd052953fe347844883e30c1c0f854d7aa5e4db29c4c00d003a04528f0c5990ae5128e0a784a2976b4f24a0181148da71b4c5da4943864a)) (q (ReplayFast.packedGroup 6 0x4796390871f068a558a643c6130e3e1c746434d398c6a30f2686c4bb0e0a3422681c63103d9339e38e87012c96339c25d95ac99d7325c6754ce58d122be266ec2252c521a2447348d385f60bd4341822504621bac4694cdb856a190c0f64cd98c3e014c41888350ece45cc3b8920d06f6047c4114cd188160d62661c7050e1634b468e8c8789761b5a642cd0119e2348431b964090b71a4c61e4823875a4bda173cd1d074230da02ec2f905ea0ab415a856b0ade07b41c5885b0c2e192431686310a1e017464b8d3e80bb0b9c17d82f504620be41568c87051a017462c882324b23212411c28b10462de463d868b19290a3617d82f50462331c683828b1985017617d82f5046201746428cd1051a138c63d868b172101768ce828b0f561f7402e8c951987089463dc6e915ad017614584e300ba2e448f2870b0d1231ec9058d20990f0bec17a823105f20ab46618c8719b6339414884e31a71316664b8d0d19fa0e54621485b83360be417a82ad056a07b4303838b0e421c7cb2085e90ad615bc1a2850f05f20bd41568c5910b6336466e8c411a160e5467d4cdd99a60a2c1488c8699b330bc6638395198931661a282f905ea0ab41c68c59192e335c2b5856f068a143c69f828b19a71ba448d4c9785de0bd4649c71d18fb0cbc3a54c599986321c66d882319d1216e2b5856f068a143c17c82f5055a24444b186f119d233541448c9889e313c461b8d01072a33c2278c4f118620e7c67644f187220eac619438b8e3e540a15ac1d303ba0e2c1c684f110b6316498a82b498eb4a6c67883a51a1d0ad615a82f905ea0ab42b5856f0d2f141c37c42b5871a00fc17782f9056a31d430992f322fa12f413f81b70d2e58b466d4697856a31d425e917d2c7a0be417a82ad071a0bec17783990df2135463e962f19ba197c34b4c7d8e1e334c63e91e5192d31d6b1e82f905ea0ab463a83931912331466c871f0e3a1c3c37b86f919f2173426a86d723ca12fc6394c75ac7a0be417a82ad0e3e1c7466d8cc719161be426a91e518ea1c3c37b8d090b9a12fc36b4c5989e20e2c0ee8c59192658c4b198d030e12336a681c3931a0558ce685839319f558c68be963119d21c3c69d56318e1258c2b16c70f1a11316642d838b071a15ac2b78c592c57142493c529b87520ebc6774d39844a2b5a681ccfb0e12336262cc38b00ce0bbc2b2838d2466061242dc38b071a216c62c8ce389ea1de262cc1dd07160e3442d883f09e2316442d838b071a077441f963309e1216e0ee838b10b613c2638cc711945337e66f8399074a33b266fccff072633ba649cca3073a3166b168cde90b7216c62c4c8d991a0e4c1ce8cf0991b34041d48cec98b33164638c39d194d316666d87131a01216e1c6803f25b11a5e424821a89e30784654438b83c20e2c2788c591a0513c61c581e12c921d9c0ee8ce103a6333434b8c9122e6017c987920d232647f410f828510b613542788d2a98b30e2c0f096490ece077467081d3199a1a5c648871f18b231941118057241206ec8ce8617050a58d46974c5983a60bec17a96510462031234bc72100b64b3414491fd0c2e06ec69c8d2a871759248b9876703ba074c39082f505f2338c41987d307160ab434b861f24824a6c638871f0ad615bc6438c59191e0184b1b8c99191a322c283805f0dfe47f431a8c94991b1c842b8856b0aca066c1a2863b22ce590430686111912324c64b962b191a0f1c1415637991e15ac2b786e30516481c28481bd1916089494b8c94a537490430f929b190e3164b1b8c99051648340de8c8b044a0f2c9838c94ac6f0ad4645805f261e464c8fe821f09aa13c464a529b8c3e1c84638c05b259a47d40df91fd19ca33a410f963a8d2f074c64e438b83a6077467188330fa60e2c30b861f18e258f21c5d6490ece1c7c1c5869703820a1442d929b0c7658d628186fea53745cc3b391fd03820a140df821f0df21c8426a837b2ca5216e14296490ece47f48b981dd10b633a4672965119b648de378919290b759243b391fd22e60bbc2b2919d1a6e5944685919309aa514c0c246978716074cb2491730d2e331c1bd84d510b6591c94d485b85f60bd4118923710b54a6e0e981dd2c6d1a5e0e981dd1986338c41987d30d2e58d2638c2f905ea074c0ee8697055e0d1401f87210e3e15942b7819b2c8217a466286110366334c9478c7128a6057c07384f525351a5e1a287210ae215ac2b2819b0c760ad441f91672c82332c1e3860d0c2233146648ccf2c56334a1c5c69707165932b29d63b1a0d59360e9964c90b7031462e469783a6077434b885b2c6a017c3848d0aac9b328c02f8c9c90b7336c02f8cc28d2f074c0ee86972596593442d56518e424652b27c5b90df95936965964d2c9633a2b26d2cb05161c4c692469783a659243b38697037a327234bc1d30e42087cb268cd5044a1a5c69b564d83ba4b2cb25c7090e0e337a965c3cb259559260f081d303ba20c46718ca8ac8f18d438f86f4ac8b173437a56418e421c7c0cd83430c2617a2b15c5f5092e100c1aa4d39843e1a72671c7210ae215ac2b2819b19c60d1469c861322ce58aa69cc7211a723364923919519c934e61a287210ae21c7c2b58565033634e48b385e90c6e5904b21c70919f5590692387091a6d58e6698924719e934e630686111a72187c3878cd29a73) (ReplayFast.packedGroup 6 0x88202ec05d1939023e38f94e680bb04644188767056a0174047828b18b230fc380870d188230dc10d8285054a47b4614421b8e3e514486f8c33256630f208cc2b500ba023c145861f0e4215c42b585650e3a066c08c8c310686184c10d8c59187e17bc380870d0c8e310461b8c4322ce460c61a85b52b92056210dc7210e3a1ab43548c35288a30ea08cc2b500ba023c1458119187e1c3461b871f0e023104621821b072630cc110c63b09e61bd210dc71f0e3a491c61e874b05aa437a08ccc5900b9023e02e8c590516023c3b3883102320e8410d885b01ae1c8438e962504421c0462a843b1a650886145808f0ece20c408c83a100a6017410d8f7310b61eac06b87dd2326135411084f10df218d41689639240a314a278c7210e3a3d2462b843b84225512110c7210d26234c69b421b80ba0a2c04787ab0ece20c408c83a118b21f748c984d501ae216c10d870d18aa2dd4110421b851615c42b585650ade10ec10d8d1f240a519a21dd64106e60a2c02e81df05a206b45ba86f90bde1c0432092db1e92506468c421b82b2086c96d85ef18aa08869028d328437344c9028c4c8233023c3b388310f561dc43d287d30516187c02e871f0e3a046410d843b0efe184c1a187210ae215ac2b2819b044217bc6848d2322ce1c1c69d421b843610ee62c962500a610ec01783ad06b6208c923885b0a5e3484680941b1a3d10ee67c870d19e10cc62f883ad2431086e38f871d0efe086ca198d090e1a340210dc21b071a0eec42d8d048437184c17d82ef0aca15bc9798849099a086c2784119811e1d9c418828b0c3e017417785650336316408c83430c260cc41108159260609c40c443ef8e023d22198c5ed0bde342469980d7077a489462a422184420ecc356864684431c842b8856b0aca33fc68b91672309046602e8c59011e1d9c41887a50fa60a2cb12811904420ecc1d68cee8443187c32382210d5a33ba110c61f0c8e014c017943708d233fc7b9885b1a2a506c689411980ba3164047876710621eac3b887a50fa6014c14587210e3a04641c683c319da035c42d802f286e312c68283fd0c1a084433f4119ac4a04641d692191046124c0a08555036716d465941198e3a33b467c870119fa33ec2da945105aa1d32047c05305160174047838d07660ed41d683a1023231641f781b3066233b48fe822086630d0c30f805303820a1438f819b23fa10ec19890df1a121c04685443b8e4215c42b585651a6a341c8b387011a6d0fbe92091fd02c605646768221866233da0acc1592399058e68a8cff260e31820acc04d05f60bbc0b14119a3fa3212047c05d0e3e1c743bf8caf00ba0a2c21d805318d220d43b880d710661f4c4189625247608848fe92410c3e0704142819505721c043868c63067600bca1b9219251e208c360875507de1d143c4808f02b204643ab4c69ac4a187c32382412475318e38f8cfb21be33da62cc71f0e3a1dfa627d19310b31354948443b80a647f421d88591407037468a485988760a2cb20805d0e3e1c7431a80d71406216442d870116ea313c9028b6318a9313e38f871d16c634ca5bac6130e421c7413981ad1a663154216867e90b30a2c02e861f00a6070421d96410c6a2164501883122e648da501c0dd1a312166b2086350c6e1c7c38e8d0b0e0234243bfc27316c510ee02991fd05164904b20923b043e187c42c883101ae280c31b86350876317c6858c4b23ea0244a528c8a88775904145861f2482014c8fe8859106220d43b880d7140618d48b981c1050a017415a919308761dfc98186ed18ad1dfe9208d25189e318c8fa80910efe323a21dd19309aa187c928843b2442326463f8c6b00d2450a501d1730c2631a4629930325da02446908d0723e649440348c9490b3014c8fe96410c260134145805d03be0ad4390871f0e3a216c42c86351a62504c2118d210cfe1c34a568b631a69216642d805323fa5904501863710b1280eb208641286634c242dc6a928552166b20923b043e1a6432044f184e24732198c72105f60bd431b828da60e45b2145c05d03be32a20b1d3032826086a02ec05d056a07b202ec4f119d6017415a82ef0ad60bd417c856f0336181c8f2828b0c5e192431682af051a280c2828c970662216c42c871f05de1c7417c853d02c65332501cc9714062dd4594c6e91a7d280e3758d3e90b3216450182c31419216e5948b67057e2cd2146c2f905ea0abc0cd860723ca15ac2b78c5925e6216c685828d1a1a141242dc39f0736325c02682fb05de0be46938d1b241612eca0a92e904fe086c8e6428b8336181c8f284f119d60174390871f2c8217a442d8ced005e496408b828b0dc603449d287408517331c17a82f9055e342c90e828b0f5624443b8940f1a0203741ed8cfe90b7216c1ca8c7d19ba480c64b8cd6a4070a2c8cec6e919b5337617d82f519aa54141188cdd1a6d31f642d83950e3e0bbc17a871d0dea1bdc26a828519b631f466b4cdba406464a42dcc9719f913c666d8ceb00ba0ad40cd8c390c0e4794619885b2c8213c242dcc2f0c56017c17d82f505f218bc31682af188208c461e919d051608943d58adb18f61f7426a868906f913c68f28c33185e1c8438f85e910b6310446984f109ee1bd2469c62b00be1c7c37a928d0ded216e617872105ea0be437182af11a6216a92cc38d0c99)))) (q (q (q (ReplayFast.packedGroup 6 0x246c4c6811b016a385a693cc531d1921e66928d2710f2334c08e8e909a4f1bb40918e909a4b0d141a48d0f8b2e141a4d5c2e11a1e176c2e9801b0bca0b6c16a8d690b120c440c289ab0db24ebc9dd9205064644740f44d0f8036004c0454d0d86464602683c3fd06b933466838d0f073a34341a18cd11e19343e1a18d0d068a3c1a686cd0707220ea41a28cd11e35341e1a18d0d1a1e33446834d0f99a2343a68ec207287d346e10396209a1f346c686838d1a1e0e4c68e4d0f9a360e3468790469a3b0d0c23e8cd71fd9346e1a28343191a3472687ccd708f934361a28f189a13081c35088c49a0f341c7ec83932045341e1cc838f1fcd26ae012801306860d244d5811499fb495c2504cf9ab9e0e7c1da83ab1f9933ce1c8839d1b6d26ae2c784c8835700e40d5490d93561b244864c7f884e42723ecc3a91b8510fe3628f46842716243918c7f19e633e42e98025002617941098c8f0a8a152c17c82ef00ba1b5c3a58185022a0b6c13e421398fe1c8c67c8d070bc2176c2dc86930b2e324421f82131e9a1a7e21e87d8887f17842ed8693068a3c7c3ec844119fa389a109c34506860f8c2f085d3087e26544c684d709c63cdc746869f04063cd40c18213030910fe21f843d19fa38ba683c5e10bb60d1464a8f251e2e16e434985971e56324479784d70d8133f600d94c699f331242f085db12d233ec67c869312b61a247954cfb92d217842ed83450d26256c3448f1e99f331246784cf398920d147918f310b7e33c41a28f230bc2176c012801b0bca152c29f86f51eaa1a4c09b8f4f1d2610f4a174cf192b610fc21e908099db16149fe4ceb840e50ea674c6c5195d339e05a8e3498ff31fc62485e10bb625a46738cd712b61a4ca8d4ce798fe31244b4895b19c317842ed8ce098ff17842ed847318fe26044b88cd519c31a4c3448cac98ff1c8c23985e10ba619dc63f86690cc623144ca831b19aa337617d805d042d33562f085db0d260d1400d802119ae3c8c7a78443018238d263fcf4b1956335a624cc7f18920d14651839319a232a2624ccd5068e0d2466b8c490b5616c42b94c49868a33446244cd7868e0d242d685b30ae5335663f83451e4633541c88c951e7931fe63f83450686328478a8f07072e323c7854cd5868a0d0c78a838f1e4533461c68cc38bb6174c326484780ae211a64cc3ad2a31325e128831526fd32566438ca5191e3cc244cc535113131fe64a8c7f068616b42d98ca1216532561a18f089923176c2f286f4991f16c42d590b29917146c4ce4c89991225c423289949913114422e8980990f16d42d485af190b32cc8594c7f86863c5263ec49d06b918f61d685f10c791e662fc879898f317342eb867a98db01446364c778ece45cc94581c098e717cc3234c6d805a052403e4c6b8bf220e489c866b034a1c8c12e86d88277059409d4c6986224c9a631cd7f01a238aa62cc30b0cca15ec3954c57862251d262ac405051d00ce2fb8032989331247998f2507323c62629cc531d12136c7904c5389b2135c7484c4b8bf2587a624cc491e4e0e7478b4c49875e0e5c78d4c438b0616e261bc337065e0c4c3a44c318be64b6a614c653234e19da613c03906b530962c3940696eb1a6c2dd4b639a0e34dc26b8d209363166c3a44865960a1a3c5fa48198e021c3468c81191a1d201e390919e8c731c8417d82f50d261a6431c822e8fb31a9c4ca405980b210fc9374033806633423c4c0dd18491dfe26b8cd48e8b0a1426a94528c7b20cc41888350fa645cc3b8861d005e4864155941706f20d6424183ed0afa201a015c0550056053c03e42a38e3e18f415146c193621a244c646238d1e1a2c5ef44f189e20e6c1ca8cee89e330d41c78c3086af0e6c65242b58b6a1c743a4428ba30630d41d08cfe84371a9c112843d161d05661138a5c80bb01740ac8ca280bb01740e881d503360a2c308821a855701440a48822843732a410d8cae85171c8438f83451bed05660ac82b500ba074464b8c4284ff18e4390843f0d3a08b4613415986e601740e881d5056a0bbc17c828b05560e341cf839b2c4e4bcc68e8d11097612f413f8158855701740ea828b0e421c7c15586170c4e188c6978d2b0dee070c34e42ab80ba07540e8828b19c2015415586110c2634b467987050e2200bc6978d1d0442135427b94170fb23242155c05d03aa07441458ce100aa0dcc38f856b0ade0aac679802f06ae34b43828d2f04421354a0b87df0ee601f47db84f7029232421abc02f00ba07540e88ce10e421c7c38e8b630dae06b413c849318f2053c03e876f0fa6581c1ab8d2907fa19fa155c05d03aa0744670871f0e3a590431e8cc31a5d0a2e02e828b2c8218f4155870f0e261c246928c871a750aae02e828b2c8218f40e88ce719d10a2e02e81d119d60a2c02e81d1055613c464b8d3c89e3015402e871f0e3a184427882790d82208c3b787d30dae124c19846c1a24a053c0a48c7718da44dc3848c7e8c830fb496444f18e3e1c745b142ab851633e4155814102aa053c0a48cf118e6322425f912e85570a2c67c83a10c3a015427882ab282d13c63ef87dd0ee620d403e80d710ca00ac6248cf518e610ee13c92048557135402e83a108763224b21871f0c7a0aac37f443b89aa1c7c40c924519f50a2e02e81d10435088638f924484371c3c67541198e3e) (ReplayFast.packedGroup 6 0x23ba012c01310fa0b2443b401b804a006c09b8f311d2622c44c640c98ea23cf2010d4630a3a4fc2009d5050026008400d80c1221e032445f896d068a41bc23d8e291e56110c78b446b864211aa486c71d05f9237e19190ea9153521ca5588de9143246c98f45e193021a244b8446b859e4b82009c311002616546fb831100261654486873d1152568c064846b06420b3c61b446b802611ac64880c9115222842f0490d88d631fc00945e1889a22fc66185110b4e206c83c89131131004e06488a90e9234dc2e985e50dae178433c9505002606dc486905f1ede342482e48a99152163c1888021296522a61888953264e22a24a9c3110b1e061423590f3084e254c85980c90e921cf425f88a10192330c669c32105aa30da661c5db0bca1bdc1a28025003604d42858598922722fc22688890b4e206c83c8cc30aee4c7c835891299874c7c48b4c8b816a22ea491d31f229a4e7245ac5271915228645093b701921d24454c5db0bc217942e991992a0a0d147a78f23088638d2450d47b062211ac0098021213a16549e580ab084e568c39e4899a63e248a439c17102ca142a235c87308d622d44a980c91e6e46142a1859890e7032445f889910e6231423895ef103641e41889095263e2284ab288a89133091c06488bf132a22649f948b1aa0a0d14791843d1e9d11ae2358969048e22c2235ccd3198611ac8a14cd399a222d400d9233253111ae06488bf08ae11ac4ca469f8af61a7a644c5350b45321616a93a2916b17842e9867b190a3a2445a8f28990b032464488be92a7032417782f50e3a34fa497c3ed0ec31a3c05bc0b726711a7e3b0872a8b6301741038ed4819354142f085d3068a04ec06487470b6216ac2da892f0cf233b445a90b31a0a34c434f8d12925f0c3c09d80c90b5616c43a385e10ba624bc8378676925f337485940c98b120322473c399076636c237fc32127750d1e05a9520827f05bc19b40c98bc2174c1888185068e032449786768193239c6488597004a006c2e9813b0bca3094916939f064204fc2ed86ff0191239e09d85e10ba617941919363273e19e49168c24868f35a409d8013004232149d795050276006c1a383490042030c669899511ce339c347913d0b52254c72584551301334e00d80210186334c72f80b52a0a397272fccd30042006c061950511be02cc72e4cd38d161a2446f4c85a6c602ac6428cec8193334c0644443888602cc46f40c98036176c88e8021019254141a2906120423b3472f92831f3d48863a190c5a1b64562642c5a91909146692685189a4b0bc486249c38abe143a4d5c3430692042469249878be200e4870490d9356243245ac8b5138623243338986a40f41bc23d5203a7ba12fc9e44cd38dd6334a8f9cd0d03ae435a8f6d0790e85473602e82fb05de085a8c2c345068646128d3cf171e4a1364745518581120f8a732c14f1cc9460ea14946292db11c44b6518188e211b44b4516d88e257da8a1c3450686450c9f1839322cf0e846d95143868a0d0c7e48c991ff5168695185a0931b263408e8884a26f1054195512f88a21692444c5350a4e222285cd33b1039416e07a96088f171e2c2d04fb788be266279bc5932165223629a851b11193c7e36c93350dad3afe36490b09d130c7c2ca8df7804251da4ddc2c9060a42e43d949918b32324245fc9911376091c45f4bab869a3c224c8c9bb132254145d5846120de11ec7954d3f8e920cd269dc31f0db134de16d83369a6b4dbc38d4d2fa7921b62696c34306924a4a695c31f031134962c784d099f70d0c1a486d50b1a1342670c3012812551a66bc7510d7933562718ebe99231c742ca90b296534d7c9b249ab8d8a26aa493d31f124d26ae36388fe933b176c2f2899d0dea2ca24b6c45f1329250623385a4923745342cf413b92da084c38e813b12360f7c66a821312da246c23985e10bb61a4c84e871d19ae161c09d801b00260d1c1a48021015615cc9cb93dd0b2e083c94080c118c6008400d80c1049209044a088df0d1202d47174941868a009400d93b526c60c944a0813f18a525b62f085db04261a4c2c3871d0276174c1a2801b068e0d0c1a480210b7e1d1c32683e303c6076c2b985971922030411989ab12da2fec46f496d99a20d144b684610d123ffc8139039240e3e3a4d5c94d047e239a4b6c4610d123eca270c3ed08aa1382109cd2b0bc2176c349896d042626643448ce119f525b64a9821313321a242f085db0d26174c33b898708a640cc4cc84531355254e2f085d319da24be83786789237330c09d48798b2e141209dc13b12da246c38e813b0036008466b80c110f1246e48d813b827617842e9834506860f842398d250cee34ac124892f12a6198c49a85e10bb61a4c344905b1a62335a695c213138534961a1834507c21c746928cd599aa2652692c13b1a561a246924d2b849224d2692c5e106860d141f085db0d261c7467dccd71e9d25b6668896912b61a242f085db0d2633ec6788f2a9237334448d413b827625b419b4ce78166239a45ac8b5130219a446248b58cc6199445a49ab8cc626641f68689016a4ce24b6c747027625b44d5832f05ea335a4d5c2ef19ad25b6668834506860f8448dc21312d921e66688ce712b504ee1a28025068626ac1f382e105aa21e409d85972bad21e600d80211a4a030437c8879111a)) (q (ReplayFast.packedGroup 6 0x100c4aa416384360d5c2b285710862017417d82ef042e102c0b1861b0c3e04642e584031522081c66082a31969172e68c82a3199104661d28cdf18ea046468c440b80ba0bec177821704360d5665c8d11040e100c3558aa482c717dc2b285710862017417d82ef042e1aa41aa8393074a0eb476a85b1186a00e426087970f361d9c41d8163081631348f78c612412075c66441638b6248ac0eb8163241233221aac6a90bee01742788ed50806017438e864721c220cc01b87d318de0d5413a84930db513c635485f70072081ca05435780ba1c746898cbb1a521ab401c85ff074a0d5c278923510661f4c89c8c270352124ca2544f18c36187c7a482a3199d0d5e0098d2900ba1c8438f86151a660d5c30b861f0bd20674667435780ba32ec2ff8039246a20cc3e99139184e1b240d4421b83b2086a146c209188d086e659805d0e420bec17782f50aca1c742b7821b0c620a341ab82b525be29c43a5864d213e132411c82db03c6180410b84f10ba6172c1d58c628b9701746628cb719ee172c67a44f180ba30bc6168c3d0b9630ea146c63105190d5e1ab805d0e420bec177856b05ea159438e81e3111a08c410b84f1187a348468a8d3111320ec43558a9a89e313c402e8ed51992344c2e5c207044a1a8452e44f180ba1a9c06e8c2f185a30ec112820714b90d5e17d82f50232078c11882f905ea0f2415b8357193a172c2788cb08b970f2464044f183261dfc314805b052207043d6822511a2233c8f286e50bd6172c3428ada86af0be417a82b700ba32f476a8cb51982320c11286a705222b6a10dccb309e2078c15a8ca305f60bd44038231114a0d5c61a8c2f043630f2452c2fb05ea08c4311877f940630f2278c721233e32cc2788ca303c61c742b2856b05de0bec390805d111a229417a82310ade141415c874b0c46227416a82db05c21dfa452c05d05f60bbc10b856f0ad6141461e8d2116c622641cf8a96913b2274347868916392276585868b181d1dfe1ba889d044a1dfc665489d93ca2b4c1278ac88c47188c6728af09133017465e82071a61223630087490cf219dc10a84270b7113c62b5856f0716223415285071946004c15a888d09aa0e2c142862f0e421c7c44c81e305aa13c437e86050a7217a4008836e9133336c64e488d8e3e221631786f48e7700e43e99139184e1b2c0d446c1807a018c0af808a8ba71c7436d8caf06932f945a28b4a868b117c2d24343858e460a172c4870a721322109c20718d504ee7438d77028639a2007c00f23d10096083937e80370b941954013827622fc00d83430026174c012851119a2149c9f2895e804b1b0410985d3027622fc00d86eb004a045c09793e70aee245a012c01b0d8200941a483450dc6174c4e190a8804b1b8c01280130dd6244439d88ea804b004c01288851112256c39d88f891134cf483e915c910b004c46b873b119900962e98345003604bc285853d0026009409d88bf110a257c4ad88f30aee0c048a793e90882579a442c5d3068a006c097850b0a7a04ec45f95050e7623e447f84570aee56ac43bc0ad2ab51cee09d88bf004a0c0423695e68bc30b4c96345d38ba61784360813b0a3622fa360c13b117e1d044368803002646042d345e1827622fc3a0886d1006004c4b1853108da169a2e9c6e9027622fc012801312c614c4af689911369032615c8b56802704ec45f801b019215ec2bc8013210a41ec40d886d0e821d0c43b91850bc211349a286c0802704ec45f80c90e7615ec00987510ba521de064873b027622fc2bb80130ea2006c2a48543133a166479b473b827622fc00d834306924f544bb45d3831e21dc39d85d319151786009813b0ea2009400d83450dc6142c08b812f031a41ec436874311321784122868911761cec4cc40c9827622fc444844d0b4a206c8429079110a22c409d88bf00360d0c1a480c927aa22d2064c13b110a004c0644885827622fc444844d0b4a206c83c91510036150c4424889827622fc00d91850a22150c2d1914f103641e4442d36d0d8121dea4389988bcb138c78c45db832617fc01c938a8ba7090c012413b8bb6179409d801b0a821bd42e99505068a312464a89630dd241fc4ad8cf1088240622e9c5d300351ffe12892ae8fdb1ffc3f645d38a9604ea012c013042624ec01288bf0026149c44e4213a66a006c2e985e520ce34ec4d540258036004c09d854b189224aa00dc025117e04ec64a8877004a22fc09d8c870a7e084c38e8c8f003521f6362857f10c521de43b896908b6265243bc46108de256a012c8850a22009444481131a590096442888d004a14d443e88850a220d1443b83010656110c3e2487d90fa22160098885113b253423885a7103642144894885abda227444296150b4e11c44d2488590364214464831f114a521c44248a58e3a206c83c87410dc6421416688a5049222a444c8251064a0bf40e182d124d9232640d90792a0a249c121823f119255dc474489dabda23bc44e82cd1f6e169c99a88a491df23bc01288a50b4e117c48d48a5aa0a206c41390790f9a4c7c1958243047e0c0445288cd2aee23aa48dc8f9060225b4af349138026521c49a487d802614d443e48ef822633ea462c3011189110e842907908852316163832a9177231484988ba91630d14221c7410dc6142c08b818c804b009400982cd0596) (ReplayFast.packedGroup 6 0x14b650585890b7211cc5bc807b20de29f45c4852d1662223429b891f016a38ac6bf824300c21b0c5b7452d941601ec48f9335062e2e34340852d0d4602d471580611afd22362c485bb04ba223442e8a0a911b29f411e8adb04864edc5b747c387fa11e42c4888d0a9616ec5c483ed114a29f43e18b970e8e22a61218b6e914b4f34598891f0bd222943b08ada914b005c88b80a503e602d499c868311322dbc191862691330c04ab39486911b113423185b90a962de242ecb31171a14bc42e8b6f0e8e2e5c36d86cb1e712176598852f02820ca416382e31df521462498b31022a4d2c074890d172d21369b4818c9033135437c85230dd23b02403d2dd1c351e2636382c910991dfe016805328620702043c0870102009a3b6c06b26111cee0488043002509fe0a1827e8e0b01b41c2418b816a0fb422a818a843b165c10e46fd808e528c1b8860f0e791b9e32a809507f5004e009908c8d87004c62b46a38026575234bc01329c119fe00994be8c83004ca64463980264a7a31ac01328e9189e00993548bd3004c9bc40ff802603fa2e5c01327f5042e009810a89ef004c8d044dd80264632251c01322b50ce60098338886f004c2f440278026009a219d1290bae0fea205c7490d79101e033923e86f312f42a842e780aa0e548f885ff0c4e00b438282e700fa0b2c0d487970f3e45cc3ea8379282e48641ac84dd0afa190425142e7872a1dbc3b687d322e648641ac8379282e15f4241864121610ad6471824911a90a8e25e9144851b15fc42e428b80820daa13fc02d00a201f210dc0e702be00f49314159a62a141a047c56b0ade023c34b411985ea32cc08c815882c70b04a53415985de324a08cc119043632a208cc21b00ba09fc08c807703d1046608c821b04fe058c2b5856f262a05640b281712c55056603382ef0aca056208cc28d196232cc08c828b19460e7410d82a30df20ad427b82e7191a018c0b29238856b15ac2b782b50a0d0d5e25e8184854732cc08c828b18e216d416a86fc851b32cc08c828b051a0ad43838d00851b0e7465981190e020ad41778565191a348c8488184851709fc08c828b19463274375919c851701741458c2f185a310461985f311a6507469c428b80ba32c464e828b0be617c42f68cb7282232ea145cca311a6507431a8cac84ff32cc08c82a3056a32c43838ca682b3541c0c34119823218e413f81d705f60bd40ac8231182a08ba0acc21b0232102c2e5828b08660a341ab8c6518ba056433f428d8ae215948dc8437051a2a446558ca5080e311233fcc6518ba31846338c5f0be61ab4103805f24be185e4448a928b970a2c10d827f081601940308c5b06af03546888d13199217cc354961c8517086c08c827f08660bec17a828b00ca019c0308357045e172c111861701aa16c230bc0b514a9172e2e58c64851732cc10d811904fe010402e81d728820a2a2e5cc610732317a1abcccd198e0e64664428b8082022c2b5856505c2593a0acd267051605641ab8a5d161e2264103844118cd0d5e2b8856b0aca15bc111940c82b316c468a815918c10a2e35686a91a2509fe08c8433043601742e586170c7209fc76a9189197230b41d98a9a84ff01741ab828b0be607a433f8833106244e48b984c1000200b461a8c330d4649bc13f8c3c8cff19fc6898cff0d521a3630e8c728cff1ab46188c730dce0a8c685463988661c8438e860b0cf1185e02e8617244a18e476a8c2d01b2311a31cc2050f12313230bc5b101ba174e02e8c2d040e30ea2e5c21b0b9516c62d88d128b97444c0b1428d80ba172c1468cba8b97081c1028c5086af0d5c688443380ba0bec1778215244a33721abc0dd18710d56033808a8233086c654811900ba1c8438e83551daa33bc01c85ff06ae345430c86a50866172c923898710660ff43e991390cfe309c0d4860909262f9468b45cb80ba3b541ab8d15086633bc66f8c75075a30d403381710b964beca838c4c8b97017476a85ff00721c8438f871d0f3e1f5440c8d170c121b5c33f84931a0d10ce02e8ed519de00e417d82ef03fe085426091391066491c66f8c75075a30d401d806702e2022a1abccef00ba3b54390871d06ae30d41d685cb03fe19f4ac7885107fa087c68b92e50fa21d9c91d84328b970eb402e8ed500721c8438e943b09820ff43cb8c290cee1d9c10f86092476345c219c7010b950d5e1ab872105ea1c7434c85d30baa50145318677260e07fc1fe8cdf28750d5e02e82fb0ae20bbc2b2871d08650d5608c805d05f615c417785650e3a1ab465083a506aa0d5c4b285d3086710cca1145d38ba618e4009803b05f215bc04891cb0115174e030863886af32b41ab840b80ba326a1abc619074a17c435687210e3a261c63983fd106620c489c943f03fe19fc3048caf007244e40d487d3184e064c19d871d0e761b0c5f0868d0ea90d5610d811919420e94356872102c603741aa918b18790d5602e8c2d007217c4390871d0c32491c4c3883307fa1f4c89c8c27287e06a40ff867f0c121b2461f416380ba07a208ccca10aca15c4218821b00ba0d5c0b1861502320d542058ed51a2e13c440c8cde88170d543548403074a2f521aac05d05f60bbc10b83548233004c2b285710862017417d82ef042e1c8438f86170bd2046465c8d11040e100c4594119833a186c30f81191992))) (q (q (ReplayFast.packedGroup 6 0x98470f41bd856a06f412f8321064a55fc174827b066656ecab6838d0bc617740ce82ae866706740cd81e500220064833808a84f70ba413d85d5002200642f386dd066656ec083808a866706740cd81e5071a55fc2f185dd033a55b4157c3cd07be1a5415784b51c5238bc9398e26855f388406a8ee884f717542f381a1033609ec697425f837a067415a81a1055e17542f3825f0e3a3c7a12fc5d50022067c00c81a1003e19fc17e831f239106f615a81bd0022067c00c81a10336007c7028f01195e3b74468869706660bf40be8e6d04be09f613e88a286670674777832509890ad62ea85e705a20ad436c8333003e0b5400c8599064a552a2ccc19d1dde1316abf8e31096b570c11188d4856b0ccc008801f037a0b4416a82d9098a02ac2c9819f0032008c38e93c9063e2ed486691c3064a0a74abf863901161b7c39b82b5096a20fc87d865d22a615cc2d68598907f109c32e47378bba0064894850a8dbf4f240088023105e0ad231cd57f0022007c18f93c90156164c2f185dd0032008c1af82b5105e12d431c85090a164fac34e85970dbe1cdc21395268e6f0674ae2872f19ae56f471a8eed0a6a21d236fc1e3226a197231cc011003e4f2425a8023105e02ac1af957f0e3a164c31c87370dbe078c32e4737a2a6478236fc35f0bba479a31cc5dd003211cc9fa81e323cd0ad62f185dd033a38c434a8eed05690cce008801f037a0b4416a82d9098a02ac2c985dd0032008c35f83330e3a0c7c39e8bb527ba43342168427064a1d44abf82e50cba022c0f1854523cd0cce16882d50bfa09f416a8332898b17542f3909d0db2381426285fd91461b1c46344c58baa179c36c8e0504fa0cce3638243129d09f612188ec837b09f40de809f013a0ccc174823d28b22362199c27d037a131419985651199131604e90f30667090c11e88d484fb0c94ac441bd837a0b54455827d2b1206f416a833284fb0c94ae141bd84fa06f444f957f0166388a0dec19b04fa3b3c018819d1dc6327c2f185dd0baa179c0d08285043e0c94a358639055e06f43d29139034e45c477f85fd1e021cdc33c41bda41a06f477b861f01ae20fc77e83cd1aed09f636f82b9033a068413e82af06420c94199d5c3115509f636f82b904fa17742f386f50dc606740d0812f238254cc44f427d8dbe21c415c809d0baa179c0d0819b11a60c8416588a3061a0ccc13d827d098a061a469c871059a22aa36fc6df033608241028ed88dbf1b7c15c88d30bc6175446b867911d30c7c86648d78bc617540cd871d193619e41058caa91a702740ce80110032066c192957f03ca55b470083df01151b7e04e93b327b2427436f88d312121b244d348d3813a4f649d982b9013e00640cd801f11a623a446b8d730196030470f48e991ea1b2c4b948d7833a06842c9927f030e057c156c2e90559234e13086c511f51b7e04e93b30baa179c84e93d90dbe066c1028edc91a30c84466c311219923262299356917f070c8a348bb9a8a35046a680d71bf122d6238845f146d11962cd846525fe28b2232c45d08ca2892454ccf31b612296ab8881a8ddb048c15f86ed21452236a14818c90bb160c1af90ff0a8a15b42654851821a422a38dc57f0ee9112e1ba844a8e13047428e93e68a5b039c0c242e78a5a29f417388a88a5b12045c9906f170215e4296448185ce162438d885d0e121d2c1738b6f171222d45c083ed08aa1c6c42e8a0b29ae214405a948717222cc483f87910f2a165c99a86e30eca2e34223855d06e61204282485da79a2cc4428c2e716de0b24180832b11921f123c4c08b1aed1c6e3c48b970e360b9c5b793c901e20c7c288858910ba282c16694d710a22e449ee853f0b6a22fc46886c320de0c0c53e485d85ce2dbc9e68541166233845c8485185ce2dbc0788b8d0a220b34a6b8b910a7e2de49f7807b0d860c0c1808a7d166241bc13a95ff17011e2638d8b8d05ce2dbc2bf851110a2282c9e6854116622e44374878890a30b9c5b78819a8ba21843e687c3860a0b34195471b85ce2dbc29c8b91266a33845984717894203c4a3f4709941616ec2cb81391722047440c461b8d92218a173c61b172616241738311030a03c4a3d8b8d119a1d1c5cb857f279a2cc4365886317224f0c2cb8541111a1f0c45d461b85ce51ec5c685770a5b58345c442e785ce16242ca874911990b9e1738b93114a282c1738b930622061407895ef1036207440f90850ffa42243c3876329562b6c19185350a5a4afc53a8b310572186c03d815c8c370b9c5c98b8d0aee282c29a83230622061407890f300860974364934b05960454428871b09521c5c5cb815d003a07cc30d802f0be24bc4a3b452da66a2cc440f87871036421429a82cb02ba03440c742e78622061450588cd0e8e2e5ca6b8b910b2e234c2da82e7171a4cd42438b3128f2215c3d985810a5a2e02173c5b5172e124c362852f10ba3ce413c82752a3a56b476b8efb1e761c247998a71213e0f1478583df1e320b9c6bf48d38b2e23343a38b970622061487991dd0b722e3429f857f0d8a23440548a7d2582232442b48d196f22e345c0915508c62eaa466c311264e2e244448ada91934214a438b88917f14fc9e18b7900f6282a45dd06f1701044618f859502224fb245ac23f04862b6c53e88b18cea5222452c45f17111b0e0ae94c30655) (ReplayFast.packedGroup 6 0x18492e92d8837b030c3028121071a01041b78493037a3cbc1cb8f3b25b2078c8be920b1d223c0c7a88e6f006a038c0a280f8837b030c3028121071a017ca0892e91e92381c0d387970ece47f42568f4c8243030c315805f034604846c386e11e5e0f7c0de8f1328224ba47a482191c0e08240d387970ece185c0df41bd818604846c386e11e5e0f7c1b981bd0382078c781412181ba3cbc090828f81ae381a090c02d01864ba478985ff02421e5c3e880d1189645c49728e331e9207fc1fe88e8824318ac02f876723fa06fc7a6821f0d31030e7a183570242361c06e80d701863cba090cf430be60d5ca0e862b0dc23cbc09092fb257a1e5c3cf86a90ece45cc3ea8f492482465c8c994111e260a3ca2a840908022324241930486af3d0c31581a303720e341d0839907260e746c38f2f1e263cec090804128824bec03087971c661d9c90441219e86068c0dc8e0701860e341d08393073a361c7898f3b00761094a2093ad25fa163c18d83568187381c2f9862b00be212c6c3802d11de1d9c412923b1c66087c04880c300d23a4463b812100f923be01685f30f2e20c48b882470c8d212e2f9862b0f021e5c3e888310c8e1aa47a48f5528223c4c01c943f28aa06a40ff84930d9247ec7a847818ece4b4c9208e328dc318ac8b18e330dc23d0c2f992db0e8a20c49698e068dc3458c71986e11c0e00ec96987970fa24bac78983d9244a3d240f185f91896081c7818035034a39bc13090911ea11b869398f4d18aa3c4c1ec862b0e8a3d0c3168c550dc23c4a3a2c6ad257907060e08e6f259e4adc3cb879f1e7645cc3ea919328aa135424981670aa10706315805f04361e943ed81c10e8a464a26fc84b037a018c96c808b1e76078c0af88ef1e0506f679081e31d2217fc78188170f020a243d28cdb0fa644e426f945525ca34749688455037923be95b8e6e91db019c0d181b928ae0f047a1808b0be63dcc0f3816500b63a42474d1b7280619f2471c70f1e05236e3898f3a91b31c4c78148d782a2052c737873b1d21235606e8d8691a7002c1c248d188e653ca467c31f2bb5232e1b6836f1157108420b84ab0ae5229e25e94a2912b39cc0a18daa85770c0415d434386020d0a43dc03718f921d61cf8cf2857b0e9464c424f857a093a3cec5830f3921c602991fc843b14e410e42e58b060b9202cc39900b11b9e20f86e6905f0f1c93447c98e3a537a15dc2bb0f911a8e18b86a28da70c1c369469b863e52849cb469588e217f69a285e7a70a206a2eec1092245166629a93f289c344dc2d144818e3a561200cc019033f067c0cd831b042a02a4ae985e30baa004433b427b91a60caa00cc481003209ec270828510e1138619988ab05b20b7c453869b096b41c4b0540198bba179c00c86f72982229a240c33311560b0c13dc019114d068602d91fd1e9a47d47a040238ea24e5a008c01100461662008c1a1002209244db41a1833a08fc12484b511c641bc46b897d0af256acaaa915080471c7413d88d10646008c46785fd284e1382011c27b064655fc2f185dd0d2a06740598e21044a38ba008c01104f6008c0d0832504921204a1388948343068400844e1912a2fec43a40238022008c0d0c23f0492238a011c27b064a00449e6831f20ce068401182491341068612489048047004418f88f30d92179c2ee86f71ea2092446d401184f60c7c2ee85e700221d1c01193cd20ce23cc47689370d92138419281a10dee3d42270c5e30bba2354abf869511d202cc72d402380221d1c13d887b284e2364192890e80234f7413d831f0e3a178c2ee85d50022008c2f388ef11a24c8c1998337064623cc0ff906f2a5620bc90f869526a61b741c684932afe1384465822504463972465c87511960a5446748ef91de09ea479c5d50bce4f3460d48ef929217742f3824111aa0c9448786f70dd63d520d0c19d03421b8c37586e9121e24f409788eb864a0ada474c9490d16235246dc6eb0901236646a8bfb1291235e233847112f922fe16888be91a71f148429079114523362bd89ba918f310c2c1931c841308241038dfe918315eca7b48b3ab3e1f12451c18f2aaa1d0a438c871284e229a44fcde31d86050c740483fa1124f023cec5970a7216da39bc5350dbf15ec2d1469b86020c0c45146978a52584a33fc3e303c60f8231cc5951a5516c61859106866716c419183330482091c44f45fd8bba17540ce819b05c253f22d8c8cd0e3a0bbc69f88cd05de0cd42fe90770baa233438e85e3023219e41c686390cfe1a5c34d89bf0d5616c231cc5d50bce1c7436c8d33048e18e234bc5d50bce1c7436c819b0cca18e41038cbe8bfb41dc2ea85e7119a1c7436c85e3118e17f408c8d3d071a1a5c33c88c11a66198c35588b30d36345a34bd0770baa179c466871d0db217f43a48d3c8cff19fc4df8667130519fe334866512f918e648286c7137d16664a480c7126113860ce819b1eae1e747c144c589ae3c8a25ac24304922302199c8c1047a238a15ad34b21562312157c4730b6d09f674c8e951eb9097e2be84e0837b15f41f692e6803f11cc2df40198022006400f82b5037a1afc34b825f04fa228cac4823d119509f612f81bd0d7e0ad40cd83212bbe09f213dc71d11d1097e00c801f01820ad40ce81bd04be0c940cf822e84bf066cabf825f016602d446d425f9c46)) (q (ReplayFast.packedGroup 6 0x3940248757011a02ec0098e3281cb1214072855c837b0814015c04d1e26076c6c3802b033b0e541d382091e4100ae0158e6f03aa3b7c0ed8d8703b23c0c0ce80d71c0e092c3b79139037a0ef2125c0d118da09fa0dec04d1e26075476f81db1b0e035c703802f189650fc7a481ff084e23a410c402b809a3c4c0ed8d8703b23c0c0ea8edf259e1e7c3b880d11c6600ac79092df077900ae1ca802a809b06f46c3804d1e86092c0ed8ef0849701347a181bd1b0e07060f08356809b092c76f81bd1b0e09ac1e98f2f07ae3cec1c681c11e421874026828f106245cc92880591d2238cc0618ef1033a1cec3a28e06851f092c76f81bd1b0e09ac1e98f2f038230c4790424b809a092c7a884c720de4f6a125c26b037a361c1eb824a838306f46c39457078209ac7a141bd837a07047a141bd809a09ac14784c71ea206f41e7824a851f06f4212828e86af030c76f427f9d221cec719426b809a42447a8870f009a42447a8826b1dbe4bcc25e824a84d73c0c02690911ea217bc025826b01863bc40eb8d87005a09fc25e915526fa0ff47a48c4b0d52081c3cd9139107620cc33685c70c8d09fe0eb8d87005a09ac0268f3b27523a44028814b01ae1e641ab426b840a075c6c383a10a19092e3868f3a840b030c77841a3a2263bc2026c24b1e860134102917d1ea2068c76f81dd11c5084e79d81dd11b10816125804d03463b7c0ee84df1e8501360d18edf040a38cc1258f431962361c109804d1e4209ac1c683b3076a4bcc89d8f2f1e7612dc20b92ef0e0909ae7788d871e860ef4135827f0c6e3d321dec1bd1b0d01366c381bd04963d0c1d082131de2014c73781a31dbe0814719827f1e9a01347a486a9285620d406b8400809b184c026824b1e86108ca0986531e7619dc3868f550e5e3d4213fc053009a3dcc06b85ed1c0e3d242168211236d084e1258f431cde068c76f82131e9217b4354827f1e9a18641de8f210742015432380dd01ae20d479784019c0e1dc498192531e750ef61028e330c7e09ac0de427f84263d241258f4303463b7c1028e331cde0744781827f1e424c1c1de88da84ff0e8430e8837005509ae1dd8282845b3d541358f508427092c7a181a31dbe06f402694131e761c4c0e88f0283470814719824b1e8639bc01a821303463d24116883322724bec2608e0703fe011c21691b6845b361c0618ef11e8608b4790840101ae1a947038f4d01221db2116c0c31de23d0c31f8407081218fc11686530d39068e6c380c31de23d0c01a81a30d52312c3cf91390ee220cc2008f210c7e101c639827f0c323a447a6941f1ec9101e1c6828288030e84346421381863bc47a18401227220cc2038f490d52185c790821303ae3c0a30bc06b2575101e0618ef10be6504479792db1e4218fc2034401a5f613046258e0703fe3d2421691ee840b092c7a184011dbe17cc10280d11b0e0f041e98f211e5e01648ff92da88133d3430c86a518e5084e30e8c73073a084a102c4011dbe092c7a18e6f006a10240618ef1019a381c102850da2263c82102c0c31de248947a48c4b0f2e45cc02c8f2f1092075c3078204880303446c381d301a2361c30980ad04963d0c778822324821eac3ee850d1e42016479783d310921002286c24b1e86101c31b823303ba3c0c28688db0782338a286cf031de2092c7a18e6f1d220acc0a282890e1e27747a8917d02ed137e46c8f3a881303446c34401819a381a1e6c0d51c65092e1258edf03c2361c0e0c1c10379092e0618ef104963cbc9748e0701ae076c6c3424b81863bc40ed88d481f3038c07c4205840a3c0a109cf3b22fa08163878f508243057c73740c3840a3c4c0908d8701863c841258e33284a3d341098f2f28ae3d0c02083c100ce068c0dc944111da0ebc79d424b8426035479742138242361c0618f21040a3c4ca2b8f430be620bca088f4d1e92089435282070c9e084c71992410f4a1e9c41c91390f6248ac33581a5049616044dd42138242361c0618f21105e3d341028f1328223d2432794571e861a9402083c100ce068c0dc828303ce510404592790bb217340b581650a1a0db47488487034248f410987a4840b0f341028f2e879b100471981211b0e030c79084091e9a4c1c1c683cd18aa3d0c703861f0d5a4aa2204c4011c6604846c380c31e421894353840918aa381c01d92a91e860f3426f440981863c840908d8700ce0e341d291331e8508162008e33007204846c380c31e424b7c4178f431e9a0814260879722721d9c41981a1248e3a441d492cb1e7508160ff8207040a3d24703842723dd10060618f210242361c03381a30372015c0668e070076035479783c7105e3d3489a8f432882510c79d43df905e3d32104cf2f25be0862090c12104123d0a090c3df1e2617fc02980c31e42187c1d684f102423dcc7a4821f286a3d321efc05301863c841048f430c3e0f7c8fe92411e9a38cc98383bb03790f7e01687a50ece44e447792fb18960e341abce07244a3d2210cc0d11c6508260618f2101a238cc96f81bd81ba3cba090c61f075a48ec3b388ee8187030c09081bd1b0e0e6c1ca8f2f1e260706974828e837b04841c680c30c56017c0de8f13007217fc1c783911e5e3cec0f18f0303821e9489c92d1189650fc9718e071e9207fc7a8842718f2427a0e0c1bf24124b3410f8e331d22) (q (ReplayFast.packedGroup 6 0x14fc8ed402f8dd24db4291932e805707b401f81e680271c0c000c0131e8601347898001075a361c1d28f2f07263c844178f4d071a070403383a91e760cec0178f0300563b7c01f86a500661e943d388410e1e3d547a8944f1e92193c0e9923325b23bc47378e91032a089402d803701c61a443ab80b920fd00ce0098f43009a3c4c00083ad1b0e0e9479783931e4200ac76f882f07523cec01984f51d2206840e98ef08067004c7a1804d1e2600041d68d8707263c841c69278805700bc7818001071a013478980131e860e4c79081c107523cec1d68d870056059c0b68e911cde45943cb8767259a068a015c001071a013478980131e860e4c79083ad1b0e019ca838e0700263d0c0268f1300020e4c790838d005500be0098f43009a3c4c00083ad1b0e0e4c790806707523cec1c681712a0e381c0ee8edf0057030c778863f019a0a0c719400180563bc40008d8701a238cc03580d72346381a015c04d1e2600046c380131e8617c40298f731e9a00bc790802b10b6506c7a4402b8002361c0268f1300263d0c06e8f2f005600bc79083c31e76030c76f819b00a620c441a87670ee2490441180d71c66235c703402f8002361c0098f430c3e0134789802b06e644941f3802f1062336431e876722e63a447819241282e05a442c8e32805f030c76f80011b0e004c7a180dd1e5e216c7a480d701a2381c71980450422109c8db40018056004c7a1802f1de2030c76f80011e5e0f74109400180023d240178ef101863b7c0cd80131e86187c0268f130d5a12e403e91871c0e3c847198091240a084403391ef085e1a8a000c0131e8600bc778861f0056013478985f10d52191cb0e8833106238cc3e980610066381c96980911e420f1c7979169000248a492f402f8056004c7a1804d1e26015430e8f21078e3cbc02c8f49080633ac017405980263d0c01580550c3a3c841e383cb1e7618647a680131e861c3411640558056004c7a180550d4a1aa43568f4d1e923cbc7aa865307ba3cec3868f510c121cbcb1f405580aa00ac0268f1300263d0c2f8864721c220c41fe917301ca3cbc20184b91e92381c09083cb1e42016471992a923de084476f4121809a3c4c0098f4300aa17c432380e51e5e12e470388330fa63cec3868f5103aa3b7c95483cc81cb013478980131e8617c441987d306b6124c418917300560f741e38f3b1e421c3424c92511ea239bc748815f0436039c8968ede80ab01347898039005f074c76f402b8056361c0268f1300263d0c2f880e50fa60cc424980551e4206740de81c10c8e20d43b8802f1e061c4c1558f3b1eaa3a442da854c805f015479081c1009a3c4c0098f43005e3d2409084f11dbd048602a8f21009a3c4c0098f430056361c1048f5101ca1f4c198849304e64fdc102402f84123d440098f43009a3c4c0158d87005e03943e9943707fa0cc424981211ea908260de80131e8600ac6c3804d1e2603943e9833109261cc4387928f1e763c0c7aa8e6f0b6a05bc2aa4205850608620e0c0131e86187c0d141bd80560ef20cec0131e8606743568f2e833b00ac6c380e500263d0c0268f13005e1f4ca1b83fd1eaa0cc4249819d1e761c347a881210d523d220cec02b1b0e03940098f43009a3c4c01787d3286e0ff40ce405580263d0c0268f130056361c01780e50fa650dc1fe8331092617c48928f3b00aa4b6c797819d88ea3d5202ac61d00aa20c441a91730ee2505c41184d502821542090c72f2429039641987db0ede0134789802b1b0e004c7a185f1248e03447a68e33260e3c8489280550c3a4b6c79d837b10463cbc26a81410aa616d47aa402b824200ac77880e51e42004c7a1861d009a3c4c0e98edf09e23d240eb8f030e1e3d447aa872f033a20cc618944f1e5d06763e9913925ca5154a1f83fd092607fc8fc412180263d0c0158ef11e76075c46c40e58056068a05dc25701dd00ae0098f4301863b7c0158f2100fa3cbc0ee847d1e063d542da88da80fb004c7a1861f009a3c4c2f892db0d5a20c425c87811c0d00ae03e802b1c6501f60268f1300263d0c2f8918700ae3cbc7b983de8057019c0618edf007e004c7a1804d1e2617c49838f4d1ee6491c02d88331d221f4c9658f3b0932048404540138026361c01581c11de1004e0158ef106ae004c0ef8f02802700ac7788053009a3c4c01781bd1dbe02ec00987a50f561f4c3b887dd281e01f479d8141029e05247378e9101ce0f249858f211ea2464c8cb85fb06b248641f6857d092a146205dc04d033a3c4a009c02b1de2014c0268f13005e004c3e887d722e61dcca07807d1e7605040a482191d220f246278f20802706f476f802b1de2014c0268f13005e004c79080e51d220f240388f3b226a1cc47978f5103aa170c2fb81bf01763d220eac04d1e260d6424c8403080a39bc7a4843b1c0d03960098f2100563bc4029804d1e2600bc14492cd0b8a06ec3128359043e3d3490b8f4908060822009c02b1de2014c0268f13005e205c987920d1d22087c14280130fbe1dcc03e8141215e0862009c02b1de24834143930f043e205c0de8edf2326465c0098f49242e5422009c053009a3c4c01781950bee581c1ac84830afa0fb400987e70ede43dca0784e88177087c0158ef1242e5442009c3ed1d22066c0268f130676120c1a8857d0fce43dc27484991cde) (ReplayFast.packedGroup 6 0x241c9ca9319112e0d0c4d740038b5a092422783b70926000c9ca93c9112e170c46288b309e1113e1db84e5089e113425c858106820cf419f87750fea128c2528882889f000c8ee804d0b96160426f8961131610ec22744df89be1022272c4e5076d113e2278f2489cb4f6488a809d09ca12e42e5c04d12d647744d985c98a3e1022272c581009a0cec1a0833f0eee1efc42f87ef22b2103c457844f1171127ea4388828877147c29b888a885f0ff423c440386d60da400592c2876f0edc20182491345100e19f83410afa1dec3e2804d0a5614bcab783b990fe4f3447843b78492268c19d857d06820cfc3bd87fb094203c424f858928fe4f2448386cb138103de3648f38800f0cec19e807b076d00164b5843b12b9000e288824907fa013419d83410b920cf419f8403077217543bd8333068e1f143f487fb10ce1e343a18741031e139425080f100061504867809d25fa103c783884707123b92001c511000e0014001842f09aa55bc37580f70efa0492272c5cb110d0ee602684030a22092419d8341067a0cfc27285d50ef60ccc1a387c50fc21fec43388c50e8223f4478849f09421c040a183b889cb100c12484e50bab15f44d144e5880609244d1833f06821dec3fd85890a220cec38b44038a2201342a38539085e100c4b084e5089e0f3605a83cc8b9714442a385410812266a2e3c04106a9103620687ed093d171607a86c28abb234c1b545538a7e00cc8e285be8a9b03c407a947f1215146684987f70a1b0cf419f868926ed13062a285ba879b0cf419f84c0809b01342868747067e0f3405a851912962224a43907f11ca421437186eb0f8a2484ab78325117e241a28cc68908c24ce2278c4e5078626bc267c33d067e133a272c3c31315133e22984c3a1261a249a044c1888e1fe43ca818e879b0f344c94401862643521e6c04d079a0924499874709e10d1e1a0833f098501361a3804d08020f0c4d94401809a100425cc4c1132d10060268997009a12e42ba8032809b0d1c02685890652133c20083c3079a262c4d784a72126266c4338553066616044bc4401879a165c01984e9089a14644bf80c712dd0f0e19e852308020f0a026c04d068d128e1a0833f0ef603663e287c2809b157425183330b020cfc1a0871b09ca0f342ae84a30666160406c83050a9a045c08e814d09ce1f148429079290e013424a898a8b87268c089890689470f343c687c7031a139c0a6814906760cf4251455d8aba0ccc2c0892d092a535c49f449588e612522aec78d290e24ca267c3cd06820cfc078855d264a06343c690890e360ccc2c084cf060a1536166888c899f24e42a6892d08e60d7caa880a9099e15b445686bf292e0c2ca69455d879a0cec19e81470286128e78c84a31e15155e05180a700ce009a026c979009a1d022a6c93910ba24b2273c3050655128e1e08d7e87870d0419f85230eea20141e142af8b0a0aba1a3c34709ce0f34251854d264641bc0788553094e22f412389a2894f0cec1a0833f0afe1b142534553a0de13a42b48473266a0d7ca4b9111118d15361e6834709ce128c23991ce8947128c2a6845508c225fa2a6c96f08d2264a251c341067e1464496896f110251ec25b84a30e361fd228cc33b06820cfc2c0877b0fd210342078663013a35a44a544e789ce14361e684f18b7e0cec19e8f2307763c52274c5852231139e194874a89cb25d483782431179137e1a0833f0ef61dd442b886729ee1c0c3a04347932e137c2cb83471365137e1e684c12361130e93d818c89830cfc226833d016a111c3b2886b2126270225cc341067e27049959092896f0cf419f84a5816a111a251c341067a0cfc4ba89890b02126605a8d9b0f7d12562c4803288eb0f244cd443b86760d04362857f22fe517206cc33b067a3c6478583bb07823c946bf80d901a6380c42a8e2a886f0c14af5440188020cc2155c341067a0cfc3ba82aa879b144429f854b079a10be204888a879315fc1e4440986820cf4374840109c9101e19d8405984a1afc992835a879b14fc1e6851108070f0c200d0f710d24db21efc6c50afe127a1e6c9af018e262a1e4c33b06820cfc36293290fcd0f0e1a0833d023a139a155c80505550ef6186918e86b712942ab84a886b302cc05a8b0e86af0a443bf43458a6a2842118c325038608c413d82f70572250a19cc41709864512125c24b0ab21d82199c33f06821dd2198c55705571ba4272428f863e1654ac9428985860b1415f89f2850f161c39e427f884656da02dc03900b509ae18295ed0af60cac385871126661d02125c45f0d1e4542116c5791281086e18f95cc8433136c26b8e9e842717045a34209804e0454050959a840b0bc486841d58c463d3a0e0ce9f1d46135c75041bd8446015c0dd401180221cea043c011010d068e00891e483430044a4f419f802219020cec0110f91066e008863481ff004407f41958022172a085c011021505a600885e88243004425140f980220ce2071c011086d009e008802680b751542ff92b4806b016c9084019806a03e2008c0e30bc617540cf80110cf21d2c0cd8f4b1dc2081c00c40e58b124f0a071c19f0665035e2bd8344819b11c4b0740c38dd6000205cc57b269e4d2a03ec6e900010166999936c80ab421483c818d26f61d02029c4870a721422026c5970e5900fe2c8873c8067)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e43e6956f11ee424c2e1440f8b4e03c440e87fd081e206c83c89892126268a207c33b068215dc2504407809642449be88ce878715e41e143b9800a0ee4496840708a224ca203c579081d0ee684e894b01520ee2001c005080e1024002843b0006130c0024003a8f604249e4800309c90f3619d8341079910ee19d834113664f249ca80f113360f362bb8cfd2c250016204800487931d94435933c800b000c4d68005079210ec44782cd058a0b2c4a283cd123910ee00284d1000651ec25b843b1289134600189b9000617044cf833b279203c4268835b0ff61fcc286898e89a3000c48186c9133d0f2600189ad137a134444783c9000651ec272c53d2a15134600280030e920b3416589451a6e240a1e6d2d7120500160018005128a13444de84e70f8a42141e644d189ca000c0028945096e240c18090c913721a244c744b7890e163c25b86d5262e044ca48922509a113960018005128a267c27789bd0b824f2448180f109c913be1a0833f09ce1c6c3e3400580060c44002888f28f613c44de85952792427427782e11df513be38e833b067a05bc77b8ef509d613bc21586fc89e3000c1e4c3c9133d001600184f1000a267a278d1a9000603c4002899f0226240cb04891d0006263c001888909e1145600189b90a32263a002c003067614542e080051205145600187fb210a457c48e94ab09e34f4c47044e58676107a26fd4a3119d107e18086c9083e0caa261d3f3131112de2ca84870daa044c251c53b0999111619e833f088911d619e833f08ba111221dc2c91205103e1a0833f0b411036001840d133e15f44bd440d8aee15e44ba44078aee0f0a202c33f068215ec95243cda90e263a1e1c341067e4a92198c47108be264a155c10b246101363a786bc800f0c7c2ca86fd0c72012c26383710c16233a002c0f50785000e00183310b0a489c07882ab000a11d4206804d06760d0400387fb094214541e6433185560014206804d0662255c28a8589081d0cc6155847500060cec19f8d69013a137a155c40d0afe15f415584750006124c026833b0662265c4b78313184a4f1c9f78fe4866311d419887fb0fe612da198c005080a10342bf847500060cf419f833110121d942228689080e2702202c40d0afe15f4155804d0a2214542df896b278e255a198c005067a0cc2002c2ab08ea000c20680050676162491380f1080a15f42bf897913664f1c612898b0b7e12dc35f85110fea1ff41ad4405800a11d419987f5096e262a155c2ab080a10342498005009a10ec4b042ab881a10142bf82aa880b000c3a38005009a10144d94475809a128c4b3845b132510ee29584748557145c155440f8006103419d8341244e03c425080070ff51036002804d0676000c2068961133651ec99a888b08762404165840f13661b1c9a68c851231103e6b48747275e480c9128fec881b000c026840d0b922572206c04d28f61724a6b887e880b17244b543df8c8a1c52003c341067e1dea002c003000a150429c851106761394278840d081e25d444080070fc61ff41ef84051309103e20684f1000600142a085390a220cec19f84c3110e001c3f187eb1ad2027420784110b02197c9d789a88987000c002851106760d042be84c310024c9425044c389e2000c19d833f0985103627884e50006001429c8511009a0cec19f895712ba15f4206896b07be2004261c4c31ad110362be8003000a144419d8341067e4ebc612865f0d7e1032278c04d09ca172c27889568b971394231845b12dd1396002853909ca268c837824711790f7e19d834107bd13962c280030b2e013427285cb089a16f43a3896b08de27022e5c4e50006161491380f1000a1504288804d0676172c1ad86bf184a25ac44d86c9000e242c3f0908525ae457c49245cb800600142a08511009a1fec40087f30fca172c3a3896b000e226a2e5c5850b2e16f49e384b7132d1396002851107910f3624c89588007000c0268929079a116c49943cd80060f34499449986820cf419f8498899f1d0c220818e800b000c002859709ca24b4001894b099e24ca272c0030b0a16e42728932800b16242cb85b9000a0ff4026847889e311544ac449b8522210a002c0050b2e013419d8f3d1e2a16ec98c85bf08420da48aa89750c1e39c424d8f52800b165c002897f0b0a16e44c984e5889a0f32253c6e300a500162c4922701e2165c2dc8d690e8e01340028957130a0cec25384f10c8a14dc27240058b2e162400285b889e325d4a3d888089cb3c2c9748f3289bf103c3f783410f7d130e3f7809d081d12962c387470b750ee612388ac800b013408c844d0b0a165c3a38d69244e10640788573090e12944cb84a71311000e00184c30772137c00244c38772001483784c3048a22e220fc7f106b50ee61dc906f0486230a1e1c6c906b50ee6001897e800b0134001895707720d9c288906f115e0c0c08c858506760cf420489610a8214e443f895d000a0b3484e93c9065603c43e387fd06b61afc467841f085a4bbc78343b9809a165c4b083c319c20ee21b3c58516ea16e2029c59700a503fe07f802706ce132a26fc96f09871164252449f8f1a127a25cc1190ae5129619e833f0985128e237846112b1113e1c183850b9a002c1b643b786da0b92001c3b70492013400189670b9247744d74003800609241db844f1026) (ReplayFast.packedGroup 6 0x184c0e1854d060a090c13d8a6a8a9b070c16c8a890616250c02a82eb10ae419c2a646138df200042f682430dd62daa2fbc325274117be311861e89a3134431a45e98986035c2f785e906464ec40f9830f254e51ec6b4932301b217dc36d80fb0c4e32bc309460b8df2172600085c9048217d63758b908bdf17a426181f301ae4f348379115222e17dc30585ef060a53dc42b88610f9a47b4b05956f0d0608c459645ef8986035c9e68b3d0f66215c83c931f0e862dac3418325276917a626180d7279a44540b485f70db601fc6c280d1018a38c2261c0d7098617a49db85ef156e08f458d45efa8f64e3c2f785f48c7b18f458e824714b118f6120823d157117a62f48c0d01ae130c187863d21aa2c6a31ed06f079230022f4c0d709860c3c86a84c301ae41bc2f44637854e1ae437d463594b208fc54444c38c46130c30f46238486091c5e244c3a0de11ec026874f09863cc230fca8904922ae207bc52701ed18762e892748c2f16142d68473097113a62a584e88c274394a7f460b8afe16045fc45f78d8e1b145aa4181863606022fac5f71546119c2fa45f7861617dc334823d162645d456b45f797f212845be45f59562248c53c45e3814e43d22e5c5cb0bc517c62bd85a521f245622f7c5ef14b20c2c24c947b162517be18892ad254e15ec2f7946f0f6517bea9a8b2c8bdb1bac53c45e9a71e1be400085c92956421483d881b10da08b498f8b7c8b931bac63d44ef8ed252aa222c10702ed0fc623894ea81b3041405287ae81af13bc06c80d70486274c11f89e92af2111450340d981b20fc406b8243060a17a42f687c5210a17222f6c8c50486114453545e982c629e2299c71f1ee9036606b83f103e603648428533064a55c22edd33d181d0fc61f880d68007000c2ed4009800600222f1c0031019175600187548b97000c3ae43f1847e0c145859487059a50a206bc3f101ae290483789d3061619943b58a3281af0fc452080d7142a28a46b4809d082628ca2e4d487155114ce8af948717090fc61f885328b430f4426443f187e21684a1385c3a7a60b9a2d0c0c7284e4f4c5c2454f82963a4a209c6630b02104c9c187e887e3031434c889d1c5e02cc05a8b0a81bf063c1f880de8a9b4cdc5dd4533978a031c5d945159e2a13962da8f0a87870f0c5c743c98792532a261c45f09c9105623884671805092e22f824a81af130c06b8a3f178617045ae88c50f8a4214a438c0c81af14542bd960d1466145406b84150a661cda20ac57b082a1692299c81b079b42141e640d78986035c28a857b142a2f1423880cd0b4a2a2440d81f3210a55c48af832516d51466001830b0af616948a8881b103a421483c9089290e1d04960872b0d5e18842fa86611055145626184f1978e092461040d789e215ec28a8ae72956421440d80d717651456b06823f161513c65e3823f163d134612195b08987130c2688a3f284e4f4c5c744d189e22c6a261c4c306220c8c69f44c389a2290c26189e889a31344286cb1f11123042278c889181913be61080c7182113962388c0e89a3134426f908510361cda26fd4ab22be2b5a268c57b0e6e206c40e908520f24224a55818d0e821ecc08b86e308d62b32261d46d1036035c51944a3a792004484e44a1a65a4cda24fc54f1e79126699b90f92c29105620a826a88eb209c3e6956e88bb1f1440d885706561b7c38888c088af031471a42bb8dd60aea13dc2c904f5114612882d11285111618284b4881b1d1c9b143c38df2030a1a3c2f3255d0cfe307836884e709cc839433d859e466a19dc65521f50cce38187288007000c28a42ff89b63f52002c3012c15000e001833f0786000c19f82ff0006001419f8445066615dc206859d068e0cec19e93c9213a03ec05383811e0e109478b43478a622572199c34706661e3440e94870b4a11b44ac43478006001419f84450a2211441a38333022e219c9c0850a88a34f2407d9403213a0cec1c08027014e024400383331c4a207405a894112dd11164d48577132e117c24c443b884a001a203c31f080e4fbc26f8638881304b4204440f8102102684e80a78146029c01343418c061804467433f8b1e00140018409081e14c429a896b11360424a6789850af251ec4a88341067e4cd488a890b027a0b249e7832a881f4e540018535112e220c849868908ba21ac3b284448813102429a851b272a222a204c51b13650f0e29a83c2880b15ec2d283cd81aa063a17fc51b0799001600180050a360bfa1e6c52713350bfe2bd8341067e1dec40d80d713150016002857b06820cfc1e69067291e0bfc35f87290ef6215a1e6c0030a4e15ec1a0833f079a24e49e7826a879b0d0419f83470ef61dd408b885710ce1ecc3a0931f11fa1b8c2358914800b000c29a80048787149c44340058af60d0419f8775093d000e002840500050ee62c7848709450cc685c85a28007102400183b9111600144d7833110361fcc4c5868908e90cc619895ee877300141dc93f30662264c2d38bfb103623748429079031e1d0c0568683221e091c45c43b9800600141dc895111360f341e18984879b0f344d4840f0226242c18088c5058e1f143e590c9210a200c2d3818f0882265a207c59306760cf4a67896b132e115c2d388210fca14ca1e6c5930a9a0f321dcc00527920ee4198840f092612dc2d3881b104e)) (q (ReplayFast.packedGroup 6 0x22a398d1a521221cf2395c041007a132a360c06300ce4d8235dd1130d7501d61c080748263444c98a82b2817704c405d46bb9a061a8e0f6873103c9191e0f681e50c0e12b2081c0d11c4902fe05f86470a76166c23e80bf0c8e14ec03782e103fe1cb40628e291c0219741ac81e303ae077401d8f2701161aa40338f29244a040a323c6470b36481a329ce3101a23612323c0bf00de0314170859b0aaa0b540ff865d03ae07741e583d7020641bc106c46708be2894a138b7a820738a47748ed51e2e588478440bf80de41bc19682db05aa0b842cd810313624f2484e80a1017e042c04180c50d4502fe84e93c900de1c74837830f0b362ed405f9131041e191c23d86991e5238a479586a106b1040e837806f061e07fc2cd872b08fe45b435d84930b1e2fcc0818185030e08243a4865329f21204107820d0e7a3b548d584d31e1218bc9588f268ca7031432e86c10ca51aee29a86ba8e2f02cc38b4777a53a36bc3bb8fbc80d701ac03081ec8ef717347b046bb8b361aec12095f48eef054473a47758af615e451747738f1652aa35dc9e70a4a278205fc0bf2a7e045235cc4870d7117262b786bb05f9026e013815d013507d60fa85c88ee327b44f2841f13c51dbe238846716091db61da83a91b651daeaf9827922191d163a28f448ed3166ca4e47618a4e2efa3aec0c714211d5e23d8f248eab117c2388bb68e7702d439d474f890e141403891f6898718c4285433b8b36130a0cec33b03391d161c98f228e7702cc57147318c0e1932396c45f08da11c45ef46b38dba1acc282406980d2446a395c59b20de11fc8b68f248e530c6c0c2470f8cde4bd446746fb847e09244f642898e1e0a2437d470f85121c3a38dc1330262009a38bc0b516211c3e16682c913e11bee50082cb164d1b868e98b430d8a2cea365c81b29b2209a34ec69d27c91b0e2b092c4877350048e383b88d3b4dcca4746778b9a18bc1b883e68c8f11c422f846717e90f861bf864907c109b602e826c8c434f8c15e91671f9106be0f981ae8b3b00f431c4559822a009c050863889e300742469312888f045431c41af863606ba21bc6e32a9d08de98f8b68836b07cc85b8237036a1b2a1a2c12f0bc108de16f81ad00fe08da116c12d0c8d057605084f080df166ca7a906f086e0d1403793350d3a583499a906f045a206c40f90850f0e52ac0c7837b2bda4fe422382cd01a2057407893c9162242b45c5444793ca42b4502437b8a6a149c518406f8cee15d483680a1013a0c6c0c2857920de1a74085806f27e62894a13823f16f655e457e406f8af215642ce806f0a6a2892037c511009e135405a948720fe037c99c87910dc618843b2844706e60e7c1bd850b0fbe01bc03487ad10e2388234ec5790aee289c2cc8bee8cef5834837859b0cee0b3429a84e10d3a4fa418082e3016655e4564467793f211d4512466b83e60c945da844384ae12021a2c43720de0d142bc8a0f0a6a4fcc5d24345ac1a0d149fc93e916d202ccabc8ae2886f41bc18d859b20ce110c9e590a90e9a15842af866b2b4e58342cd822d10362074413907928f242243e687410a8610dc23b8be108da3cc2335c18101fa4ecc0508027025a41bc18d90670ced110e18d906720de1b0c22185770af22d3cab787c5210a521c5f74443830219ac9e480fb213a0284013960d0636419c837859b045a206c842818f088602b42a1816d0dbd110e2cd844300da0e0403386df88ee1972116c22d0b46149c5f7466b8636419c837859b0e9a19aa365c0a1004d19ae36d8f532c1a166c3358f3108ee150c2d2881b0d96110a335c46717ee19ac5a646cb8b361694798881b08ee41e41e290bb0e811b0e0c0831b20ce41bc36193c9213a03ec0508027025a19de5d3960d0cee2ec48a885270d0651849f493f90dc602b40598b690bd22b8a361d06f0636419c5d3960d0b361d345dc866b16711ae618d8561091a41b40c280a502291a9e03395748d4711ec32e469d8ea23c1223ac4751281175e1fd85df0bae1bda346d3f916e119e622f8f308cef117c2338ba48cdb150ca72466b8e460974330c6c72a5d1956096936a8ca7019c28546478252009a320c12901f605da31ecd252a79021e2a18027010e4f42305c3810a0d17be1e48a368bdb425499e8a368b93028404d856320d9137e0368026882b149c5e04025863600921f8c0b30a4e4fa209fc13f0bdd0f0e1e18449271e0fc212cc25911090fc606b844907860c4c86a860a878711241e18c850df217b400043c381ae11248378c850df20f0c9b185c887871d1c1f883c3082a0c8c0f984de8beb005c00581148a1b050c73a44df914a143220ac3f1082a421440d850c882b52ac26f89e887e30fc420a8c1e8bdb17d412385ec8c6b070c16c957a8c47073447545efa78e16fa224c44920de17ba30fc47306be15141f144498892303c601845507da1d8458e80b520fe17bcabc85f488930924224461385a21be22f4c1cb21a511265e28ba91766107e05a94870d12112207ac2c70a5e03d420f454d9476127a286c22d0b4e14d451444f1814a009a004c1250f060022268c7510d3503b635b80ed0921130e23d87511e6109ee339866f01c5035e06b827b0986134455d823d276e2c7a268c4c304f6035c18790d50a19130e278827b81ae130c2f4827b276e18f213dd3cd09a2) (ReplayFast.packedGroup 6 0x19cc36888ce855b0bac15646d58d1655aa1fac3f50241116636a954286330c64a93444b88b2112a1a2c6e3068907be0f78045863e16549cd80448f7b4d9c8ab81908f6f1ba4998936c83331d440cc434785ee0d1a3aec2df20c9186e2ca90a9272a06669cb930127b9065e0cb81990f7917be05980b513c916f6078887c8a3f1ba481f44818b0e1d1c2de446ba64241f40c84453a18a4db21efd36d0dd2147c434876307bd0fb612389c8867715f430d40b78d160fb422980b6858728143788a3285271ba44f4401b8dd60b0c83f8741015a21a443782330f6e1f340dc801b052507de17681f72965096ea8f96028477522c3a0422784760cec113846b0bde27ac19181f3090209342e089fd29aa06e40e68a090dd64d720e6c1f30626110c12d81cd0396057413d90ec8bdf0cec51583c9146911ae19d91b514890cee113823b0676103423589ed277628dc19088232c2d0cee235833b0fce27b2235c33b0e8e11aa19dc747268d08ee11385ef0eba275c19d89ed0476286219dc75d14320cec83c87430e821a0c37587f514150cee3e2833b2ade11444ff475d8492283c20f8a108bdf1d7441289ed0bde28b2412c75d04cd19ae856866a8ebb1d74abc87f985ce1bac3fc907e8ebb09243ae48238dd6282a3fbc211050d1e06283850b0916437ca98473d863a19cc301873c8cd33f6c81183ab1b99110e0f98325088511ae34c87811e9d10feae88cf91151099e12086fb13bd089e13382270e91099e1138a2b148e2914331826718d227ac3458830844f099c113843f0fee28b221fc267044e19f4411882513ae1ebc3348857210a41e40c6936d263e1d0408b8a4114161b8c029846b147a1b6c21f48259046089c6b48247013a104c4e747f9816a28da113c7f91046089c2c0882b104a27b2415cd6901424c8c19181f32ae2435ca6a88570f6627fc415827519d209ba418cf4b18523d3a113c83110460904113885720f24c7c64289dc844f198c2c093ab0e4a276c36282268f031a2c3c0483183e60c8c41186630b025354ab8885727561c946b4932301421b14415d2bf038a042c4fd4825911228da411ca49145e107c51c4821818e28e2133c2670eba0924133ca2d1432208c173824313ae0c6c5248a190486275c182858129b608fc13389ed0cbe07cc10b81ad1042521c51b48238486275c11f957913d920862c090850f8a1e348448353000a27fa40bd5dd275a04da406c25529ae0f0a404c2d12a29201612a83c28a9b166c2a6480383ee1fba400c6e928c1127e3a88813093d1176a0191bb27910cce37c807c84d70c14af6826b08ba1f1c83c908906661d023fdc45f16f51fde12389cc84ab1fdc12a87f9945a031c51247f784aa1fdc123806f018e2a7a3fbc59917e91ec639b90f918b11da641f881c8677275c3d882e684ab0954233833a84cf2924aca8a1884ab119c12a87690af2169440d90790fee424c9e982668fef583451b47f5864a0a3a3f8c4670be11fa63978f2c8ed31da43f447ed838607aa0fcc1c31d3608cc0fc87ed24d91da62cd84670fe21d443b447f1903601bc12a87f10b361d2423387688fe72abc3318aac8fe341e43a1868306460a3a3f7c325231d082689882088fdb1bcc34947e98af232223dad5710f691f9e11e89d6858b046c162884c8a5314a482d425584aa1f9c4f1853527e62bf23f3c25504962fec5fa47e5a4063cf23f1c5350a4e27423f0d3f914fd089e99a89e6844b1f8c11382251c6d1efe3df83fa8f5f275c8ac8a4884ab119c3d74195832a09523d7c06f0af2166c34c847b0f5e14d42d1881b210a52ac3f287e11e551f961ac818e8fc31a243efc24714a91efe32d82fc8f5f15e43ef87e10f7e206c3d747e39f1e088c72547e1a0f21f7c99e87be8fbf279483589ec8fbb149c4f3473180961cc204dc4f701351ebe2bc912e84ef1eac3d7426d84ee09b2222c2dd088918d61928634804b0b7c01247db8a26584a204c12908110ef619083bc8f970d7c46847c980de0f0a2e3c3c10b8d1f0e0f98e9a8bf70c9445f45cb8bf621ea1a9c6632b290d461a983510b951efeb088a368f630c0cb0547af8f5e2bac1238a4e8f5f090411e8a8c8f5b1a2c5db41fb87f207ea3d5c249047e090c52e43558b3a0d52022c1b70092011431c459d807616723d3c6310a09115e7dc904286af0d0432640bf8c520d5a037c06f017e4d8c22b47a39bae3aec0a18e7c8c331aa481b450d8a1a3a9222bc699017e3d3c0378337065207fc22b822701a236240f181d71e8a3bcc35286190f4648223bec77d0a151e6697d8619044a429a1bec62b06f91e2e380903c84cf4c7c502425b864214ca0e8c793189502fe03780bf26a21e2c03780bf0b36435c8d981f306460c3c10b874904ce0744686875904b612023c5c06f017e4d4403780bf0b36435c19181f30e9211ec38e84810f161d6412d826f2791096e19181f3061e096c872879591be4ed4ac547338e6619bc989478ba3e619723c0c68913c91dfe30089468ee31744873420da7f22b4a05fc06f061e02fc197877f06420bcc178859b0e9253a490380c50cba02248378699041a38a479583590d161a243b88ac9052a2b4a3bfc06f017e0c3c19782f105e60c84062859b0e9211f4396869929d23be47148f2b06b2089c3448ac9057e2b4a3bec48b0ded1b06243872b0d82))) (q (q (ReplayFast.packedGroup 6 0x1d449cb867127ba01d4063818f0e821b8c9c28449071a1b7439d881b20f218d411b440585b21fb21ffc0c70f590deea438bb6800b090c20a837b00ea00143e29085290e04f44668aae86f7090c1bd859b0ea24e5c1c68449281201d4ab7813d849229ba002c075027a09245378ac1000a101483e83fe86f7090c20a837b0f8a4214a439615154d0deeab7807506f5105640d88270f9a4214a43824300ea55bc53343ff849209dc1188a7c87ef42143e28004871b04249f2842d0c710deeb0a8a6884631d0c341823086a71da42d24345a10a41e426740ff8b1615cc1fb80fe867b3ae481584d920050b4e1038fb0848b09145ca934a848b09145c1426b85b24f5a122c6c9057e1eda03ac25d00b60cf4a6e807506f6091426a83fe848b097403a95c104d501d602d946500e9043e18b82df021e0174950410f85be0c5c128949b10064e340878026831358343d6407580ea06242288245060612d412482e6848b01d40c4833d06a61d8406684148313144402d81070eba0e32064c0a7031101d602d80c9048a016c19e846506a6168c298807505a6206a122c05b068a032619e8353093e537418185a309c20914064881a893f016cae385a3103620748429079211251840c686e3022e17843468c59263e0b9a122c3030b461b2c12282e6868b016c19e83530a9a1194a30834500e911962bd8577156901d68a78075093e0c14232454d80b6571c539834528c114c62f38a8885a70944169883088b3583455643f1ac1a2a121c6c52708b10d4e9d8805a867b4f2c02d4319808e4dca0f5c1c503d50c560008e8b09c63c5a02dc05b04ba1cdc2cd831529ea42b402d87ff0f910c5602d87c904ba1cdc19e87fe84e7203402d831504ba1cdc0f9859b04e61d249b187c929ea1fbc3ff427383e60c6485e867504e6466a138d06b1771016e02d838d101a1dd41f895e5103a422413885310f5e09144ec835313990fc6406825514521a5c4e985b114850e3602d825507e209c696b805b101a09540cfc7ff0df2030c5034075a7f229f202dc075092609740cf881304e2144428d80d7090e20041c6835f1e2a1dac02d8ee084e3067c03a8f3d04e2204c12e873707b6070c19288090bf613b63ac959687b71ffc06b42718a7620020cfc07504ba1cdc2cd92bf0fc101d63ec80751426090c3f140758b361f643a88f3d0aaa01d42768ef3033e0e3412e8737043e0c5c2c992ab030e09c48d1806100da07a479183db0cf241a2276c25d0e6e07148d19498833f166c3ec87511e7a01d42aa951f0eb21a04013806100d636241ed80dd1e6101d62cd8555071a1f643a8854d1966097439b8e35062e164c95581870d02067c0e2808307023bcc03a8f2309da458c20c8f3090871ffc1e147d984ba4afc39b443faba210fc67c88750fb120fe8168ebb09b2401241ac39b200d20166f08d6b09c63702400c59b08fa1cb4798450d8a1a20fa0d8c1b129791ffe26a83328fe33ad42718ff88fc320d43a647dd9d763ed40a28e7c8bf717ec0e1914904651926324864b01c51ec67f584e31d511df63be85068f5f1ebc51647739cca35aa39bc20d06f61a7e37495328aeb15dc2f34531943227240668a1a87e3166c3a883f086f70dec1e143f1902615321bdc3f106f5127e39b87e087e313bc106437b86f6083434f92ad215251ec2ba888907e22fba22cc53115290dee106837b0b3603143a480b31c690dee12a859b018a0dec22c872d08fa02cc714437b86f615dc5fd849e86f75704b06837a89df15e423384ee8ea711b43b9469f8d3e08fc10647378a4e2ad234fc20d0e6e4cd434f95c707e11cde2cd88350d3e15dc1f8469f91122ec234bc80d1481164623884ee893f222460443bdac2a2efa106c26b041a292c3e4826b20de20e4563420d84d6090c561820d28f62b2c2bb849e84d70ef42bd826b0bce1f22135c20d077a09aca3d859114ae149c9f98a548b230c2c24c87f1255a2bfa1ffc51b01ad09ae1de857b04d608341de9465020e1c8c3ee8ae522461f241ff8ae0877b08341de93cb0a4e519458c43bd877a4f2c106449fac1a2b22106c20d13b614d410693f315911196350869e841b083424f43bda7e62c42106c20d101a20141a3c4650bf90836106834700de1f24a428591077a20021a3c6970a6a509c1a3832104a20b3c957881b0e6e169c2388b248d2f27b44e280cd13dd0ef62bd857716310d1e56e8a4d0f622b6a106d3350e3a1d4c10689e72c26206c83c87410dd60d1c4ee420d8ea6083434b85a708e22c5a106c71d103642148af820d0aee2b541a3c2cf068e0ef2106c81b0ea642148af87ff059e08323ffd08522be1ffc106c20d15b51ffe19087fe841b031c10648398af2179a3eecae515da569424c47538a6a1f7224fc59b04ee01bc24f87531071127e2cd87c9108601bc24f484389aa1642420c23d14c1117e238845e8a1b14340a781491ccd20fe6b88daf028a35823d6cbb717720334542468f8d1e1eb241cd3350a990ffe23383fe906f4db43e445918a6a146c4f4445f88be2d4218cc5910cea0c6241ac7511025179e2f395e490671a5c60447bb8dda1eecabe40ff8b1603fa093c1272ad120c619292ae904b20943b6c8310eda19a2418c3a3075e0ec46db482b9b9a56e41ce8dbe904b578c6e5482380960db23fac071026d1f9e3938fc68ce7) (ReplayFast.packedGroup 6 0x3ce8378276819303245768241179903269ca93c901e20322066d30d064d0326064824115c20cec57240c9975a0cec5df40bb81661ef2057c00315d1016e00186bc80431a3c0c4400380b615ec010800301ee1c24b0687c916a20334533405b8042000c07b805b015e09245b240af8b36000c079805b0652008407b845f09a1016e010800301ee02bc0f880030a6a000c07b802108be016c2d340af96ca031c5a9405b903641e400180f7004202bc98f881b210a521c9e98b2a8043000c01082c706020cac3e290790e821b8c8648683015e56a4056888d022e0ca407b859b0ea20ca40a08f052ab60b8a010c0030a6a000c010805b00df509c173405b840a016a010c0210006210c03784710b4e206c84280c722be091c53b4021815e008400180f300b611c42d3881b0622093c83c90850b26063c0c687430e8202b408b86830dc649dc2f4810b01760322127c00308e2169c40f8763103641e41e182cb0dd21cfc35287188043000c29a805b000602bc9f980210f92093c60485290b85093e9f9805b000611c42d3881b210a457c12380af04974f4c53b4021815e093c38480210aee11c49e98b8c80b7016c12587c903e20952125c24b000614741388bcd08e2169c40d90790dd243645dc4271800614742cd87510fc909565e68247151d092e0f88bcd2b8e09c20f8c00301e6166c3a887550d350676863835c80b709cc9e083cd10ad000e00181f1116a016c0018a49033a275c44980af043e14620f8c19d000611c40f8857b019a454434489ce83e3000c02d8820833b41bc0ce405b800622d40f8832906b607c400182550786016c67085e70af227da0f8c00303e2286410280030ff108169e980ae83e308140ce800300b6092c057847106b60c8c4588003018e28140f889ce8497031c4fc4205990a0674238835a833b09541e183470007067400182052a02092c2bc87fb0bf9000e05795790005092e2f3820483132bac3448ae2815f0d441258307015e1f2400189ed0b322c3a057c3fd015e2c5c1a994d713d902be2bb851309065834a3093e9229e4a9437780af03110d6e2cd84d0860f092c34a87c9018e1f7a125c69f295641ec4368bfb06b6092c0598307071a421440d837b0b4e03142ed872d0a7638aa1c6c83700050d6e5fd824b06a257041ad835306f714d451b435ba95641ec4368bfb0496421440d835b106617b21adc0030f921f6c60443538bba000a1a8c3510ede09541a985fd16010d4e12a883907850d4612a80b309de2fec83f86e918050d3e18d815d21950ce613d947c8663092412189d6860f15dc604412785b2049c0ae812b27bd095612a806f000509ce2bd8352840b1f24001407580ea081209bc6330565018e0318136844308b49df8026841b16342668731099106768378002811b15a40464075844201d2087c107021d0666288876c832b17640ca4197841a2b3a07bc14104e503ce0a0880c81731c7439940b188420ce204fc58f077102362b1819c80eb0bdc31b404f8c7619da004c3cf119500162a494932aa2122436c4003800a51ec00480031566031c5534003801201d4001804f158229bc1848498809f149c00180050622002404f8577000a11c42c880b921aa297a001c57700121164293809f000a4f240788595062215dc00486c9000652cc046960d2c2a453c9f49461103a1a1c34280b10dca1ff407984a9153e22dc1a840038aee1b249e480f110c60f0c07d909d00ea01142cd80a7009e11c4b0a914f27d2518440e86870d0a02bc37186e50ffa19b407984a90006224204fc57706f600260028311001208f404f90d5162d027e0028009047a0c4406390d51611002600280750012065c36d8199013e150c07b409f862215dc29395c1013d06660cb857501ad065e004857700ea01149e480f1032e149c3649615103a1ff475f83c30a863cf476b8f3923f6081c79a41978aee065cb068b50832f166c84e93c901f615dc23885a5103641e4293945f26da1b8c1e1866d0a86029c3ab4009801200142bb85272b820c4486a824715f1002603a80090db611b42cd81970d9253b20cbc46d0aee14942cf881d211254e403a824716c90026002846d0aee14942cf881d0ffa206c8428753279203c40a08199060e1b2485880f306b60d3c450818f031a065c00441998622027e86a820c800b0e3404f8005150615e41f8409f871a066419883bd0af2146c22493e50696027c23385a5103a1fac40884110cce2eda1dec38d000a2eb40638ba486630664198824708ce17c41c6939517990cc6002819900ea0e349ca833083330e340028ba70332149c1f94199871a00145d38075077a0ffc0cc86db0dc2027c23385f10b4e2f0440e855b069a2e8c04485431bbe03449f44009815e02c400440f38d921214079939887ff0e340028ba70b46206c83c936d08910ef6002838d174e0ef2198d5af166e0cc45d742bf8d920afc3dd43f3ac1a2ec21ded60d17490e361c6857908ea15e4121837a871b090c002807514ca55bc3e29085290e2a7a1bdc0752c1a299a11bc12f2141066600280750b3606620c4c6510d220fcc4224005800a08dc1bd8bcd0af606221bdc00507fe08de2cd8751000a4e5c11b837b077a0e34224875526890dee23885a70b4a15dc063851b08920e345d84237800a206c842837b000a206c84290790b36)) (q (ReplayFast.packedGroup 6 0x1b741438427243652cc63c8093046e1bdc066809f0492006c173408581de001418f8085050e42742c48059078650e49e14085800a4f240428161272a42742c480590786165c38e93c302d2500c8a98573091615049fb80ef05b21bdc3be8283010d03be002939500b20f0c2cb85890e3a4f0c0b4909d2806454c2a084e9051a086c27c8086813f00043758b69018e2dba043cc63000238b438380d11b010216002858900b20f0c9e1854102f2021c2048478800b016c3a68005272a0aec3a8827327b9001602c83c303de0214002809f02ca05c40b581770b1e523c243906727b24f9439582eb0c1e471c1b680ef0aae142a04fc00500b20f0c0bb8109291e4f6429e93e5063252e40ba927f014608b2002c08503de05a402c83c302ee042483393d927ca0d8404f800506c60ba417691b703120f0443941898a8605d409781f5045e06e412c417783de085411c416d812a02aa042c0590786088412280850b1e042424393d90a7a1cac34e864102ee04b4053408580060914110821503de05a402c83c30db61c9c12790572ac20624097808504aa05b4389904a82db05b4279901f07320e4c81e8ff704e249f212ac003049e09acab042458112088610a81ef00b20f0c110853d0473000c393952e8443000c10a81ef00b20f0c0bc817b025e0424ab0824e842b1d340f7d3c903de05ac9ca82bb02d2011410a82b904aa0b6411041efa79207bc0af80fb02d2427403f80a7043609140b493950576011411c426b84d607d20f7c16903dd0aee84e93c901f64e540b4831f0b2a01641e1875127ba4fdc97a80f90cda029c30d421585b207a40dc8214810f4274a0193c901f6021c04a8543272a165438e817924260a361f4843b07cd09ce9fb835684b3085412c4271884a4bf212fc003168e4cfc5bb422180062ef45cf822116d9096600194d0833320940cc82590cd20e9c7f342598766576212ac003167e1b245de424f80061b6c3f3424580065584aab81f48473000c0fa81e70372070c10a8b3f177a2e7c5b686c9044314ac9a642158006090c53682bb14f507d600194b68313000c5cf82c9168d05a6040831b21aa020402c83c30312150432a816883970c6c27b815d0429065e001840a8313065c04080d900b20f0c9dc865505e2062411041978102036402c83c3032e03140fa822105e24ee20d0c12d02da019c0c285611385065e02c83c30a8641bc03f80c50dbd062606281f4827b2e6c56f83c9173102060648081024f162402c83c30b2e15049e2408180b20f0c0648169063616240c0906f20ce445c9e185970a821bf4387871d002a01641e1847907f619b41c08081009e0f9c1a081a081774f3409f4059800601649e685c080b301649db80bb0312049c83782430279062605d906f024e29841238b40817706242c48059017607dc26a86e900021be483f80ad1d3502ee02c818909aa02ec1994127824e4edc02c40bb864a02ec0b441278dd2135409386f90001049e0c48059032e049c391874b0cc1065e1928589272a04242a3906727b21d2c17685bb0ace132c8ec860f0db243949da412799c206242c48127272a04242a393d90e962f348e785bb0ace132c5dc8425083e2eba093c127032e072c5e64197824e065c1238a86832f049c3648197039742740c4804500b21354a4d82d90396029c03f938d2b3a096420241cb80b2070ca4d93c9063e1c74192858909aa52c40fb94b3000e186c11c8533012a4984248857304d614042d585ad0406438c1f184ad0809065e3a5952e824f062402c911709aa0c94abb9149024d062602c93b7019102ee0e594d480b301640cb93cd01761ba483f80b5159102ee0cb8059048a02ec99180f128f64f3443e824116b102ee02c8197048a4e3ca3d93cd03122ccc05d8b5a8313065c0c48245832e0164122823f0b124f34420831b222a06142de8b3a848b065c02c823f279a2d0c42093cd272a2cec8378b3704be2ce20cbc0590d3e04fc0cb4205800652ea0f8c00317964f2c59f413f80061702095d5fd0cca198c55040f7a0de11e2064c00319ad01666708058816f000ca54405983e203dc05b813f28f64c8c078812b00b202dc99180f128f6032452b936d21b61b4a02cc059016d04ae43e8b1680b341bca3d83090256016457f413f83e203dc05b8277222a04fc57241f181ee07c4a3d80b7040a0904095823d15650816a3d830920de09040958bfd00b31b1c2c08058825704ac99141f181ee02dc13b8589063644540c280f1048221f45df413f8b120c6c0c2812b81e2032207bc003016e1c8c20540c98906145c14640b799c20324a3d80b70b2643d4a5c9227014603ec01380f7027e07c45928b190d920afc1ef8add15f604ac2a5936a83e3032405b80f7027e41bc120823d158104fe2c992270e8e04fa07bc003019202dc83780f71846091c55f40f7800652e42c9922701f643d4051802720de51ec12e80450d3e2c8458a86e90a2e1b2415f936d07be2b644348af705ae1d8c20781c92a521c5205bc0c928f603dc99180f1031202dc58c833b160d02de06480f703124c8c078947b03e230745ff80b7181507c628b86c910c615f4642824483131d1c98d40f78006032407b8c2304822c8a07bc00328f64f2407880f716060cec58a40f7800603dc1208c0481ef4f24078833b0006090460c40c98192) (q (ReplayFast.packedGroup 6 0x486090908922b207aea438be08243091c1fe8045017b521c1104045863e1c740c68117031e02b42c781ff266a4e54022822728c6457c1e1822d0b2e121c29c80530de615cc10686c126c21b4409090e90cb2196c05e9129052e07aa16fc18d022e424c3a0936d0dc608840298bda84d7535c54b42598ac257e208dc11b04b102069e68080845b2dcc0638b7883432834a138b6682e71ab4828410786da58641b540fd8df24d6c00040d981b251ec187816900b24f2c08393b305ba0f0c05080fd045a009c22281730c7a068212bc4110301026604c82fc849f095c1f8824f284e0b7a12bc25705c2102212bc42d04ae09ac1fb9179064d0fde1f8824f027e063c1fb818084d702d4135442d804a02ba1f8c13f0302334c193889904d50f7e165818087b345ec27843cf879e0f7c1ec83f11b8110562e8964488231b1c3648c1c881304fc00d43b788120eda207c62524a9102e5eb866715391026172804b21150d6e375835a880b4f2c00d43ff85a2325a0a1cec71bce050c74240bd97be02f457c43f3946e1a2c4f243f187be0e646ec43df879e0f641d783971b850f661d983b110690f3e41595b9076a0e7c7fd43cb879649e21e6c56125710d8e7c38f9709c63a7210cc2191f550af61b18621057a239a1e4ce8f1b06050c735415582aa3a321dcc60f050d0d8e3108363074e0e3c6e143639b6e0e6c7e642b18d864f0a129c25317020d8ca13822684a70ee45d6832120ea0ee45d68363044e094c1e48117023a046c6018b8106420f3460385870e8e30949de8609079e14e436e86b10d6a0b5415843cf84a60ee45d683c906c6089c08e8c03079a301c2cb84a4879b0d8c11383c907722eb41298117023a300c0c093231ad2010c1a380f10d8e0b2c1e68bd50a6e53bc9d387850dc64224029934b17f90f361b1822704a6045c08e8c030b2e14fc284843717e90f261dc8bad06c6089ca1391df17024f4c43243b986c6089c11f9427160a2e04121957915490d8e1298363279a06021b1c25306a6094c5d683630616301ca3d8bfd0afe43749c78b8086c7094c5d6836317021d6c6038c03264651ec078887d17f90d8e60186ed0f72202c9b3947b17f90d4e194815e868f121c24681148617165c2a084a4861316fc8e285b8859313f42eb857284e7160c260412b82562ad2102c5cd2a8107c6332866314a5053e7428ec7028a3f0a09dc13b1ac6053c730415383e21dcc0aa81531aa107c66b38ea102a2398a057c241015d074e1b1823d071902be11e8272800b001409f83b8800b02bc1848005059204fc18c4005800a0ae41288059020e0c5c99a93cb07864a84a9e812f0566074c0b940af86120d1c05783b906a60094146825d040a07c4087c30b094102be18483470036009408780ae86130b34165813f06110ef61ec804106dd07f6467831f03fa4272001c0030da9089e00182268427000c10943b9800655821c6c00313a90dee0018a5a86c7000c4f5436180062cba1adc00316ed0d4e0018b6c86a3000c5f143478006285a19dc003173d0c9e0018bc88633000c4fe430980062cfa183c003147d0bae0018a0885bf000c52242bf8006287a15dc00314f50a9e0018aaa851b000c545427380062af2135c003182509660018b8684af000c590425580062c32129c0031809093e0018b92848b000c51a423980062faa110c00317b908560018bd283eb000c5a341ef80062bda0dac003153106060c081b513fe0c44a139387166106d60da805916bd06d60018b610b2e15040da818116b205a42528a6f16ca54e442b9085290e2d420dac1b528f62d020dac3290301062602c83c2830306045a0823f15a2090cabc8a6e8303000c5b08b31284e057c4ff41778ee243a20bad5ad213d05c603094b482d7152c0bc416187d205ac1f2404d809a55dc18d816082d7151497c41279b1203be0a18e70809b000c02680d701de535c113406b8e964c8c3a4404d864a070c0d787c301221c6c404831b01de55dc35c95650e96049c026958d28f9013600181af0f86024438d831b03e601748d1806d00d6470c28785970099049e001831b2aca0c940e181af0f86024438d880901de089c0f99577024e473410b82fd03c2077c12b850d022a4c6402641659b12153c79e416183e65604865415f8b1242a400d41278c024992084c71f0e42038a07dc00308c2421a012c16900b20b7c01281070786094c9d9818101420574116807f02e503be0b4802504a606d2066cc530bca000204fc35f292e1cbc264401b8036049c002408781de042200dc0052792006c0b59395213a162402c83c3278605a407d8541010e109c053884f119e51c403293f70d260212043c0052792006c0af831f213a162402c83c30b2e1c749e181692806454c2b9848b0a82086ca598093010e033404f84788213115c7dc8fbf0e164152077c6bf102a3ee482287111f81027e1e38780810f05a402c83c3000a4f2400d815f0436427438e831f0b124f0ca598093013e0a1c23c816918f201641e185410b124f0c1e39121010d027e0b48059078600149e4801b02be086c84e871d063e1624a598093272a4fdc97a809f08f24f0a04fc059078615042c493c302d20f1c34980878a160a9c042c23304ed006e02c83c3000a165c2c4871d278605a484e940322a615cc24593c90a824e5418f80850682) (ReplayFast.packedGroup 6 0x21ac3b281230786165ca1081ef022a090412392bf1389048e05a844a817b089c05e906f03ea031c05ec19f041e0a1405e83c302721bc409186f91d7102f6113906f13ae083c2cb91dd017a28f40878a48833f067c022845b146d067e1078285044e16240da819e841f089c8378311041e4e1c4e3420f848e083a109c22720de07d2107c311270e282a0fac247139d07be20c914080e718fc0398597221107ae1988a18829b084433d41479a6a55ba09dc147029a04ea0eac6450089054e9fb9128828f054c44a81470296355a0e6c6cd2919072e08e889c833306641f58044829b05140a681491ab507268d283b906d906d623980328343161c09f418f80ba44ec97984172281062e02287451e29058e8829249045d04f61ba804482430fa41e7804481fb0f9415e8044818710fc0224097869a0112040c09709bd006e879801a80ab14dc022c045190a0152022c22d008a015404080fd0b2e02f41b385390a82144499180f120de0b1450e89cb021e288a05ec747278e1202040c0bd01020afa05ec24f027e05a412381b48103086c0409427045902069e9805580aa01140408055048e2e82040d06f150101160408055008a2e82040c081062216240228bd5017a07fca5994b1047a2be419193ff27761a0c9108bec817b01145ea808126462a6c05e8af9064610340f990d717da160408c826f0f6a2d2205ec04517aa52ac3c8876529962f7a040c24f008b0204022825d0425011604081f50102085405e804510ae41e402a833b17f61d040f793d306b502f602a833b0cc6199c11c81b501b20afc14a8bfb045a07bc19081cd29a90116040821522d608e402d847f08d201141a886c90fd23ca2040c0c31ad24c8c0218311017a020408c8121064604f402281630db60d247a3867d041e084489894d5038a072a0b1c081017a030c18892bf024104f60638bce824304845fd8aee8243090457d8581008a2bcc362872510ae41e498f93870459030e02a9082817b015406187471052030c3a3815f01861d1c02a8b99008a162418f81850232089c0d094d7064a2e742cb8451176a03a41ec4081817a030c3a380551732199c540813d0102046402a81a1008a19aa05ec65f023202f418d81212646062c3318bfb02c62bba0c5c31b02322fec57d8163864607cc89894d5038a0d3a090c0551732198c5d140c380aa030c09082e91aca02740b18b991746104c5cd416382420ba417980c306460cdc0b18f4b017a085c0ef86a91e89058e61481d48243440402a80c3174604645cc86630b122fec7a58adf0cfa07cc18d911701420bf40c280a529aa03a4089c1c5004d030e02a80c3173211a423c8f3081874d4c90193dd063e0cd419b83212a5608b4aaf80c2817b102c331866515210156121823f065202f40af818f00aa42d454989cb14a2521c0b1907b045a21b4118405580aa063c1248bec80ab41bc09081ad031608b412882d107fe53ec9b2810102261afc0f594f710ae072c0e4805483d715fc2c08bd0831702f41948081044e0b041829558824304841248180824302f4194815f031e088446287c5210a07ac11082b5118a1f148428301017a062c0904221849228820c5c8c50f8a41e4163832906861d040c5888c831f063c18083030e3a09241678221047e08b454d8181215a2be20c7c249059e088411f822d15f209ac51082cd0656223411d90c90f8a045c3718683210a21dc0c742cf849241bc86142978dd21122135c3530179088605e8329284e057c11340bd84260ca409f801b057e23143e290850179086e0f78889044104860c780b517b1014e090905700a6418a090c1210e021c348264121a0b21c0c82340538e0e412a022c21b00a6048402283fd28f6089c13585970a72129210dc121043652ac83d886d26da0b3c29c80d68437014c090804507fa0a5c52893d304350a5e029812107fa0a5c57c8bed064607cc2c087b50232086c8568180852f014c0908583008a0ff420f821b28f6089c1358597090e14e4a3c8857052e0b7c9d58be0852f0c3c1fe829685bf4f4c56242cf808a048402983fd043651ec113826b0b2e121ca3c84a510ae160c5fd8bed212e16043d98181061e0a5e16795bf02264a82135d4d701ae09ac2068be717f62bd210dc0fd08f24772029c12107fa086c11686eb284e54043a08227089221b42a38597090e41ec0c6811700a6141c3b8863b09a60eda10dc21b07fa087c11f813c84370484022820d0f8a086c56f8a512ade2b1408983fe8437011408c821b052e2cd48568a80852f092412fc4510301086e0908045041a1f14ab79579150108368429079031a1d049b6818b822e1b8c0298448824301140da821304ba048419d956f04be08fc3e2912703dd048610980d9057e0a54116824f17f655e40f740458242219c3c68045295607bc98f88a3038608b2022c1210f1a063408b87c710ce0ff40c582df008a08320c5c4530e82129c1e1412183fe0ff48449159024242143e2820d03160ff410d822108ee54eca57418b87fa42248ac8121210a1f14106818b0e8e4c6437f80fc8317048484287c507fa42248ac820d266a4e5414b907b10da4db43a083c30dc6014c10e811706e6062c5cd4297860627d4195420d83fe08e42c79335169655bc5d183111ad24c8ca3d94b301e2089c04a82cb2b422fa42cb84870971))))) (q (q (q (ReplayFast.packedGroup 6 0x21c486f839d873a3f7a095cdb31b7e3674095930f075f087c8de43ab8c0a180421a816f0c960eac2aa43ad83c6192c2e682830cb90eae05480bd031d0ea6325847c807f00fc23f434189f24d0a09ecdd3008a40a204bc3fd03b2078c1d186070c02192c23c8ed5012e07fc8e6943f0f2e1d9c2c4813d22c204aa09ec5cf0b9a57a48948597002a0fec97785b8825704ac6df8d9d25663742095c26b073a21c47c240978c0e0ff423c8ed50c0a180430185cd1e520d041fe8479012e0ea410383fd08f21fcc09582e50786062409e822700f636fa1d4c28322524eb445d43a78b6612e219ec33d1b8a08f46ed43a59ebe09ac6ca43a38c960e8c1d28327864e094a1d2c3a50c960e8c18186010c0a181c78783a7155a081c76843a78c02181422680a908690e963008605089a0e8c3258303086a181c2e682df047603541d383a507520e1c78e43a985be360a1d3ced3070e0a0c6a543a5840e02a455643a38c960bca1d0c82309660aee2e682bb002a44a21cfc3a1073e0b7c1678dac87433e846d4833b1f5d0e7e6d3822d1f450e7613582df1ffd0e6e81d8df120a60ad4af4901a87334d0c938877921a50e5e1cb823b056a36f21cbcdc905be3f5a18cc3192002374c1358fe0872b40bc16f8de487270b3c19d8dce871b0e341c982bd0582376a1c9cdc5046240221c6cde520820afc809438b9b123c541bbc26b1e450d966f6901704d63fca194c3611bb636e41948de486c30d847f482311fdd0d8619d80452081026604c857286a70d4c6e28ddb047a36e21a9c33d1fd20afc7e7433d808a09ac80443319daa553401c8db286330c647e982b51b750c6616f8376860f0b046be42bb8b9e0d941fd4295a08e08b48164245848a3fb481682df1bc509161228fe5058e36f2122c1ef008a375a0adcf151e6208ec791413f9e2a3d141678f308237091408d8f0d04763c6a08dc2cf05623c1a057c07b02b5008e06480af0046046c18f938682371004127813f0236091c15d82950719095615d94270719046e1b09427063102be05780238046093c08d80c704a9046e127832303e643b49da8683027e05a4458822723be031cabc811a85d7448413340fb849e11f407d8ef8848b3c5c78482511e4d074e6eb826b2009064605e81d3048a0bac183932110da41ec05a819083a704a4188956503a50c3e358958284f309e4170c22720de063a13cc0bd049d05ce355817284cf0c8c0f9830f0f2907ae20b84b2839f099c37d8a18836f0ba4917418f83d60cc41f64177867a1fc426d84d71d5905d60ba817709b6138c71e4177a8b638620bace411ca6136470e416b9bce0ca46de410d821a05ac723826f1c7d05ae11082bd1c7504367228e3d0562393a07fcde31bce0af46e440499af608f46bc402b81b24edc1c780ff05c200ac1c8800080570b8419b86f90ee2165c32a81cf00560e2c0bb862f011241940b594fd01ce13f40628049004e19746a185b3249500ae17086f90caa073c3b894c503da00ac044810d06de49ac1a6410da22a21440db40ff81b20b8419b8747071e03fc00086f90ee2547435884d30b2e47242c191dd090e2dfc317810d2b0e132c0c781e681ff036417083370e8e4edc1c786e306a605d413c82ef061a03fc36d427985c219542cb83370e8e0cbc17a80ff0db656b4a9b81ad0c224f6c36b9065091644a428240ff8b2e08748ee80ff220607b4044847882eb0b8419b87470caa05d410e913523b905d636d95ad02ea4474044906504f207921c8d0c11e021c2c79c40d981b21022153c0c7054d0e3e1bd838f01b303649db80ae871f15040c4437b82be10221bacfe3200609ac6ea4095812a0dd21bbcdc70476374a146c24704920a32040c583090e4d840408572815f093c057824706f5095e12b82490dc10dd620c83fa86d7165c8a0425984b2343a1b3c421084a060a1adc00b06dd0c0618085c486a71ba406b4219841a1f120e0c1c104323ea42718fba8433136410c4351858a20121a4cd771df6052c74341b5869206d202cc58900b24d641e142738b7e09cc1e9856725290d261a48cd520910d3e3a39352869b0d3478d8f33047a3c321a6c34d057a0ca4783434d9e320944785421b9c56389c11e8e2482b3165c1e6815904350d2626c84d71d950d0e3d88fca808b0eac022433b875a0112194c3a900890c9e23180448607116c02242f388de011216fc3a700890b3e1d2804480f301e402242c787620112162c52100890b061d08044857f0e7c02242bd873a011215ac39b00890ac61cc804484df0e5c022426b872a0112128c393008908f61c8804484770e3c022423986ee0112118c3b5008908b61d9804484430ebc02240ff8a7a03fa0b1d11f02c5086e2a082b083ef07cc0fb401ba902006a0e6c58d0399015e02b840e832b177c0ca40ed89fa03b210ac605077906860d095e0817319d405c420fa4f257a40cc41f58c0a208a0f7c3a3008904a6837822681ff121c3a791f7025203fa066c0cd1a4d06d680e900d1d62142c26d8449184a035a0cfc1f3061e0c8c17e41238f7e15ca087c3e7024211cc263407b80f6011205ec123146e02d410780bd08d60f0a05ec227017a11cc08c81231ad2109c9d78a4920de275c107859703de043c51e4123844e41bc0fa86891ad2089c05e8473008a41bc991804322a6083c2c481192136) (ReplayFast.packedGroup 6 0x192c2e6812b1f623f7481a8f8d00724b8c3cb876700be0e1c1418e4921c6015a02fc02d074600dc300812b1f62180c81a86071daa18147ee803925c61e5c3b38f8d1ffa017c98791fd02cd015e02b8dd11f664874022903923aa409a095c607074600dc76a802d0c0a1804301864b0b9a17ac0f2838721c604ac10f80c5044904ae103812b0f2e1d9c0b78f71261e3e9a0b7c20702561e6c41d8797107a1d9c0b7930f1f9240047ff826100ae1a84416922b1c76060470583fd16520a020b7cf7b1f223e147c7823d04c23f143508f8b1c6e06041c781b12c0504ae09581a52c023e820b3c21f237a40ca024c3a3006e1814325804903b6444c09ec1d31fc9012601b802d0746192c024412b807250fc16992e3040e40d204acfa11f4e09ac6d440498c0e3b5430286030bd63f947c995f1007206a43cb87670c0640f430090370c0e3b540c985cd0bd6458481d86250c9e015c2ea8e4d0d5e0a0c81f90052c0a1dc201bc6050c9600dc024812b08fa3bcc8898079012904ae024803703b63bca024c0370c9611f430285cd0b6a01240ed83871dd63b9c11e8ee4809316d40248eeb1aea011477240498b6a444c0248d7f0a2a09ac78c40498092011415f8f068207059c00792d8812b36241bb851480f301e415f80451fad01e66e4823d1b7900fe1359010806f06e4325802d0c0e1814300803700f206e40f28e3508fa11e42c2803e80f31734325802d0c0e07941c3847d0c0a16d410d802d0c0e0794325847d08f216143028601007f01848d1912b087100de0dc8037007e1734325802d0c0e07941c3847900f2438c11180ad0372181c3028233012a2974054877e812b1a8480d8ff51a363db203cc037015a00b4303864b08fa181430185b5072200043b8841522c20a140fc81bd06b21e9435091391e22347476d403f815a00fa01bc0ad0b9a192c0dc802d0c0e07941c386050c0200dc01fc03f21c608ca01fc24706b100de7878f1d2c423b62016c60103c600fc01680d11b0500b601f8037005a07640f1860700f2040c6b98d751a3a1e4c04a410381a200fa04ac5cd0ba248240de8629050a1e840004079807e034401b81e30c0e180c2f58d731afe361424b80391a3a1e7c3ea812a807f01e401692df03c635243258037008a01e401692df03c6318c04a85b51c6900de03c802d25be181408181e30c0a35e2016c03f0c0a00dc0f18db10c9618043038079027a3f3c7ac802d18961e5c3b3887122c23f4201fc605006e078c6bc864b057e05bc3028079006e139403c86010c06192c12781ab007e0c4c18e828c83571d240b7c03703c618146de8fd70c02181401b8ff3006e181c3028f5b0c9618043028079006e04f40168c4b0f2e1d9c9878871043e46f47fa413d83b23dfc7c181d91ef2078c6cc82bf1efa16d412786a122c23e0201bc13d0c9600dc1358079012a16d4791413d8c9600dc135804503b2078c3038601067a3e1c7ae8d1d0f2e1d9c4389161201500de0f186070c02180c2f580371b1a371c6e280391a3a1e7c3ea813d1b82125c095c12b06b904f60f1803700f202542da8dc8812b0ea403c403780f207640f1864b047a00dc09e8d9f08fa078c0ec80790b6a369201bc7d10f2e00dc03c81e30c0e180432585cf0bd604ac0d58039287e34740d492d106ba174c6ed825d1a8e124c0b785f52712010c04a85510aaa162401385a9284106ae0f18d911b1e06ac8b08d9283571a8412785b51b2d04f6325860703c6017c11e80370ece4c3c8fe821f237a364c01c807903c6180432585eb237a37746f4816f1a3a1e7c3ea812b06ba124c2aa85b51be100de0ec81e30c0e1804301864b035600dc09e83a51b8e368c6f58c4b23221e5c3b3930f23fa087c8de8dee835735646aa8d531aba017c01c8c4b0f2e1d9c98791fd043e46f46af413d827a127403c81e30c0e18043258d8d1b8a098c103842f035504f624e803703b2078c30385eb02560d743e887d70ece1d7ca268d8b00be4c3c8fe821f237a364a095c64b085e01e204bc05f06f901e60ec81e30746181c30286010c963b5419883ad1e52312c3cb87670256192c30283a303c607643038ed5012e01e41d6860306320cc43008f2918961e5c3b3813d0f3e1f541358e77093a172c0dd83fd01b201ec113413d9b663dec7e48871261e0ebc7ef40978c0e0e8c0f1860506623b540ec86010c06192c2e885eb033a06fc09e81d11b9e372c62584970f3e1f541ae8097049e1a846e893070cb907460df819d008a3e2c8128c4b0f2e1d9c4389027260e39140de9209050a18a486f902a837f06747ee8db31ef6312c3cb876710e23f7c98380d11c7106760ce8fd91b660afc7e4419d833a01141358ff8833b36fc11e8dca80f305bc1d6819d00f106ee30383a31daa078c30283310c023ca4625879f0faa17ac04b835c80f3181c1d18ed503c6181419886011e52312c3cb8767044e07640f183a30c0a192c095864b0746078c30281d900f20ecc438839d237a087c0df81bb0c520a141d88374833b0eb430383a303c618141988ed503b2180432581d107fa17ac249819d07660eac3d28871073a46f410f930f1ffa3f248788c4a87571f4c89c835d18963f720cec5eb1b66067409541d183b20eb40f186010c0a181c1d183311daa192c1d5807b1b9e074409543b39ef609ac7c243b18ba2)) (q (ReplayFast.packedGroup 6 0x16c03f80d1078a0d241e881392376165c1a3850523920b92068c05700ea016c03f91ce80d3015c03c806100ea0b8c019828900b6028c323823300d20d22052d37100ad028644f80a12a2e35c2050c1510296399a046c1712345016e02b807920de089c030807505120b8c05c805700f2018403a82e305120c6c2c48187014a41bc11381850a7214fc2fa805a8067015c01980a10a7e0234061c05700f204a2046c05700c201e403a844905c60a2404640a180ae06bc0198079063607cc2c49603011608cc117806701420612060c2890299028602b801700fe018403a807905460a241719161211e0532019c05700660c6c2c481872a9208cc05b906f00fe018403a80792b1a51f40ee80a0816f019c94b40a18512030a019c05700c2028403c85890b2e028c01e83470a0e142435380332629028e02b831b26e1028602b807906361624296950e80ff015c030807900fe030405080a32a1e039c9e440a180ae167403c85390a7e028404540a380ae22c406085970b3a01e405183552c061e02051c0570b3a020c05195fb07820dfc05b40a380ae165c38e80790b12028a060c05700f201d417182891162089c05cc449011b1be409c86e9023a3a8a03fc06100ea01fc040c333089101fe02b807f0a7e14e403c806100ea0b8c18d858903ca1a8c9fb87f7030d01fe02b808100f2018403a82e3051222c4113831b0e3a1624061859701821cf40d781e500fe034410e84870c5e15cc37b84d3011a07342478287026a005405c40d180ae165c03c831b2376490c10888cf2abe1aca03fc0570b2e01fc09d93610229030e22481390df20702060c0570b2e1c7403c85890126001c10e95fb0592005484c408180ae01e4030807505c602041df81ec8103015c03c806100ea0b8c6818080816f015c38e80790b12165c1c080c101471c3c27885588103015c051808100f2018403a82e3051222c4113871d0b1202dc2cb838101821c3c2788bb48183015c2cb871d0b1219cc24381cd280215cc07183f9021502de02b807902720d22051c057010201e42a2853f2212028600b8bb48103015c03c806100ea0b8c14488b10102028c1ab80a08147015c040807905c60a2431880a188f20e7a040c0570636001c5f981c880c3015c026844300f21f0c2518bb5088606bc3e1957711620c6c38e81f3064a14cc040816322920acc051819b00ae0c6c2c4806128e602840c3818508f208442a2810f119d028e0ef862d0671028602b80fd02c20722049c3e70185024630f80568103015c2cb8539010101d602b80110646535402b8d690142435c1919323063607cc0eb80a3185644c201dc00d001600ec155405b80f61e22013c31128f6009a02bc05b00ae1d42036d14900e90136837804c80af008c3a4404f8022008c0cb401180ee162400880bd00b206249e185b500ae00aa009c6db22a652cc33e8479012617242b982f900ba013c28283c506fe0eec30a81088023162403d80b70a7e12542cb8c85028235a4991804300460044009806d223646ec09593ac802301ec0a08077090e00448d68c630296024488d80150e9e4eb48e682c8802701ec05b853f0b12165c2dd832d092a32140a08d692646010c03b8311011e09d4134804f002645ec0fb93b505fa46542b78504802701dc0628c630026194a027c771009e042437b86b70131023e8dd8115068e03a4284808f013102de642802307b502460688e168023024406080110c15029e29183c280db01dc1a4814902a9015e0c482d72445008e001805b213a000c9cb86e706220cd41918321066e54ac2ca87392792182402c80bd0046000c02c8311066a0c8c19080570b2a1ce49e493db213a12942df8597278e0f0c09c93ad0df2017c1c280cc80af000c9cb859506221ce4304805b0cea19bc6b4932300f2089c2068057066e4eeca9583210dce008c252834f0b7e165c1e1813900bf1be406683c7078a56d2011c699057203c428884bf040248b4aaf90ef0b2e0f0c01181cb1099008e374811d1d91000e00180a7016e07cc38e819f0e8e087c011867506464f2484e8a7501d2057423d826705d6548c036862d00bd02de0538747049e0c4412380d92aca0952053c0c50005028e0d7811280071d1c1278003043e008c0518247054d028e88794691a19000e3a38699049e000c05b8e2e804f43d494c87cf0146039c8dd8027025a062203fc48d1a1d006e11f82491649001606c8159000a04bc2a085b302d20b640988d0f091a006c23c807f014d05a62a0823682b3001402c847c808b08c40228ff0819305ac6f14005800a4dd40649495000b05642a0800505ae0322002c1590a824e8c002413781f604dc326415982b208da0b3c2c704de07bc6d84159a71e0564202874c82b304bc0ac40fb805a43a2002c00501f504f61cb813c828f3acc26d902081eb14bc16686c901ea0c040a3834b00ee190c0cc415f843255ba0a6cfc31f4a09447d641238e8e057a03cd3cd02d100fe03c8fed007e378a04cc099024504ae18682db20ee06b4aef9215235d025620b804b0966572a02fc0fd114e048202bc60d02990126016864c806f0bcc193402d805a0e8c30386050c02180c32580371daa012402b81db22260c64794809504c2458402f86a103020684aef90770e95017e1ce8dd080af181c1d180371daa00b430286010c06) (ReplayFast.packedGroup 6 0x3c741608f3e80a3003402881f106a50146018800d00a23c7415f8f3480a34ba4905814a806300c40068353071a4ba461d814b00a2028c6f64051812a07d2018c0c31bd900a602580eb21490036006834b01920ca401480c31bda0cec061905080530324006839307290036006803101c2014402e810722263e6c092811519c647547628f49052200d43d287a922721e0c06984d5027613ac09491eb08564bcc7418e111ed24a2401485eb0b9a06a4894825d0be9034e09281bf205e1c140698e56824b444c7cd807f20820b1c817841702a63d2409287790786136c762412589aa04ec2b984fb1d8a0a4401a87a90f0647ac3818e832122413a083c05d001a00c407095e92266002cae581b1082e052202ec03101923fba006c03101c23c3c227813b00ba041c006800b225210cc2e6836909620692070cd2919ea18140d140cf8f265132028c0311b723794302863100a251241b640518c62181461d95e922660a0c0058d4f06de06c420b841d1b9e033c6a3403180a236e461d80311bb608846e780e11bd642446ae815f00fe105c0a991131e92368409284d5027615cc27d849b1ad9057e307833f06da0034005844f0866057a106c4ff02a618ec9a1805d2252002c083415380fe105c1a0412587861de426d8d6c81c300c43868dda8063038427a803124b60f24108403181c204a49798d910be613d46b684f31e9213ac09d8c3b0856351c88980311b4200d43d29139035209743808deb10a6054a070c1610976085c6f54051841a01ec028405d87424552028c22d04620144812805d089e1c142128e510196383202ec231045a01448128d1f0276017408484870ae6105c15d836d001a002c219405d8806444c7ca82711c1a04ec26a8d1f00fe105c2b984f909f63d2475e8291006a1ea43c191eb019639fc728804b00ba0a0a028c22d042206fc08a821909aa04a427984f525e63d2475b8ed52a9a444c02885f31f1a0a4401a87a50f5244e43c181a923d6049412e8e7b01c20a8a10cc211037e058425d9035042f47541f74161870a085c1c14115821e04540b08385042f17341ad4211844e0454087855c837f02e40988417037e038c27583850706005cad9420d845a190c1b08fdd01863fca104c1090e5248c421580aa840f40541168dc884033ccc1588f2483f307e41008dc904de375a100c2c7057e40120fcd02d1bc60ad480841f181860d920dfc109026212ac07140c98c620122022c0c9008a411c19d8fec8287050c80a8fd7067637220a1c14304a20b046de40c185c60302071c1bf0ae6016c07141439bce09ac7f8407780ee1e8c116814283df4f24394867c83db089c0f2c0e50311077e007916e83a70d0c0e984d709b23aaa0e9c2ff1d4d067609d81090d81059e0ce8167033a074c6da823b1b81074e0ce82b505be3f2a002c00500560dea0e8c0b501662bf20e6c46104a5072603f90be838f071c12984611749071e2348455176d071609d804901f61e9a0e0c04901f6130a0afc13b0961015e0af80568247048c02b41bf874e015a0ded0fd00ad06ee139805680b3016402b41b9abf6015a0dac25900ad06ce0da805683630dac02b407380e6015a0d7c49500ad02f605e8056835b083402b41ab855e015a083c10700ad03960728056834b0edc02b41a1a726015a0cfc30b00ad066e8d8805683330f3402b41978a2a015a0c9c55300ad061e3e58056830b1e7402b401f803e015a0b9c2e500ad05c6991805682df309402b416bac36015a0b4d62300ad0586a16805682bb4f0c02b41599aca015a0aacd6900ad05469a98056829b473c02b414ba19e015a0a4d1dd00ad04ee2cb8056826b16ac02b41318b52015a094c53900ad04562a380568227151402b410f8a82015a085c53f00ad04262c1805681fb11cc02b40e98b7e015a071c5bb00ad03662dc805681a316dc02b40c38b6a015a05cc5af00ad028e2d680568137162402b408f8b0e015a03fc58500ad01e678b82211e3501d613782bd1e4d01ae0b98619206101a692491050465017e43c805680bb17341b7401180ae15bc38e85650ad615c402d85bb0c2e01a402e94b10cfa017c34c8277002230ac62d8cab03ae3bb438b81f106b1017e17a872105f61c7c117823521c6137202ec05700d215942b585710ade016c2dd86170e3a017402f91cd2b1a099a02fc0570e3a15ac2b293c480bb015c2b2856b00b616ec38e874b00ae159402d856b0ae215bc2dd83a7030a061c021807900d2185c02e82fb05ea1c7410b91ad05b632148dd808f00be0f0a034c2f514ea015c38e856b0aca016c9e240618d9e168202dc1b300ad00ce02b8033038a070c0d7807500f20c6c0f9828905c6016c06180610ada15bc17e822b0136123405c406180ae01d406180790066070c17181c7038a06bc03086f90ee201a4a2885390a7e0dbc045804901fa16d4060406980ae00cc18d81c300ea06bc0e280c300c21be42cb80790b1201a4aae850680d3015c01981c30df2165c03a80c300f20b8c14481af0a060c2402b80790d4e0d22030c05700f20b8c144831b0b12557402b80b90b2e1424287853f01161aea02dc05700f200cc0e281af063607cc17882f90412028a019c05700f204a402b807900c201d4171805b006601fc034806b0eed01a602b806900f2018403a82e3006607b401681af0512))) (q (q (ReplayFast.packedGroup 6 0x3ed2018ce930222053c1588e79028a3eb2014c0092c06043406a883e80170164005400d9caa1364721400b80120104b01808b00160544212815502b20ba4176943d01e5002e0048e93071e45f40148107044e047405740098062003405c800b0b9a00d40048849030500d601a8f4501920e2a01ac031001a144401f8d88801700c400680b9071e04640248035028611e41c19129025205ac00b800b0832429201fc33b032d00de13c81d51e8900d6006803102620e3c08c8009006a011c1134035824e3a4a006c031001a190c0288035008a375c1678dbd0c8601441c7803f0aa213cc6fa912910a600da022c33b045a3f948ea903f0e02511c81e403f830a0e0a01ac00d0c86014401881190c7600fc19d822d1fca40fc01a878a807f190c028863b0232375c6fa82cf1b7a00d401bc7011be500d62e685d9071e12ec9fb86d70aa20da404781bd08364bba006ce93001a375c6f38035001a01246f340358c6618b4318862f1b4a37c46e48037052210f42718096801b00c4749800d206200fc9058e7d014a401407d903f101e18cc8f18f92801b003401a803f819204f201ac031071e04447498031241603ba006c2df00620e3c075800d044e496c03b400d85be03ac0288031071e3a4c006838906f23e7403b8705268649c472c90590736110411482c307320a4a006c051023204ec0c284f309d610ac97990590852384c7b5911301520032018c03103f2091401a803f008a40c41638de6808b08c41108dd6807f07e41228035052a378a01ad5e902760614068807f229500c608c8e93007e01140258de3208e0b0480880a1209a11e420b8423084a444c0188e0f1f3200d43d29139034e032c7b38e5502d206c438240a19bc60b040509010809700fc02580bb01fe08c415f901481770114050c1190419012e025803f008a3a4c05084db017604ec28591f702d209fc1388031222602fc3838de6817f08c47b58e1301533e742fc820b017d02866fa823120b1012e01f80450142424402a80450232378c82590470582404423c81530e02413201fc0a906e600fc06080a12122012cae581b9015e0b1406c40c1815203040e080bb01b3016c07d904c818302a474984d9038202ee22480b1800a0642054c0c9038203ec01583c2814b44ccaf4800b030a572a02dc4e309ae3b0a02bc01502c249e4022404d8276042c0d5403b80e246fa01cc03b03c6076c01c9161009a0c8ca78404d807200ec0ed81e103be4b740c883c3007603ec16281d304fa05d41b186e906b2091cb10900e807300ec0f08039044e063c0e7831b015244fa01cc1df007600b40f1813708920b1401d81db03c204e40268eaf1d523a5c74e823b047200e42ff8eb500ae1e9489c8c4b25a250fc75e8dfb03fe109cac84057a61e482410f8806809b04742244047884a05640a5831703d602c200ac01508920b841628f3c802b011c08c838f0aa200ec25e84ab00ae0104045801501c604d41044047871e154408c803b026212f425588ab008d00ee08d834d071e154405c81310186016c06080bb0386480c02681430076022cb018015036e0294a5940bb8176046c07b8276818302ec08d834d01860e3c2a89335018102ee1a6811b01860cdc16a8842814b05640528419095d02be224816f01ad025e9069201012d02ae067920c80db0acc8e082ad00d9022602a80ae810f0f8c0b34061800a0dea02fc44900bb3cf479184d91d2500ae0a39010804f49e402e4013800601fc06c4005831202ec0028013021e07040e28199004e11e2009c005033e043c00981090176052424383c507a2018402f86b102e5004e044808700560b5c16e81af033e043c09d809b02aa0c440f28059004a0cb40094087820a05c2015c1af033e00ac012867c8057009400281af021e02240bd802b091619240aa8043015605f40fd90d50d3100ae072810f011205ec0ae813b02aa010c8a9817e800b0014044808705ae00aa043c0bb01ce043c0bc817b02ba067c09d86db02aa0794012810522a605fc076808681cf04bc0878179025a05ec07385e2825f4f940878179025e05ec263808709fa4764025877106e105762b2801102b9000600084c51e7905b603f81a0824b404408ac2b1208d03d6020808b00ca079c07a92f280230bbc00840f581ea0f0a083c28b01eb04a40ce4079a84e2da203ac073221201c415b405d80ba01d4100405d80f23c6202bc05d020d00de810903f056a37d2001c15f022a089c001803729ae303a01bc15f022a089c00181250046071c22680370216509c11f82e7161e015c60480f504bd015e0118057096e0602001c46902be04540928037089a089c0478003012a535c5f84003844e000ca6b81930785057e22a81cc824b00dc22681250276042c0cd412581ae1134a6b81ec822b11340f2411185e609e202ec05d056a08b478d41079e2e0c1c79340eb9b7a08b47f840e39e623d141588f2281c31ca4055814a81a71c74243813b0222072438d40958276042c0684047821248c43948573008e05b202ecd81056235ea028c05d040e014415a8de680bb40c480282c11bad01461588206801b00c400680511b8a373c1588de480a3014411682b52025014681782c11ff900c6006803100a20172014c3670013016c05c813124b6012c25e8425082e002407185d1005203ac087849080bb) (ReplayFast.packedGroup 6 0x321401840078dd204ec1e140018276062409d8081001a003c020800700021d04436907b031a045c0e1800a801f04ec22494d70bdd0036020907e801704ec0364007827602b4a908448800304ec00080070aa2002c09d80010aa205343a5847900ae00240ec84ed0075002e09d84070016028c1078039010d002e07493c702a1001e003800d001604d4098800f040a04ec30e86f5005d003e09d844920de000c988877b0dea147a006c00b026204d4003800102761124a9593dd27920b8c22e8bb527ee17d43ac9121241e4424aad827720de000c18a400b800e000409d800b029a4f2484e94a30cfe506c0068675001e01a413b400f80e6053484e8631011a0212006c001294619fc0a6813b0892089c001800f002a18ec00640158276159c884827b0bea184c0ca400f827631e49d691088017001c07e800b063e0c6c33e400b8abe001c07e81ef0146000409d844902b2002ca9593dd08ba4fdc97a85f501f24424015400b8086000409d844926924c443bd86f500160b448dd85f5221200d2005c13b089204e4749811d05c1001e003813b02720b4400080070016157c09d800f23a204e4150856923761ca401f80fd0862007ca9683d507ae07a2005c001000e002c05181350299002ea92845c800f000409d84490ad2157c00380fd0862002c09a874b2792549446785f5061e4fdc88480cc8017001c2af856901fa10c407483d502761124749811d00d609e2003c2270276112400380a302620594005805c800f089c000801505a2006409a814d02762ed4003831f119e500c00e80170cfe4f848844019827600b42244015844e04ec22482e32a4a04743a58e92800300a401380010abe159c00a856901d2053404f8227000600dc98b808305c600f409d8449234e3a2c05b801903963caa01bc5670abe15a4014801501d2009c0a6809f0006000409d84490ad60aa439a84c923ae0f0410181770df20a7c14d91c303ee07f2014c0270002005409d80a3078e06ec101813b00bd009e000813b03c649e40148001002a04ec0f18026802b000409d81350226040c00440018002005409a81130011005600a8036808304ec14b4037827600be03e8448802b00bc09d86f9053e0a6c00a813b024218ec9079149024204ec2b5814d00d207f200ac13b0abe159c00a93430c760eec90784c8802b04ec051802f0002005407e8165044d00be000813b0abe159c0178041006e4a043178a71099101061e280c8806f028c09d802b089100be32182b9027611242af8567006e105494084c921d20d7c0178226806f000409d8449006e089c020817701220442020c55f0ace03241df8041099100de09d84490002157c2b3803701920efc2648049008315a40c382a9003d00de0bb808700060d7c03d8350800304ec0078139053a0a641528037008a010402380010146089c09d84490093000c006c6e90019000609d800f006e04e414e8299054a01140208047027600042244047826a04c408992870279010609d8139053a0a6415280370082011609d863100e9010601b813b02720a8427680910077458411980f2806f04ec01b804100760d7c3bc8029024100de01b8041826a04c40898ce300a100de09d800f0abe0104051812100e21fd48df8036808300ec09d8139054a0104029403b8276157c2b384cb0076024a020c13b02720a9422480010276003c307836d077603a2015ce930056136402d904c807f04ec40b403d8276157c007820300c600de00e80e0806b095c0d94031806202c408e83c280631be4002813900623ae406e80db01aa35bc6fe95491c3900c600281390df200c4058804f1ade0f740538ec0806302c402a8ec101863a4a016c11d1d2500a6051801480330c94884910b02c60bdc311400d8a4640aa005c009078e03a2004c061005200dc014801900160024749800d03ba075c0a0818b105e019ca838f451de63b847a787991c1100360a080290032002c004800d007a1a9c0c5400d801a3a4a014c0091d2600a401681e3001900b60048061005900a60048061005200b60f1833705c100a6004806103c600b40f0803d00321a9cb0181db00160cdc7828f151e463bcc71a8ee12c4204dc12391768033002c00480e900c20064113807f03420f2c0ad40198012002c74980e902b604fc03381e32466003678281451ce1002e02c80290012002c02085c70116580c032801903c600c401a800d24b605b4927400d8016002401485c70082580c04580650032078c0188035036a0032018c0090032078c020808b0b8e002c42981b500620f0a01ac0351ec639e47c48e43203e00fc80a4035806a0ac47268e7d1f2640f476a803f819e490201ad0571cb23e747b58e85289a18ac96a40198012010404580650052002c00c8185042a079a00cc0350012010404580652c06171c014800b1d264a1401f917d0aa202bc24980190fba047c02280d51c2901160a28fad1f8e02ac7bb4019822239f400c903c807f002c0744035801201042e3800b006a041c113928724b63c8c1e182c5022a20fa01ac00b00fe0684006c00d0012171c00583c306f200c641f8111058a0492006c0090082580c2e3800b1d26482c0da83c3107e035400640298016002402092f3030a077402c80310b8e12f41e181e1005100c602c800903c203d42e3800b008200a48be80312ae6)) (q (ReplayFast.packedGroup 4 0x60058001048e090452a94270495002e000800b00562a12005c249003a0006000800d009e0554837809d0006007c0058019161d0036030800104f2008c5db8305059a2064195802718110006030821300461c8c1248025018a1a64000874b0e76008472e4001804a0c6c04d80230e46013c0b8815520de03c404e8003001600a406f80b303a22b24a1394d70b020b2c363826515a6035c1268321001a0002014d06f00461c8c99a812a804b008c39181f3006600940b88155064641bca89810104da520cac68626804b00cc124845100f1002602680250011008e0118061147200a45578c1720de509c5fd800317162c440058014804700a4011802d005e00c45568249150900c638e801500de092403c402f805e2edc11f8b0e805f2fec1248ae2805b018411389cf11620fcc2f79080805300a4121802b848e2eda014c023048e305a013c1ad0f89009608b8088802f1354058811d0f82554c00b401f8166037a000c001013100761218aac8027000422680128033026c0fb817102aa0c44191832f276a44c417e90e52b31005e027815702e100568568032801f0d7c07e871d2a86003c1fa81b08023042c09994e2801301340044007800e1172007c10b07c1003601286b8801700446524005800a02f2003c12300b10006000813b000e) (q (ReplayFast.packedGroup 3 0xb9c3e28015000a001e3d5956f04bd00160068015000202d4a9083c320fe1b8c840868300c2031c13c8021064a11440e183df00121d2c147800521a6034c003400580c2002c02a807b04b60012005d51f0eb20184008800f2346111a004c001018e2a34a43878f0f0e1e3484480b52a420f0c03082790012002c12991591799005600080b521020054abc8020802b0004a4390850f8a02d403080c704f20b34273956f0302006438e8015018a0b447114019aaf2006a006c001016a013c0aa809d01bd002e000939727ba18240af8253272219ec49786570bee2baa002cd7d018635fa000c00b000a0004a138c8505cd) (ReplayFast.packedGroup 2 0x80050606000c0038013035e144400b83c2800f00040028461016a001ca86801505cd001e000800508c2000c181844d013602d4840950d2a420d1417383c30f8a02543a580070042000405a9521078641fc37190810d0611440e1800b0465001600080b5001a031ca43950d210a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30549 : (runProg 6 (evenMask 217) (s30549,get4 s30549 0) p30549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7773,(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),Z4991,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨(R u113 Z2549 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z4087,Z176,Z176⟩,⟨Z1357,Z5454,Z1357,Z1357⟩,⟨Z2083,(R (R Z6236 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2786 u120 120),(R Z7277 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z491 78),Z4447,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1501 29),Z5553,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2233,Z6576,Z2233,Z2233⟩,⟨(R u60 Z3054 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4608 u120 120),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1800,(R Z5676 u120 120),Z1800,Z1800⟩,⟨(R u45 Z2337 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,Z7593,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7796 u64 64),(R u65 Z30 65)⟩,⟨(R u24 Z1149 24),(R Z5017 u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1961,(R Z5858 u120 120),Z1961,Z1961⟩,⟨(R u49 Z2586 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4316,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1394,Z5474,Z1394,Z1394⟩,⟨Z2158,(R (R Z6312 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u24 Z2844 24),Z7346,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z528,(R Z4499 u120 120),Z528,Z528⟩,⟨(R u93 Z1580 93),(R Z5577 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2251,Z6640,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4658 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R Z5713 u120 120),Z1828,Z1828⟩,⟨(R (R Z2457 u16 16) u47 47),Z6813,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,Z7818,(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5043 u120 120),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1987,Z6024,Z1987,Z1987⟩,⟨Z2626,Z7143,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4354 u120 120),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1419,(R Z5504 u120 120),Z1419,Z1419⟩,⟨Z2179,Z6396,Z2179,Z2179⟩,⟨(R u60 Z2949 60),Z7381,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5604 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2275,Z6713,Z2275,Z2275⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4715 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R Z2487 u80 80),Z6849,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3596,Z7721,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z7851 u64 64),(R u65 Z115 65)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨(R u8 Z2040 8),Z6140,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2743,(R (R Z7173 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z406,Z4403,Z406,Z406⟩,⟨(R u84 Z1456 84),Z5533,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2205,Z6512,Z2205,Z2205⟩,⟨(R Z2998 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z594,Z4567,Z594,Z594⟩,⟨Z1752,(R Z5643 u120 120),Z1752,Z1752⟩,⟨(R u109 Z2314 109),(R Z6763 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,Z7537,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1031 84),Z4969,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1865,(R Z5766 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z6867,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3652,Z7745,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7777,(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z4997,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1942,(R (R Z5819 u103 103) u120 120),Z1942,Z1942⟩,⟨(R u113 Z2553 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4096,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6256,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2795 63),(R (R Z7298 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z498 78),Z4462,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 Z1507 29),(R Z5559 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2238,Z6592,Z2238,Z2238⟩,⟨(R u60 Z3061 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4623 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1815,(R (R Z5683 u103 103) u120 120),Z1815,Z1815⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3437,(R Z7604 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7800,(R u1 Z36 1)⟩,⟨Z1167,Z5023,Z1167,Z1167⟩,⟨Z1967,Z5968,Z1967,Z1967⟩,⟨(R u49 Z2590 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4324,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1404,(R Z5482 u103 103),Z1404,Z1404⟩,⟨Z2162,(R (R Z6328 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u24 Z2853 24),Z7355,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z542,Z4515,Z542,Z542⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨Z2255,Z6656,Z2255,Z2255⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4667,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1832,Z5719,Z1832,Z1832⟩,⟨Z2466,Z6831,Z2466,Z2466⟩,⟨Z3503,Z7698,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7830,(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5052 u120 120),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z2001 u47 47),Z6064,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u84 Z2664 84),Z7147,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4364,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1426 60),(R Z5513 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2183,Z6420,Z2183,Z2183⟩,⟨(R u60 Z2962 60),Z7393,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z573,(R Z4538 u120 120),Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5613 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2283,(R (R Z6733 u16 16) u80 80),Z2283,Z2283⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7481 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4955,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,(R Z5743 u120 120),Z1852,Z1852⟩,⟨(R u49 Z2500 49),(R Z6855 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3616,Z7733,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,Z5436,Z1336,Z1336⟩,⟨(R u8 Z2046 8),Z6156,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2754,(R (R Z7191 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z4416,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2212 u47 47),Z6528,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7415 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z601,(R Z4576 u120 120),Z601,Z601⟩,⟨Z1759,(R Z5655 u103 103),Z1759,Z1759⟩,⟨(R u109 Z2319 109),Z6770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4973,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1869,Z5777,Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3671,Z7749,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7781 u64 64),(R u65 Z22 65)⟩,⟨Z1140,(R Z5004 u103 103),Z1140,Z1140⟩,⟨Z1947,(R Z5826 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2557 113),Z7022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨Z2133,Z6272,Z2133,Z2133⟩,⟨Z2810,(R (R Z7305 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z503 78),Z4476,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5564 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2242,Z6608,Z2242,Z2242⟩,⟨(R u60 Z3068 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R Z4632 u103 103),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1820,(R Z5694 u120 120),Z1820,Z1820⟩,⟨(R u109 Z2363 109),Z6801,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,Z7609,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R Z7807 u64 64),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R Z5029 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z5992,Z1971,Z1971⟩,⟨(R u113 Z2604 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4332,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1409,Z5488,Z1409,Z1409⟩,⟨Z2170,(R (R Z6344 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z7367,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4522 u103 103),Z554,Z554⟩,⟨(R Z1654 u88 88),(R Z5594 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2259 60),Z6676,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3196,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u84 Z923 84),(R Z4680 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1836,(R Z5725 u103 103),Z1836,Z1836⟩,⟨Z2473,Z6839,Z2473,Z2473⟩,⟨Z3547,Z7707,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z7836 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z5421,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6084,Z2032,Z2032⟩,⟨(R u49 Z2693 49),Z7153,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4375,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u84 Z1441 84),(R Z5517 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2187,Z6436,Z2187,Z2187⟩,⟨Z2989,(R (R Z7401 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z580,Z4547,Z580,Z580⟩,⟨Z1729,(R (R Z5628 u103 103) u120 120),Z1729,Z1729⟩,⟨(R Z2292 u124 124),Z6748,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7486 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1017 84),Z4959,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1856,Z5754,Z1856,Z1856⟩,⟨(R u113 Z2508 113),Z6859,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7737,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5441,Z1347,Z1347⟩,⟨(R u8 Z2050 8),Z6184,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2777,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨(R u93 Z1489 93),(R Z5543 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2222,Z6544,Z2222,Z2222⟩,⟨(R u63 Z3018 63),(R (R Z7421 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z611,(R Z4592 u103 103),Z611,Z611⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨(R u109 Z2325 109),(R Z6778 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7580,Z3357,Z3357⟩⟩,⟨⟨Z1042,Z4979,Z1042,Z1042⟩,⟨(R u45 Z1886 45),(R Z5790 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2525 49),(R Z6880 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3677,(R Z7758 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7792,(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R Z5008 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,(R Z5843 u120 120),Z1954,Z1954⟩,⟨(R u49 Z2576 49),Z7059,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7318,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z515,Z4491,Z515,Z515⟩,⟨(R u93 Z1533 93),Z5570,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2246,Z6624,Z2246,Z2246⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,Z5708,Z1824,Z1824⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6808,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7813,(R u1 Z45 1)⟩,⟨Z1200,(R Z5034 u103 103),Z1200,Z1200⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u113 Z2614 113),Z7129,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4339 u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1413,(R Z5495 u120 120),Z1413,Z1413⟩,⟨Z2175,Z6380,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7375,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4527,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2269,(R Z6700 u64 64),Z2269,Z2269⟩,⟨Z3207,(R (R Z7471 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z936,(R Z4695 u120 120),Z936,Z936⟩,⟨Z1842,(R Z5730 u103 103),Z1842,Z1842⟩,⟨(R Z2483 u80 80),Z6843,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3578,Z7715,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R Z7842 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z5425,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,⟨(R u113 Z2719 113),(R Z7162 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4386,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1447 84),Z5527,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2198,Z6496,Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R (R Z7406 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4559 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1735,(R Z5634 u120 120),Z1735,Z1735⟩,⟨(R u45 Z2299 45),Z6755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7522,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1024 84),Z4964,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1860,(R Z5761 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2512 113),Z6863,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,Z7741,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z150,Z4076,Z150,Z150⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6212,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2782 u120 120),(R Z7264 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z483,(R Z4440 u103 103),Z483,Z483⟩,⟨(R u93 Z1495 93),(R Z5547 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7436 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4599,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1788,(R Z5668 u120 120),Z1788,Z1788⟩,⟨(R u45 Z2331 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4983 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5796,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2529 49),Z6893,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3688,Z7769,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7774,(R u1 Z7 1)⟩,⟨(R u24 Z1106 24),Z4992,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1936,(R Z5803 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2550 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4091 u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1359,Z5455,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z6240,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z7278,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),Z4451,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1502 29),Z5554,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨(R u60 Z3055 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4614,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1812 u103 103),Z5678,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2356 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,(R Z7596 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7797,(R u65 Z31 65)⟩,⟨(R u24 Z1154 24),Z5019,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,(R Z5864 u120 120),Z1962,Z1962⟩,⟨(R u49 Z2587 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4318,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1395,Z5475,Z1395,Z1395⟩,⟨Z2159,(R (R Z6316 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2846,Z7351,Z2846,Z2846⟩⟩,⟨⟨(R u15 Z531 15),(R Z4500 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1581 93),Z5579,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2252 60),Z6644,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3158,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z883,(R Z4659 u120 120),Z883,Z883⟩,⟨Z1829,Z5715,Z1829,Z1829⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6815,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7820,(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5045,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1996,(R Z6028 u64 64),Z1996,Z1996⟩,⟨Z2628,(R Z7144 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4355 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 Z1420 60),Z5510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,Z6408,Z2180,Z2180⟩,⟨Z2956,(R Z7382 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z567,Z4534,Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2277,(R (R Z6716 u16 16) u80 80),Z2277,Z2277⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4716 u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R Z7722 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7852 u64 64),(R u65 Z116 65)⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨(R u8 Z2043 8),Z6144,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2748,Z7177,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),(R Z4406 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u124 124),(R Z5534 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨Z2999,(R (R Z7412 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z595,Z4568,Z595,Z595⟩,⟨Z1753,Z5645,Z1753,Z1753⟩,⟨(R u109 Z2315 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R Z7538 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1035 84),Z4970,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1866,Z5769,Z1866,Z1866⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3653,Z7746,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7778,(R u65 Z19 65)⟩,⟨Z1114,(R Z4998 u120 120),Z1114,Z1114⟩,⟨Z1943,(R Z5821 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2554 113),Z7001,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4099,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6260,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2796 63),(R (R Z7299 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z500,Z4463,Z500,Z500⟩,⟨(R u29 Z1509 29),(R Z5560 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2239,Z6596,Z2239,Z2239⟩,⟨(R u60 Z3062 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4627 u103 103),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1817 u103 103),(R Z5685 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,Z7605,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7801,(R u1 Z37 1)⟩,⟨Z1191,Z5024,Z1191,Z1191⟩,⟨Z1968,(R (R Z5972 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u49 Z2591 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4326,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,(R Z5483 u103 103),Z1406,Z1406⟩,⟨Z2164,(R (R Z6332 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u24 Z2856 24),Z7360,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z546,Z4516,Z546,Z546⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5590 u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u60 Z2256 60),Z6660,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7464 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4668,Z908,Z908⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨Z2467,Z6832,Z2467,Z2467⟩,⟨Z3505,Z7703,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7831 u64 64),(R u65 Z70 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5418,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R Z2002 u47 47),Z6068,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u84 Z2670 84),Z7148,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z354 8),Z4370,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1429 60),Z5514,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2184,Z6424,Z2184,Z2184⟩,⟨Z2965,Z7395,Z2965,Z2965⟩⟩,⟨⟨Z574,(R Z4539 u120 120),Z574,Z574⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨Z2286,Z6734,Z2286,Z2286⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z979,Z4956,Z979,Z979⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨(R u49 Z2505 49),Z6856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,Z7734,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,Z5437,Z1337,Z1337⟩,⟨Z2047,Z6164,Z2047,Z2047⟩,⟨Z2756,(R (R Z7197 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z5538 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,(R Z6532 u64 64),Z2217,Z2217⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7416 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z605,Z4583,Z605,Z605⟩,⟨Z1760,Z5657,Z1760,Z1760⟩,⟨(R u109 Z2320 109),Z6772,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,(R Z7556 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1039 84),Z4974,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1870,Z5781,Z1870,Z1870⟩,⟨Z2522,Z6875,Z2522,Z2522⟩,⟨Z3672,Z7752,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7782,(R u65 Z23 65)⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨Z1948,(R (R Z5828 u103 103) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2558 113),(R Z7026 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4105 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1382 u31 31),(R Z5465 u103 103),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4484 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1530 93),Z5566,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2243,Z6612,Z2243,Z2243⟩,⟨(R u60 Z3072 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4635 u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z5698 u120 120),Z1821,Z1821⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6802,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3465,(R Z7611 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7808,(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),(R Z5030 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z5996,Z1972,Z1972⟩,⟨(R u113 Z2605 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4334,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1410,(R Z5490 u120 120),Z1410,Z1410⟩,⟨Z2171,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2171,Z2171⟩,⟨(R u113 Z2927 113),(R Z7369 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R Z4523 u103 103),Z558,Z558⟩,⟨(R Z1655 u80 80),Z5596,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2260,Z6680,Z2260,Z2260⟩,⟨Z3198,(R (R Z7468 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z924 84),Z4687,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1837,(R Z5726 u103 103),Z1837,Z1837⟩,⟨Z2475,Z6840,Z2475,Z2475⟩,⟨Z3563,Z7708,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7839 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z5422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z6088,Z2033,Z2033⟩,⟨(R u113 Z2708 113),Z7156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4376,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1442,(R Z5524 u103 103),Z1442,Z1442⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,⟨Z2990,(R (R Z7402 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z581,Z4548,Z581,Z581⟩,⟨Z1730,(R Z5630 u103 103),Z1730,Z1730⟩,⟨(R Z2293 u124 124),Z6750,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4960,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1857,Z5756,Z1857,Z1857⟩,⟨(R u113 Z2509 113),Z6860,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,Z7738,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z5443,Z1348,Z1348⟩,⟨Z2067,Z6196,Z2067,Z2067⟩,⟨Z2778,Z7241,Z2778,Z2778⟩⟩,⟨⟨Z469,Z4432,Z469,Z469⟩,⟨(R u93 Z1490 93),Z5544,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2223,Z6548,Z2223,Z2223⟩,⟨Z3045,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z612 u80 80),Z4594,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,(R Z5664 u103 103),Z1765,Z1765⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1070 93),Z4980,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1894,(R Z5791 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2526 49),(R Z6882 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,(R Z7762 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7793 u64 64),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z5010,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R u49 Z2577 49),Z7061,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4115,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1390,(R Z5469 u120 120),Z1390,Z1390⟩,⟨Z2152,(R (R Z6296 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7323,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4492,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5572,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u60 Z2248 60),(R Z6628 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4651,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,(R Z5709 u103 103),Z1825,Z1825⟩,⟨Z2435,Z6809,Z2435,Z2435⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7814 u64 64),(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),Z5036,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1976,Z6012,Z1976,Z1976⟩,⟨(R u113 Z2615 113),Z7137,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,(R Z4340 u103 103),Z316,Z316⟩,⟨Z1414,Z5497,Z1414,Z1414⟩,⟨Z2176,Z6384,Z2176,Z2176⟩,⟨(R u113 Z2939 113),(R Z7376 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z562,Z4528,Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2270,Z6704,Z2270,Z2270⟩,⟨Z3208,(R (R Z7472 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z957 u20 20),(R Z4696 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨(R Z2484 u80 80),Z6845,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3579,Z7716,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7845 u64 64),(R u1 Z102 1)⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨(R u8 Z2037 8),(R (R Z6112 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2726 113),Z7167,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4390 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u84 Z1450 84),(R Z5528 u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2199,Z6500,Z2199,Z2199⟩,⟨(R Z2995 u124 124),(R (R Z7407 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4560 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1736,Z5636,Z1736,Z1736⟩,⟨(R u45 Z2306 45),Z6757,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R Z7530 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1025 84),Z4966,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1861,(R Z5762 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2513 113),Z6864,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7742,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4078,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1354,Z5449,Z1354,Z1354⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6220,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2783 u120 120),Z7267,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4442,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u93 Z1497 93),Z5549,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R (R Z7437 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4603,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1789,(R Z5672 u103 103),Z1789,Z1789⟩,⟨(R u45 Z2332 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3410,Z7589,Z3410,Z3410⟩⟩,⟨⟨(R u93 Z1088 93),Z4984,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),Z5797,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2530 49),Z6925,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3707,Z7770,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R Z7775 u64 64),(R u1 Z11 1)⟩,⟨(R u24 Z1107 24),(R Z4994 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,(R Z5807 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2551 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4092 u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1360,(R Z5456 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z6244,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 Z2789 63),(R Z7282 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4454 u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1504 29),(R Z5555 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,⟨(R u60 Z3056 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4615,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1813 u103 103),(R Z5681 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2357 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3433,Z7597,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7798,(R u65 Z32 65)⟩,⟨(R u24 Z1155 24),(R Z5021 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R u49 Z2588 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z290 78),Z4320,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1396,(R Z5477 u120 120),Z1396,Z1396⟩,⟨Z2160,(R (R Z6320 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u24 Z2847 24),(R Z7352 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z536,Z4507,Z536,Z536⟩,⟨(R u93 Z1590 93),(R Z5582 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2253,Z6648,Z2253,Z2253⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4660 u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1830,(R Z5717 u103 103),Z1830,Z1830⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6817 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3500,(R Z7696 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7821,(R u65 Z67 65)⟩,⟨(R u24 Z1216 24),(R Z5047 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1998 u47 47),(R (R Z6044 u16 16) u80 80),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u60 Z2645 60),Z7145,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4356 u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u60 Z1423 60),Z5511,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2181,Z6412,Z2181,Z2181⟩,⟨(R u60 Z2958 60),Z7383,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z568,Z4535,Z568,Z568⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5610,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2279,Z6723,Z2279,Z2279⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u84 Z968 84),Z4952,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1850,(R Z5739 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2494 49),Z6851,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3614,Z7730,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,Z5434,Z1330,Z1330⟩,⟨Z2044,Z6148,Z2044,Z2044⟩,⟨Z2749,Z7181,Z2749,Z2749⟩⟩,⟨⟨(R Z429 u13 13),(R Z4407 u120 120),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1469 29),Z5535,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2210 u47 47),Z6520,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7413 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z599,(R Z4574 u120 120),Z599,Z599⟩,⟨Z1755,(R Z5648 u120 120),Z1755,Z1755⟩,⟨(R u109 Z2316 109),Z6766,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,Z7550,Z3335,Z3335⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4971 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1867,Z5772,Z1867,Z1867⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,(R Z7747 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7779,(R u65 Z20 65)⟩,⟨Z1127,Z5002,Z1127,Z1127⟩,⟨Z1945,(R Z5823 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2555 113),Z7017,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1370,(R Z5460 u120 120),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6264,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2801 63),(R (R Z7300 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨(R u93 Z1527 93),(R Z5561 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2240,(R Z6600 u64 64),Z2240,Z2240⟩,⟨(R u60 Z3066 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R Z4628 u103 103),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1818,(R Z5689 u120 120),Z1818,Z1818⟩,⟨(R u109 Z2361 109),Z6797,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,Z7607,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7802 u64 64),(R u1 Z38 1)⟩,⟨Z1193,(R Z5025 u120 120),Z1193,Z1193⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u113 Z2602 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1407,(R (R Z5484 u103 103) u120 120),Z1407,Z1407⟩,⟨Z2165,(R (R Z6336 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u24 Z2859 24),Z7362,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨Z1639,Z5592,Z1639,Z1639⟩,⟨Z2257,Z6664,Z2257,Z2257⟩,⟨(R Z3183 u61 61),(R (R Z7465 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z920 84),Z4675,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1834,(R Z5721 u120 120),Z1834,Z1834⟩,⟨Z2469,Z6833,Z2469,Z2469⟩,⟨Z3506,(R Z7704 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7832 u64 64),(R u65 Z71 65)⟩,⟨Z1254,Z5419,Z1254,Z1254⟩,⟨Z2030,Z6072,Z2030,Z2030⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7151 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4372,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u60 Z1432 60),Z5515,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,⟨Z2978,(R Z7397 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z575,(R Z4540 u120 120),Z575,Z575⟩,⟨Z1723,(R Z5617 u103 103),Z1723,Z1723⟩,⟨(R Z2289 u124 124),Z6740,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z980,Z4957,Z980,Z980⟩,⟨Z1854,(R Z5748 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u8 Z2048 8),Z6172,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2757,(R (R Z7199 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2219,Z6536,Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z606,Z4584,Z606,Z606⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨(R u109 Z2322 109),Z6774,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R Z7563 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z4975 u120 120),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5784 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2523 49),(R Z6877 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3674,(R Z7753 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z5006,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1950,(R Z5830 u103 103),Z1950,Z1950⟩,⟨Z2574,(R Z7052 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),(R Z4106 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u31 31),Z5466,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2144,Z6280,Z2144,Z2144⟩,⟨(R (R Z2835 u120 120) u127 127),Z7311,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z509,Z4487,Z509,Z509⟩,⟨(R u93 Z1531 93),Z5567,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2244,Z6616,Z2244,Z2244⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4636 u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6803,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3467,Z7613,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7809,(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),(R Z5031 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,Z6000,Z1973,Z1973⟩,⟨(R u113 Z2612 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4336,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨Z2172,Z6352,Z2172,Z2172⟩,⟨(R u113 Z2928 113),Z7370,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4524 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5598,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2261 60),Z6692,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3199,(R (R Z7469 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨Z1838,(R Z5727 u103 103),Z1838,Z1838⟩,⟨Z2478,Z6841,Z2478,Z2478⟩,⟨Z3566,(R Z7711 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7840,(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5423 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),Z6092,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2713 113),(R Z7157 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4378,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u84 Z1444 84),Z5525,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨Z2991,(R (R Z7403 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z585,Z4554,Z585,Z585⟩,⟨Z1733,Z5632,Z1733,Z1733⟩,⟨(R Z2294 u124 124),Z6751,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3318,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1019 84),Z4961,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1858,(R Z5757 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2510 113),Z6861,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,⟨Z1349,Z5444,Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),Z6200,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2780,(R Z7247 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z475,Z4434,Z475,Z475⟩,⟨(R u93 Z1492 93),Z5545,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4595,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨Z2329,(R (R Z6780 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3366,Z7586,Z3366,Z3366⟩⟩,⟨⟨(R u93 Z1076 93),Z4981,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z5792 u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),(R Z6883 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3682,(R Z7765 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z7794,(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z5014,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z5848 u120 120),Z1957,Z1957⟩,⟨(R u49 Z2578 49),Z7066,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨Z2156,(R (R Z6300 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2839 u103 103) u127 127),Z7325,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4495,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1535 93),(R Z5573 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2249,Z6632,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z5711,Z1826,Z1826⟩,⟨Z2446,Z6810,Z2446,Z2446⟩,⟨Z3493,(R Z7622 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R Z7816 u64 64),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5038 u120 120),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1983,Z6016,Z1983,Z1983⟩,⟨(R u113 Z2616 113),Z7138,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4343,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1416,(R Z5499 u120 120),Z1416,Z1416⟩,⟨Z2177,Z6388,Z2177,Z2177⟩,⟨Z2942,Z7378,Z2942,Z2942⟩⟩,⟨⟨(R Z563 u79 79),Z4530,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2272,(R Z6708 u64 64),Z2272,Z2272⟩,⟨Z3209,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z958 u20 20),Z4703,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1846,Z5733,Z1846,Z1846⟩,⟨(R Z2485 u80 80),(R Z6847 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3589,(R Z7717 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R Z7847 u64 64),(R u1 Z103 1)⟩,⟨Z1307,(R Z5427 u120 120),Z1307,Z1307⟩,⟨Z2038,Z6120,Z2038,Z2038⟩,⟨Z2731,(R Z7169 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4391 u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1451,Z5530,Z1451,Z1451⟩,⟨Z2203,Z6504,Z2203,Z2203⟩,⟨(R Z2996 u124 124),(R (R Z7408 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4563,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1737,Z5638,Z1737,Z1737⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6759,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3325,Z7532,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1029 84),Z4967,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1862,(R Z5763 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2514 113),Z6865,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,Z7743,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4080,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,(R Z5450 u120 120),Z1355,Z1355⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6224,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2784 u120 120),(R Z7271 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z488,Z4443,Z488,Z488⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5551 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2231,(R Z6568 u64 64),Z2231,Z2231⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4606 u120 120),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1791,Z5674,Z1791,Z1791⟩,⟨(R u45 Z2334 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,Z7590,Z3413,Z3413⟩⟩,⟨⟨Z1091,Z4986,Z1091,Z1091⟩,⟨Z1924,(R Z5798 u120 120),Z1924,Z1924⟩,⟨(R u49 Z2531 49),Z6930,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3708,Z7771,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z7776,(R u1 Z16 1)⟩,⟨(R u24 Z1108 24),Z4996,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,(R Z5812 u120 120),Z1940,Z1940⟩,⟨(R u113 Z2552 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z4095,Z182,Z182⟩,⟨Z1362,Z5457,Z1362,Z1362⟩,⟨(R u109 Z2110 109),Z6252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z2792 63),(R (R Z7296 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4455 u120 120),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨(R u60 Z3060 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4616,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1814 u103 103),(R Z5682 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2358 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,Z7598,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7799,(R u65 Z34 65)⟩,⟨(R u24 Z1158 24),Z5022,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1966,Z5960,Z1966,Z1966⟩,⟨(R u49 Z2589 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4322,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1401,(R Z5481 u103 103),Z1401,Z1401⟩,⟨Z2161,(R (R Z6324 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u24 Z2850 24),Z7353,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z541,Z4508,Z541,Z541⟩,⟨(R (R Z1604 u79 79) u127 127),Z5587,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u60 Z2254 60),(R Z6652 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7462 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4666,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6829,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3501,Z7697,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z7822 u64 64),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5049,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z1999 u47 47),Z6048,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2651 u20 20),Z7146,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4362,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1425,Z5512,Z1425,Z1425⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,⟨(R u60 Z2959 60),(R Z7387 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z569,Z4536,Z569,Z569⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2281,Z6726,Z2281,Z2281⟩,⟨Z3306,(R (R Z7480 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z969 84),Z4954,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1851,Z5741,Z1851,Z1851⟩,⟨(R u49 Z2495 49),Z6853,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3615,(R Z7731 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R Z5435 u103 103),Z1335,Z1335⟩,⟨(R u8 Z2045 8),Z6152,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2750,(R Z7187 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R Z4408 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5536,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R Z2211 u47 47),Z6524,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7414 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z600,(R Z4575 u120 120),Z600,Z600⟩,⟨Z1756,Z5653,Z1756,Z1756⟩,⟨(R u109 Z2318 109),Z6768,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R Z7551 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4972,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1868,(R Z5775 u120 120),Z1868,Z1868⟩,⟨(R u113 Z2519 113),(R Z6873 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3668,Z7748,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7780,(R u65 Z21 65)⟩,⟨Z1131,Z5003,Z1131,Z1131⟩,⟨Z1946,(R (R Z5824 u103 103) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2556 113),(R Z7021 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4103,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1374,Z5462,Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z6268,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z2807 63),(R (R Z7302 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z502 78),Z4470,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1528 93),(R (R Z5562 u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2241,Z6604,Z2241,Z2241⟩,⟨(R u60 Z3067 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R Z4631 u103 103),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6799,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3463,Z7608,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7803,(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z5027,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1970,Z5980,Z1970,Z1970⟩,⟨(R u113 Z2603 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4331,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1408,(R Z5486 u103 103),Z1408,Z1408⟩,⟨Z2166,(R (R Z6340 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u49 Z2895 49),Z7363,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,Z4520,Z548,Z548⟩,⟨(R (R Z1653 u80 80) u88 88),Z5593,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2258 60),Z6668,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3195,(R (R Z7466 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z921 84),(R Z4679 u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1835,Z5723,Z1835,Z1835⟩,⟨Z2472,(R Z6838 u64 64),Z2472,Z2472⟩,⟨Z3545,Z7706,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7834,Z88⟩,⟨(R u29 Z1255 29),Z5420,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,Z6076,Z2031,Z2031⟩,⟨(R u49 Z2682 49),Z7152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4374,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1440,Z5516,Z1440,Z1440⟩,⟨Z2186,Z6432,Z2186,Z2186⟩,⟨Z2979,(R (R Z7400 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z579,Z4546,Z579,Z579⟩,⟨Z1727,Z5618,Z1727,Z1727⟩,⟨(R Z2291 u124 124),Z6743,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z988,(R Z4958 u103 103),Z988,Z988⟩,⟨Z1855,(R Z5753 u103 103),Z1855,Z1855⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7736,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R Z5439 u120 120),Z1345,Z1345⟩,⟨(R u8 Z2049 8),Z6180,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2769,(R (R Z7200 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z455 u77 77),Z4428,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1488 93),Z5542,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2220,Z6540,Z2220,Z2220⟩,⟨(R u63 Z3016 63),(R (R Z7420 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z607,(R Z4591 u103 103),Z607,Z607⟩,⟨Z1762,(R Z5659 u120 120),Z1762,Z1762⟩,⟨(R u109 Z2323 109),Z6777,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R Z7565 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4977,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u45 Z1879 45),(R Z5789 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2524 49),Z6878,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,Z7754,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7790 u64 64),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z5007,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1951,(R (R Z5833 u103 103) u120 120),Z1951,Z1951⟩,⟨Z2575,(R (R Z7053 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),(R Z4107 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨Z2150,Z6284,Z2150,Z2150⟩,⟨(R (R Z2836 u103 103) u120 120),Z7313,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4488,Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5568 u120 120),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u60 Z2245 60),Z6620,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1823,(R Z5703 u120 120),Z1823,Z1823⟩,⟨(R u109 Z2409 109),(R Z6805 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7616,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7811 u64 64),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),(R (R Z5032 u103 103) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z6004,Z1974,Z1974⟩,⟨(R u113 Z2613 113),Z7099,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4337 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨Z2173,Z6364,Z2173,Z2173⟩,⟨(R u113 Z2933 113),Z7372,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4526,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5599,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2262 60),Z6696,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3202,(R (R Z7470 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z934,(R Z4694 u120 120),Z934,Z934⟩,⟨Z1840,(R (R Z5728 u103 103) u120 120),Z1840,Z1840⟩,⟨Z2482,Z6842,Z2482,Z2482⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R Z7841 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5424,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z6096,Z2035,Z2035⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4384,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1445,Z5526,Z1445,Z1445⟩,⟨Z2197,(R Z6448 u64 64),Z2197,Z2197⟩,⟨(R Z2993 u124 124),(R (R Z7404 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4555,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1734,Z5633,Z1734,Z1734⟩,⟨(R u45 Z2298 45),Z6753,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z7500 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4962 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1859,Z5759,Z1859,Z1859⟩,⟨(R u113 Z2511 113),(R Z6862 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7740 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z1350,(R Z5446 u103 103),Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),Z6208,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2781 u120 120),Z7257,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4439 u103 103),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2225,Z6556,Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4596,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1773,Z5667,Z1773,Z1773⟩,⟨(R u45 Z2330 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3368,(R Z7587 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R u93 Z1082 93),Z4982,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z5794 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,(R Z7767 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7795 u64 64),(R u65 Z29 65)⟩,⟨Z1148,Z5016,Z1148,Z1148⟩,⟨Z1960,(R Z5853 u120 120),Z1960,Z1960⟩,⟨(R u49 Z2579 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4314,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1393,(R Z5473 u103 103),Z1393,Z1393⟩,⟨Z2157,(R (R Z6308 u16 16) u80 80),Z2157,Z2157⟩,⟨Z2843,Z7344,Z2843,Z2843⟩⟩,⟨⟨Z522,(R Z4498 u120 120),Z522,Z522⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5575,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u60 Z2250 60),Z6636,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7457 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4655,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,Z5712,Z1827,Z1827⟩,⟨(R (R Z2456 u47 47) u64 64),Z6811,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3495,(R Z7632 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R Z7817 u64 64),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5042,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1984,Z6020,Z1984,Z1984⟩,⟨(R u113 Z2617 113),Z7139,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4352,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2178,Z6392,Z2178,Z2178⟩,⟨Z2946,Z7380,Z2946,Z2946⟩⟩,⟨⟨(R Z564 u79 79),Z4531,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2273,(R Z6712 u64 64),Z2273,Z2273⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4714 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1847,(R Z5734 u120 120),Z1847,Z1847⟩,⟨(R Z2486 u80 80),Z6848,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3594,Z7720,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R Z7850 u64 64),(R u1 Z104 1)⟩,⟨Z1321,Z5429,Z1321,Z1321⟩,⟨(R u8 Z2039 8),Z6136,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2734,(R Z7172 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4392 u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1453 84),Z5532,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2204,Z6508,Z2204,Z2204⟩,⟨Z2997,(R (R Z7409 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨Z1749,(R Z5639 u120 120),Z1749,Z1749⟩,⟨(R u109 Z2313 109),Z6760,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7536,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1030 84),Z4968,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1863,(R (R Z5764 u103 103) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2515 113),Z6866,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,Z7744,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4083,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1356,Z5452,Z1356,Z1356⟩,⟨(R (R Z2082 u72 72) u120 120),Z6228,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2785,Z7273,Z2785,Z2785⟩⟩,⟨⟨Z489,Z4444,Z489,Z489⟩,⟨Z1500,Z5552,Z1500,Z1500⟩,⟨Z2232,Z6572,Z2232,Z2232⟩,⟨(R Z3051 u127 127),(R (R Z7439 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4607 u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1799,Z5675,Z1799,Z1799⟩,⟨(R u45 Z2335 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,Z7592,Z3417,Z3417⟩⟩,⟨⟨Z1095,(R Z4987 u120 120),Z1095,Z1095⟩,⟨Z1930,Z5800,Z1930,Z1930⟩,⟨(R u49 Z2532 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,Z7772,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30549 ok30549)
