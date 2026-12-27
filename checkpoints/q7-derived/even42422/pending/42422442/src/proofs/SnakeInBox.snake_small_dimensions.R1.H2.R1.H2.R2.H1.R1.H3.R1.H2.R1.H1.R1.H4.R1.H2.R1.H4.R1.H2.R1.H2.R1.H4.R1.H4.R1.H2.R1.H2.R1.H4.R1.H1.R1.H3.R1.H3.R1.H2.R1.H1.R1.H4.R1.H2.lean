import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s28764 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 9371864816135868874792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 891797947766325260) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657385142991847472) (lf 1071934784022380558) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 4899282953) (lf 1008913530458210348) (lf 4899282953) (lf 4899282953)) (node (lf 16443154581) (lf 9371756733043346669614) (lf 16443154581) (lf 16443154581)) (node (lf 680011) (lf 137999715532836) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 1107975676206120996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12080816274) (lf 109964249694280) (lf 12080816274) (lf 12080816274)) (node (lf 499757) (lf 8265105214304626065460) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 1107993270875504708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 129756868477008) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 7379517371482252951582) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 1117002666804412488) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915977) (lf 972859992011096072) (lf 136904835915977) (lf 136904835915977)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 810737553727979550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 810742495222071340) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 8560172037099036901396) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5167489029) (lf 1135002774548742190) (lf 5167489029) (lf 5167489029)) (node (lf 16577388695) (lf 7527172397661583638574) (lf 16577388695) (lf 16577388695)) (node (lf 9224371956932425629850) (lf 891803996086911014) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 1044953871946678310) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488007) (lf 123158389325908) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 8265042165009354391606) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1098987171132375110) (lf 1876069) (lf 1876069)) (lf 3375385)) (node (node (lf 88859811120682653817520134) (lf 9298059819944828796958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101424440460528091144) (lf 9150593979034708475980) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943819) (lf 972885280778911752) (lf 16040943819) (lf 16040943819)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 1134993975838007326) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 1135001672419377196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996332616565440534) (lf 747682760227078164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135041812513980596) (lf 972868789043773462) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171595) (lf 100061195821110) (lf 1171595) (lf 1171595)) (node (lf 516157) (lf 9371909855430677545006) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 138001997414448) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 130849266335792) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 7379454321087469649950) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 109956800512064) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 138005219033168) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 57727112241161) (lf 6420241649148895789096) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 698134917183275016) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 9076861008551869251592) (lf 139104127590605) (lf 139104127590605)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 783720904101576748) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 1135001672419541036) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775538359) (lf 891802890870849572) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675923) (lf 117658683621440) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 1144013269854847028) (lf 1564827) (lf 1564827)) (node (lf 193520556818524) (lf 891820486613844036) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114833145) (lf 1107993268392165444) (lf 17114833145) (lf 17114833145))) (node (node (lf 319523) (lf 7379481342685233922078) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 1008923970718318656) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 1044928033423917192) (lf 92364614402088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 1130531058946473992) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 1062926485121794060) (lf 16040911023) (lf 16040911023)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1134999473396285480) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 118757658820620) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520453) (lf 1144008874291871788) (lf 11342520453) (lf 11342520453)) (node (lf 65424633258023) (lf 7896026214343152943150) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810635) (lf 90170356006948) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583272) (lf 8707908128071660404772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2080563219) (lf 112155823800387) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 9150593965840568942644) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 108859906195526) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1108015258624950352) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 900806791725056030) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 747672308155727880) (lf 128108474212521) (lf 128108474212521)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 900806791725080606) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 9371756731943835041836) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 882790748645785614) (lf 14430134419) (lf 14430134419)) (node (lf 112434528969722038816768052) (lf 1044916484390387732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13758472331) (lf 98966985769012) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322663) (lf 918829987132964910) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 118758397141030) (lf 8389402717) (lf 8389402717)) (node (lf 2040041) (lf 9076861025044543668262) (lf 2040041) (lf 2040041))) (node (node (lf 819742003734659206) (lf 138546787287107) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 8265060179407863906358) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 14496784464) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 100617059360903) (lf 9150503881753393463326) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 9372081008709192351820) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389501035) (lf 972886380290555912) (lf 8389501035) (lf 8389501035)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 878296496611885096) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 8265042159511796252716) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881991) (lf 1130512368053829652) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511255) (lf 1107967979624464406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302671) (lf 1116992774085738550) (lf 1302671) (lf 1302671)) (node (lf 516147) (lf 9372062977818008420398) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 16846094384) (lf 8523603999) (lf 8523603999)) (node (lf 16980549821) (lf 130856380121136) (lf 16980549821) (lf 16980549821))) (node (node (lf 156136825651220) (lf 9371702681051725103134) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630403) (lf 1144024264971190336) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 129756868862060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309861)) (node (node (lf 57727649128457) (lf 774711500521963560) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 1130494775062216712) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 7305649320498383061004) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 94568939257900) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 9371909854331165917228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136903762043081) (lf 891797948437413910) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421719) (lf 1062939679261065252) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161207443) (lf 123151745310784) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 9150485879449511854132) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 118760410406980) (lf 1843423) (lf 1843423)) (node (lf 17047716088) (lf 1108004268743245892) (lf 17047716088) (lf 17047716088))) (node (node (lf 1368227) (lf 8264925058224903012382) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 1117015860944044096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 3154468875) (lf 1134999473396121640) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 1062968268711362572) (lf 7449976913) (lf 7449976913)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 130304812884109) (lf 9371954888128416448552) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855441318030) (lf 1130533258238197772) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880243) (lf 972867689397911572) (lf 16577880243) (lf 16577880243))) (node (node (lf 1006739467) (lf 900815587818102830) (lf 1006739467) (lf 1006739467)) (node (lf 11437512780695877238806) (lf 900815587818078254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 16712130793) (lf 118758396264486) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838725143) (lf 1135019267223158860) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 900819985864589366) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1071986468182671468) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 1008893184392560670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 1008918473160163404) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 882780298319101960) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 86867056025630) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 8264961094718503436332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308438262509879364) (lf 137998239399950) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 1062968269248233492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835717) (lf 963869287243235380) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405033) (lf 9298077843139431333934) (lf 12282405033) (lf 12282405033)) (node (lf 761941) (lf 1130533259983028262) (lf 761941) (lf 761941)) (node (lf 1040507) (lf 1044942872669356080) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851398) (lf 1135024764781297750) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1144019320927797406) (lf 1008906378532257846) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852564517) (lf 138004279394384) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 8486322021408760414342) (lf 1008893184392724510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 1117015860944044116) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389501005) (lf 1044909887320621064) (lf 8389501005) (lf 8389501005)) (lf 3490135))) (node (node (node (lf 1006706695) (lf 92363473551400) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 7896125292435443646508) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415255) (lf 118757188919316) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 1098960780235767830) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938911367) (lf 109962102112320) (lf 96217938911367) (lf 96217938911367)) (node (lf 11585104751533025017898) (lf 8264961099116549947444) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827031) (lf 138004547862576) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 1108015258624950320) (lf 2089087) (lf 2089087))) (node (node (lf 1288081174635470870) (lf 7527046288075924013086) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 46734412161093) (lf 1117004865827602496) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 134154915111028) (lf 7047274567) (lf 7047274567)) (lf 3309863)) (node (node (lf 128104447402149) (lf 7895990182247599030312) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 891789696731316236) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 900827139401121836) (lf 13355835527) (lf 13355835527)) (node (lf 11363464594523139899412) (lf 9372062976718496792620) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1117015867454570696) (lf 138003206029334) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323383) (lf 891802891542118436) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5704425491) (lf 138549404860480) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (node (lf 16913465568) (lf 1062958370958999622) (lf 16913465568) (lf 16913465568))) (node (node (lf 29140078370853) (lf 7379508364282998194206) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 1144050653250650176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 1099009161364930670) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 11745452171) (lf 8265042157312772997160) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 1130484879725854732) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449747505) (lf 738668409583337486) (lf 7449747505) (lf 7449747505)) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 7527055302971760164908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448841) (lf 1130537656284774412) (lf 5436448841) (lf 5436448841)) (node (lf 66528306159701) (lf 1098959680723877908) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 95663149309998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819292327) (lf 1008901980485582894) (lf 12819292327) (lf 12819292327)) (node (lf 2056403) (lf 91269867372582) (lf 2056403) (lf 2056403)) (node (lf 16712130793) (lf 972886382303821862) (lf 16712130793) (lf 16712130793))) (node (node (lf 47832447049751) (lf 117658683621460) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1116992771199598646) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 9076870070726705397868) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 7527172388865490616350) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 8265105227498765598796) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1044909887320358920) (lf 7449976939) (lf 7449976939)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 1008913529518686238) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 94563637657644) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509764628) (lf 1062934733740933134) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664461493) (lf 738672807629848598) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961448981879698046982) (lf 1144013272338382900) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12215287976) (lf 1116988373153251374) (lf 12215287976) (lf 12215287976)) (node (lf 15101305037) (lf 1107976778201088038) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 1062958370958917680) (lf 2056435) (lf 2056435))) (node (node (lf 18790662164) (lf 1135043456478969976) (lf 18790662164) (lf 18790662164)) (node (lf 1441187619047702576) (lf 9298167919530025418806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 138004682096720) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 22542605918217) (lf 9150548917749667250206) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1144052852273938516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 1044953869933412360) (lf 68726792233005) (lf 68726792233005)) (lf 3440987))) (node (node (node (lf 1543626759) (lf 1008898686447255592) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1062934734143586324) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 747687701318516772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171597) (lf 112161125400640) (lf 1171597) (lf 1171597)) (node (lf 1548443) (lf 963869282075672628) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 138005084799024) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 9002902928456405270596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1843359) (lf 9150359766565317345310) (lf 1843359) (lf 1843359)) (node (lf 97926681115943859833552900) (lf 123151745450048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 11342749833) (lf 7527082322370501181480) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162629) (lf 137997836746760) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 972885281047347212) (lf 17114718443) (lf 17114718443)) (lf 3342691))) (node (node (node (lf 1122313) (lf 94568939421740) (lf 1122313) (lf 1122313)) (node (lf 12685058213) (lf 810743596075876398) (lf 12685058213) (lf 12685058213)) (node (lf 761931) (lf 1071941933532561430) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 1044925280483409956) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5704687637) (lf 139646432993344) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 1008905279020630068) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 1130534361507938372) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 1062968272603676742) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 9150395795362336374814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 8265060189303468556360) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 7305577260705321746440) (lf 8121032745) (lf 8121032745)) (lf 3473729)) (node (node (lf 26941055082509) (lf 7896125290236420390952) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1130494775330652172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7047094321) (lf 118756785651726) (lf 7047094321) (lf 7047094321)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 90673421184014633310388236) (lf 963862685006069800) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040681671) (lf 1130512367516958732) (lf 16040681671) (lf 16040681671)) (node (lf 1657384043480219696) (lf 1044953870336065550) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9740205152082650513412) (lf 1116987276527599660) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 819750793988456494) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844770111562) (lf 882795697320525860) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2039929) (lf 1044953871812460580) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 963880284506996808) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107757) (lf 9150548929844295155764) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1107993268728021060) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 130856380121168) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 7527091324072197799966) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 1135017065582329928) (lf 14430036103) (lf 14430036103)) (node (lf 128108608430249) (lf 738665108900970504) (lf 128108608430249) (lf 128108608430249)) (lf 3195205))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 891794095449096212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5167751181) (lf 1135002771931029550) (lf 5167751181) (lf 5167751181)) (node (lf 100617327796375) (lf 8265042160611307880494) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 1071975469710950438) (lf 16712114409) (lf 16712114409))) (node (node (lf 118208171532423) (lf 136350381572180) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 9298059833138968330294) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1098987168984891462) (lf 7852597349) (lf 7852597349)) (lf 3408153)) (node (node (lf 88859811120685952352403462) (lf 9371846796239801221150) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 9298167931624653324364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 1144003926154002462) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 1144008871808335916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 85222083657748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 9076545764274534137878) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 963870386754863158) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 9150593962542034059310) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 10402529328) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 134148203872304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 7527028273677414498334) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1008916274136809536) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 127557845606504) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 26940786647049) (lf 774711499179786280) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181279307) (lf 698136016694919176) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 878297596391964716) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 1144008871808499756) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 747682760361295894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672215) (lf 90165322580004) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10134659219) (lf 117653516083264) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 7527172400960118521908) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1130512371275055172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833121) (lf 1044953873959944260) (lf 17114833121) (lf 17114833121))) (node (node (lf 352291) (lf 7527055295275178770462) (lf 352291) (lf 352291)) (node (lf 1026932878649893058) (lf 1117010363385823296) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 1108013062084804712) (lf 15638257863) (lf 15638257863)) (lf 3424565)) (node (node (lf 1400875) (lf 963862685005905960) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 1071933684510752780) (lf 17114718383) (lf 17114718383)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1144006672785244200) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040648847) (lf 1044920335097200652) (lf 16040648847) (lf 16040648847)) (node (lf 16443662547) (lf 972859992816402452) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004101) (lf 810743601377476654) (lf 13490004101) (lf 13490004101)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 137999715794980) (lf 2056413) (lf 2056413)) (node (lf 206716307161192) (lf 9076861023945032040484) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3691175955) (lf 963882481382768716) (lf 3691175955) (lf 3691175955)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 138001997496390) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 1062977069904658536) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436549) (lf 918821190502973470) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 747672310303211528) (lf 136904835670185) (lf 136904835670185)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 819749694476828716) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309182611) (lf 1130511268139532302) (lf 16309182611) (lf 16309182611)) (node (lf 112434676543674628493180980) (lf 1062930883168305172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11610988677) (lf 98960543318068) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322647) (lf 7896125293534955274286) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 1044926383417786406) (lf 794717) (lf 794717)) (node (lf 2040025) (lf 891820483057057840) (lf 2040025) (lf 2040025))) (node (node (lf 963857191810515078) (lf 139648916504660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 9298077847537477845046) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 14496522320) (lf 7315693637) (lf 7315693637)) (lf 3375389)) (node (node (lf 6715398561535624495238) (lf 9298077834343338311710) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 1117010363385823316) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742797) (lf 8560181037701221892104) (lf 7315742797) (lf 7315742797)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 783718705078321192) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 9298059827641410191404) (lf 3288719405) (lf 3288719405)) (node (lf 135804653084887) (lf 85222083919892) (lf 135804653084887) (lf 135804653084887)) (node (lf 69827109511223) (lf 972886381230080022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1433743) (lf 1135007172595253302) (lf 1433743) (lf 1433743)) (node (lf 516139) (lf 9372080992216517935150) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 127553751547952) (lf 15101321431) (lf 15101321431)) (node (lf 16980484317) (lf 134154915053616) (lf 16980484317) (lf 16980484317))) (node (node (lf 156136825651212) (lf 6641602572536254922782) (lf 156136825651212) (lf 156136825651212)) (node (lf 1663171) (lf 112155823800384) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 138004548747372) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 10920940892388331929636) (lf 783718698434543656) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925323) (lf 85221278351368) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 738667310071709708) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 94562496806956) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 85222218137622) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310421687) (lf 1071946878650023972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7748434236364146507923) (lf 123158389325888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 9371846808334429126708) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 118760410144836) (lf 15101305049) (lf 15101305049)) (node (lf 139654890193120) (lf 9076861041537218084932) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 1400995) (lf 9297942726354516951070) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 1135030259721961536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1099008061853302892) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 11745468587) (lf 1144006672785080360) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1098963530357309448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976881) (lf 1108004264985149452) (lf 7449976881) (lf 7449976881)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 9372080988917983051816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 1071941932861472780) (lf 130856783528078) (lf 130856783528078)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 918829992434565166) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503480342) (lf 918829986595995694) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 16712130777) (lf 1044926379994775590) (lf 16712130777) (lf 16712130777))) (node (node (lf 3691175943) (lf 1135019264605519939) (lf 3691175943) (lf 3691175943)) (node (lf 4362592303) (lf 918834384642506806) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1044943973456347206) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1108015265201700972) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 1116979577060065310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 1117004865827668044) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150634525732254580904) (lf 891787497708060680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 89620801552414) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 9371765739143089799212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544200348022960848916) (lf 118757658837006) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028069) (lf 1098997066267262996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918828891447050372) (lf 1008905283517022260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711606453) (lf 9371864819434403758126) (lf 16711606453) (lf 16711606453)) (node (lf 8389369933) (lf 1071947981182058534) (lf 8389369933) (lf 8389369933)) (node (lf 1007723) (lf 108857020432432) (lf 1007723) (lf 1007723))) (node (node (lf 1543675913) (lf 1144031964036055126) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047702576) (lf 1135007169977679926) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 129752774836304) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 8486322024707295297670) (lf 1116979577060229150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 1135030259721961556) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389500973) (lf 1062924286098538504) (lf 8389500973) (lf 8389500973)) (lf 3539287))) (node (node (node (lf 1543577607) (lf 900827139132686376) (lf 1543577607) (lf 1543577607)) (node (lf 3288703017) (lf 8265060173910305767468) (lf 3288703017) (lf 3288703017)) (node (lf 118211661586583) (lf 138003206012948) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 1044953870872936470) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745222791) (lf 109955995164736) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 900818886352961588) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 130852286480432) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 891820483728162884) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1288081174635470862) (lf 774706002963824670) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926090784102505085681668) (lf 1135019264605519936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 135254427000950) (lf 7047274535) (lf 7047274535)) (lf 3326247)) (node (node (lf 11342766217) (lf 8264925063722461151272) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921869) (lf 891797947497889800) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413527748780) (lf 76971183046668) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 6715425586424339398702) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136354476007624) (lf 1044920335768289302) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310192311) (lf 972886382169604132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 172037) (lf 138546787147840) (lf 172037) (lf 172037)) (node (lf 4362575925) (lf 9298077846437966217268) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 1062957274601717828) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 1098987168514834502) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 7527082316872943042590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1144052852273938496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 8633859947400709554314) (lf 9150485872852442087464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 698140415009931276) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726417) (lf 747675608838094862) (lf 7315726417) (lf 7315726417)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 136350381572163) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 783720898799976492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1107970729880502284) (lf 6510223437) (lf 6510223437)) (node (lf 66528306159669) (lf 7305793440084505690132) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155085) (lf 963865988708352046) (lf 1155085) (lf 1155085)) (node (lf 16577454263) (lf 1116988373153087534) (lf 16577454263) (lf 16577454263)) (node (lf 1728667) (lf 137999849750566) (lf 1728667) (lf 1728667)) (node (lf 16712130777) (lf 118758396526630) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985488019) (lf 117653516222531) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 1135007169977516086) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1071965573368102982) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 9076897092324469669996) (lf 3162383) (lf 3162383))) (node (node (lf 56628003282983) (lf 900806792530427934) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 1071931485487235080) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 1116982328389730334) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 963864884029161516) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 972867689532129302) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1215988393071165446) (lf 100066497396790) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16644489396) (lf 1135002771931168814) (lf 16644489396) (lf 16644489396)) (node (lf 16980386013) (lf 107762541953072) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 14496170032) (lf 2056427) (lf 2056427))) (node (node (lf 18790662152) (lf 1144050655733727352) (lf 18790662152) (lf 18790662152)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 134150821412944) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 57727112241189) (lf 9371909846634584522782) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 9372062999808240975958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 1062968268442927112) (lf 139104127639757) (lf 139104127639757)) (lf 3473755))) (node (node (node (lf 2617368583) (lf 1008913530189774888) (lf 2617368583) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 963864884029325356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 1130533258775068692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65427854778423) (lf 747687703466000420) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1171593) (lf 112155286855744) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 1008905279020466228) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 135250333057072) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 118760409792580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1835166) (lf 9297933719155262193694) (lf 1835166) (lf 1835166)) (node (lf 125907840344261) (lf 136347495596096) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631)) (lf 3457325)) (node (node (lf 15637749925) (lf 9371756729744811786280) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 118757658787848) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 972886380558991372) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 2751537159) (lf 963864889196724268) (lf 2751537159) (lf 2751537159)) (node (lf 16443220149) (lf 7896017207143898185774) (lf 16443220149) (lf 16443220149)) (node (lf 1007709) (lf 747687708499165220) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968232630) (lf 1062939679261327396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5704687637) (lf 918844280247222307) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 1116991671688134708) (lf 4094074925) (lf 4094074925)) (node (lf 876611) (lf 1098986071620747332) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 1071975471858434118) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 9297969747952281223198) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 9298077857433082495048) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 666607517010395144) (lf 7047028777) (lf 7047028777)) (lf 3506497)) (node (node (lf 59926672416805) (lf 8265060171711282511912) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 85221546786828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260479568) (lf 882783597659455502) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651596) (lf 1008898681950863400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 85221547048972) (lf 13624729743) (lf 13624729743)) (node (lf 1990771) (lf 1062968268845580302) (lf 1990771) (lf 1990771))) (node (node (lf 11342520455) (lf 1135001675037114412) (lf 11342520455) (lf 11342520455)) (node (lf 9002857884217955877012) (lf 7527091332868290822190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 1062968270321975332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12080816260) (lf 1144024264971190339) (lf 12080816260) (lf 12080816260)) (node (lf 1024061) (lf 9298122882434240004148) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 1130538759554515012) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 134154915053648) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 9297978755151535980574) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 1144024264971288648) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899593) (lf 738665111048454152) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 872488965) (lf 89620801388574) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 810742496564248620) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718232147) (lf 85221681004558) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 972886381095862292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797121270128132100) (lf 1144009971319816227) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 9298059828740921819182) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 91269867634726) (lf 6510321749) (lf 6510321749)) (node (lf 16712114393) (lf 1108004266729979942) (lf 16712114393) (lf 16712114393))) (node (node (lf 118209782210711) (lf 136347495596099) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 918834385179476022) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1107994370387132486) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 100617059377319) (lf 918821191039942686) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 9002893888271801679880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 1144001175226966046) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 7527172396562072010796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 882790749048438804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69827109511283) (lf 118757322522646) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1171591) (lf 1008906383028650038) (lf 1171591) (lf 1171591)) (node (lf 499755) (lf 9298167915131978907694) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 16844980272) (lf 8523604055) (lf 8523604055)) (node (lf 16980549869) (lf 127557845188656) (lf 16980549869) (lf 16980549869))) (node (node (lf 156134677839884) (lf 756691604454309918) (lf 156134677839884) (lf 156134677839884)) (node (lf 680003) (lf 1117002666804314176) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 127557845344360) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 57727649128485) (lf 7379472340983537303592) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679563) (lf 738675560167014408) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 972858892767887372) (lf 130307497500845) (lf 130307497500845)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 9150548925446248644652) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 85222217875478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 118758262046756) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161191059) (lf 123151745286179) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 900818887158333492) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 107762542051396) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114800353) (lf 1062968272469459012) (lf 17114800353) (lf 17114800353))) (node (node (lf 417827) (lf 783713202218582046) (lf 417827) (lf 417827)) (node (lf 918844288368394372) (lf 1135024762163740736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 3154485291) (lf 1008898681950699560) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696983726) (lf 1107962482066587660) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 9371909852132142661672) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528134) (lf 1130531059214909452) (lf 130856783528134) (lf 130856783528134)) (node (lf 16443662515) (lf 738671705970737172) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490266249) (lf 95668450885678) (lf 13490266249) (lf 13490266249)) (node (lf 11437260579116744491030) (lf 9297978763947629002798) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810587) (lf 118758262923300) (lf 1810587) (lf 1810587)) (node (lf 206716307144808) (lf 882796790993518630) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 2080563207) (lf 963882476215304259) (lf 2080563207) (lf 2080563207)) (node (lf 138551150149804) (lf 9371954894725486215220) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925351) (lf 118760544624710) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1071984269159415912) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 86867056263198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 9372081006510169096264) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 972868788104249352) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 918823944785068062) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 7527091331768779194412) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771729391762) (lf 891797947900542990) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1098959680724140052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472325) (lf 98966985932852) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 8265060175009817395246) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 16712016089) (lf 107757508788272) (lf 16712016089) (lf 16712016089))) (node (node (lf 963870386419851410) (lf 139646433132611) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 16846094416) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 8486322024707362447522) (lf 9371864810638310735902) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 1135024762163740756) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 9002902895471056437256) (lf 68726792478797) (lf 68726792478797)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 810740302842593320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719401) (lf 9371846803936382615596) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 137998642053140) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440279127) (lf 118757322784790) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 96217938911371) (lf 1144014371850010678) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007679) (lf 819754092523339828) (lf 1007679) (lf 1007679)) (node (lf 1843423) (lf 138004279394352) (lf 1843423) (lf 1843423)) (node (lf 16980484285) (lf 1062977062656868400) (lf 16980484285) (lf 16980484285))) (node (node (lf 1302559) (lf 774706001621647390) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 963882476215304256) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 130856380489838) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 11342766245) (lf 7379481348182792060968) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 137997836484616) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 972867688861040652) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 900814494413422636) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 9298167914032467279916) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354476007638) (lf 118757658902550) (lf 136354476007638) (lf 136354476007638)) (node (lf 135805995245751) (lf 882795692287361060) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 136350381572160) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 918833285667848244) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 1044942876092203076) (lf 1843421) (lf 1843421)) (node (lf 17047716064) (lf 118760544010310) (lf 17047716064) (lf 17047716064))) (node (node (lf 1466531) (lf 9371729702649489375262) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1144037459110920256) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 11611234443) (lf 7527172394363048755240) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944145) (lf 9076861010750892507148) (lf 7449944145) (lf 7449944145)) (lf 3228021)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 783720897457799212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783495310) (lf 1130534357749841932) (lf 130856783495310) (lf 130856783495310)) (node (lf 2007157) (lf 118757188304916) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 918829986596020270) (lf 11476770955) (lf 11476770955)) (node (lf 12282388647) (lf 95663149285422) (lf 12282388647) (lf 12282388647)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971)) (node (lf 2040055) (lf 1062940778772693030) (lf 2040055) (lf 2040055))) (node (node (lf 5838921751) (lf 1144026466477916236) (lf 5838921751) (lf 5838921751)) (node (lf 4362592287) (lf 963870381587300406) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 1108019663248212084) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 1134993975837982750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 1135019264605585484) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 74772159791112) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 86867056287774) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 900814488306450476) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 1044920335231418382) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028021) (lf 9076861015148939018260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 1116991674574110772) (lf 1171471) (lf 1171471)) (node (lf 16711606441) (lf 963865983540953134) (lf 16711606441) (lf 16711606441)) (node (lf 761933) (lf 1130534359494672422) (lf 761933) (lf 761933)) (node (lf 2072827) (lf 118760543928368) (lf 2072827) (lf 2072827))) (node (node (lf 153933104447496) (lf 1135030262339436640) (lf 153933104447496) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 1144014369366638646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 138004547862608) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 1384489) (lf 1134993975838146590) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 1144037459110920276) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315497005) (lf 1098953083654373384) (lf 7315497005) (lf 7315497005)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 918826688060915747) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 9150503889449974857772) (lf 4362477613) (lf 4362477613)) (node (lf 135804116164759) (lf 1044920335634071572) (lf 135804116164759) (lf 135804116164759)) (node (lf 65428660084791) (lf 1071975468637208598) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745353871) (lf 109964249595968) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 918833285130879028) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 138004682096688) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529086) (lf 972886384317087812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546511) (lf 7895981169550786134046) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 1144026463994478656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 135254426738806) (lf 7449927751) (lf 7449927751)) (lf 3457321)) (node (node (lf 15637749927) (lf 9297942731852075089960) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 118756651433996) (lf 1957999) (lf 1957999)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 918828887084392492) (lf 13355901063) (lf 13355901063)) (node (lf 12148170917) (lf 810743594733699118) (lf 12148170917) (lf 12148170917)) (node (lf 778333) (lf 1130531059885998102) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 8707755005684329529380) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 434197) (lf 139646432968739) (lf 434197) (lf 434197)) (node (lf 4362575917) (lf 9371864822732938641460) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1130533261996294212) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1107994367903793222) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 810734799982854174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 918844280784126024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 972854494452875272) (lf 66527500754985) (lf 66527500754985)) (lf 3408193)) (node (node (lf 1417261) (lf 9298059825442386935848) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 972868788506902542) (lf 7315726385) (lf 7315726385)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 756694358199435294) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 7895990184446622285868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1130538755796418572) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 882786896194338836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3020005387) (lf 1008901984982138926) (lf 3020005387) (lf 3020005387)) (node (lf 12282290327) (lf 1135002771931004974) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 882796796832153638) (lf 2056395) (lf 2056395)) (node (lf 16712114409) (lf 1044926379995037734) (lf 16712114409) (lf 16712114409))) (node (node (lf 118208171532435) (lf 123156241842260) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1144014369366474806) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1071965571220619334) (lf 1990819) (lf 1990819)) (lf 3211535)) (node (node (lf 88858040197222780681601030) (lf 8265042151815214858270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 9298122895628379537484) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 1116979577060089886) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 1008900880973955116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 9076536757075279380502) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1215997189164187654) (lf 900819991971561526) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16644489384) (lf 1144009971320127534) (lf 16644489384) (lf 16644489384)) (node (lf 16980353229) (lf 138001863180336) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 127550328799280) (lf 2072701) (lf 2072701))) (node (node (lf 18790645768) (lf 1144052854756982908) (lf 18790645768) (lf 18790645768)) (node (lf 175926223011888) (lf 9372080996614564446262) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 138005084799056) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 26940786663433) (lf 9298167906335885885470) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 9372081014206750490710) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127639725) (lf 1071975467697684488) (lf 139104127639725) (lf 139104127639725)) (lf 3490139))) (node (node (node (lf 4764852231) (lf 1134999476013858856) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 1008900880974118956) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672243) (lf 972868789983297572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1155209) (lf 10939433024) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 1116991671687970868) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 138005219033136) (lf 1843297) (lf 1843297)) (node (lf 17114783983) (lf 1044942872669454404) (lf 17114783983) (lf 17114783983))) (node (node (lf 1335331) (lf 9371720695450234617886) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 138546787287104) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 128104447385737) (lf 900812289283194920) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 138003205914632) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 8707754992490189996044) (lf 17114718439) (lf 17114718439)) (lf 3211625))) (node (node (node (lf 4899020807) (lf 963877534184423468) (lf 4899020807) (lf 4899020807)) (node (lf 12148056213) (lf 8264952088618760306734) (lf 12148056213) (lf 12148056213)) (node (lf 778323) (lf 1130494776941264932) (lf 778323) (lf 778323)) (node (lf 9150697582724241866934) (lf 1071946878650286116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966046916740) (lf 918844288233209928) (lf 98966046916740) (lf 98966046916740)) (node (lf 499765) (lf 1135006070466052148) (lf 499765) (lf 499765)) (node (lf 942147) (lf 1098986069473263684) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 9076861042636729712710) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 9371756724247253647390) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 9371864833728054919240) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 972858892499451912) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 59926672416781) (lf 9150503887250951602216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 137998104920076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657385143260479536) (lf 972885281181564942) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3219847))))) (node (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 90673421238059478307602444) (lf 1116985074618368040) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681615) (lf 137998105182220) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 1071975468100337678) (lf 7986913395) (lf 7986913395))) (node (node (lf 13490004103) (lf 1135001672419401772) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 819750795330633774) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 206716307161204) (lf 1108004266595762212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 112161125466188) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 9371909858729212428340) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 108862053679174) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 135254426697808) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 9371765731446508404766) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9150593976835685220424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 8560027915313891016712) (lf 136904835899561) (lf 136904835899561)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 86865915412510) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 9297969755648862617644) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 137998239137806) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 118757188567060) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11610988683) (lf 819754099167117364) (lf 11610988683) (lf 11610988683)) (node (lf 105015642742935) (lf 9371846805035894243374) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 137999850012710) (lf 6510321741) (lf 6510321741)) (node (lf 16712016089) (lf 8707908129171172032550) (lf 16712016089) (lf 16712016089))) (node (node (lf 118209782145159) (lf 138549404860500) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1107994368239648838) (lf 7047258149) (lf 7047258149)) (lf 3473689)) (node (node (lf 96218610196615) (lf 7896125284738862252062) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514274869385) (lf 9372062994310682837068) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 891787498379329544) (lf 1941613) (lf 1941613)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 774711505823563816) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 900814489111822380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 891797948303196180) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511271) (lf 1044917583901753366) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 11745353871) (lf 1008913531129298998) (lf 11745353871) (lf 11745353871)) (node (lf 1007677) (lf 9371954891426951331886) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 14496784432) (lf 6376054815) (lf 6376054815)) (node (lf 16980549853) (lf 129756868476976) (lf 16980549853) (lf 16980549853))) (node (node (lf 156136825323532) (lf 9297915704756752678942) (lf 156136825323532) (lf 156136825323532)) (node (lf 1614019) (lf 1135017065582231616) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 138004280311912) (lf 15369543845) (lf 15369543845)) (lf 3260709)) (node (node (lf 57727112224777) (lf 7527046293573482151976) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 747682759421771784) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 972859992279531532) (lf 139104127393965) (lf 139104127393965)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 9298122878036193493036) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509769) (lf 882790749182656534) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775308983) (lf 1044925280483147812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12013723795) (lf 123156241842240) (lf 12013723795) (lf 12013723795)) (node (lf 1466523) (lf 8265042163909842763828) (lf 1466523) (lf 1466523)) (node (lf 193520556802128) (lf 138001863278660) (lf 193520556802128) (lf 193520556802128)) (node (lf 16980582625) (lf 1098997069488488516) (lf 16980582625) (lf 16980582625))) (node (node (lf 1351843) (lf 7895990176750040891422) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1144031961552699456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 3020251147) (lf 1116985074618204200) (lf 3020251147) (lf 3020251147)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 1044953870201847820) (lf 7449976937) (lf 7449976937)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 1062934733606715404) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577880275) (lf 738671708118220820) (lf 16577880275) (lf 16577880275))) (node (node (lf 900812293645844612) (lf 900815593925050414) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437512784544503578646) (lf 9371765740242601426990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 16712130805) (lf 91264834207782) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691241495) (lf 1117004865827602499) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 118760544362566) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 1099005866923688040) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 963857187447767070) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 963882476215369804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 8560036922513145774088) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 918821190502998046) (lf 2483134469) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 7896026213243641315372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 85221681266702) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 1044953870738718740) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13758734477) (lf 98961684193332) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 9150503890549486485550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1062940781927301158) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 118760409694256) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 1117010366271782998) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 963870381587464246) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 127553751547984) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 963857187447930910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 1144031961552699476) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501029) (lf 118756383260680) (lf 8389501029) (lf 8389501029)) (lf 3424599))) (node (node (node (lf 1105927) (lf 92369916002344) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 918828887621337132) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 118757658886164) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440148023) (lf 1062931982679932950) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11745222795) (lf 109955995140131) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 7527091336166825705524) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 129752774836272) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 1071984262045827120) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288063580368977934) (lf 7379472335485979164702) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 1008918473160097856) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 130856380227694) (lf 7986815079) (lf 7986815079)) (lf 3227943)) (node (node (lf 92919941079177) (lf 783718699776720936) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 882790748243132424) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 747674507178983436) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 900814488306475052) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 9371954890327439704108) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 118757323137046) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204310323415) (lf 972885282657959972) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 172051) (lf 136347495456832) (lf 172051) (lf 172051)) (node (lf 9224227824150015983770) (lf 7896125296833490157620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843417) (lf 1044942873944719428) (lf 1843417) (lf 1843417)) (node (lf 17047683296) (lf 1044943972181082182) (lf 17047683296) (lf 17047683296))) (node (node (lf 1351717) (lf 810734798640676894) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1135043453861691456) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 1108015258960576620) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 15772000427) (lf 900812290088566824) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944113) (lf 666610815545278478) (lf 7449944113) (lf 7449944113)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 7379481350381815316524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 1098963530625744908) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727597867123) (lf 1044916484390125588) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 918841538044854318) (lf 11476787339) (lf 11476787339)) (node (lf 16577388723) (lf 963865983540789294) (lf 16577388723) (lf 16577388723)) (node (lf 1728715) (lf 1107975678689460260) (lf 1728715) (lf 1728715)) (node (lf 136905775456473) (lf 972885282792177702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30238650327059) (lf 1144026463994478659) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 1008906378532094006) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1062958374113345606) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 9076861061328427384936) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1144001175226941470) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1144026463994544204) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020815994978472) (lf 118756382998536) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424585))) (node (node (node (lf 4630814725) (lf 963859941058854942) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 918828887084367916) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308434414017740820) (lf 1130531059349127182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905641205941) (lf 738672805482364950) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 25840603750411) (lf 1135006073083625524) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711590057) (lf 1008901980485746734) (lf 16711590057) (lf 16711590057)) (node (lf 1024093) (lf 1098969578946330662) (lf 1024093) (lf 1024093)) (node (lf 2089211) (lf 1044943972181000240) (lf 2089211) (lf 2089211))) (node (node (lf 153933104447496) (lf 1144037461594194016) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 9371909859828724056118) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 130852286480464) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 26940786663461) (lf 1144001175227105310) (lf 26940786663461) (lf 26940786663461)) (node (lf 972888033719779464) (lf 1144050653250650196) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792429645) (lf 1107960283043332104) (lf 68726792429645) (lf 68726792429645)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 918841537642201128) (lf 4764803079) (lf 4764803079)) (node (lf 4362477609) (lf 9298077842039919706156) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 1130531059751780372) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975162455) (lf 9076861016248450646038) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9597722761) (lf 112155286831139) (lf 9597722761) (lf 9597722761)) (node (lf 1548459) (lf 98961684168756) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 134150821412912) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 8560181070686570725444) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 8264916051025648255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 117653516222528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719)) (lf 3375405)) (node (node (lf 128104447402121) (lf 9371729708147047514152) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 85221278613512) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 1062926485121531916) (lf 8523735087) (lf 8523735087)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 7527082325669036064814) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 1062934734277804054) (lf 761939) (lf 761939)) (node (lf 9372063017957968363734) (lf 118758262308900) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 696341) (lf 139648916504640) (lf 696341) (lf 696341)) (node (lf 532541) (lf 963869282075836468) (lf 532541) (lf 532541)) (node (lf 843843) (lf 1071964473856475204) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 1044953874094161990) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 8264952079822667284510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 7896125307828606435400) (lf 14430052551) (lf 14430052551)) (node (lf 8121032777) (lf 7231790284410349322248) (lf 8121032777) (lf 8121032777)) (lf 3440961)) (node (node (lf 24741897609229) (lf 918826688598081576) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 747682759690207244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315529777) (lf 78070694674446) (lf 7315529777) (lf 7315529777)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 774708756708950046) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8264925065921484406828) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060552) (lf 698140415144149006) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727597867061) (lf 972885281584218132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5167489035) (lf 1008913530592428078) (lf 5167489035) (lf 5167489035)) (node (lf 16577388711) (lf 1144009971319963694) (lf 16577388711) (lf 16577388711)) (node (lf 1663131) (lf 1130511269750145062) (lf 1663131) (lf 1663131)) (node (lf 2040053) (lf 1071947978161913894) (lf 2040053) (lf 2040053))) (node (node (lf 118209782145171) (lf 123151745450051) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 900819986669961270) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1130534361642156102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 9150485867354883948574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023300) (lf 9371909871923351961676) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 882780299124572168) (lf 15906726091) (lf 15906726091)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 1134996726899245086) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 1116987273641459756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672326) (lf 738675560972320788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1117027414004498612) (lf 747680004737122326) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1215997190170861574) (lf 100066497560630) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16644473000) (lf 9150548926545760272430) (lf 16644473000) (lf 16644473000)) (node (lf 6510338135) (lf 108862053597232) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 129749620490288) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 756691603112132638) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 918844280247222336) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 135250333057104) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 57727649128487) (lf 9372080983420424912926) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296242312) (lf 9372081019704308629600) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307900154029) (lf 1108004264716713992) (lf 130307900154029) (lf 130307900154029)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 1144006675268616232) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 1116987273641623596) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1130537656821645332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 8560036937906308562980) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9530605704) (lf 5637693504) (lf 9530605704) (lf 9530605704)) (node (lf 1564843) (lf 1135006070465888308) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 891820488761327684) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 1098986069003206724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 783713200876404766) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 139646433132608) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 1099005862830047336) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 15637749897) (lf 918826688061112360) (lf 15637749897) (lf 15637749897)) (node (lf 59929625468997) (lf 1044920334828765192) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203773452463) (lf 118756651696140) (lf 140203773452463) (lf 140203773452463)) (lf 3309929))) (node (node (node (lf 4899020805) (lf 1008900885470511148) (lf 4899020805) (lf 4899020805)) (node (lf 16443154597) (lf 9150395804158429397038) (lf 16443154597) (lf 16443154597)) (node (lf 778315) (lf 90170355744804) (lf 778315) (lf 778315)) (node (lf 9372063017957162926262) (lf 1098968476817162276) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10000416900) (lf 109956800512067) (lf 10000416900) (lf 10000416900)) (node (lf 8389107765) (lf 1144013269855010868) (lf 8389107765) (lf 8389107765)) (node (lf 548899) (lf 1130537660042870852) (lf 548899) (lf 548899)) (node (lf 3318163) (lf 127557845188688) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 819741997895434270) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 1008916274136907848) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 8559955857719852957704) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 59926403915789) (lf 9298077839840896450600) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 882790748511567884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260282928) (lf 118756785913870) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe942c6508b853e06c2844c33f00560d5a843c56307521ab429a858ca10739e48418e5b1ce24204842d0671ced420e73c86a91cf215941b790758a6a41d2832c34720c942062ae8fdca0eb07542c74c3d88a230f21b7ce7906de41d473b507b833e41ec73e82251cc541fe1a48083004600ac73683a520fb14e41b4507b881637c41118e62a0f31cb439c4fdf9fbe1e0a83ac56306920ea41c3844f089a38e4740805320d21c443e0875120ea396c83bc1610ab60a2c0d05075875241d435681d513e541d6341907383aa16521b7ce7b1ce239dc1b78e78a0cb0124832507182c215740d0506f8aca3e72836c6dd1cf90dbe833836f1d02417e2ac8fdc86df417c72d805720ce020c38987710f261a5c14f836ea0d7419c7ee436f8682398c83585551cfa1b7433d843b06dd41ae1a08373087619ec36e85eb1cf9417e02b906720be020a834c08320cf008c0158e6d068e14e4832c3af06d1418e0138fdca0c3088c0cf505f8e261dc43c98ff2a0bb01047dc505b89de11b282cce7720af13bc23950558d0611442778470a0a704541b9505186ae3dc43c6504f8502040a826c00b002a03fa825c7c10ea141260b081a1206e067c1438e81043e411e2b386dd1ff6411628a85e4a0873fc47e287daa08308940cf503f8b96145431d503d8e263f563b887931fe1118e1a483a71fa91186230848f08c540ee239837708d940e62a18fd69e5b0d1c79650378516406a81ac029004a372a819c559087a0dca818c7c10e2140be033808ea05b14dc3508592a05714dc3518592a05301640488008a037058480d5027807a01ac04750258e9e408e3f9871ea043113c1c3501f801a002c094501d801604aa80dc55300be068280ccf2502a1405e268837708b53dbe03b8f6e826304c456f8303144104c617c82f305ea289a096c131002a04b280ac31509863ec22e9c3c5081d173e2e985050b9d201e403875b8fd21d6a809c5510afd40460f28232a01f0a6c14b82ee83670c9c19581b2a01b1474010500b81c604aa804c5030a0a1792803c53f0fc940163fd878b1fe105d60af802f03fe05d2801c0e3020519fe35b86b50dd519ee33d850f0cfd40062b781b29fff0d1c25c836a9ffb0a3c40987678fee1d9a7fdc5670dba19e27fcc3470a8e0daa7fbc16b03da00827fac6dd0bc93f7602b8fdc9fe715747f8c34106e13f860148fe09fdf14c40bc862b0e8f1d1c3f7c7e30fdd3fb612e82ee9fd7012407f4fe982d215ac28f4fe78fa21c2a7f2c4cd081d3f8e0e9856b00d206ba7f0c15f072606e402a81750e87020c3a18fdf8ffa1c323d0cfc50f413f761a0837101061e2c7edc7fb0e153f660f5823c8f4f1fdc3d34fd7868e0ec47eac03f06d13f4e28f86b90c1e12827e8c34102c21d2c3c581a10c9e0dca7e7c3af0b193f362af858e9f970b443b9880f0ed53f2618983348feb0bdc19b47038e061fd27e3c33f06a9370e01780371b853f163fd878a9f87123424f83f89f83057c0ba4fbb8d723eea7dfc33f0a4a0e5c1aa4fbd8e321d127ddc60b09413ee607180fe9f633ec42704fb78636043c0a84f9386263e4a369c6b10c921b4a7dac3030b721b027d9c4e31f630ce47d7c7cb0f9a1dea7d6c4430f5e1cea080c101001a04127d5c167007a151413f81d903253ea602483648df3002437c86f69f4f138c36c8fa59e461f0a392c7f70e493e8e19686de9f4314e41b14f9f8a7607442c84f9d82d20a740ea81b09f37149c0ba4f99889a0e1a7cbc5370b1d3e5613282ee9f270be419c4c3d81c604ba36fc6b70dbd1fc61a381670096008237fc6ff0fe130ee61e8c3b09413e462a3804b06cd3e3e3e087869ed31ff43a140998286026239bcf690e6d3e3625c8f8b878a0fe27bfcf7f0e6d3e262ea82429f0f1adc0d9856b0ade1b7a7c2c1690365039e07381289f07038c0944f8181aa090a7bfc80f0f853df60be82129ef707ac1214f6b9ed6138a7bcc1690ae206ca7bbc6e50dc22daa3c2c7850e331fcc38c4f7589720fe27b9c5c714793dc63fe87829edf15c40d847ab901e1eaa7b6c72d0f891d6640187589ed720043e24f69901e1ffa3d8c7cd0f611ebe38187ae9ecf1e1c3e087489ecb1d8c3fb872e9ec71e0c3fe87dc9ec3187c17f86be8fcb16742e545ff8fca17fa7afc7630fee20127aec5610b1905fe0f585c502fe08522cbc5030cf116562ca85030b2d3d6e38388089eb3026c2d38f52901b159c33c47e5901a203c3f247e786462602382c7050fcd3cee1808f3a9eaf3c8c3ff4f4f85fa3d3a123c2af05ca091a7aac16b02da0bba7a9c1eb04313d4635a830b0b8e1b3a300c5790c013cbe3578f2e9e9f1abc25b861f0d7d3d3679883369e971dd4396c8030e593d2679883349e8f05ec7a2c30704251d8640187609e870d2c1a684a09e83108c2214f3f8162061410d4f3d8b66081279dc4b70b661b0279cc25d1e6f07ac18382ee9e6b12dc0a44f3381da04e2798c8010ee93cbe25b86be9e5b150c1b44f2b8e821f463fd874a8efb1ccc19d47098e121df237ac6f50fa214023aec80f0eb9200640188009e531dcc793c80f0e6d3c9640b873d8f9a1cf2791c80f10193c8618382149bc70ce4399c80d101e1dca383c7070e650cf66f08dd30bd6378a19dc33d05820cea78fc4ab05ee0522273c4c3062a0542272c4e708ea139278ec3cb0819) (q (ReplayFast.packedGroup 6 0xe5405f869b0d4a3a0473f9035207502fe6c28e7100ae01841ca8551068202fc0e481051cb6416c21d83730f221f043a8906720e140ee2918685202540d602b8061072a3f6e2a890428e371f6c3fd878b06e1041603080bf02d2041471c8073053a06c42b585ef1cf904160308e710aa20d046c2839500ae416c21d83730f221f043ef8169017e07242b981331c1e415c1dc8049209a04141408e7f0a46404c3428e81036715bc84540bf8d5601842b981e11b0a07240d98e3900e60a7481a83490ae2113c7bc8387025a087c06a8389074605346f88e6d00a200ac05f80831fb61c6a81ac0610ae606cc71c81e11b0a39c41a08551072a015c82b83b9207610ec1b9878b0ff61c2c81a8e0f20ab01247dc503b853a04b40ac846ca06b015c03083950392009c0415021a0aa3a020d9c1b3089713bc81d41b39b0a04cc7078053020e01842b981e11ce20d042a8839520ae0ee4024905b0876119c1b9878b0ff61c2c0d980ff01ca056c26a8464836705a403081c9191215bc2258083206a41340ad80d90366055a7cecf63202539e629e859d0d8a1722388c5e31f450dd625c908480c339e4354871120e63e7473c837500c238e403a90211ced018603090730516429c74047d380ea4082030c0611cee0dd41c487d3070611ba3e9c0611cf242ac29c8e6d1cee0cfc29a8e7b0a6e39fc290907300aa05841ba856306920e246458c89070e13d426884471d02156c30381a10e9a1ff43e985012132166425084031cf9102620484a0a15701841c48e7906ea158c2c650a7a14e39da854c34900ea11641c350a786ea01841c4844d08dd41ce72d8e790d5239e4030838920e541f602483689f4f13047d343759cf21aa41ba87119b0a1c4473c437586ea002c00c8e7100c20e2473c838f20fa39b21bace790d520dd2842c3c5094110560eb808e882310442488414a0d714bc217862886eb39c41ba8e768fe71c5405e871f8ff61c6a1bace7906ea1c460ef80610712165473c43759b0a39e4030838f1cda419470783750aca396c73181bd026638e42a5805702c2157c73e8225033e1d3c3f9871f0a720e2485280451b961c440a681551be2024405c471180c20e247318d85071e39b473c853906ea159472d855f1cfa419470781bd026638e4852800d0a96015c0b08225033e1d4c3b887930e210dd66c2906b1cf201841c4838f1cda14e42c981d5036a015c852804501be003472d855d0682055480f812b050e10ec1ba9070a0d739e4030838f1cda419470781331c710dd63a987710f260dd2834c03b011d3e660aa812a8ed7088c0cf874f0fe61c7c05e809120d51c461a0812b08760dd21b7c80f0ed60b42030ce7900c20dbc35480711be201ac6c280771cb6013c73b8e63075205842b181bd044641a438887c10ea241840ce855b050e3a04226867d0a0e16321d6c5631f310dbe0308e791ce20eb4354836f1ced41ae06e8dca86df01a472d80651be2398c111804f0aba05840ef83b306de068c833c287057941467eb8e6c875b39e40308e71075a396c2ae8d8520a2398c0368df1009e06f4830874b0ff61c2c8428082a0c305840de9060a0a3361471c8e7720ce0eb47388e5b009e3e74041855d06821c4c38887710f821e4c3a88373022a41c21d6cd8500e638e40058015026603fc70742998a6a16742e640618532361473c80610d520eb2815c1691edd1c0681280bc875b0eb40ef859480c339e435480608def199c23040619ce20a646c28e7900c238e48378e5b03be15740318161057a036c1438e631be2088c835406180c20ecc73b406180c2077c1a0808f001e008c01f803b007239b47078dcb01c2036c7318df10dee396c2b281b10b2640ac14f85211cfe3a04217905120651bde2ae806302c20d04048822320521c0437e86f70ee21f043fe87930ea21c741b981a3023202e2852c34706d10dbe2ae806306820dbc3a9478f817a408c3c750a3892e124422d478d81b637c23c1c7830ffa018c3c650a185ae08f284fc49708b541ee1a3804520f5427622882a10259426e1e28412a043158c1a49020a13313ac23950218752408284bc5110a26008284ac341051640cc838904ba0961e42846c4ef076d420e1a48535008a0e9483dc3f506cd41d61f983ef09413e6629c908c89eb0d242b083a91f310aa62aa8ff0853339e414c86a9055213d4841506b83463f567ea875289eb0aa40da85210aca163a154c6a909ea13c483582a920f641ac2b19074a11f1b1437442a99cb6015484742a5854a0aa4177509389e23f7283fc4ef0de141ae7388e7709e241aa83dc4f509e239ec2958e6d2126421c83d805503aa396a83dd07f0e221f043a881d520f6396a849ce711cf614ac73684f309e239dc02b9067075e020c389836f8ee21e4c1b9843b08dd0a6673c829906dd42461d2859085331aa414c90910aca420a848c535036a163a3c3c16903610a6635482988dff1bfc3c34299853239da843c563074a14e42c94299853206d41d48594853339c473d81b50532420e72d8f9d837a398a3c6c78d1fe50a6602b834102d215947ce81b1035e38e414f82991d0240cc3c687fd0f0639dc1a090670266383c8418e6d20cb14e48325083991632241aa83cf07c6372c020810501fe3ce400d80b286df39e41b79083210e39da847d07f0e221f043a8907aa11b) (ReplayFast.packedGroup 6 0x1ff611d87fc9c773a1c71d504b885618440755049829a056a81fc4e10ebe1f123c7c53f05530fd41b5405d80ba0aa4113878e9cd717e42f68e6aa073123c24b8412a067125424f840ea05314342e44e6389b2055a04ac5a3012a07ca3c2c6a920411c5e2958091006207f405287851f8d02f6111805b012200c41ed80bd0e3a3dc438b8fc7014a13c41298e62a04b13740ad50218abe406e29a858e8f430f647df441f9b861e8420f4ff9878a0fda7f9c32905dd3fbe3968f1e9fc714fc1b54fd79f8a370a7e8c4b907ed39f60188e7c9f9f14bc1ab4e5d9d0606fc72e4fb58e3a02f27d4c4d9064e055a7d0c223033d068e2ae82230345002600480bc9f3f0244731c2231cc53a1e21e8e869f3705a40104f9184c603aa7c3c4f11f8d002681180089ef314fc8594f7389b6055a7b0c3c90131321e6428c870941091e19282469ea30f6c7e34f3d8a6a164279dc3cd08253ce602d82230aa6067a797c569070d3a066e1904b1b9539fe11180910aba398a73ec3db1f7d39ee02e8e6c9cb7396c6e14e798a7e0d9a34bc5870d2e1a84309851e9cef123c24b840e9ce314e48524e6d9b8615741118e5a9cc702f4812819e9cb71e4c3a9819e8ffb15ac0d74701890a1ff20d1c701034511c634184709c7313342e9480f8ae20e1a401c563070d1ff6244840e8ff712ac27047f782be3fba3f4c6e31ee51f8e0258ff88fc305a47c347d986063cf2082c05102091f5e02a90608fab018c84a47cd868240ca3e5c15f1f351f063578fb48da7131436947bf8a723f3a361c6af0d8505e60af817882e7057c0b9417782be05da1a9c33f06a50d6619f8358834705840d1419d82c206721b9c34106e5067e0b0819e8dab1ac436a46db8d621b6a36bc6b10dad1ef63578f3a8eff1abc7b046bf8d5e1afa360c6af0d811b6635886d88e7f1dfc39f47358efe1cd2394c77f0e511db63e6876c8f3f1f343e547718f9a1e7a389c7710e251bf63e086fc8f3b1fa43ce47998fd21e623aac7e90ea91e5e3fb87968ec71fdc3b1459b9006166a3afc8030ebd1bee40186fa8f37200c3cd476f901e1dba3b2c80f0ec9096e3f1825a8e2f1ff438b46f38ff61bca2cdc7e10b3514063ec85008f771f5c28047b98faa1402241c7bf09051ede3dc84828f6b1eec241476f8f6a120a3b6c7bd09051d7e3db848285a31dbc16846fb8eda0b4212dc75f04b5002637d80088de71bcc00446fd8dfa0022707c6c50a7a40fa6f8c5150b950aa602e82a89b97018c83841758a5a05d26e1c0631fe500ce0198dc299170d1c7d44c3d868e3e823c6c5651f3d03ae0a080ea8c271ae430941f382d607ca0d7c169035d06b60b481ac832b059c0ca419382ce064a0c7c167031d06460b38190835705a40d54365868e0d921b5c34706d5169635d85a4870f0d241c3426982da09a2216c34d085906360b3818c82af04fc0ab46cf8d6a1b3a3c5c3051e5d0d9e1a3836686c70d1c1b1471189ae1c423b5c56d21511d2e039906e846f01dc7bc41b1868e3e42033c4bd1ea1018605f80611ce206c402e878c80c302fc03083ab1ced018611b8e77089e02fc11b806706920e1c2b48e7d00c217bc731457d83a61a6a10ec26b0201085e10b82d70439112e2448412846f112c11b8e76889738e472d8e63216237c403081bf017e017c2a981610ed50d5601f83a7011d08e604880bc836302fc0308e71047206c41aa8389071a39dc73690391cfe1a1481043559cee398c0d88239187a383c82880611ce215441a080bf08963a043428e7f207239b401a857d1cb606fc2f78fd11cfa1fec3c083550bea0f3c73c8e7a8e3716742e4457d836208e405f868303a60a7415e444b836208e4341806108a20a8433d85ef20d906c611c868300c239c42a88341017e38e42258e0f01c239dc0d8838d0afa39b481c8e7f0d0a3a048278e5b02c2036c06e8df11b9600b481486fd1cc61f043a88fd68363398c71c8e770e3606c472d444b9cc608e4341844b07124162225ce390896396c38dce7104721a0c824444b84721a0c05f81d3209e112c7404239847239da1b4c53f20f508e60308e63017e39c411c838d1cda00fc1a3838906d214fc2fa8e7a8473398c828823900c239c42a88341037e1c6a0d0c1610aa20d0480987db0ff61d2c3c59053034132261928f38847339dc72d82379cc606c635580bf03a601a40b48061191632242fa85ef1cf639f47f1856b046e08e40d8829505de1b3483f4fd780c2406c1438fd6a09f01a40e981b2a09301842a881bf0bde39f485690488ea71dc43a94c3d817e00ec030806701c6413c73f86851d020a8461e5051817e0184290852520a13f5e05f8161033e089473e8ffb0a0e3f5a859c3c507f942c606d80bea06b159c81a50af807e0ec48174f1d8b3a3c72856c0611fab15447ea50ab82d20a7c2b781aca14f042405d508b878a10320d9c16903651e9640187a4a0fb0d1c83e50739e960cca05fc0bf1cc5416e0b0822d033d410e2178357867e0d5a820c16103410dc61a0828706e241c238dc71b202540ee2a8903c86e31d4c3b88370a06b1b7433b43718f260dc2800c07302d20ab48004f6f8aa23fc234dc1690d3536160678020817f39dc35580be8f230584820444b80c21a1473f8281057d02fe73b844b017d1a6e14e8f6e820b154c83040bf9cee361403081c91ce2))) (q (q (ReplayFast.packedGroup 6 0x1f5c0aa4715845205541c487fd074a3bf438a87d78e163f146e187d68e2b0e241158715017a370404190db0451038e03680e30fe135be2ae819e8ffb02f46e08eeb005608a40aa83890e2a068c78c840b1dfa3f742ae87d783aa3aa23c1c74321790ec6278819e84573c640d180bd04563702114c1a31e3202f46e082290457015c115422983463c6411580bd1b820ec40138e3504523a2c3abc27d02010ec605e8dc11e2e0e542a8903d21c50a0e0378e86845302f46e08f1705063bf41ca855104510dc6014874321e50a0e0d1840b1e3105560d18f1908163bf478c81a3043a3aa42ae8283017a37040aa8e8b045300a4114428383463c642058e7f1df905560d18f19017a37040aa840b2181055678c81a302aa08ae2058efc82ab02f46e081551c6a009c78c81a3043a3aa42ae82298e2a3f720d0c42f1f9d05560aa90fd1e2d055678c81a3043a3aa42ae80bd1b821c540aa827d20c638d20aac1a30342395c1148e3502aa395c78c81a3043a3aa42ae80bd1b82015438a822b03260dc480f422b817a37040138783208508a611481670346011c07182830326063428480211fee024c10c41a1817a370478c81a3043a3aa402a8715026638d402381a0845302f46e08f190346087475480550e2a002c038806d1dfa395c1148f17072a0ec40d0c1930a42068434182be8453068c0368e57001614ec1d88192843b01bc3fe41a3817a37040d18ea91bda08740dc8f1b008e3a2a10ec22b017a3704704805104523bac01580830e161f440d18ea9043a3e84768421d845602f46e08e0900a208a4775802b01061c347b48ded03463aa427885531e2e43f410e8e8a845708a48578eea845337b40d18ea9017a370470480511ade01243eb8f1b1e26419478b8e7b1d1600a485f85270052154c028870d0e163da43e887cb02ee0414200904104b20bec114822b06de1d5c1024e7b83463aa46f680491e363c4c704854721ee429477e83891cf53c6e6f681a31d5202f46e081b903823a2c86c8f168faf430c78b8ded00921f5c7968f1b0a46068c75480bd1b820704704802500a242942a38e8b21ba1c3485f50dd817a37040128f6904391f5e1c481a31d5202f46e08e0921863c5c2a981c121e21c2c3e887d71da1430e86e8ded9c6a37b478b8ed103463aa405e8dc10382009c70480511e721d4481890bfa1ce020a6f6c0bd1b82009c0d18ea91c12014485f8e8b0372430c77e855d1da23e843a890311bda020a85fced103b614ec78c855f017a370401381a31d52382402881bd21863bf4789855d0d5a1f5c2c98751071211220d1c0bd1b8242fc78b874b1cae068c85f8f171da202f46e090fd1d16070c87d50fd808e436287dd0bf1e2e075486d80bd1b82382402890fb0e9240c404183890b2a1ab478950fb9e3242fc78b90fb1e3614c486d821d843a05da87dc53703aa1a8c7e650438a42151c2a290431dd5400e039829d0f0d0a0e0238283200542fe85f8ed0a1f301141b250f78746429287ac54306d543ce29390bca1e3009402880828d37073434d50ef889e0e8c40750ed8e2a020a875c54700964292874c7df089340c404144478892111c25050e7873a3c22872c3cf1f8d438e38a80bd010637020aac0bd1b8204cc0aa50e1845a100283dc04b20f5437e0248f2ca0f7074483d4409880a10223c8c5570f213c667688f190be23c2286ed0651e2542be05e90af1b81436e05e8dc1004600a40138e8b1c6a43660ed853b21af09f40c950d58a6e1a7634e858ca1a70f3c868c5331f8d43262ab802521913d462998f50a19f15540128fdca19b0f1c2d2415582aa395a865c55700aa43261168083218f3f9c0cf50a98aaa3f7238ac71521523c5c05e8dc11da206f40e18ea91d161d2c02381a31cad43162b186ad0752164a861c0bd1b8204cc72b87d31e25410e8218f1aa18337b477e50af87323c221d8c0bd07623702854c0bd1b820724768506784fa03f2817c571035d1c5605e8dc10e2a3a2c0e18ed09cff02f46e08ded87263c2238ac0bd1b821c5475481bd1da11c560da80bd1b823b440e48f170a761d2c0c98e57076309f40d1c1331c6902f606e90c31e1237b47898ed1017a068c1d890a9011d0ec605e8ded1da200fc01e8eeb1d16085c0fc90c483473b44027806b00d2019477e8ea91cfe382205eced11bda3c4c05e803f0762023c027806b00d2019477e8ea91c1206fc0488f1703461ab483340bd9da237b48178e571dd60cfc01883db215e036c704809100b21c5403580691dfa3aa41c580bc8e2b40bc72b8ded1da241a40478e35007a0384745815f03f21bcc38a80a4a15f3c4c76890a9876642a2817cf131da240bc1d990c0a15317e478b502f9bda3c4c86190af1dd63b44817803d1d16085c85481f91e1243161ed83fb138d430e76881df21833c5c85fc5f91e113e7e02d8f9ea17b00bc0fc8fc08f6f1e9c3db50bb8a8a064a85cc03d011d42de1838f52a16b02bc1fd4e7b9cf63b42858c069011d42b629d8190a15307140db8f170e963aa284ac55f0b1941fe2998fc11ece0d5a83dc5650a761e1c0d7819319120642838c547032541be16f8218a0db151c0c8506189a2426a82cc4d108b512267b481768803154c0e0819e87f70fec2448400a0a7157403182251cb541462b880cb035d3e762928f9d1cf93a1e11d856b1f09) (ReplayFast.packedGroup 6 0x32cc6ad8565035d018e16c82e9043205040a1806310e2059c3f8914b1cda00847cd900503fa17ac6095005891a127c1ff82e905c2303c6b39005047e32bc11280a3112d40160e885ef1aad3e6e16c82e9043221c40a18141091a127c3f883ff10e644dc16c82e90432123424f8143028221c43f883ff10e6059c0108e6d02de018c1709133047e3e6c89a487180c60b64174821902820b840a19005228a44bc4398871047e05a4010834722920d1c89bcc0f227633ca438d12f10e605040a18863226a3e6c6b38c93044a00bc65781690042144443881af1aae06d489b4f9b90c621cc24f8141092a050c1ee8d37081a08941a48f9b194944d643181410286303c609822517ee05a40108347229144be89a912f181d44d60fc81fd192542b68568227044632ca856c49f092a123424d8c23044a30ea802c2d905d2086424f848d199e40145fd406385b20ba410c849f091a018c6678bfb1cda40161fe8c7f03fe21cc1ee8cc29cdb2fec66782d905d2086424f8141091a050c0b387f1229600841ff8cbb036a0d241f1852b006232fc73688fd1f8e02343c48bcb0e2644e2736c38d071e332c0ee8bca80c70b641748219093e0504170848d028644d489e8063047a401485681670fe2452c01083ff0692450c5fb8bed17fe300402d8e6d071a0e3c60581dd1781450e0fe915310c542b617082d905d2086489a8063047a44f424f8141091a050c8a181fd215a218c010834707fe454e43983e322a332741118c28a2872fdc5f68bf5044607ec43150ada27a07f416c82e9043244f40319135200a211c285849f092a12341fe840f10e6450c8a45005a26a127c24690ad07fa40128a7c349081d452e0a08143229542b60da90ac80c744f416c82e9043244d424f848d07fa018c0da9005215b2fdc0db81bf17ea42b460550058282050c0fe887322920f743f88ca5036e0182031c40b0282050c8a781fd10e645241ee83470fe23294683802100c21574031850b02ea0d9c3a083892009453e2fb8c04a29b3f9c041514b8322059c284802090ef0c5419b48738282050c4398877004145268a483dd07b22ffa8a4cc0507c633928a3d147036e070c5e3514798f606f45e2513fa27e07140df8c7aa27f323c0db8caaa27b0b641748219226a05040a18c0f195e44f401081670a16324c0fc81b7108e44fc67991431a2e15746078167192607e4423802f0a1645141b383891fba02345f15145893e12341fe5143893e12348a183fd06cd450e1d383a503c144fe16c82e90432059c6498c0f03f2127c246834f07fe44ec439513d85b20ba410c9135181e127c246834707fe33cc89f913d192544fe65783491a2e15741a38cf3006214240c881b5227e355c0ee8be3071e3f7289fc5f91a6544d624f8141091a050c0b48021068e0d2428483ff226a303c6798d17006244fc6498191036a073c0e88be31aae0e6c8a0c5511fb944fe1a38cf3227b07e443b913b87b634ca89bc34719e614cc0fc80310692345c42481d717c60e3c89b48718692345c1a38cf3071a07143e5887110921d24046903117c644e602b8082a26b123424f834707fe44cc246849f068e0ffc0fd8877226a2ffc1ec8c04a26b0d1c89a513780ae1e0a899c509068e44cc0fe8877226b0f8c1ee8ce4a2672fd40e68190a263304c2f78bfa90c705040a1886310c20082897c1fb17e944b613f818ea257028c0a5512986220a3419b91278ece1dda892c6bb0b421282891c16b02d208f2890c4ab1d51447e08e81230041447631886390a3d446e2608dc11f4a138288cc4bf09822d9a7bfc50f0a0618fa6e0c31d1b81124624b849108bd0b160a982079efe1382101c207058a080a88bcf231e4e0c8c88181530baa02d420b4eef865e1bba76ecedd1b620e3c7775115818a0e0c208503d8d5e40f2889c42308690f4624083d1086509162f18241848a0b7c12051118cc61c4281ed03d0d81443e3848482a21b192c58841ad8ade06b2885c42901d544261c185d2a20f028c10250e3a0561042402d0e3100944162eb91038646132436c510184b20a32301c7050c0543fe1e68098a08b143c82250fb89661b027c4c0b51f1143de2eb86d4a1db1dac2084dc189823702873c1e5049608123e0c4b30f813a2e3128e8aa1c71e9c21a50dd879a030404c4f17898a3c5a86dc3170dad43664058e7aa1870bfc31286bea1831ec422150918156424285fc1eb0196178c1968242a15f175c36c5091814e0082831c3f9208714fc852503d8eda2022344c6430ae61a227a4cf490d7d37b62648dec9f9f0cd47afcf310d811dc63b883e49d170bfc74586be9e5b1d9c39d4f1b9e461b62749c1b91d253c6639a87a89e2f192436b4f138702147a2ffc5d70bfe1b62784c5b30f7a201c1004efd86461b5c775cf2502a53b467dd863e9d5303d40a44e8b9ebe09ca73fc28505ca085223fc4af0c3a1afa1f4c47f07d139ee30e878a9caf1c0c4094e358cb21b5a704c115051d37b618e8dc18c961b5a09ac1490ffa04d23d8c7b1102d1dc63b888088ffb1cb439147d7842607bc2e44715834a08f2115c53b031d08a629990bc834700f40c841558a72424205ec715045202f46e08155004600a40158e8b1dd614ec852415582aa3c640d1840b1dfa02f46e08f09072608ac87641559e32068c2058efd017a370478483930452)) (q (ReplayFast.packedGroup 6 0x319a52bc1c906e217bc028805307fe31e42058c1e8f7f009461c47a1893e1254206405d81220172350c1c521e51a5e0c785f917ad0dce02b83728b2716747f443ff828204fc227812a86b314942938cbb009631fa140c185042508ae0da81c721ae31fa0c7c181198d062e0a081430a3640320c0c13f09de056a0bcc1410286425a05bc6a70b1901ee00780110a6a0b9c24d80638b3a163434b85908007018c05b807b1976012c01f8c7f1796331c00181b5038e06e46658c990a720ebc35685650b25000e03180b7199e2fec03d8cbb198e012c63f81ff007e2f2c01181750e8a1d2438c903102f2332c66183dd073a0294001808282f30ebc24f848d07fa30f203dc0b717f6333c03182d905d2086424f848d069e14ac1f183ff02f207fc63f8cc7008e310c01e8bcb004601ec0c08fc70f021f440c5818f0a8a335c21780f515d9062e0238c43007a2f2c0a0813f036a04cc632901f02560734143844f1932372c65f41818736332c0ed822a80f700f45e58181031601ec1cd838f1996431465f407b8302011c621803d17960cfc0118fc70f020a0447d89ed00f6027489c4281808e310c01e8bcb028204fc0998c650256119c0ad4179891a127c1a783ff016e2fec66783e300c60b64174821902f2011c1408c4304fe3e6a140cc43226e335a0bcc48d093e0d3c1ff80b717f6333c1f1852b00c60b64174821902f201340808281149e1b3c66b8a570c3a29543558cc682f331fc011803b188603d40bc87491f1e03dc1ac40b7816e0b64174821900c61e8467986a117c600f401d8c59225e123424f83ff181e34cc1ed902c8d4302dc16c82e90432018c3d08cf3181e008c60b8c93008e1a846ab87bf18ee345c20585ef1acd31de1cd8c39839245023dfc0b705b20ba410c80630f4233cc0118c0f182e324c02386a11aae0e6c0e48c3921e21c347b88e7d1a651a866798c17192631dc3df86a098ef14ec0da81bd031e32bc2b291430f0d1a866798c17192614ec62c8c770e1a1c2c7b88fc5034235ac3508d171b8632bc0e8912c8d4314ec2b18d490d420ea40ed859298ef04cc0418d4918ee015c3e98d16982f070c11487491f1e1efc7a88d328f7f0e6469947a1981e008c025803f009244bc6498be318b2070c3d087bf1a9204cc63b8c171aae1f2c3a087d1028204fc80f812b050e113c14e8d171b9632ba60bc023026631dc3e98d1700ae020c1c98d328f7f070c3868f691f82148424f848d07fa0d8a3d0c03f17c6012c64981c300461e843868f6921e6355c1d78d488f430e2404180571a920e8c68b40b780c60b641748219016e1efc60b9145091a00fc01d849f07fe1e840fe914907c6293c07b8c4ea29300fc6745145982e1efc5ed4f998122029260bc2d905d2086403180b70f7e305c2fb8bd6982f1e8424f848d007e0ffc8a28f99007e00ec62281fd229202244e381c50116305c6765145891a127c01f83ff007607f41f1902d0bee312a816c0f7149d305e01e803b182e157c8164c1785b20b9c1428f9a8f43008c5e0803f007a00ec5ff912f17ea1e84605855f182e30241d9902d83be40b260bcbef17ea2ffc16c82e7182d44f629b86a10b191e860e287cb0e923e3c3d08c048f7f1efc89e8c0100f244cc05b513d8f7e02dc03185f51816157c8a2913d0726301289ec02300ae020c3868f711ed2452c5fa852d2279452e011814102861fc45ff852b22923f1a8a2cc0b05b20ba410c81b5037a070c5fb8bf50f0e14ec0c791438566163a89ed12f1f822fd289dcd072267102c06f50bd873a102c6884cb781ee311a3dfc7bf0bee17d469747bf83fa02dc031802305b20ba410c849f091a0b9c65b816f02be14b40e190bd0e8244cc1fe87bf0682015c3c1838f0726339469d8049050a312c1378a23013e44e607786f28f7f44cc2af807901be102c24682d90d9e070c29690bd0e923e3c0fe802305d208646908d0d0d4e127c24687bf07fe337c1f1835914aa187452b5133838614b485e87450e3207f40119133014a000c3c183890a6e01e406f840b226a1a8484a51359a1a0e4c6945133838614b401183dd229244cc1c483a50f06015c6835133879e30f265bccb703b644d27efcfdf010532de8998cb7226b17dc0304cb783fa018c16c82e90432127c0a0848d02861fc4023853b07fe44b489a81bd193a310465b83e3226f10bc5275135a292271a899c1d5226602da38bc3e30e2d44ce10e900580f2037a05bc2e905c202dc0658242982f305c142842f04de28927cccf99009600fc5e24f99979e00f46414e6d853a407a61fc141027e04cc630829d025102de03182d905d2086473685eb016d0b1626182c49433012461f487197de04cc5f940b7a25e127c2468c13192a286405b8be7007e0ffc67b83e3138e07140db8870816f28646098023093e12340e181750e8a1c6405b8c5d00920ffc67b83e3138d02de609849f091a02da50cc52d1826008c24f848d036a05d43a287490e323e3c802803f00922f9c62e80b787fa34dc1ee849f02821254246849b027e28644a880a5016e30ec0998d4d18f210342278f98a00b304c0118cf707c63f1c1ac900517ce00ec07b8c5ca00b0e6469b4e6d80c60b641748219093e050424681430fe200f402383ff0bd633dc6098be718ba0f8c0fe8e6d03023e6e07a8a229cdb271c0de81c910e3) (ReplayFast.packedGroup 6 0x1c2c7b88fc521a22ffc2f88c130b3a0a642e58c5d1b862fda1b9c18f06e208a40788003093e0ba416c848d004a0dcc0b781c30d3a084c2ac83f919be0a648678cf68ab31a6c0c7837305b20ba40b7821304521c4c4398049205a15646234713868e0b64174816f0426063c0018371045203c429a814102861c4c01081690a32172c2ac81c3004a328402a86c50f0614c4690471385b20ba40b78213031e08a4024835d148e32dc2acc1c3004a015c31643738d36063c1b8822901e2000c24f82e902820b6424a848d0936050c1b98213190e15640da914702d21d2c0d98c6108ca325c21e887d14a230fc0108a191f85156602b80250a6a433c0418c950e16167414c8fc5199d0dce34d818f06e208a4078849f028212340a187f107f20dcc0ed81430282059c2ac89c710ae00840238185188e03d44ec4559837a23ec6504373804a063c1b8822901e2000c02b83730f261c4c04181b5093e12543c2840c86e7063c1b8822901e2000c02b814302821fc401281db06e615646e18ff11f0e32722acc14302821fc429a8c9286e743f402b87890e26020c0de8be3028204fc620813318c632a484e812b197210ec2ac837297c7015c0ed85350aca06cc5f14c938aca1e342c786ad8d5a0eda5f1cff10ab2163c3558d528d37063c0018371045203c40fc869b0e163f145f1849f092a123424d8c8700ae324c0ea874b036631843e68c96999f172c7e18c5d1927370c63d4c5d868e157c0a082e70936050c0b48fe900420d74667858c97c707d424f8141092a12340a187f107f22b8e14c840c8d37063c1b8822901e21a6c02b805500a632843a58c688d37009434d808291f71d2c87e8c690266311a34dc253031d0d4e64a90fd18b903c624f8141091a050c09f8c0b17be34bc688802507260d0402b8be30d3607e464781670fe20fe41dc8ced11f623f404e8021008e3154078870d010606f40998c59195503c67b886f901e20d4a34dcc0b17be34bc6888be30726127c0a0848d02861a6c64781670fe20fe41dc8a4511fa0084023818518aa03d4571469b80ae0e4c012869a97c7015c1c980250282050c1ed8ced0fe2323c34dc1c30c5b424c3c1422986e208a43168bdf0d36050c0a0834902d200840248c55026631cc8778d428d37063c1b8862d1a5e2f7c605814302820d2411481690042008c676869d191e011c62a869b026631ca34dc14302820d240b480210046302c697869d0d36323a34ec39919262f8a316c14302820d2411481690042000c17482d905ce126c29a869d0b3a3fa433081d1042617342e58fc306ba0eb4407865f0c5a184a330c535069216747f48571093e1234173849b20560554810866107f2184c31685c8847f05a40ea823e995f40bc828824298cf33a41cc8d289813084c2e74be789923bf234ec229092a127c20980cb03aa40ba114c18f04522f5c89985f117cd08fe29a82e709361674810851f0d4632ba114c00318ce14d40c78229036a06f48628ca88453063c63385630692127c246822917ee015411f8cf307f230e4041870b0fa21e44609869d07523022679c23f04522fdc02a818f0282050c3f89133182e304c238c0831fce1e4211fc229180a319c1cc8bff181241943e988708453319c2b18349045233cc11f8ca920ca1f4c620813318c508fe114834918ce158c6799133047e353483287d308e108fe02a82d905d2050c0a087f1042600940c782e10baa08943c8823f0e9a3da42f8814302821fc403081f902e6218c07a8049189533ce1c4818f0006127c24683f90d3a33cc1c485350b1a1a9c2f88d2899e734dc1cc8cf68d3b000c29a82e902820b640a1859d0b9a1644109817d02ce0082114c18f18ce158c00185350692127c174814105b21234173849b02861a741fc82290b3a17342e4821302ce008428f817d2042333e3168caf8d22184a114c0250ac60d240a081430452059c0108047195e0154041870d0e163dc43e8879119ee31740d08d711a9a0ea489e4caf8452050c0a0834902ce00840238c77988204cc63187d3195108a60128c77194a327463d822919273d9c7a84c77804a0154041870d0e163da43e88791192a08a467b469d831e319c2b18003074a44cc34e805518ed1a7629a869d18ef32942f88cb28d3b0094041870b0fa2050c0a087f10f2232543c185310d3a35c2633c371031e34bc2f891331ab531667368c7280bb2fdc6598ca100ba308a61cc02500562ffa619cfbd0149307e686838f19d1305e014802517e92f8e0e182288f7f0e243df838f1a22343405bc55f016d1efe1c48ced0abe16343538ce886e3000c3df83710712063c0a0814314ae14fc3f88be317822f145eb81f9005e071487983910e8a2f4c38c840b17863e641e7836297c70dc43df839d072a44ea52bca5707360e746724a5797ae0e5c5e747bf86e2063c3df85ef17cd1efe1ce87be88e331740998c7886e3063c1b885f918090dc60c78697039215cc0a08143004a0dc43f88a57077217e46948d0719ca154402b852509de020c38590311f8a1f7c1b99013087611c252bd133031e17e43dfc5ef1a6d0dc60c786970f7e0dc460b8a5717c5305e0c785f900c10dc60e4849f092a123424d8c8706e217bc02a805100a6346c6508c2d18d20a747434c0fa282337a5f1c1c906e217bc0288d4d081630ca1ffc3ff0266)))) (q (q (q (ReplayFast.packedGroup 6 0xe541c98d2e97c734441ce8d06978b1a748194a478aae1e440cf822d18491a7603c80030cc301c406f40b9985e31ac6028ca50cc2009404882230171198604190f102f118b67b586c084571d0c0da869d0c5a198452389cd000601dc0da869d0c5a291c4e680030cc201bc1154a47948e332c0e38c7e948f07240e18c8e845718b424f84950456105a316c69d0c5a06d41148bcb17be27340e28bc484571a740da86610ad6400c11581c9038631cc6478541139a000c005819304fa04cc62a422b8d3a06d46328ccb038e31fc2a089cd0006002c115813318851a760da8a47139a1a7202ec05d19312f4e3178612939b010c4e64a478c5a2f4c5234bd78a6a2f3a5e9c5650a6a06d45e7c6a90b1d291e8a38c9918fe06e45e54a19948e28645ef4bc18ce60aba571c6ff20d5291e5238cab0372323a523c1c1038e31ea50ccbc703762f124e6c541041e06424e4c0ff050923ee0a081430a2e1464010462d8c5a225e06e80028c5b127c24a80650c5921f601d80fe817302e438548739e563f02438c141028605a403b802090db1aa41d647438302352208bc533006e1d0c7e040b982c21c7c3e8819f033a02e427b81170de5218e26481528fe30e4c85e47e9998634dc3c88ca48f7f12dc18286c08f0b3ca419b46a180ee40ba34ec49f092a000c34e862d01bd1a7606280028cc3198464c81c9195519860de81c1199518b6035840e86cf13246f68f251f6d08a600181b3018a2f0a031c535002e0064173849b0abe018a0d9c0b501bd063e1ea876e82f305040138c1720ce2fba078c5531f3d000e078800302f218b434e818f1a5e075c330418f81e205e40b488630d3a3394316856b0006050424a849b02861a843c3818f0a8200f40c980210692341c0d990031f5609f41598d3f18d6119469d8c4b087a1a142178baa831f1a740c781790d4203c40b4886319ca127c24683f905d20b64109836700c2071411489c701161d164e2835113911a76078817902d2218c0c7814102861d143c281b503ae073c34e85f919da323c68883db006207e42998fc107161e267b38fc68f0b063c2fc800302f2127c24680f102d2218c1fc862d0cc208740c7874505d2050416c814319da0f6c8198349004200f401d8213191e31540fc902c8cc3087424f84950cc11d160bc862d0006127c24a86a1043a1d1460586618cc2103a3a2c5f9031d1a8607881d302f118b607881790c5a127c24a840d02d205040a1869d86920224010462d82f20ba41708caf0f410dce1a4840c86cf30140fc806082f31e141b982d905d21e24109862d01e2063c00182e1047a1efc34e90ad0fe244fc424802f03f221c435087450e921c647c781791cfa45420bcc53f007e08a40468367079e3e64616803f02f2218c29f83a70fd221b2438cc35044632aa3f4c59d0b961794127841d0fd1212663d822318411fc624f84950a6a0a647e18463081d1a760c787bf05c20ba411e837305b21e2410980f10d3a142c43081f90146321444984631f851a76316818f0f7e0b84174823d06e60b643c4821301e2000c24f8141091a050c43183f90fe21a740108849227e21c40fc8c83072e323a438c0891381212624f84951091218e0a08143068e00fc01047f18c5a063c17082e9047a0dcc16c8789042603c4001849f02821254246814307f21a7401087f1227e212614c84128fe3022c04489cc8f7f0ba41b982d90f12084c31680f1031e000c24f8141092a12340a18c010692104c3df8021007e0fe414c85f918151efe0018495093e03c431682e105d208f41b98c010f122fd40c78bf7036e2fb4111841305b2084c285884b011a223c231849f091a0fe45ff8299072e302a3c4c0f1093e050424a814302ce00f40108349081e1e1606d80f08d3b0d24078818f1802337c1ed80db0692328417482e1047a30b411188968c5b03c40a0814306e6341c1a4862d02ce00f4010462d994a3014078818f05d20b64170821300c207e40db80db047a30bc11189c10112218a1b9c36d01e20dc624f849501b6103a114c1410286211c424802083a30db43d040f186e62f5c1148d0700ae1e240c78c0506e203c424f8495081a103c34e8793194a08740e881b50c5a018234ec22906e62f5c0c7837101e2000c1c480b722690dce001818f06e208a40788535093e0ba40a082d9092a050c1b983cf0d3a1e24206840f0532084c3f887bf03a21e141ed8cdf193a1e4e0de90808f0b30045fb855d0f091e260a08143182e1fc461c47859fba06f40e18bf717ea43f43a588708d3b0dcc1e7818f06e208a40788003093e0ba40a082d9092a050c5e083db179e1fc41098ae286e7000c0c78371045203c429a849f02821254246814306e62f045e9869d178a1fc41fc8bcf00620e2c3d0859d0b92103c3628beb0a5e3f1c3c08fc51b862f1c0e8c1d104391c4e06580de8d3b0dcc114849f092a103416c82e902de084c0c7800306e208a407885350abe0a647e18559075e2f6a2acc6a90b1902de29a80b686e7000c0c78371045203c429a837307120e4c89a8559016e346a2acc49f092a17542064373831e000c1b8822901e214d40a0814306e630042ac81b5037a070c5fb8bf50fe2324a2acc0570282050c2ac8bf50fe230e45ff869b81061c347b890931f8d156602b80030a6a063c17482d902de00a410980830e1a) (ReplayFast.packedGroup 6 0xc1ff84488e9f1d0c34d8179197e08e411590a88d3700943f88bfa8a4f3f1c7b38fc089eb05e4238c49f092a03642074449a0be336a1ffc55f06af127c24a8beb047f034c20742398726330a0bcccc706ae0e240bc8071184a0d2408288711932015405f822b0e86018c6698a47045a1d3c811823f04722fea11fd083047e32ea1abc17900e230941a4810510e2326402a80bf04561d0c66383a900c6334c8648a4717f61d443f8844882f30d240828871017e1d0c0a08143000600848418cbb047e05e466342a9879e2f8a0bccc9905c20b9c27a87d30752336c1578c65051622f2082c00b000601140828cbb02f208fe1cc8cc282f302fc3a18179020a08fc65f800b0006008c05f822b0e8632641548cd32196036461242a98ac6002c00182e905c20aa4205823c847f002c00181050e8602fc115805702f232640e8855f0552087c11f41798aca07545eb4105801602fc17482e102f215940828357048607540d74357801608ee06c8002820b1d0c05f81790aca125424f800b00060aa411d8105081d05e60bc81050016000c3a180bf04560ba417083570abe0aa41acc0cb04790d5e0058003008a3274650838f004606068548cb282f3002c0018045020a060460f8743017e14d403c822b02f20edc2af8558847f157472d417980460154041870b0fa23f143c88dc31a3501ee2af807a820b002c00180bf0e86127c24a8563047e04141d4807b02f104162b18041008a002c082804518ce0154021802304561d0c041870d0e163dc43e8879106ae3f1c6468d4d079e045c0fa829886af010c115874309e214cc0cf8c95043e0aa600780110a6a167428f8bff0b9202c42e5423f817e0aa4005856300221d0c17482e103aa08fc65742a9817e002c001804118ed05e606c8412820b31141ff8ce8817f01e43a18179017e0e241b48a57017e05e43a1838906d233b41cc8d2e817f08ac05f835919560d5c68881050aba11c2082c0bf06b232ac02a8179020a33b4015822b0e860aa40418c8f0e1a150410781951ee209f413f8c550342357a1abc0bf06b232ac02a817919960414676802b04561d0c0a18357001601c41548c350106323c386870b041e3dc43e880b31f420f3c7c34357869202fc0bc814102860d5c6478167008600821abc17906b202fc655822b00aa0414676802b01061c347b48f710a660aa41ab8177008203e462a4359817e05e409f8359069221c4293805318b1149e05f8179020a33b41ac834910e2010c64785330082315403b802b0456020c3868f711ed21e3c1ab4359820a33b4015822b0e86050c688805706b2323c107804301660f3c34d435980ae041467682a9008231542998057005608ac3a1813f01061c343858f711ed23f140d081771abe350c135853d0d4a18fc3048d630f9a3162154c10519da14cc015822b0286020c08b870d03ea3dc487280b2820b1d0c29f8045055102fe0bc80790e86050c1ac8105004600ac0148bc50166083c05f410586b2149c0bc8bf317ee04141a48871008a33925f9cbf306b2149c5fb8105994a0154661822b081630bc8a6810497ef0d645fb4bf382f2149c1a4887100820d64625822b0a4e05e4292835917e61c347b88f6906ae01dc1a48871008614943c74bf381062fcc2058bf79a6e17bc6614bf380a230ba1acc5f906b11e3e6058c3e86b305e43c78bf3008a010c020822b18fe32ec1ac8c4301b2309402880830e1a3dc47b48c0b06ad2fce0bc878f17e6149c1a4887104562fdc3a1870d1ee217e46024bf38a4e0d24438878f02f208ac0a180b303ea2fcc3e5874920622fde041805500a203646114bf38e86050c059820f0bf231fa3c7c1790e86008c0158029004e1e3c6418c450a82083c13e81948a4f05e43d08bf70a4e008c01580290bf21d0c0a18bc50166083c7f18c828a4f149c5f98d068a4f149c1158c0f0e1a020c02b805101b230b2607c22b0e86127c24a848d0936050c7b88f691842303c7df83cf016607d410787cb17e6321a610c78f0e85303e1158c0e8a4f1d0c2ce80ab015a010c0208045045604fc293870d0106015c02a8053194239b4634452784561d0c7b48c21188a320c29381770b9a09bc29e8cfa98433da47b8822b0a4a0d5c5f98c47190a302e07c817697ef08ac3a18143197e015c3f880830e1a40c47b88f690fbe2fdc60280b3008a01041ac8cbb1886404c0d086831c1e335a602c3cf07ea330c7df8cba97ef08ac3a181f5041e1f2c63f47f182861fc25f9c22b22812f8e0fa80b2978b0fd467247f1804600ac0148cbb18fe0fd410780b288e3008c7ee41798456000c34e8bc500de05e45f1847117ee32848678cb288e308ac0018bc500de05e434e8be308e21fc401291308fe3154c001804f0456020c38587d108021fc41128fdd197d1fc60c08d4c88e3000c0278ccb181632ac6ad802508e105e60018bc500de1a743f88179199634446058cab0aa300943c941798d3a2f143f88003009e002c11585510ea240c40bc80828aa308ac34e8bc50fe230143a1800300da01bc61085511fba009460d8bf2984308ac34e8bc5180a1d0c001806d00de328463490371a4a306e2b38bea980b030c00147f18fe234bc1ca8d0697e7302c5f98bf718360e543ea4179804a05e25ffcbeb17eb0b9c24d86c50c252fb62928fc697d716747fa4be397c6)) (q (ReplayFast.packedGroup 6 0x319e79a878b0ce303b433847478e8e18a23f0c4db065e1f82632c2f90d7d318e33986de98c3192c87b4c5d89a2155262cc17b042d177e2ef8fa298ab0de41db43c987921172625c6430dbd311e1bb83b6982f026c10d47e18fc2305c52b4819911e2062622c3770821310e18a9072988305b45ff4c3fa2063e244314c3b90021cb425b81d10d82026c2d390b6980b178c6024c398d7607bc1774c358baa02d48304289851208c2617c4b70d81225e44b86f081a7034c6c24c2d8282097c79b40d1896e0c146168148819b03440664c2d9eb61e2a614c75b0e612b8e303868515c52f1e5e382e6984b0c543c282e698473ca40a94c218b3a08523f0d0010fc201bc0c04c1f88d21f4a60bc2830fc201cc0ab4c13822a04e22a4c5c50a9103360668020981f09843094ae395c60682440c87f1102147a605c5b314a530161968c0181aa3dea5ffc25f004119c630a82848cd719c433543c9892e10321e3c3c7079207ca5f7c31317dd2fee7a5833a97ef3cb40824bf382f607825f7c31115152fae1968f7a97c709841774bdf8a0e140c33e47f18fe20a125e5c2ef1eaa07bc28f437386960dca5e3cf2906652f1603481aa859f0b3c1184097812e07ca5e1c185042d09d613a82ee94af136c19786de948f18a43f787b88cd719ac28f48bd83de433244bc6650e21223e384833690e30c540a94849864e0bba2d2c1ef0b49046608c84c702a1203e2d890fa8ff7026c859454986b615223f8c2e504351fa626884128fcf07ac10a47d386ee11823c1c1c30f051f361828f0888f31ac47d343d188f20f423d0c3911f391e3e19090ae87ff0f141ff40638a46018a3a7c2fd1d511c5602a90e08e1700dc83f46b380b63e822cdc6b30b35096e0b2825a8dab0c0427c449589921252238c31d08e11a76266909a83a30c140e8469b897242ca34bc03721a1198625790c282ab158c0aa41a1806a068232ec1bf1e71112626c844882f315040bc458b869221c22acc04b20d9155603b880e8a9f0c8c7938f23099212540a88643020e117a293c4a70836138a27cc4b5225513d625a83371e9644aa278c4ab093f0bf42708f6d2241125619186d6891b12bc07b8305029111c62628e3488930cac06a81568803130427043ff9ef20fe21f8d1110de10ec625f87fa86e304947d443579f5a0542144cf230daa0a241b7435385be0b4c10a42e7898e04440a842e1849e3f22154c3c5097a171c1fe4293863a1f9a148c4e11f4a1b5a11fc3250e2908e617282d502f60852114c2f908fd074625b814a833f043c0a7419582961cd440586c0831701248214181865e3dca0bcc043041e065208bc3ed07e21282082c29305920a4205fc055080102de024836a80c7153c342857e80a3014403180b717b502e629980b880c7018c05bc0bf00d6225a03dc0af0b91018e02880bf00c60ea434b8bde80c7014411480d900a21d0c0318bdf093e125405b841280c70144114874306d2295c0288229017e1d0c0828bdf01b2127c24a806300f6104a031cbc317960d2424f82e902821254170814310e22f1c11e8223111e00840318412820b014434b40bf86e201442388228817300dc293405d806e14cc7e040518e8602fc028805d226a0e2405b87a100bb041405f8743093e0ba424a82e1069221c402e800300e208f40e8841280bb01441c4874306d202fc2b185350b1a1a9c633405180a211c402e405180ba03641a4810510e202e402a8051184502e61708349020a21c4174823d02f2050c0a082390042059c0c5805d017e1d0c841822b030202e46148c9d1906088c014888f1096020c1bb858b0e161f4481a8fa10ab6340205cc167017e1d0c8418349020a21c40bc822b0056020c386870b1ee21f4405c8117079e43447e388490761045e1158105069221c405f87432106059c05c802b01061c2c3e882e105d208f42b181790a6a050c05981f50ab2045c1bb88491096067c0ce858b0ab60a1c33e8c968173050c63d80b90552045a11cc05d017e1d0c8418349020a21c40bc822b05d20b840278071047a07440c081db1399074600b8563069214d42ce85e50a3e0dec11f858c830306042f88ce50fd200ac8a641818286325467b8029022e020c0fa870d01663dc486940b998f632740148fdf21a1017634e822b020a05e402e800301720604027801700321d0c05f853518020094041870b0fa240cc0378ca10f22346c2ce855f0b92074428f40b9809e0064683887100ea01c405c4181800601e411c8661000601740bc80bf0e860b9c0c042399f86000c027805d02f202fc1158743074a300401280830e161f440c0855f206601bc0368ca118d20d5c83b8d24830317c468d405d817e017401280270302305c87e8bee80bb01740c0c36d08e101761b68743017e14d40018019002e01742ce855f0a3e06040e8c2390dba2fd20c0c0030e8602fc1b681d100ba40cc03785350b3a05e42e487931f860ebc654405d80ae08ac041870b0fa21c34001834102f202fc24f8495091a126c0c0805d00e63f7427884f90aaa304c61d8c790f06024437c80e106a50746001836d017e1d0c17381d080bb0db402e90ad1add0606001806f0f260602173c017003214d42ce855f0a3e163411c823f85ce126c32e90d50c2508e624f8495047e17920bcc0bf04561d0c0bc8cbf04721a6c3a78cd309ea) (ReplayFast.packedGroup 6 0x381c1128df89d473a8c8408e90a2770c040a55139861e0bba89bc34b229d44d64bf8471132d004e009800b016528ae36a8a2aa267333c0a551318982130c25f89baa25f124c20747c19eb61f02896c31505cd44ae18a87f4a253124c24e8412891f134422e4417891e105a86ac075070d3ade3f48386838f071c0dc8e9c9d633ac41c78eb69b2743546dc81bf1b1936466cc8d91071a364a893c503070d448e18486ce9e373c6c3e150ff85ee0ce287ec4c1062e3eca87dc4e521ef3ebc19d50e182ce4382879ccbf04ea33345e681c1193543c618b8478a1df124c24e840ca1cf0e6c76d4849827e212227ac30109e91fc605887f107f5439617b814aa1c736bc72681331c4d43860b58214a1b3129c2528b4a99ef0be467b4de183f607e46f050d5837a072475050d3820e1172868c64b0cb22d8a3f8c04b0fe109de1838276974f2e9c6478b96a19f0c2488e86ce8523130414850cd897a0fda72bce570d19432e800845aa1930b7414250c58daa2532861c0ad0041068e2a081a2a17b0bdc80a4bcb860e2f2a85bcb510daa28fa857c72d0da942b67768eff072a36ba73fc3071cfd427e84f840c984714fc1b1425f84be0a12103c4c3040e054213cc315184509d613c82749fe71adc12e8ff28fe30c1c02280490fe10b5e17282d7050942a600f800f01fd42761c3850f0859425e647895a98cb12a463250938952129c5a94bff9eaa2ffc17750839e620cea751c22704463a8a840c22d1d913d2617c8f48a0ff08a417c8f4c9bab37540ff8e64882f125c20b50719c8a365c0998e14a0db1e7c272506b897e10fa61fcf231e4e07ac1928c3e9bc7378c3c744f9814616d427c4d71863e0b9a40acd711029419e802813c985f0c14396880103a230bc04d8faca0cb044469282e69d27188c7494f578f1e3d5c407505f81ee04e21acc1a506b141467ab86c0852b0bbc14a823c8fcb14d43f250378a8a18f2150c2a1057540d620583b4a05f05b400f801702560aba815ce570d1536c60dd8db09ecf0cac7b35023824a112280cc2f306713f4e17c86c0967715b47e9475986360c8c59d426d8646341a100c7590df609b4100500d8fca16747b54c0b98162e8c2da8a6c981716c46054ffd97f61d3a7f8cc69224e04127f3c30b05dd3f8e07484a09f8715042e44e9385fa3a4c7924fbf81ea04e2332c6650dbd3eb62d382169d530bf407a8ea90e9d3ea626b851f0cd6177436f4fa79e121dd272dc3231cb5112e242844a90330c5c40c4fa58856184a6b1c31d1ac6196408a8ffc9f4309648944f9d865603548914f9b8d72099c1774f8f9e4e3c8c61f4f8983d6035411f4d63898a358a7c3c37707790bfe17f880e9ef33c947ad86609ee7333c3a74e9381f63a4a7b5c5030bc93d9608a8f649e5b0c5c19b4c6386220c5c59d46218b4e17f230dc32918c5140630d86210a0130a62b1851e89f3439c61484f8848f06941234d219a421cba794cf2d1e513d9e3b2836f03c6112406a8107047a065c1464f65863a19647fe84709eb303d41394f378426150479b4f51854608f279cc26305dd2fae2f18bea9e6f00f40c94f358a76085a796c73510163d3a794c4b70e9d3c9617e84b101f60522745c4b701f63a2a789c77518d13c2618284b70e5a20047844c3f864630fa08cc31b02313c260e88f590d81355e1958d569dfb1cb40a44eeb809641c2754c72f0ec609c2749cf6504e53a1e40487070e9d1b0e25b83050d860742021c219042a010c85d4d019a021dca736c4c906460542431c32310c5399e01f83fa9cb70cdc7948c729cb3136c06a8e35878a178c2094e0986fa0ef21f5c34f07d537b61bb8c6b89a231aa6d3c5d5016a09026c4d0e30481361628a850d0cf9360e29e85ca9033206436c41f183e243fa6b8c7050bf935be796828c9ad7440c19184c91dd5359e2a085ca9ac7196436d4d5f8bb6178428f4d5b8242046c0104d5781aa11241218d5380e608f25f1c6b917c5090e121823d1a9b15ac3c347898f1205da6a4c32f09b61b7c69fc18108b2104269dc64f1c1134de21484a09a670ddc1dc4d2f85ea0ce2692c73b1a431c9409c4d1b882610441e58f129a2f190c2324d1180ea04ba424c25d1091343607280fe9a0f3c5c40b873d05cd3406791849499f730a4102428986421d741444cf7862e0ce2679c4d502ad33b619c8f4b198d33a6798878a99cb12c407b843899bf01e409b4c8f81ee323a66dc4d92135335e18c832116751b0e39a86c299a7041c09c4c998abe3262667cf4b066d0d5e21184c706ad32de2ec8cb68ffb1ff409e4cc78962331a65fccbf1cce3a4c6cc4cbf997e07040e38e58999712c417b8cc781ee052213bc2e504ee0852630c31918c132fe6c181bb1b1132ee0838448997315ac2f24cb78bba4472659c5d5220532be1828f348cbf0de4208462f884e197c3178c0e9957295c654c6950de1329619184c92032440a650c38d1b4d3276205846098770c1461d4c67860a319a0cac305096e0652361c80b0d8532662b086de992f0ddc64ac4d10819324e1728212879313441e44c8f860a3cd439a90d8989717546254c8d90121c1c2464c87a0420ed2642cec91d8a179c7634c8381da0a1263fcf25220531ee1a7843298f313143c74c7786563cda639c4c91f6d31ae73b845c835b06b411b81ab00e61182634c311066d))) (q (q (ReplayFast.packedGroup 6 0x147c3c0854b0b02157c2b089fd0bd216a46b986450de90ece0d0853b005614941fa80650126059c1d986b90d6a1a8c31d43b38d761ae435a8d3d0cfe10bc35285b114110686015852507ea024c35a81a10a8a0ecc2f98d3d085e28242d889f6876734c46b083d9085e27da0d0c02b0a56149401a83f50682019404986bb0d721ad435b8167034234c41ec89ff10ae21545008fc70b52147c3c085e90a961f446ae86f51fd2159c6568d650ca6372a0d0c02b0be600ac0bcc5f5198900ae1fa86bb0d6a00ac05ecfc31a6900ae1fa802b017a151435d86b50b92352a05ec52500560fd41b680650126068432e842f13de0edc1da827f076500ae29283f502f202f40d0865d0a5e10bc13f8d59076600aa13fc6bb0d6a3f0a0d0c09307b603dc4fb40bd87ea05e42928093017a0f6c4fb85f9085e336205ec52502f209fc34180650cba068434287811f8a17e405e8dc30362326a13fc0650f42404c13f865c8d4f3fa4877465d812635b44e68c1880570194049865d139a2f9402b802b1fbe4222352c9ff10ae27dc28f861d0b0227f233fc6b513de27d430e8d2d0d4e27ca1d9c53b00ca024c35d86b902ce33441d9851f0aca157c65890531ad10ece42983b31a95197629d86bb0d6a172460845258eae1492320c36d21dd14961fa8093189a14944fb8c5301261ad44ff817918be187435589fc8a4b024c1ec83db18b627345f843f78d5619fa0d8c6b90d6e15bc14f86788327011c86b4065871201941fb81b1032614941c9838f19cd14965ec838b17a1064e032838907ee06c40c98bd519c60e6468543f7871243ac1fac093093a122c1fc89cd07ed01961fa80650926064c24e840e87eb0e2404990b883270e241fa857f0a49063604982eb05b606340c98541043115fe049902687eb0fd41e183890afe43ac6784619878645da2cdc7eb0fda1bd438c8007014915fe1fa8389073a43ac673452587ea0e248ba43f587ea0e5c1cd83890126409c5ec43f581260f0c8bd8be10712409a1e1c1670a7630a213fcf630341024e0e6809281c717e42f68cd48127038c64d80930bf2329a071c0e303b22f3404981838bf22f62071c09301c6060c1ca80551fa902f635d86b5017a30741078d668307024c0c1916f04fe17e48b8427f998a342c2b482218bde34e20c1c0e30ea240c404981b503060e741cd8ce68307060c0edccbd0bf2339a0c1c0550056020a071c055012606d4071839d072a331432e87911a72342c2058c3082f31ae435a827f0d4a40da071c179036a024c071818303b61f7c818822100aa06d404980e303061f6c3c8865d19f230ac2058fd719c50886015915e83b733fc0da80550f22154c82082870bea15fc2fc86831a7a018c1e1802b067e02fc1278221036a01543c88553208205848af870d20623dc45f681db21110f0e35c86b71a0a203467c41db8d6a1adc30e86190f760f0c2cd881118c22dca0c1c55300aa410414386b90d6e32f4292817919b2060c2bf80630d0633740ed8678830700ac87441798d721ad40c140e3812606d40718178830709fc34f903682f305e48b781db030633620edc06319ba159c66a85ed1989060e2a386b90d6a09fc3204179a2de01543ed8fc502f233542b48f6f198105e638a8c270fbe40c402a8083004a03645fe40e380aa024c0da879101c617e469c40e3812645bc0da80550ace038c81d915d0306076c2fa806307ea1e4c0bc85f9180d1e4e2fc8d3487eb151c35d86b504fe05ec6b68c1907ea17420edc09300aa3f6c07141838bf23502071d16f0ad217e46854093a2e645e40ed81d917c232b466681b50d721adc69881830be235742058d151d021e4c143802b004a009c4068cf1181a315c6b280930516038c63a46eb89ba1baa0c1c1db199a32b469891790d760bac24e86b909260b8c24586b502ce08f461b9129081e44dc111856922de147c67885410a8a060c6ac8ff91ac20f645578ab10c3e29da8b9c1db03b22f848b9917b19e145e60ed9178a2f70e6469851798d56351a8bbd16f0ad2357466685f11a6130a635d86b9069230a259dc349167545d68758bd0a2e70e2487551718bda33042b48cd4a2df1aec35c8167068e151c28f4cff8a4a148c67f4f2b8aba06dc3598f2b00b945b60fd8fc0a2d707ec6e650138a4a0e3480951698abe15ac0f04f5185ca3d428b3c0f71a42331a8a9c3170952454a8b2c5d708f1458e07b8caf22c33db41d8515d804a45728afc05522bb06f404141af80d206ba8adc0af042d4566087831b040d41e6657907902a1455e3a7907905cd3d9612c8f649a5f09546975155862e223c271515385f24546200888f911e1f3a7afc2f904aa16cc7af8d2ea29f18d4891514d866e41b43bd514b8bba135c206514986463c5a8a3c2f3066d451625f84e0900b198431288049d6f0bf40a44eb19d6e1042755ceb107360e547555121894a12a45044c01865630020f8c2fd2241033e06781f09f4b099c7d242d985d201442d382d90431450e0148060a07b0be481e51178992445a316c4a90c59450674881c11d8944fe77e8774a27b0c74541513385ee44ca74ec1c5036e3a727cdc1411f353c6e2608f1b09c143fe22790d4a13f134484f50f7a1ee1382547c31706260c445474fefa1fe3fbc3ba508189b2032484d4ea39b420e5c6dc4e0781b242ca6facea31bea) (ReplayFast.packedGroup 6 0xf664f789f31bbe0f646ec49f387ba0f8c76d49ef9e0237a41ed8ee493db031c0ad492185ee31a2481c64921b524063b9887691fb3c9c89647df862e130425487de91d712ac1b9c40104ff3ebc463401180220dcc13f48d586563e02463c2f71e59227e260878e91031304278485b8642459242bc301198d215619182e690a707fc0fc8ebe8a570bac295483987220e746ce482b895e108c07c88048c03070c0db81c51b1d1446013821287a3108c07b83d10edd13ae18e847886970fdc0f84349a0a2440a176c3151a5d0046008827e8033093430040118a220044267834b0692103c00c80d909d6000c176480d815e3e32295c0270429145e1918f1a8a23145c288852b099a1794406815a8a57144428b85e506960d2429547d5860207f40a544f9860213e2284cf071dda3a6c3ea8e4c8023004413fc27f0a1120361a4834b09b2035420747ed883611e213fc27f20491fae17c880e8fbf0be47d847db85e631a23e6c2f318d21dd43e0c72d03e1137e25584de8f430bdc8b3479385fa459a3abc3951b3d1d4666380f70ff9081e08882068e3342bc3e247179eda331a26fc4df0e2b3db40f844359e4a3c6421a457f810204f228dc13d0e4a1ddc19b450991d60bdc28487750e5a15fa284c5170a22142428d82e118d20cdc43b833b113e231c187883904ae095442d8881018e06947ec457f91d60bdc2bf470d849a32fa37dc1e504961f32356cf3110ed1a9e17c8c688cff0fdc36a434d86423c6a1a3c1d30f0d004626685170a220d241a58011081e0dcc06586e50bc9004600885110a120d241a3858d0b1e072604683b680230d241a383b5002223541a4834b099a103c17b80b5099a00441a4834d02b220ac18a81c90e563c9c896814f21a6240a0e4c011039119160e281b71d41186675c8e6103fe3742296c52d22d900461a38619002219140ef867e8c330d241a38ed50022191477683970c31004632283890032004404746a5871a3aba351c1f91bd119fe33f8edb071a3bfa33fc39107163b8a32eceaf071e3ad2329c4d3094119161a483470c8a36846d4838b1b5d19161a483470c8a0e4c1cc8ed48c8b0d241a38edb0c830e3c7764373899a0dca30cc1df1ded17fe1cd8ca08bcf169c2c0cc8d0f7d15fe663892087570eac65745518f821b52292c16302ca1bea286c7c50e5a1232217c24f1f25107e25b87710f7d0fde39687c509c90fd6836880884ff0d241a584d904fd0f0e39787a708650eae7ad87be85db1adc2678f4284ff032420741c9998e24020d0c09b0329064e06e818d9bbe01840fc8eba8307140c28685cc82eb01a483440e39d56364205ec3030b6612a4360409383f200bc1ee81751f7a3e62032c59d1ed6172201ac24d0bfd009e0bc80271a5900ae1828f4d0f7d009e013802b01b60eca015c02b074e15fa013c02b0a8e024c01a81930306038c30c802b22de152c0328d151892157c2b280271982347c05e8ca281c700d40c6802b22de15a40714183805600d48b78bd5078615a40718be0806b0db435d802b068e1ae42a386a7006905e627783f6806b00ac8b78035179a060c2f88be10abe2fa201ac03500ca024c0bc85f90be209fc6b48cb5034227342a881c884ff00ac8b780650126157c6ac8cad139a15446064179806a00ac8b7854b01263bac0328cd1139a09fc5fe83cf004a0bb466681791fb90bb664d86b50d6e107c35486ea83932ff48298c14834333540de8cb482f301e417582ed05c607248794035812600ac2ac87e3093a122c2d380af07f900ae0158179078600d429283ab02f310bc01583c31ab200d42fc8cd0817b089405e402b82f201e401a83f5005601940498ce30b0234541dc81a11a3227346018cc107b607244f641a18056338c2c08d15006a05e403c83b907ea0194049849d09260f644f681c1194606842f38d1e8b0305e40158ce300f200d41fa806501261aec35c81670a7610bc68c83d90bd2347c2af851f11fa1ab47e64179805605e41e18cc1006a0fd42fb827f1a3105e60bc8035005634540c6c5f9198105e61fa8179031a09fc5f2418d831a352c217c3f504fd0636035803d012606320bcc06502f20eac67880db186e0374666871718190eae2f9803483b701ac0c6c3ab011d05e601a85f317c102f60de8055218e457a01ac6bb0d6a0fd405e802b1a160f0c0bc402b805600d421785811a62190469e864500ca024c4e68541198a07240df8bd9194e00f48278193031a35040ed8c4c8c8b10bc69a858102f305e46984641998a07247d58bd88b030db4877836d0d76157c24e84930d6e1602217c36d0d76127424986b70c8210bc2af85818bca14ae065840e885f0fd413f842f1ab214962fb8ccc885f0fd413f8641006a0db40328093076608742178e7d0f023f146e185f3196110be0158093043a10bc2928c9b0392035c5e44525805607040df80d7179910be5fe81bf17f1076e1358ae2806b0fd435d86b503b633c429d80350c8210bc2d381db19e214ec04986bb05d61ae416d81670abe147c00881910432024c10e8c9f005632f40de80d717a110be1b683b3893a44ba01ac5c919e900ae01583f50d761ad401a8fc319e9068610e840e806b00ac67385f7197900ae1fa834100ca024c35d86b90d6a1adc0b38525006a00ac29581a10a760ecc1ec89ed13fe215c42a8a011f8e)) (q (ReplayFast.packedGroup 6 0x5a40b6816702b209ec473830d05620c9c45481f101ea1cbc3928703027204f40838079055e1a240f0427b827e06cc13d86c9190109ee0d9815904f604fc35a816b02da218419386c905dd09ee09f8683050e0aec13d8c8112421dd43bd872d0f3e332c48e840112551f365e88772836706cc3e6881102b23e7443f889d04920cec3ba872d199624723e6cbcb0f9a0c240b6816721520a123e6c2d1057620443e681b31f3a222c255889b189b03241b8489ba28a226a445c7c50f9e1cb43848337062607c44454bc1864e05a40b681251781226e458887b113609247fe4bcb85a2241a49bcbe9124d241e26e86f090cf0c541888822836706cc408881f10ce1dd4468c2550675219e396851b999620ca0d9c81102b606cc007801f02da059c07f828505e20c2428d4865821e459a28dc8770eea1cb44008ccb10f20c5427a8ccb120e2f2c49341b398fa20443e683150a3601e443b87750e5a1dcc7938315028a026c0a484750366054a408c2d1001e007c47688691022209481288e70602219415888a901fa03d446e8c4d1d2612c43a886230e5e0b2471982e70f4e23846728e2d08ce0e64468486586022094116c8bb021e459c46e4227845a089c747481191da05a40b6816702b2239c18682b1064e22a40f880f50e5e1c94381813d027201e408381e1055e15cc321868a861b12ac476813f11760aec88d88f719020c244788c8f11b90b4615b82b518c20c3443488a91176239c17d8259102220940f887071f3a22340f2831905a21ac435788f70dc223c2408c8bb11ce130c7db8f270f86130c5ea88dc861b0c3415b8c6102b51f3617982f510c90c3615b8c61056a0c3443388650f9a21fa186c30d0dc20adc63082b51021231626086d890230bd44088f9d1166231449b8c63113a451c12c86b103ca3f2a408c2f51f3a2a3c40883370ee61dd439681f1114e22e4144888a861b0adc09f8c61061a320437642898d6207942eb82889923043c09c4c818d6e0cbc7aa4c7d81ee31f2430c8cd11d6231241dcd01118d2046408886104aa2232408c24b049e21a23e0c7c1102102fe41d861f104101960b4816700ca333464081bb193501960b48167017e01946484cc98a16147431f4cc1996a24e445b8623124d32d665a88ad0c3a22d265ec0c7047932de0b481671d123a9c0db8ecc996b187c31289228ffb03d43fe874e996312dc74387be995b171c18590e0994f30bc7894ca38eea328639688011795327e18a83171085199e0b4816d064e049433382ae98eb31043304c6198c203dc63a4c7d81ea22b2630c15918c231d637388ad11ba056463a883f17f21b944214c75862a312425b892698c31b9c37284b118c222a45ff88b898c30bf47928f790e5a23c441f877510ed317e62f8c611c460e6470d4c61871e0e4c70e4c5f9af235dc1c58d7a98b710842194c579c7639ca626cf2511b9312617e8f729883202c3849146986f1b940ad46418ce61c42284cedb0a1219046d74c3189a230ae1bb85d28f0b1e140a84481896a03dc4fa83510e621cbc3ce87a707ce12042194c278e7230763968cca983331ac20881070baa329260ac2491f913046214811d08bd19a63378669076530362f18d3f0e21302618b87339e2e1ccc4634401895610025f2c2f91f9d0b9e8898be505cd301e1bb848e8b2707ac2c94c0383d63dec2c9c23d1ea6164c1094bff85ee44fc4634bfd86a20f925fcc31717e30bcc25b8f7297db34940a84be985ee333c6634435896203ec21a435782220d5a5f2c7a70e7521ce2ee85d90765083601481b900aa21cc82042098412083417746118ac218441d946998ac21a642c64be19cee405a3c8c1bd0f21068e2ac81a307f52f762af8f3c97b316742b483b297ab12942704bd1899228025e6c72b0ffe2f2a5e4c4b722662f240154bcb83a21efc5e4c09b15c7169c34d4a0186463c9c79188630db202d42ea869c8cfb108c25f84408c131824347867c93fb135c1e585d90825150e2a186ce802300445e548058022433a3eec01118811f2e0088bfe8f0300446ad469780223ea2335c0111abd18a60088cb68b37004468d40d38022034a066c0110199147e008866a895f004488f449d8022447224cc0112121122e0088ff68767004428f4021802200821b4c59b0c510bae21182e3895e2012110c03f06c9076e404870703e106c628190a482f305e42d985b1144505e657985b5144d02fe01381c5037e31f205ccbdd073a34b2031c06302f23322032c1c5036e32b2031c9fd00c6019405c8d310bee356205cc0650bf217d469a406580ca1aec35a853f0b95019601382eb05b6084c1b4852a80c727f45718a01004e17e403081c50442339c01380610d761ad435b81db17b20e6c03281f50b9e40346c183cf043e34f434b87811ee21f443ee80bf00c501961cd802700c200dc35d86b50d6e02e43e583cf0e823da403285c90fa21f7410f853d017e34f4031c0631a5a1aac0d841db83b6009c175849d05b6122c35a83f91811076e175849305c6126401c8bc901ae0ecc11e855503a6413c2be81db08bd2f2635a86b7201a1ad435b80af00c928064fe8a010bea2f220d8cd410362329a5e4c9fd15c705e46a34a019a6a17e46ac49fd8d521ad435b86e893eb03dc0a3417182e2080a4f9c0110152430a2c9c0110a82164a4f7c00d2039) (ReplayFast.packedGroup 6 0x6a435a830b105a12640a08f38905b0c2c35a832503d60b647ca8c0290470ddc05a810718d5208617b8fb08413214c6e94027804e082240fc2f31849206e25889f4902b13044814811827e31da2ffc3970bfd0b7616e8f508f23009c83d405580aa1e42308c16d0c2114ae26a8c1082eb074c0ba42db85b614aa3f6c5bf1179080617d8200852b0c9414a459b89a2166a3c1c2f31f411a5e194869685a300bc3c14275804e09d2132c2650c25084644784e080f720440b5816700f64384790830b04a2034440d88f080f70b44408816b02ce169c10887ed05a60c3c109809b00f632b4127877d11251fb62d3805102d605b403d81db8d6a3f9a03dc07b060e094412780bf114222740ed87be8d5b169c01542118b4e0b444088815013608440ca88f08423084444685a700a205a40b5816d02ce1ad465682ef11b20c3c12680d901ba213c0f084b5103e20940ac827b11ce1ab43f688f6903f144c285814d02b61b9c2c686e711da05340b5816d0d6a0bbc28c85130dc623dc2f2833104da40e480788e109de405a40ac5a7102205ac0b3821306160c1c4788cb111510b46168881102ce3e7441088f1102a207c39a88d9101602bc7d687be904320940b5816d0d6a0c2c87085a700a20bbc192832d117623dc0ad83670dce23b240fc305102a1cd4405880e90373de446e4815896e05ac0b381d10e9e026c7a288a885a320440b3816905ee095c40a83150d1221dc3ba877b185e1e7c40d82d10956130c270481b82d605b40b386b5061632b487082130b4e026c028877d05de0cb448a48159f3a05ac0b68167103a205435a830b195a4384109882d0b4e026c25a8051227244ca40ac2f702ce05ac7ce883f194e208c1acc32506b1204643481b304ae211a344c68910ed1f4e17b8c2480f71464285816b02ce084c03d90e08eff00bc6198fc08efb12d489947338a26142c5e74657849e195a364c4670fa51afe1bb8be08d5b22342eb88f68d031cb4333c2f7096a052232bc4c90efa1e3a24dc81522050b4605f893484a30344454415d8f3e0ec2068c0bf05ee094466080d1116622dc45684ab18ca202440591530f3e1c2445c914517aa31a445884c3114e2f0441040d184a202fc0ae80d11269057666082f7095605741688e9305923dca168c4ab05ee249c7a782d109362024419831706221e7c49588bf228a2f0448c425185ee09442558657124e22dc792872d0f8a0ec449886811ee5195e32b88ad18fa3c7c8b1872d11621dd43e286a717aa229c26186671041195e7bc84ab18fa3c7c624872d062a0c443e28833117e0ec4333891884a302fc49a88b301a33de448e40bf817e03443728c61056e0acc32b40d1817e034405f850b001e007c28e816d02ce03fc31d8251050902fe05f89370d030c5418b8311107e24f45e088ca8caf12dc0b581670cae233442f867104ae0c444448be522660c1c2d38c168caf0c5c32b88c717d20c1c3ba88010f7a21e2128c3070ce2220c647887882bb24e445a8f791245046642583131ebd02fe128811902b2057425b82f70d02202c35f80bf062a30947b988b08d030bdc384873510ee32bc07a882082bb05ac0b3868103a2026c7a2815c8d031cd440587bf0b4e05ac0b38f2102bb057418a881f0ce3095484187bc82bb12dc17b83370eea20040ae8c251ebe207a068ccb518fa034208cc6e5023109461288c61126222dc6608927084610d2128c93102320944183827b107e19c434088fd0e551a0648884b505ee05ac0b3814b0136084a338c251060e05ac0b380af04250946442825506761dd43968ccb124d05763de887a8233046463085130a3a05741598680836f0564095415d8232318415b801f002e0acc097816902ce05741838251119624c449e885d0cb2045471e8e43036e3922128cc6102b2094232bc3170cad094664f8657126623344218115098e41e407b892a82bb046463082b705660bdc0ae8159193e19c4444885f04a2210a338c3370ee63c8c2388c25104509461288bc68caf0bdc0b68167096e126c3388bfe82bb046463082b305ee230c4998e5b02b220da08cc2f702ba046435683170d92206c49c892f098a2fa45fc88c70056126c3b985291e461b6486d85990cae194452346c98d5a0c5c364873312611b2635683170a3a144c33b82f702d205b40b384b71812126c5ff86150c3e03b4458828505a6056481746ad927a24ec17b86ad0eea21dc36446ad900239ec49541198d5a24cc46689210ee63c9c08c86c982b2210a356c2f702da059c18b88c70ee61dd4791872d10021ab478b89310056126c65781d11e9e169c30a80ed013622c4142869b060e242c051887a8d5b24bc23888c88d131dcc7938f2308011a1e17c887685a312a417c86ad0efd08b663a82c91d1506ce0d9822d05a223b466482b11192248c28dc31117d1126e6748336845b06cc285851d0d0608b431d430d8c9e1a1a13dc13f190108b634181b30a16147411682b10c7d08b6186822d04f6219c17b8be91066309448c430d84f606cc341815b099608b435a851302d2005c00f851d0d921b8c2778c9f061a0ac4094867908be126c7aa833105ee0cdc3b987751e4e3c8c39686890802146a344cccb125510064318da722050c360d98683199108b613d81b310d20c0441286830a16147431f82b1045909ee34181b30c2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107a416c891120a42fc4374825867e0d0c414882f08321a2221bc159086d19163d68928886f10dc322873f8f5a20d2259c2f909661cfa40ed0831e9d20163d68924886b188c21a47ad867e0d143c0c4b101ee0f0c6654771983a1dd239fc5b10ee2203a322c43702b2209a241c4b70e7d10de3c0843709061b8c47c44838f021b8c21f84378f021b9c24188ef0d6219143d6843711c5120e3c086e7090619143d687b3121e302448647b397a21dcc46344838c8a1eb424184c90d620d141a188e3118e12d4887448389920c8c3588111096a120a39fc33f068a03dc1e1848c89070d141a184830e7e05423d6c4c9064619a633480b502a62f9c39e8643102e32cc1bb90a3192d1e063c088f3062a2fa449447818f021eb426488f9087f0c545f4892c886f0d0421f84368f630be43c2c3150f091eb63578345068612dc182876f0e561dcc663887711bd1e0601587808e671dbc480402b862a2fa45e4873300551e0637288ef191e237a21bc3450686131c3af87ad086d1d1e33190168d870be47e986c30c3a1cce2d889088d87203c487466b899219aa34bc5b10f7d1a262d8841e8cd71abc1a2834309061db481e8709102e33dc2f586d88cd30ddc60c443f887e1ec48a44645867e0d1432287a50cd210e625884388cd3119c32287a50cd2131c21b87b30e7e44b446f4669923618f6258863c8c8b119c3d6864508ea10dc258891a8c8b119c33484c70c8919a63d684370c8b246c31e87a90e6a332c471463d867e0d1421cc0f7086510de1a2834102221102145c43708ee10e2106c28b041918b63228e5c817f02fc0ab46298ac61042312c257067517ce0d286888bd32e9c5d445d1976a2efc7bc8b0c8b970a7414f8490887f11dc23a8649087d16e617980f5199e05122cdc3050c59147e2dd802085c71984171880908fa1e7c5ea451d80e2200a28cc4bb0d9d08266f082088a2741cc0a5450b87ee1232257c159134512762d8888a8933133484543b381ea03dc572419d8446016c0ce41778e8e05da0e7c1cf10cd003e007882c8573003c4304295801e20ca13dc00f17b1094600788728367003c3344191801e27ca0b6c00f185105ae007880482d3003c59d4167801e1e0208cc00f0d2d03f6007866a81a7003c31440d1801e166a066c00f01a502fe00780cc80f7003c28f4065801e12ba02fc00f0939009e00784988043003c1d9401f801e008200ec0270321005e02f9076801f03440da873301a201940da80fd02320afc00e816b017e01ec00b816702d232fc0d985190a26036c06e80031fe60a542f2800f04f60942007c11901a206d415f816b003a005c0018ff30dd2003c00f816d02ce1b144e4427b80f617a42f98ece817f03440da8119057e01ec28c850b060e0c2405f85cb10d223c42d98250823300741598c6081fb005c068800f02ce01ec0b48cbf00ca007400f80dd0006056c1938f5504f60acc07e8c7d023109ee06881b5113a1bc200ec0d1036a003c0b382bd0d3e0ae400f816d003a0b4c4e4425181a205a40b38cb71cd206ec74a401d80f603440da82bd04f603440da82bd0d5200740328695057204fc52b8f5506120564376407b84a201ea00ec0d1036a0af4354816902ce007403d8cbf0a3a3e7413dc5b904f5007606881b5057a1aa40b4816704a232fc00e851d1f3a16e6450815a8a3b005c06881b5001e023c15e86950d561464289801f0bca1b940ad80db03021afc097401d81a206d40b382bd0d5205a41288cbf03ea1464289827b1f3a179437084db0192007406e888e84f722ec06881b5057a1aa40b48017003e059c0948825021e38dc71f81bb1c8d094612980d0836703440b481671d7a01840dd8e8e823303440b481671c1a384c0dd8e16803b1464285800f003a1744059888d10d216e46eb40d184f6056c06886f1027e09ec08c81b302d605b477781da81a3059c08c800f003e05ac0d9851d1e8e03f4109830b04a2207434f8c7d01a23864478862511b9147608c816902ce037435481e084f704640d9827b0616438427786c502ce2074007801f02da03fc1428c7d1c2909ee285851d0d86318431e881d017e23c4454827b001e007c07e80f51c311b0e0b6811903660c1c0b390a9050a18540b58f211e8e026c2d380bf0d8623c240ec119036607d403d461f8cc6295a13dc8ed0c3e22a208cc84f103a09ec42e80bf10b244847ce884b062622b408c884684f7213c40e8f9d05ee05644258859062612ac624884d061209ec8a8885e903b213c40e816905ee22c442f88b300f60924344884a91672074458885f09920bdc18a816906721dcc7938f2308021b642eb884a9163207445882f711661b8c42c84ab202922d625590bc9167095403d48b1909e02fc0ad48ad85f2059c0fa807b114f0ce461787748b7323c42dc88d891431b9c05f489d86120afa3bfc0910efd226e18a8be8912716c4015488f8a16174c447846307f5223e28c850b0b9612f42318f8a911b21a405188d8911712cc5f24889860e3fca442c1071a2d220e19581da90ff12f4367487b8c9240ac78b42a7830a1f72151c2a705460bba004c05901220022131c263221521e6006800b025d219e01e90b086070c0c12a90830d8121860a0849905b1214e26088189087276c5088a0d107f45840f848378b620652419c781089120b619281eb047a) (ReplayFast.packedGroup 6 0xd02434c1eb1105219e1a58ae090c300fc73c485f8806111a174c2e91f7502c62df80b108160fec3f68361004121760a08d368f530f1420683ff04a118ce18586330f5121661de83b70a720daa428c1ef043120a61bb8c97188e20a41de484f81da334c0c0484d824e047c00f484b843a0aba134c2690a1e1e1a423ccbb02710abe12e82ae8b7f17142df802083170fe40c583fc908b0df42c183b48eaf3b742ff87571da52106190913c85c7048c032848b013102fe19580be81f303e4171421b83de086a309c4270c25105e20b848e907b109c80b483583d6084a419c1990519040e00a800b020520be5fd8cca905b3d2c87246238c461a32413c2b10cf5209625a80068a270bdc289480781d23442307c60f01d210b2402c5c30b7a00823f9cb6721a22c523ecc5071be1120e18984828f9b1ef440387d88dfb1b1c37e47bb8b6216cc52847b994ce215c5d647ad97d22eb238cc31706222cda0bfc32b027e07ac1838be302fe0082379c317062a26ea052c0a51e5d0026379874080030004004450180021402379c0010de51bf600087ba8df300043dc46f580021bd2363c0010df91a1600086f88cc70c5418989668c8b15dc345463d8d36410c7c6459b991e2e3a27fc0f501ee2bda27ec3c51ff212841a78c5a89f70c6c08784f781ee41e2279cf0118463b6a241c311151110fe1168bae886f2fcc15887e0825f30b4644812e88630c4c624441f8f7a3cc469743af862e093c6f143a98eea10ba1d1c24f06263eca1cfc3050b3643f42f590f0868b1dcc19b4343870e029600a842c800b1c642934001800a000440288ee800b001405280010de10cfe04d9132814b02941a1833f0f9a12ac48d84bf086d0b861888c48814b0d0c1cf8827014a136c3e682e10836032447f8c2b12110b863e6833f06860b8427287cf0e12248446043438f5a0cfa1a0c43f14ad0cfe20f8827014a136c35b813f0f9a0cfc25f88e3073e234c1bb88df0fe622ac184834111b612f41e287a310fe12848a585d90b82109c01043418f9a106c27287c50f4a18f219fc7cd09560d141a1903f08621f342558345068640fc27087c30f560e7c46980a5067e0d041d18d0f19c20ebc6898d090d0a17b469386dd1a390e8e1cf88d3014a000419f83a319d60eb46958d450bda1a146a786dd1aa90e8e3e6833f068a0d041d183a919de1a148358d03089a238a218c41f067e0d046a88d2319fa0e8c1cf88d2883f1f34255841f086e18543e684ab068a0cfc20f84e10f8a1e9421888de883f185405287cd09560cfc1a284bf083e238c1cf88d311be1fcc21888ab0f4a034c3e287a309ca106c46d441f8f5a1f3425f8483083e246a241c2f70f9a12ac63483110ef644cc3cf809b09ca1b1c36287cd2166106c484441f91820b866268826814b20940524001904a0004052c0a511f1000641387cd000213cc3318a570dc20b8424188df085e107c44c8e591211120e000882709e6198c52b86e109060b82279c0010f9a12ac41687c50e5a1e943a7863d115e237c49082b311810b8647982f70bc60b8445140018eea1cb43708645060a000466388de80031f3425586e10c8a1dd439681d110021e2c34184ff09fa000427b84f309f61eb43a7841f0f7a0da2322c64511e520b63e683b112361eb4471443f881606021cfc7cd067e0d042bb841d087e0e7a414c53904a1209e002815a904b1f3426084ab068a0d0c358903e8f9b00143e688e88fe70d1421a47cd800a1eb448f47b7884e303a3dac2591d251ea62e186ce8f470ddc1e28c948f33135403281568f2f31047e9479589221fa2181c5b306051dbe20484648d8702d4618441f8836107a21fc4e50f2e1f1a21cc7c709c910de1a2834309c210dc3e182c70edd10de1a2834304220b3481f43e780d6449c23143e5820e0e86064818085170664082402b81f200aa002c005051623e446f8005067e0d1407b84b108661ea439a848d0dc623ca145c005086e234c14588db0832001414588db0d6210dc469833f068a0d041a18159104e12d4264875f0f6a1dbc3ca879d0e560f941f386d50e9e169c04d886b11563164428808107410a2e002833f068a056441384c91402237c3d184388057188c1454005887e001401586c28ee32f445e6476d8f9a0bb2015c02b05ee0c543d683370ee62f4449686e312511cfe18a8bc88e671cac66546c38f5a2422344c4b5189112ce3db8432887f056439f441f867e0d0c2594005883e05341e78004883f10dc361841f086e0cfc1a0868902b2210442288290dce20f42bb843f118d107e20f84370d8710640ac8828883f1a24371841e8d130cfc1a186888cd709545fd86d4883f0564420400785ee41cc3a74005883e001c002443f8ef21e641cf4007800e191426486e3014b1eb44964007800e1b8c494877105ee0c541768339110e093c85f88a2800f001c358843e800f12d417b834506861cca002c315083e001c0028001068a0d0c48982f70cd61b0c37189170d621db43b7875f102e1dec39587390f1e0bb40a581530fe60292361c4c90dc6245a335c4b11211107e21b8825096e0c5421b841f0b621b0c33589168d8720b418a824f085e3d243ba88010dca1b0a416c3151ebe10dc20f85b1105d107e18a8f5f068a0d0c81e8be50992093c416841f122e20be44a90bf10e9107e19f83430832)) (q (ReplayFast.packedGroup 6 0xc448a649198d0a3ed248bc3251fd924562f1891291cf1b544738a429227032c622467f883619fa1fbc41b07ed13c626184f09223032c007490f8836139241bc09b106d243642e801e9217043c5f649098daa028c67d48fd8e9e288a469cbd511973db442b434d89560d3224ac74f14ed089e3ce83e8844b0ddc24a42238446089c6fb82251be522162d885b512b51a3e1a5897c8bd31b5451945b7a012425224acf231e4e134488b8e6d092a125c442445180be303a111cec11d3e088c7004113a04a1a3c22885b7022603241b889011196234c08985b708a21a3c06483711202232c2558567188a11a42ea8f1b0bd1232e26e88fd06ee39dc3a386f084d3002c134401d8a8200722dbc3cf0b6d230682288ca835b23040d64341889e0d0244ac2fd11291d1e234874691070c5444143e7874e0f9a482c1eb047d00d6190803491a7234c260841d15420bdc1d748d391a62acc12785851fdd22d605a90390a9d1a3e08984510b6e1a3c482841d1542266412788b4920b044c2db868f08a203241b888fd12030c4c1888a8491fb107447bcbe916e91a3e347902491eb0c4c18a89628d1f16dc22880c9188a175434788d309563c6c44ecbe9172d1a3e25580c90302041c2db845105ee459c554824f0626001c7f78aed01da1a3a1b9c4a706e51afe0648567988a22742b386be91bb0c4c18b831512d91e665f48b848d1f03240c084d106ee103c1e68065011631142ee89fd0e021e64347816b11ee0ee246dc5d51e35234e18983171565223e25588e088a3044c22885b7083a2cfa2d6d09316a6130427087c50e5a12345a5445189ba056c22884690b59114622885b716a62d44446cc8f169516de20d811288a31144089841b15262d54260889f102e1e7c5ea8b4a8b5b03244694451a04a044c19786e1083a106c5a88b3f0192234c1bb8e6306e2041c2288b1316961ed48b38ad50602223451b409f83a21efc050809f0b5a16dc37e487386a200aa420c6d51485105e070800087eb21cc6174113a04a105c420811307e921ce0bd82bc87eb0324447837105f221cc1888a8507ea203a447c371151a0c445f48aba90e70be48a648418872105a225ca430aa22d5220bc4170226223a20bc113089603240c08107082d112e5a9850b1695105e20b84e50f8a200434b441789ca1f1c39288dc8227112c08980c906e22a3c20b427f898209fc271444b8896044c0648181020e0dc417b914d22ce21ca225c11308730c4c20bc2f72299044e21c844b15262a7c25384c109c61f1439688fd1526129c54f84c109c61f1c39287c50e5a1f0c79180c906e21d3c541884114ea370454d8a9501ee04e408381130216105a23cc0f701ea2b5a225c479087212ac46d84f9089511e621c847909560d2c42d8ae088f310e40648371120a4364480831909ca1f14396890908f2044c08584170897216c5aa4417a1b218bc06484dd0896053447a8b5f01ee206c04f80a10d0a1c7405d8def082e322c5a483511bf511e627287cf0e5211e2484c4e50f9e1ca4083847990b623fa225c4790baa112c31980d0920b10e4481c4dd0ddd240642d8b1c91ff417c5af48fd8daa2852479c6d50e9e288221cc43909ca1f14479872d11f328dc42b8b4a91ef14fc2e648f388721f143e3872d0e4a03240c088ef820e23bc09c48f18302041c802813a91df1b5407b8a3888731b840648371057603240c081070f323ccc39284388f331e6419780c905c60614476c30b0426085c17286c5050923a63e2872d05ee21be3a7886e91cf332c53148e399961d3c53c48e185ee084246fc92119962a1a46ed05f16b91e6619780ab014e03643cc48db90b6290a46cc2f51829234e1bb88ac919b18bc31b80208d1f176414c816a88cb1344768441786ee11a42688465183e060420b84870d1e1bb460d91229197402413d48bf846e22fc24748c98ac6116a461c5d51889230635090ab053a11820ddc1bb00c10d362eb834c917f08dc865489d86ee40cc44e485180422014428489d86ee134462287011cee2272106c55b04190a5e3368675052d19e633c8460917b16742af85e483773a740dd48bb8a7a0a1244cc7e303c106ee74781bb1d7907be0f78c2084d300340be8268852f0a5c44c46538d6e194a171ce63023a1e641e682e2917314d479a448b85ca03ac245426184c2201230dc4d30c3522de1de83b70a723f322cbc5070b2d19e621386789167134430d8673193902660f68098907b134430d8673107a0942132c42704c91c061bb870091630edc1de80450b120daa131c11f04c522b62688411081e428c1e588ac84cb19b413248afa08e1042456c5671fe922ae23084271ff518b63168e651d2206ec76248a98b3a034216dc6b90b7e0b6a451c3810abe3252450c50320511f5e3eb82168fd3167c3f446918d220ef244ed1250bc91a4e82285e50b7e2142232c4650d26117244ccc39004103ee53f80fb1571225612c8f5891232d7c6478b70911f12ac27287c50e5a223c42d8a95091a2a72447cb5f091a2dca286c50d17a92236208870113fa1774069816b0f6e2012445c3071e7d221e2b6856107791fb61bb83c88dbb1b743f64883862e0c444c3487588fa2f52439c311150d161607b8b968a93061c31b85850a911fb63f681b290df331c57f486b96be3c94570444d96823c945694341889a) (ReplayFast.packedGroup 6 0xe8e25386f887430bdc1d14373860e2122130c313228d006600c811304c2129c25f84e10f8a1cb436a84a7097e13843e287a50e5a1f0c0c78a3884c3129c51d82610da90b3636a895484ff1044321836d08890986398872d01461e743e2841b0a4e16d41f4412f863220ca00cc019059a0014089902504c20e84197813f0d6e09fc0f580c7025d09fe37082b70fc2129c13f84bf09c21f143e388010e4a0f941eb837302750f5e34b89e886e701e435586a91b264502130c005204a0cbc09f86b702260984187c1eb018e04bc0c042618226001481284db065e0c1c2538907061e12fc27087c70e4a0af40bd83e5027604e403c80ed086e32641b981ef00be098473f4373865e136c64c8a570c1236145ef861105090c3e20d84e50f8e1c940648181020e04e407b8b5684c30984142427f861e2d9200cc0050d6e1374166825d003220440ad4019859a00140898373094e12fc27087c50f4a1cb43e1800506520f5c370827f09b60ac40c78a9516b6278420d801884ff129c25f84e10f8a1e9439687c3031e263413f8a9487af129c25f84e10f8a20043e1825d060e0f5c21f87a50e5a063c5ae848b90021cb463343d7894e1a5c1eb443f82f61adc183884903da0ca412e813f1872061c0c2807b02ce295c425818087af2a7413f899486e72a5c20d830f16ca1b845b184e5204a136c19482b10032278a187c41b0a162d5a17fc0d903010b3608982cd094e12fc27087c30f8a1e9439682ff15ae063e2118cc7103603dc0c742ff894e12fc24f42cd921e129c3e2872d0e9e2b6200cc7c70e061f2438285790032312c345414b887e2ef2027c4f514d100161b980050226013c0a584a7097e13843e2872d11cd052e33f8a68809f129c027814b097e13843e2872d05ee331c47083111669052e38c8684809f129c17f8493097e13843e187c51e4e1cb489686f9009e1ad412e82f70296331c04d82cd10222af2166c96d05b23222027c4a7097e13843e18f27225a1be43e2872d04ba0bdc0a5809b009e1a3c04f82b113ad013e17b84a7097e13843e2872d0296026c3e18f27225a1be412e83070e3a027c159804e813f0c1c0f585111021013e18384a7097e13843e287c31e4e44b437c87cf0e121c7417b872d0296026c16c8337059a0c3c78f80ef01da1f1c3818801159622945648c650d8230bc30b83d7030a09d481f81ed0842059c245804f013e19342ba868a8e3b26fc784896c8df30c4c470468f85622522249c25d07e226ec193868f158207ac40880c711aa08fc11e849302ae15ac801468f86261a165f48bae85ff1be417f841b0df2129c25f84e10f8a1cb434287c31e4e44b43e7870909ba1a3c06389050c4a210a342c1f115010bfe2538b070d0a2b043a786f3018e1cd4007880b05fe2ef237cc4a706261a1425f88e909c11a166248b0684b7096c37c464992422a221acc1eb06b10dce1b98004831f10cc163818e89d7196486043d587aa10ca0b8c25302e1137e342871c800b044c002911916ce0ec420d87c709be1c9457084eb163a045447f44eb8566240a002c4a702261374260815b027e001427087c30f8a3c8c396880108e213ac515874f0836216c34b8acd15062c6c19580c703d6398c35a812e89d70c9c25384c109c21f14400872d0f861eac79186d50e9e13ac0638697112223cc7318107056642dc3248f41147122467bd800f0baa2b7c36982b316dd13ae25384c109c21f14396874f064e1f0c3d5841b10b629d40648e63020e0acc54d86491e822a52002c4c1094e106c293885b000a1f1454b8a3b10020cac06386971ef62d942ea800f09d62c52097cd53025d17a686886491631081e19182068b5b22445b9427f863e081a134c41d09c9090e18b83151359089e84985ac8227044c81280c706e209fc134822711a6090c37085e88487031c1b8824311de0c448888b2c91df12ac8888ba91ebe2962121c32b018e33cc091811d020e0dc40f58027047a090c0cb8f47222223ba469c8eb04fd0fc617b84ab09860c54108427f84d2044c11383f10dc22d54469898b0656031c1b88cf3023a048c13f86d891a71b8425580cb0db2003c2d6d15916250fc611384dd022616b41f88b54913b1d3c56a46d996aa28dc5a584c111a517a65968311113909fe589831d098207ac7bd8027048617547a386d90f822b52134c113044e409419580c719e6041c483827f04d2089c5aa82f722ce2e5a13fc0c706e209fc2f448ef96aa2cb43c18af490cf200405e45e98956130427087cf0e1217a488d88c7162517a63e787090f8a1cb446390b689c70ac44e3427f8656031c6798123023a0dc40f5802705c60c2c7be8d56844f089c812811304d3031c60642278836044c812822704d2031c1b8827e83b733cc08e8123004e0dc409f81da844f106c08990250bd2129c2718a43108216d400280a3044e1cc2271c113204a17a425384c109c61f1439687c70e4a0cac06388ef19e517a619580c719e6048c08e837103d63dec01382430baa3d1c20d8371094e17a443342698656031c1b88cf3024607ac48e824283b70c2c0ed821304d20b8a48eccf3023a048c01380df01120b8a48dca330a36298a38ac08d01bd17a626084eb09c61c54566427f894e09fc17a85e905ea129c260915484ff09fc51982f7123517a68a684e506221f1439685e89237))) (q (q (ReplayFast.packedGroup 6 0x128421380fc83ef318c12a8d2f0eea1cb46658b3103ee2be21f3cc6306672fa45c8427382b605141e382550872396417b8b2906220cca0a2c3c702b60bdc21c83e704e612f40a284b3894e127e06484d909c509ce12a8b29155a2e941448773093d05165f7825504e61dd439684b3097a051404d80c909cd05160a2913b01ea11d458683af14f9139e26c90b309c7426c46085d287cb12f419783e487cf0f9c25e83c702b61ad427184e581921252271c32f04e10f9e21c8aad09c623621e3c15b0872139425e83c70243031c1b884d908920f1420981210236174c0c88f2f019e3e2c1ae8294878f056c21c84e5097a0f1c193c3270192136473183c50826048408d85d30322230485943c782b6136c21c84e5027e139c1848ff3012b1ad425e813f078e12840648c4d082639dc04a8f8b07ce037a273c25506761dd43968ccb0eee1c9419380c91cc6041c7df8af889cb09544178b9083ef03d412c81f689672bc459480f52032096425943338666138e3ba872d19962e42259c1f70ee9129e8a786ee893f0cd47e48317158d08061e2820088f7128422985d288ef0cac25e83e58d6a09c626c827084e7318c6974271827e0f140648e630942201c73b420190ba134483085d311820e0c23b41ff8612134c25e86b5078a125442e80c1018a064400f90b307f20ffc02485bb00960f940d986df0d8a43220fbc7610e5a05240a2827104e611ec0ff81f70401125626984bd0d6a0f1484d85d310ba27f41c1819107fa0ffc12881b3084e2fd4329449389ae122e0658e3488ef0644859447188322ff2222c4690acd10e6222866b079b28c4188843880cb03244fe832f1cc6136c1bb8d490e02103c2ee83e502d60f3429a853f00ca022c1dc44458cd61114537831708711116824866b12ae0bdc19480c91cc6041c8b38a5c88870c5427a443997d22972212c0c5003d0f561ea875e883712d428943f79e4a2d62050c2f7062e1ac446387750a4a132417b84b5062e231c899878517fe1dcc05080e11e4e00040a943e9865219921f2c5d901a609441ebc1b30f6d0f4e12b824f13a50f460f690dc8743028c51e439599320a2c2c74165884610d20b1c16302ca0dba1b4c305098a3d5a187c4190aee17ea186cfa70d0d0b367b3872a84ef119c623404384ee010a145c30b0b8614dc3674211857e245c15e41c18fae0b9445d418f898a0eba09dc7370d2d03ce0c7874e8107089c14886e104220e8411386bd074609ac0028115097e0ec43e187c70f9e1d943d587250e061c244908b510c9e0c347a08c13088a1a2c2218105027603cc02b81c10a460e5421280830c561fbc3874211874208440028b1305ee0ec43e2872d198e2c92113c3a10956241c1088005228a1f0c3e78f270e12089c1b4828b12422d4a145c115228a1f3c38487c510021cb43e187650d060e8c1358291000a044c35388d722c6074465787bf0f16026c07985a70a520f4c2d985a9061e316454989df059a0a2a1b4c00504220e8425591450f863c9c3e78709044e1f14400872d097e2cac5898fd30746084414880050226223c1e8833a844f089c13f836909ce1a9c4c143a1842200140898b27169a0c441d043d192021f541878a2c87470844002811307a212fc41f83a287a32c9c2558aef05c22d321d1cacf15aa0c44447427f822a04444c14227844e262a108c291000a044c13f9025074612ac1e884bf07621f143e7872d0e120f5c17b8ccb21ee0844189862504aa293c12e86b710220f921ebc7c50e5a23e43708b510f8e1c0c392825d061210fc15889df0af21a3430a80c9109e0a121e8cb4d07a220bc5c743d184ae0ac44fc43a3a04a001408984ab074612fc8a287c50f9e1cb4384889d0e9e0bdc87b8211062629dc312825513b23e2447e43a389562d345778c4903e203d4189872f15561c94423434b81ea03dc576427f8956044c0028291069645143e78709204a0e8c13f8b530c4a0ac44ff427f8f8a20041e883d30f8a20043df872d03a21f3c384827f0c4a138a1e9c0bd146d0f4612e843f060e122a1d1d0250956044c0028291069645143e2872d0e9e1f3c384880115aa2bcc7e98179085e189424a8f8913b10da64d5912d16a50d2e255834b15de0da41598b9a86d3166c5ce434b969a13746248313112e2aaa148c0050522044c5cf8b5509560ec417b87c50e5a16140a442cd8caa196c1b442918696001408983a3052223ac589429189820c7432c82cd08ee0a421d1cb4d062e0e865f48b8e86970d2c1d082b3000a12ac8a287c50f9e1cb438488c711390e860029025095645143e187c51e461cb444f83a1102a1b4c36c8a930baa30021d0cb5119962e4a1a5c005022623ac5a642cd88e20454275427f83fa0cea00cc01910360f6c1e984b280331cac00c872e831f03d469040198f4e0f42002c019031e001408982cd097e0ec43e187c50f561cb436a8ccb0746409450d84490e22178c06a810704fd0b3617b82cd019206041f4867f143a1c4420d914d062209141568a2e859b0fc41fb82cc831f00640028113094e0d2c25f841b204a0e8460284a7097e13843e787090c4a1f143d2872d0f86063c1eb83e511bd0f5e60288e2869742fc20d83e90696139487d83d714f50fa620d843887cb0ac44e743d78f9e095c38483d6861f0cbc09f86b7061d0f5e32482b113a1) (ReplayFast.packedGroup 6 0xc4c1278fef06721dec07b879f07622eb20cdc62f0c3e02bc19780c905c609442e283612169048e1138123033612ac18981ab097e138c0d341ab862603fa0d3cf5f14b5066e189824f05ee0ce43ba872d01c612fc3dc412386260cbc1f28123023a064406482f7066e1ddc39288f0824b0cbc1b8861b0ce6049415782b1043902760a2809c82cb12f42e384a682c313741e64157893e21fa0a2c4dd079a020a04ec083028a02720a4c1ed1ec1051605783070192136484d85d30ad21a4a08cc46301bd042e17b80c9023102ee25583130492079446c8fef0ee61dd43ae80ef0e5a40448728091005a02ea04ec2f7019202740858a71044e046642985d519b5042e04180c9013a032466d85d505ee214c159891a813b12ac189814d0492079446c8fef0ee61dd43ae872d21ca00b404e80ef0176175466d8082817708c41198161017503fe12780e389562082061c5d50f45001e25b8006817f0c5420f4087833608c42a681ca81033a8c6d7407f826638aa032c08b010e007a004c1450966051418586b50012056c09f806503d62354063832b10d22f8c2c9823d185a02ac013856b034e01cc40280bf00861214891406580ca1b8403f81450012056c159802b0c6a0c2c0618cd70232052404087e306d618cc2e18485042a0b7c0854081801201fc03282b300561b840618cd7023202040cc80e304fa055c0d58bc500e61aac83840e3828a0c2c004807f00ca0acc31a802b0dc2030c66b8119010206640a480ff050a0b9435586a90426026c7488237178a038c1dd8b7908362d0a07fc0ff002a06ac0abc6ab1d21052600580ab030a06ac10982e50d520a1401d8cbe823305244f2411581562f0a085c2171cfe02ac085406580fe0af40ad86ef1dde04fc00481450616097421f8c3900ca04641424065828a0024377815b087e03b4032821701560452032c1450dde056c26d8eef00fe169c365839500fe00ac032833b02ae1dd43408aac80cb00240ad8b4f16d227942bc81f71d8a2d0c032846c82af0c4c19d8be90eea1a045c8414997d2281208cc6310c72046203fc009056e01fa085cfb901b2055a03fc14502b60024158808101860c6408586ef09b63bbc0bd813f061601fc62c8239015630e408a828500be326406e8436822b3ee417f407f8d8a01fa085cb6917d22ec2061ca99156e2fbc5f4407f828a00240bd830b0632030c5ac8b9112421df43ba809b0e5a01fa061c1450b8616f42d3800902f6056c07b8be9169e030c09c91670e421c9c16187650e0a34ec1478b610c860f5c52b88050baa45a41878438818705142e185bd02b6136c0048107022a06045b080db07ae10dc64c880481032c5c5f78be9166101fe7a3866705ca320a03ec53105a1003e35a800f1912030c15c402b87a62a6412689e48013002403f8adb028a07ac03e8b1700562db40ad8f65018e0cac5b081db047901fe004807f0dc201f4631808117d22be2040c145001201fc370807d010207ac0ad80c7065608f40cb8cbb0f050206631808080ff01fc377408195a21a24594407f8056002203ec14513da003a015d0bf028900260b2802b162e2d3c1e38a990dc22db456d82590bae358c5b086b1096a03d417e8319028a3aa40a4872b0e5e3c9c1b7876318e607a444a89910a62002423486be801323940fa8b4316b20bf43a8879300fe020403e810b00123f020b2c16509cd02ee02d84df017505961e3802b0dc20b241798bef02ca0ebc23a8c48878f0aec015c02b20920f1c54c8adb169e264407a84b51d6e1cac7918c4d18f22d821e3d04900560c5c1e3816582ca2ab21e3c24f06761dcc791878f18f211d47fe8977189a2c02015c02b078e1b84164cba5161a0b2456343c78dc22db20b2c68914f900ae0b28b6d15322b6c5a78329005626441e383e480572d3c56d8b69063e0bf407a84b520ca1d3c5b0872f0f4e1c0c5ac88730056188c3a88b43069e15cc03c8d3286670ca40b3c16707c905960b28ba116122b0c164c313049e20920b2c33302ca31344b484e31361059627382c902c9139e57c8a7d09c70c4c5f442c9896a312416483131d262ada199c31506660c5444d868915f112ce05782a888f70c04484447790ba06420b2cb9102ca2e6221cc08d16850fde08383e58192398a193c3c5219905c606584d109c505160a2817114790bee180916682e305140ad817106021124083832682e305140ad817105f62a6427c8b4f079b12f425942fb85f6056c0638181020e05141808327a2ce2d6217dc14502b605c454c84f9169e0bec27283e485f7136c18486b5012a21220b8c15b028a1ad41e6832702e22d3c25e82fb07cf0cac063813f09b211241e2847b04e10bee0a2815b079a0c9c0b88b4f097a04820b8cadb05f605c458b825907ce2db4358831d059a1b520b8c5b515b60e8436a87310eb605c415a89e4864f0f340a28adb05f62a640f28327162e096418c83e716da1ac41b7872b07ed0f9e35e8f76864f05140ad83cd153213e45a784bd0dc20c9a1e6c14515b6056c15d8b69189a0f321e3c107078d0f365b0816516b10f1e25a80f284e71cac42b41f78afe15ec20c86030e4d05160a283cd03ee10e40a28a53097a04840ad41f7828a287c127882f14b9051617b84390d6a056c09f83c7028a031c13983e7097a07dc25385c108ee1354271c3c520c2)) (q (ReplayFast.packedGroup 6 0xec2033c36116be07dc570400584c20d8414881ff0982019c26c8005027e0e8c0649081093e175405d82fd10320e7a05dc36105220f1435a84bd0942108405d8327156a2a5c1a7878083ff019c26c8261000a04fc1b084ab07460a440f880f515821cbc39687a70f8a0bfc55e86b5097a2f5413481ff08fa2a9c56484330f4630c423484fd069e22f481a426186c20a44130832100ce001484085d50f822312130c067000a098407c84a906c210c45af426186c20a440338005027e0e8c25581f101ea1cbc39687a70eea09845b98b5f16ce1ad425e84d5093e13f2033c36107660b14033896d098207c439687c517aa2592162c34d07660d844db83b3094a0b121d9c4f100cd0b16162836112fa265c46e8c48876326fc07c89b6874720fc033439f80ce2a7407c8a94872b213422f4371900a1f9a1b0c36100ce409419784ab07ee03ca0f4c31503d1092618a824886c3124c04142df85be2dc43278b1c868317c43ef430f815e171c1858f528607136c1f486f085ff019c55e8f7915950bce43185d518fd0bb67dd8fa485d70aa421240ff8da203fa172c4ad08e1010e172804285bf10ec2f442d18a0e0f5a167c50f08a1089e18a8226825f02ac097409d818a0272164c06714f90b1613580668553029c1e8429789a21dba147c4ab073d0a2614d82968503135c3d441778a6205da13ec27d1baa07f48b5427d9d0a1a8c763419b8986066c270427184960a22124c31312d508e63b982ec846f09a44c44233873236b2113c323063e2a7a10ad039118239da100c25512b907fe792872d0f8a21d421a41f796e60bac5b341e9862226120edc7bb14cd072e851856b192906ae4208b5482bb057481241a78322000a0d1c0cb1861066e77e87c482bb05740414165873a0e4c77b41619b7e360421e8da882bb09ac0338e5904d6019c26e81250dd9055e06e9063023b02b408e41498b06162401041258d6a04920a2cc85028a17ac2f78f0a828b3c442fa8f0c826319e422e412f83d60c1c1404125897a048e09083e6823b00fc1fc41198d6e135c84241138aa228e2058c0af07a20f148309115192a007c1c080b081a7175c24d40bd8182103a05dc4d10d6a12f424a8200813b134488440958a2e30d41624067a04a001604a809d14ea00140338113153a02ec0338113153a02f450a8a9522c6034c54b40bd817a202438388571529044e18486350dc2055a033ca9b00ce2a746478a9480cf12ac26e8067153e05942608a15152a232c270406780ce13740914005800a2a4a05dca9f0982143454a409d8176027404a8119022602bc1548adf0226032456b91630a162b6420e8c3115a504665108119022613740918ad915ae0c0438b83b0823328843708ad715be04c408c4113800a2b5205dc09d012a2b842608113013a02541488ae1113e205c3cf83b101762b62089cad70a1a2b7a04ec09d012a0472069c32f0226187c31780d30c6e094208ec4dd0106047409180670de1048e27286f0823b020c26d80c92136177419783e5078a103c03a89fd0d6e047405781490566048c86a827110f2152424387dd0d2a2f4c12841238c5e2334069411d81061b841e284db0192103c1b6832f07ca041c08e812307621f0c3e287ab100219f451c80bd16b9048e5b28a3b16ae32343de411d81061b8426d80c92136177419783e5078a103c03a81251862047422787e103220adc06f81a3011e399c5eb88f10c5a1c8c4e1886713d104660d38cc681ff17a43f9409d828a0a4404a809d064212ac46d9080813b16b45b980c909b2127c84085d3201215a42f285a3013a42d44458b5f214a458c2228b66813b2dcc52180bd10121c1c2468b5e812b12ac04a809d019203fc53d83b11eda238a07fc37114e6146c53c409d812a0e8c04a809d024603fc25e84db065e1adc09f80c9078a174c1f28271094201d408d842d0322141c08c83f882470274272809501ff032409180ff0626093c2178fef0ef6057427f40ff86262c1425f80fe824730c41898123049e10bc7f7877b07661e7c134412397d22bf204ec291013a0bdc25580950192136484d85d502462c1c8a28f6d10dd048e17b8852813b027405dc4bd0d6a13540648200813b135404a814d0192174c84d85d501760274057849f201204641fd409d944a289c51484c10a19025604a809d0106048c097806702c1048e091812f8d06240a04ec083012a02740cd82b3025d069e7ad80bc825f069c1d887c50f9e1cb4384812f1e3d069e2418be91569066e55f83b10f8a1cb46658ab8813b0254091809c825f03dc4908a86824704943f0832f09aa12ac26e84e50192174c09789fd07020e0c1a086f10a5623343178191056e034c06f81a30d5218b44e0830313a9034e26a80c90ba60e042df81aa813b032466d8c4d0baa2a3c2558f1b17d22af204ac09d0106048c0b0819b00cf12f418484db065e1adc09f80c9213609c40698ff300ce02520cdc16103fe048a0b0c683120d04be26d832f0192174c1f28c310ed5048e14881610d061baa04ec09d0106048c37082f7025e0c4c1278fef06721dec3cf80f707622eaa097c1ff0247089c09184dd0de2069c15982b70336136c1978313049e10bc7f787730ef603dc3ae87650f3e0ec45018b2f033203241e283e50826041c2ea82cf025d06ae05780c90fe20b8a0d3c19b05ee) (ReplayFast.packedGroup 6 0x9d635b843f05ae0dca09fc13f0702093c21c418b87a6093c21b413f84960954179411d8cba365a07fc0ff05be2d9a003c159027e00241628063000e062c19580c7063204740f5823d032e0f3425b827503fe06040838487083a322448281c90642095c7fe448792421e0c3ba8c3b039109d60f5806300120b14243841d12422fe43ba8c2f04ea0722243c009058a32245fc81c886330f3400486710589001e0048007083a0f3418c848597d21012003c2c50de20acc0e483cd049e0c4c00341518b620542241c4670159120625c8ff888fb22144a885b31355105e00486f0873f10d421086a707a10bbe1ca83810d4e0e7a153c30705de1f2c15380ab05a9054e2d883aa82a30c1434b83ab032a1ffc0168f2702c6054420b815285ff16c417f44719cbe06f46c3446d8b1e3f3432f42d585aa324a234c0af07f643ac8ad40b190ba109c12880b08057131c08884f6800b00140154009800a00221d0c0050741117600285d088a300143ac444f800a302a222c00518c510ee0028bee8873001450f4437800a2b1221ac005174510c60028ba0884b00145454421800a2ca220ec0051641106e0028b168827001459c4405800a2dfa1fcc00513610fde0028b5887e300145d943e9800a2ed21f3c00517310f960028b6087af00144ce43d3800a2daa1e8c005169d0f360028b42878f001457843bb800a2be21d9c00515b50ec60028b0a87470014586439f800a28c21cac00514d90e060028a3c86eb001452e4361800a29aa1afc00513a50d3600289e4868300145074327800a27ea190c00513e10bfe0028aac85e7001454c42e1800a26f2162c00517110a460028b6c851f00145d24269800a2efa11bc00514dd07fe0028b8a83ef00145c341c9800a2b9a0c5c005154504760028a488187165c34c40ad899219a203ac4c9062a043c72d8fb7058635ba023c2170e3614d40f04019800a00642778b6a8033011c00c8b5c808f00140568b6516d605640888994803300145b584cd015a2d940ac899501ee030c023904d00ea31441e2801916a5011e00280ad16d6056402380f7018626542668b65023a31b46378e0b18e200645a984b9078a062c25080e50321047600280f7132a2dac2668b65201604ac6298c4f18a203a400c837516a501d682680c51c1601d420740c39c9a08dc71340ad808e2d1c0618b5d015a2d4c1a884191db502b600280ad16d6030c7c640ad800a2dac5ae80f7008e2d1c2588159132a026c06e881b0e561cbc39287a7023a02b405481c9084234342198e27073235f20e4c00516d6132c2a78b73023e324458d411f8ce60e5208ecb5d01362d4c20c848081872d740028b6b0996011c5a380f721d607dc031811f0272313c7138dc51c22385406181f91846410c1f681171482003408e84270b7e02c46be83810abe059209ccc8b009218f208fc0dd21f201141f790a510ba14e47f58e2f1c4e0e746be40c384fa085c520408b8cde177a023c00516d607fc233804702b22654061808b021e2c6c1bb811f0dee1ba2045c00516d607fc0ac899501162dcc08fc4670dca132c1bb848b1c72126436488b3208d030e0028b6b03fe119c02384b902b22654083808b16e61b94061811f024e06441ff883c818700145ae8107132a03dc2588b6b08ce2c6c18d83770271022e0618ca4808f011c0028b5316ba03dc2588b6b03fe119c04586e9122a2a740ac84f9132a290415481c91c161b2408786731635072600281ff16d6119c3748915153a05644ca831f06ee041c09c811f107a2134032835f076d04e658d890b027211f439182bd0f4a31ec0e4408b800a07fc1bb8b6b08ce05644ca808b180e405c3a381070c862dcc73684c906461cf4348881701b6230c36d408b800a07fc1bb8b6b092e39dc3728c97016a0bcc5b94047800a2dac0ff8467008e0ddc6038ded0852036c7f583b6808f00140808b5316d607fc233905d1f7241540458047077e0f642e78535060e1f5a0ffc00516d607fc5ae8b6504c3044407b90650582459a00cc0f70962108c2638018846f413480541f7800a2dac25c87e3069e2d4c1c4836521f230f4611803f042e29040518de71aea0e740fb42078a6a1c6a0ffc159132907de76d90f91bbd07c635c86bb0041077617b8cec8337066474a415d85a641ba0a5c06b070d04c62028446824b14ec0ee85908243095440e410b815e1a6a07cc5b51315020604080f91dfe0e6477140f9873a439a071c4cd094102562ea8caa81070c5c78b406783d60c1c04f82a7042500160ae8361000a1af426e86ec800b038c04a808300ce00140858ade800b025404181250009038e00280950106019c1b08125161d025603380f90982038c182809512de0a3c1a0885281c7019c07c84c10106001404a896f12f60c5c187894b04aa038a04ac4ab0106019c1f88323040e025456c40f986c22b841f8897c817704a40984067910213c403380bb095607c43968775000a07dc07c812106c22cd205dc4f100ce020c00283610d6a12f425581f10e5a1dd405d812181e61f6c08383610892265a05dc123130d019e440812105fa12ac0028361107e03d40cd80bb2046052c0334121810612f4002830f05fa12ac1b081f101ea1cb40cd87750f8a1384090902312ba068c46882368243020c1b08121226107de255836116e60b8459e40bb86c2)))) (q (q (q (ReplayFast.packedGroup 6 0x162c04f836520ea1c4a04fc0b91a8d01d6045874b006605940d4845301020a740ac901f0b160d9403180e2806704a414e80730f0e00cc0cb8107013e05640838197053a00cc03981290f0e3e140e680e71f0601d45a487a1170901d604f8293028a062c03a80a71cda1cec3b38105051a192c12c8ae8814f25c44cf87b5133501d603a8989133e192c7f882f105f20bd414289a1129e18c41b840759cda1cec3b3810500ea029a0c5c9811cda3c9c3b988c71621051614986e7056e05144c08b11164613243d84145828a0a343b487670e7a1ddc73681b2828b0b0c12c897103162b4a04fc00507ae07fc20e814508a239b404f873b056e1d9c88081c8836724844c4414587ae07fc20e84c917ee3eda094c1a90ae215bc0e5408b853a01cc0e98d4d0afa06a4827909e806706a414e807309a604a40458347006504a626980730fc222fc0748128806706a414e81c100e6134c0458787056e00cc0ac84168067070414e80730352134c0458787039a06d4196826b0d6e1d2c80f8f830252006c0a080e9185a081c14182351f461f2c22c830902b6059406c84ed094205142e781170b3e0f3c0d9852100663bfc78185ef1d7500ce10780331cd63a0a019c0330f11083e77185f91d5d081e35b832d185a050400d815b0d6e037c07180b283830a7415d81bb986e1b9400241a9853a04b40cdc1590009066625a87a50e5a331c07b8423058e0f520c7c2b9054d062e264878483030c144534165a15a05942558da8821f043c13f8b2682ff16cc1b041678976002209fc6131f4a04aa071c4b9078a038a061c59701860d8c040412391ee2cfa08dc55720b5031e71280c71c5d04561b18c230a85029e0538b4481933b143528eb4818f0e3470f40a7a21a2d2204fc1f703fe192c20e40678b82147a002c06703020014134838080cf06043388181000a019c21c813f1f261dd4396848d06e9001600280c70302019c09183d1076616c465840058012031c25480c700ce060404f818100ce031c08d8313000a060425b8f9317ca1dd42d3872d022a439404d80c902ba0b8a002c005018e019c0c080a705f2046c04f8313093a0a3c0c783e68237093c04fc2ff013d029e17983d105220da41f24047860e011c10b4095860e04540c280478382084a002c181008e019c053818100ce031c0238123096e046c21d833f060e019c08d80470876060417c80c70012316410c800503c63f3c19a82ff0b621dcc21083270eba066404a82308237011c19786b7018e019c0c0811b024604541b981ed02cd048e25b809f05fe16c412782448237011c0338181014f169c04f4047818e019c0c0800907a216c408d80a7008e0c0c38d853d075603b407a82750765011e26d832f0012011c2a0871b063d011e26d832f00120c7c09187e10012011c03c83050ea20fda091c7e108360f441798009069a00140cc8dcf19561c6c103853f1d1a0f6c0dd40a78236136c19780670012029c05583330fc20c7c10780c70012019c179820701ba0784386834c8237046c0c080c70351046e10b8181018e0f442d8806702fd031e0c0811b018e048a0bfc2f3075603d41d98c59087e0d34002841b0fc2066a063c4db018e179c1fb412380ce032426c849f074d046e0338181013e169c06484d9074d027e25b82f90d82027c4058709085e2484312842505620d7a063c0c9074d027e25b82f90d820eac40580f50e1210bc16440678236027c0c5818100ce12dc063828f052a16c465883a2818f027c18b81810316046c25b8bf917d20a541dd406788920cac0f58cbd00e630042f082a909b20be40638009015e0e9c16d806708ba169c091831709461b043cb880907761c1c665411b813e0ab40c58237062e2fa41ba409f83160a4404f841b063a0ab41c08c01065607ac65e856b03020c1425b86af08920aa42ed8d5700e6046c1d9817f00ce06a641b83d082370964166874e813f0ab41c0832b03d632f40c080c7204606a41f2844902360b74013809f076620ac1fb42ad830216cc0c582ad096e0eac7af831701ee0fa2156c18104d31ef44048707091a0fda0c5c18b030109167fe83c68317002444b8493217e113c0c583d1074206520c5c44f096e3f4c4058709073e19ac177418180120f4c0c580c704d2060417b8711055a0912134c18b0656031c00483d304d2112408382f707e2095412b8395068230040f589050baa32f420981970f0620641d8847505290fc600483d305ee09a418b83f0831700241e982f7086e0c4c0c583f186721dd439683f0855b041c3218197055a3fc420943f199960fc214ac449065607ac65e8073055204bc03382950136111489943a7815e174c06f90b5074e11a224dc48d0e6a202c1828c8f101e2d420a8c30509360542069c98d01a62d7a25ec98b16aa395c88240a18cae0282256c6e311b9054626486b102a10abe5ad82af16a112ae1c88db8838f01840e38db11b1512a61e983d107ee0abe2d8858080f70ca403d82af057d129e142825d057910f674c8ea5087a390216fc2df0eae17fc41c44a593522d4444d8b92893713247ab40b78fc60a1429f80b6892b263c4c9887b132d121e6bb8d7b072e35fa190c4472139043e13f810f134d0c7e65486de86332a5418f898c85bf1d5c16f8399071636aa16fcda307263b5a10dc30b0b7a086a16bcc272259) (ReplayFast.packedGroup 6 0x1b147d58216820b03d454040e7842a03f481c40bf80121b9c06d800905d6017c16c80b902ce1ad405f8029081210a407384ef077d039e003846f010102fe00484ef020a039c00484cd0212158c20684970ac2159425980db016a017c0ac80b903ea1b8c1db845b000e165408e81b502f6316415886c5025a01d603a80bf0a1210642f88b9f1ad6269a05fcc5702c210f428485311fc202fa082c0e7001213340848563081a125c2b084b301b6031405c8167061604341db845b000e04047bf81050d9e0d2c2d384191dda36bc1c784f2821b13bc004410980be22e400480db05d60b6405c816706161ad4428858d0856102484640e781b60bac02f82d901720024266816706161ad420584070052128445c855f08562142072c4ad0fe90356113906480bf036402f40d180121b9c0b3828b01a9017e0728009061603443738519013602e4154815901ba13bc0848277021a05141df8f9706f6007c073805f02f60f2c0f785a481cf059c14585730966002418586e70dc6146430a863f0c1618340758107025a24440ab80e7094a059425e8a9282cb16e45f48aec81cf055c073877d08f1055e160822711ba04a68b3898c81cf1df424a84b501cd0396004816701a202e426682a90d6a036406e8109021a05141bd82b9003e039425083cb02d60402084c0090dce059c0038157051604a2068c0dd00121b9c06885a700a2082c2e180b90552059c35a8165031605141bd801f01ca1024084418b81b2055a0b2c00902b21b9c37185a700a2170c05c82a902ce0c2c35a827702023ee4686904d031e055c065829705120cc20abc00701aa04a20a6c55f0c51034600480b90b861b9c06882eb004e05341bd8144829b001c06a80dd025313bc04040d5a12a18a42c640d1801212cc2e186e30dce1b14105830b002a03440948805029a001c23780dd01b203520a6c00906f2051606e908c81a3034406e827682533e947cd904b055619ea082c007020a200c62f40d184c6001c06e80d909de020406190951f4a0342091c55f082104361bc865f0abe00a2084c0090b8616f437186e709de0efc62a846d0202201441382ce81ab02044019095082102e625980b90b860daa05fceb51df617c477640b98616002425990f50a31029e005800d036d026624b84290132007a04fc0f501ee2892045c619011637240fd8ddc811707e40fe8e7480eb022c03a8da507263b7a045cef304663b6203ac38b071e36d2039c3bd02ca001a014c3b905be001a007c351000f027c1e6800716921b9404f8073013e0f3400386e31691001e04f83cd000e05644c44007800e003c0944007813e2d042648007011600a427d8b468053027c37383cc801f053404f80070d0601d2003c09f014e01cc04f800713120c8c26488cf01722cfc5a0800f0e561cc47938f230eb639b443191030f1e1b5c0838059021202d42ea8a910c8624441238a3513ba0c0405185b504a600a43a8400f813e001c4c480b9167e2d0407b84c90daa113440d8a35001e026c548878f0bae204c6b58725016a419a05cc09f000e26241e684b317a228d41398b40814f027c1e680a70dce2d1a053c007013e262419183cd02a21dc459f409f813e051437180be813f001c04f80a701721fac4058709085e1a1c4b040b981aa001c04f8aa111ea093c05c40a7813e2a9412780070492029a06ac2f701aa0c4c12783390eea1cb40a28ca1198e2e0a06ac007013e05144b0873f154902fe091809f154e093c19d87750e5a0432053c1dd1705027e0ab809f014e02fc0a280d5099e1b8c2458b7a82af029c221809e81ab048c05383150f31029e09180a7095e0512053c09f028a035405386e31341029e0a2841f0622029c045409f8316048c04f8a4d134607ac18a806302ae2e34185830f16fa06a40d98aeb0efa026c16c8f47042106ce18a812302ae2e34187868916f906a6373814482af0c54091815717e22baa0abc3070619027e0a286e3013e42fc525409f831642fc0a2809f129d035622480d50bc643b438841238246055c0d981a9014229120d4c1b305ee06a472d808a835306a40d982f7062e30fc1a241a985ee06cc26483af02ae028455041578246001c0a284b9078a06a44a7810b096602bc4d08ca10eea10bc4b081570e2506a63d9814482470c5c3358123028a0c5c6978773000e2f440d440298406081401481e7123106ce0a28159062e06a65f4899a831705640a2c405028a001c00482c5045a072415983d7062a41fc094414581160c442424129968a04a45c0889b133d04a60ac81f6821b332c5c2402d85f20c5c19b87731e46440c2648f2710e21e143ba88010e5a32bc3df878b03a214a430b802d1076043408480910c8e166437e4105890e041470e839d1c4104161cd83991c51039e5f680f30992131c58340b983ba2e0c24e8b74813f0c5417c80b9013e0ce205cc0bf0eea1cb440081d10fd61efc04d8ae31489027e05f8257138a093c50b82f90d4e022c04f85f30c82293204fc09f014f19c44a780a70eea10bc312896106b22502053c8010fd632844cc409f813e1dd4343409f862a0be440087eb184a2f245bb408b962210740ac8981062a2fa458f407596222d141b3898880e72d145a08c8f168d00ce04581a90e963e1c094829d00e63e1404581a90e9600cc0b2808118ba114c03a8005203e)) (q (ReplayFast.packedGroup 6 0x369208dc007023505162778f00827f3c0477890ff1c9d04f67578ebb000e365a09ac279225504c60a08fe2825f079412587cc82430b4c85040cd89963c9c45a886280970334071804b0931047e098851c823b3b8477a80c91b6d046e6d680c31b69016e0af855700b616643a687530a02122208ace65021f13bc02f410d91ea42fc121410982121dd43968ccb149d0426895819b12a103be2ac8fd1139a3dd2041c98d01de04244d9808712a6020c4ba83f9131a048437189b482131b941fc408787f2021c3728011136a020c4ba8f291365021e08489b68107263408689b5010e020c4db867112a605ec85f8c2f07522592086c98d01de1b8c1fc408787f20434371808712a626d4338898c821b2634077c083136d021e008808712ca42fc4db810d1319021e1fc8011136a0c1435784b7060e25141358831049a26340878313136e3f247a48be50ee61dd43bc85a70b6216bc2d4875d0e5a1d544d280af22b632bc10c86e502de0af407781e31366021c143836f0c2e096a084c10f1319020e0878953062e0fe408682551a5e1ad425d866b0ee61de44d28f230e0a020c01a89b281070f141fc84cd0da2020c4d7809d10ba064434d85a7022a02e42fe81090bae259208ac1a30f4630c423388bd01b63e1a087c011021b26d425b83171ebe254c087896503d6043412b8945022a224c4d24115815e3d1c5f88974821b0be418b83f9021a0ce2087c31707f2093c217810d893a328c4d2410981961a7434d85d50c410416132806681ff0c0488340fb80221ba2075c539212902f626680bc81cf0e247e340078732001a072c397000d03561c9800681a30e4400340c9871e001a063c38d000d030e1c58006817f0e7400340b98aee001a05bc4d3023d016e02d811a81571454168408582ce05aa040c4550c1d01f6371800880eb059c891406593722d8c5328bbb0eda29943358b9a80bf00140ad405381b620a2026c4b907f9012e21580fc8093114c22b8116807b36546cc85ed1b3500ee0448085003d00560068015011d008e2b885650051007604083bf000d004600880ab003a05f410b86c500120044055801d0616059c277802300920224259815902fa085c10d88350dc6045402589ef20e20e2416a80b70dce00ec01e8479049e03ea025c3771f0e052445e8265203e0f2201dc167061612cc011811507120044055801d02fa012400484ef011205644f7907121c600f42fc803a807b35f46e28e331c163844029807c8077002400880ab02b20c2c00e817d106a12cc04484ef004601244f79071042e0b5405b86e308f213fc256824f10f60412011c009002202ac00e830b02ce13bc373817d0dc6022406f80b5042e170c41a81b509660564005800303ea1ad402681010562407c011800700ca030c45e858d0ac6075423080750239008e00880090156056400e817d01120134080830b0562407c27786e3106a085c2598277077e22f401e810f004600ec030403d9c8a39342f88e54807739bc1ed8dcc80470044055801d02fa086c004830b09de02241df81490c0a013408082b10dc609dc1c4815904d620d40da802303ea1b9c33d86bd00761fdc06880ff1bd63c1c1ed8ee880771b9c33d81f51dce1c2c06880ff1e290076004801101560074341803d042e170c025803b0092017a025c01d0d060afc00880ab0012007434188ed007b00f40c4804b00bf13bc05f80070b2a020200ec30b0022017c00e84b3001205643718035017102fe1df8c550b1d02e65db8b5b094a02844d94065800e002c006802901021024098909c80bf02ac0978f5303d63cdc389401d80121b9c008801d030a0afa01ac6e700110076004801101561b8c10b85a70966056407b80d10dce12944f3899315362dc400e82270906132401a80438832001a00ecb6301aa264a008c00900be056405f80df021a1b8c26686e702ce02e4063808d0616010c00886cf01920aa42e180e700ca20147d2826705b219ec14d801d0d6a2444250846d076a100c14f80e51bea18b44e740e5801237d431689cb01a312b45f440c9988a0ddc64340438a060de423683b480230b6418586b50d8a085c0ae80430a8a42ec3188010818f02fc068805f017e037c0848009021a1b9c003805f017e037c05c80e5209a021403580c9018e03dc07585771dc63bfc1c58ef681d7281c12b8b5a81cb0024266805f05b21ad40b382a9017e037c08686e301d6448c2e180e709420f042d386e7000e12cc03c81590616007c047817b0562097c41a80ed1f7204fc402814508be04d400486e70dc6017c05f80df00f2056409e87250e521ddc3fc80e501fe19120a2c56d115d04fe00486e70966017c05f80df00f205647d28643026a04f439487f90c8904d6252813d0e461cb43cd866705ca2d6a073ce7701ce01ac215801e81d70024371816700be02fc06f830b02121b3c2e180eb042a039c81c8e770bc2109c0a540eb82ce0c2c004805f017e037c08684cd02121b3c08086e3000e056416c82a90d6a12841e5813500d2073c00f82d501d620d48008cb9027e10442b88804826b059c18586cf0012017c05f81010dce12cc06f807902b20aa415d82bf036a02140ec801f05aa3e441318107054204fc402854b026a15dc6f38ec51c063e7c7504135828a129407a82fd096a04d20a2cafb160625e416b8adc8213) (ReplayFast.packedGroup 6 0x36c08e8387037200442e68515115106e62e4871b0fd1062601a86cd031106ce2b181a98d5202c2069c10f018e2184069400f801e3b6a00bc017035236840618da88353005c06a80071da90686455848e833f17e42fb8f0a81cf039c05884971145039e09e80b101ce23220cec3771f0e052445b40cd860a12dc3df8349019a1ffa0cccf23220603362ea80cc832b3c1478780e51dcd06162f88f0c81a33ad475d80c31d5d031e0638edb1daa034477140c7830a3bb40638efe830b030c0728ef6830701840618e7280bf120402f41818366017a0b2c16500bd03be077805e819b033402f404b8096017a05ec0bd00bd0196032805e809b013402f417f9fa2017a053c0a700bd05f67f2805e81c7038c02f41798906017a0b8c80d00bd042e085805e827304e402f416f84ee017a0b4c63d00bd0576650805e82b7146402f41598932017a0abce3900bd05465e8805e82971a7402f41458d36017a09fcfff00bd04f6265805e826f119c02f4133899e017a097c4ed00bd049e274805e823f12e402f411d8306004445040fd80be133407e816905d9046e06e801c822b057402f410d80be126434e83a501b23e32082c3770769040e7c6805e81a7017c277807281631654002858c807b0fdc0ac80830162040c01e8b5e81630fdc0ac808301a62d5c0828b5f0ee202c45ae410587ee056401e40d387ee056401e83f7097242cc2d3805102b2020c5af83230ee2120c5ae806300221b9c0b88a3916b62a5405c824b01a5040e1fb877116ba1ad41e284b9099a036484d85d5194a04445ab809d08ed02c6041832307ee1b9c6838b5a807b040c0828319007a2a541fb86e316ba133c35b8083015e203408583c507fe0b6408b8ca10e7235c40588b56807b041454a83f70dc62d743728a390f7a04bc37d81e504961ffc04d80a302de1d745a590b31f160ffc3ec900705021a7423183ad016a00f41178197037207844f0410587ee1b8c5ae90bf092628e42a88b4a820713b41fb410188461e02079ce0f0209039e2ca80051eb903260c28bda80cf019c03a40978646054203fc31b033d01760998dc6806312c407b8423098a0444191885522ae0d5c17387390e76194439687a50e4a1ebc40d8433026e11040cc852f0062032407386ff0c4d00ae191802a80b72fa4041405583e6025c79d40278e8a271a009cf011dca030c77c400987e611da002c0130a7600140ef85390296018400481d50a6a16242c38507036a36bc00b8e9b1e0214b43a087d100aa3c0c2058dff033a1acc143855b1ff63c1a00bcedb1b5e032477640138b12161c82b400983be001429c85890b0e3ab46618ebb198a004c84c8027000a14e40ef85891d76330c75680130b0e06d429d81150a6e3b0c290853503aa3a3c84c8cc5002e047c6fb8ebf0296088c760824100b60024557402790be11ba00bc5390b12001475d85870a6a42647fc40139b2a032475940098026002415885370a6a01d4002814507c616c400c815903d214dc29a80750efa0062009c587001214dc29a80750de100262c384170a7600140308589001e077c29c85350a6e0024081811b0b6216d400b81010025005e57e80111449004e0be826f019235ea004c009000a162400781df0a6a161c281801307be0f8c2da80170816036419e401781be040415d8263002e041c093802701e6289200bc4ef21c5004e1b681df1b6604fc09981011c5500260ea81df000a14d42c48587036a01fc00481450a06141c00486e30cee00441e7853907c616d42d58017023a37940098802802f14dc29a80090dc6146429d8539021a17ac09e80610ab6140c290815f00ba1d043e880170dea181c72890d5023504f674f85b701960482086c11502be01743a08e8f0a42156c37a86071d8501fe00285350b12140c08681df00fe040e77880c91b6501fe40190d50206393c03f8db2821b161c08682bb02b20f7c1f185b1003204f41ac8249226504f61e7847d02b6207c0bc410d8b0e1bc2002c5890a7614e429a85370b0e001408683fb22b6026c09e81950b6617dc0bf83750c3a11cc765413d8a6a043429c8480821b00142c480430b0e0434218813d0b6617dc52a88b90136056425b830513522d4462190e4827b161c2c48043021a001429a8157027a29520abc04308622d4412a8180821b001435e85870de200142c480430a6a04340ab810900861af40c08255031d06062778ec682af0434002813d834222e2086c0050d7a1624021853b0b6617dc0848159031e04340c04109821228da002c589008614ec29c8535027a00240028019086a0b841fd915b1ff20c5404d8395094620b4697413d8b12010c29d85390a6a12040cd815703520064008813d146d06a624081a90022042409ec4ef027a09f20d4c9ab062a06a20abc5350a7212042c480430a7617dc0ab8255049e04241a988b90022036455881eb03aa08f20abc019002228dc277827d02ae03746dd413d89de037409e41b784aa20ba0d9cbd1175d06a60ee8b94831702fc0c5418f911a00620c5ce2f0266394a0c4c4a7057d061669480bf1a8505f6711826f1de505c61ff817082c305846dd416b9c96393406a8d8082cb11ac1db416181aa3be20aec0cb0d39046e08d8ef31b6a032476f415b8b6a076a07cc0f91299055e0038ee4829701848a180371b3d046e08d8ed901aa))) (q (q (ReplayFast.packedGroup 6 0x374009810f0039004e0da805f004a158c80d80350025009608f81b502ae0564014805f1f1600945ee80d702ca4082014c10f005100fe0e38cbf0c0217e4238402982ae036c08f802902b2055c0da80730a72157c7e6859103e206ec1ae804b117a381a014c141028608ac2d3805f023e42cc022801f078a0122012c157023e3e2c06b8028800306d40128077000200260a081a6800306d4012800900ee0d5435083c5023e043c08a8713032200042ed835b01f9009e0f8835b00c500260da8025023e00247c5810f023500960ab821d02b1008618a80ad0001005e1db80168037365c05f8eba800b1bcc5f44003821e1aa4008829900b200142af805d0162000c006c167027a066c03e80110d6a05bc1bb801b0bca159c2d080b5018a08ec06c885d1fd60034158846502b60bc40108107007e41c48718025004e38c2010c0210252089c05680568043237402187731e4e053c02d400d827a02ea001c07d0d52004414c805903aa00142af805d016200341db801b0bca41142d0800306d5006e4588712801b059c093807d06f6102c20180df001a1794010808502420aec0ad82e9047d00360b3812703361ad428a801b001a27bc020907121c610b425085f70e85006e28a8167002223ec0599125003610b2001c1670d6a00340058045085a000c09384a080b3157c02c405d83be01667cb8075057d015e0a787391e4e1cb43b9887710d50126062817c8067007403980330092226202ac101010500fe6e2805d1ae900be08f8015022e410c017800d00160c8201dc42301ee206c25883c28027017c081817101b2004a01cc3cb004100de093840c805f0fb4611402787ba07f4084402588f2095404f4023821e000200ac14501c6011485285070a060d0a004c563078a1aa45eb908702fd001e5b88855132500060038001007e088406e8168800f000400380df00c6011487c90a51ce2055c0a585070192038c05283ef024e0e0c00440078002001c039853906c6001c06c800100e605640a2802f01d5001e0038d971b5e102c2f88dbc800f001c0cd8001002a02fc011802521aa27bc0d8402581b201c4001800108a6009429c816d01c630f2012c40b030a3b12011c01501b2001c000813910da062a00ac0070816000475d8f030bd63c0429f801520fa438a00ac0d900e2000c0cd80011e0234b41a784f3208601244f74007800201cc29c800701aa005474d856503aa164200ac0d9000e035400a818d00c200040398ebb0046377c01280570a72066c2ae86991e0e009c82a8e2700d204b414390410e9a3da407a8172804f05ac871820d21be14c478240239a52070c0de80611d3601bc3c840079dda001c0b080d91d6a01cc0138023005f06ec00740278076008e2f88efa802b43ac000400f8e2622f2003c07301b2169c000814518790006000800701ba036c6fc8dff020617dc0078e04800300540008055004604bc7c5800f033d008e06e8006802b06a405a814c8003008c0038001002a3b6a011c0011d76001c0cb80b51dfe06fc0174015816a06cc09181b31dda3aec092806103263caa009c7e50295001e00e81b3002d000600980011d3615c400381a90039001e2b881a9039e15546948d2d000e393422980e301ba018475d8eff038a3b6c2998ddf031a009c3bf400780c23aec77f81c51db614cc01b815f00b203740c98ddf1f8202443a087490d8e1c7c8534001802600540728007004601e475081cf1d0600dc0e78e8302be15c4035817503a615f4717808f035e394c01c821f01c200046f340798366004a011c01d1b1a008c0d4401580263a5c2aa8015003a01a635480e6802b15c475780150bf23b8a013c00f07b100560e781d700d2164479e801510fa00e445c83fb07b209f48168e1e8027031c00b80d1010e009c74b878d0aca075c0348e6f0b223cf401c88b907f6004c1ec827d00f228dc12b8092804f021c00b80d1018e030c74c878d0aca075c03485911e7a00e445c83fb07b2022c0134087802e03440638edb1d361e342b281d700d2060c2c88f3d0072082445c83fb07b2009e0138257146d01e66ef8dd90186376a034c0690829015676280e51d5d010e46e87f48077157c058400f801e034c29a81271e3a173400885c8805f037403c400f821e003c29e81b30371003e0d9810f03821484281853f0a8200740358387005e010c01d81931dfe042400780b914bd00ee0d981c10a42140c29f8541021e00740358387005e010c2e786cd01b603742828127025e018c02a80cf010e100c42e887d00760622043c01d1d62021c2e581d31b1101562e7807d0b4e014400e806b070e230402a80871f0a0a8c1528794810f18b40438ec50bda3b22043c1cb030a03940438e968087043c00e80db01ba07d400882a90dd22fac021862d00f2072c04480e51d2e021c75740899dc63a0c70183db0efd021e07285531f3e37f203ccddf1dfe3aec6ff80f11d35010e7c281af0112026405b402f821e06cc0e0853f003a036c06e819b0a0601ac1c38079032a15042908683037600d42e781f5008601846ef86951db63bfc75d8dff005e3c1c0e2877f0c0e003c1f087fd02ed010e2e785a7010e010c07b83ab13562ea400c81990e65021e0438043172e03345ca41cb9bb203946f341c9803228fc2a88b50838306cc08781b98372308c00e41b980d6) (ReplayFast.packedGroup 6 0x6c0508689161d007600680350376005c12b800f056e008c09b8005062a00045f8889300422bd200bc00d0376008c09b8005062a00040ee8017112600845cb4017801a06ec01a80170037008c09b8005000200845d44017800a0c540ee81bb006a00560508bb8801f0014000800f142602844ff400f800a0c540008be9112627da006c00f000a0c5417b8c2517d2003400880150142013a00ac001171d003e03e800d800a003c002831505ee00046128be911262e3a005c023026e09741838329111230e40f681ad109a01ea002c19b0106000407b80230016262c0a98019002200d44a680f9218a264c27c872b0e5e257c791872500fa032c002898f026e0ddc6f6810719be0032005c19b0106332c3968775002e1894490800b002a251c4c28be906b2092200ac19b002a020c0008ccb0e6a202c17b880f045226a2005c19b002a005c0058082802f004403e819b0106332c3968775105e231c1004015802e00d400a40178336020c665873510161cb43ba8625002d00560cd80830002332c3968775135606dc4ad8625002a251c15b897a802f066c04180010d2e19844a182b712e5005625a819b0d123ff40f4824904ae0d644a34005833600044c584f912be032c4cb8f17226a1b4c16585d508f6090412981a5127d00060008015003200142d387bf10121c1c246803c802b00040cd80230022005403e801d131a25344cb830110ae1cac00b897f04e2068c4af4017803a001400a8035004604dc03e908f0b76004435a80010b4e01440cd80f304ca005c1be8675003624fa00ec023002a004c0028015006a008c09b807d211e16ec00886b50002169c0288b5f14860c044328b1d01e6099400b837d0cea27ac00dc461011a052401940158022000403e801514762d5c42b872b00022d9c0cd8151131d0056087807d0002006c00e82610029007603e80110002047c0cd8023131a25344cb80f70962108c42b872b0e5e3c8c3d386d3086617541a78f8b021a046a00dc0010336006c01a89928037000400d803516b5006e088807d00221af4000803105f6290a009c32302f1003e18a87d30f59000600285a70002003c0098ccb0e5a1dd407b82f703362fa441783ab10ee092412a90bf12b5004e0078001000a169c07b84b119961cb43ba82f703360eac5ff8877137d003e0008011033601f407b84b117d220bc5ff83150401000600082f70336309404140018046004c007801b175a007c0128001003a023450440258c5e02ac374401d8036004c007801d05ee2eb40878023000a000450482b70dd221dc3b98f27004a2ccc30d859d0339009601186c300fd007e00d8013175a001429e801f0d3e18ea00fc0050b4e014435c842701c5006e00f801d00fa0014362800f021e049c18a8023015a00142dd86b50b4e0144011801b022e109c000806714160df4046814900e5006e35a8025084e006a012c0230002019c4228a0a803f01f4008801d14b6060411c400f8336020c18a8013001e2eb457b91470ee601f40c0400f862a008c007807d15fa31242dc8475013604d405a80010e2a2822007c023026e00141e28c3106ee325c06d80d9001e01ca00ec19b0105004e0cd8083062a1ab4002c10f0009002e0db8024800b047c859805f000a007407b80130962026c0a3872b07de02a406e802306b60d741a7811f0336007c039800b0076263c0a88b66803f017c01183ef01b20e940be40138962026c0a38735101602bc0dd807d0032004c23f83ab0b6628fa00ec03d000b0bdc011805f06ba0d3c08f819b003a001435b813300fa009c041887700520f141bb885d003d00a63ba815d1759009e002807d00be06ec0cd834f003a2fa4417831504aa009401390bf0cc5009e02f8023015e01341ad86dd0922041c3d040258336425c4ac4005833600140418be9105e220c18b825704aa25244ae82b501f500160028315023e11d43fd9132800b008c02f819b069e007400282f70f0a208c09a400585ee066c3798005066e26bc0c08772803b0bdc6128054802f000408e4009801a00240368156801300340ab8017033604ac074800d001201cc08f80d90232056400790b2802f005c011800d06ba007482c90a301d2007e04e80bd003d003600b8023004e00740cd80730d5200a403986a90336003200ec12f003a00bc0128455027a01b403980170a72008c44381f1033608ec2508859203e19b401c4025804a008a017c01d0046005c013c0df008a216200ec15700e6005c29c8023110e07c4040806d0039003601380c1024e01cc00b85390046160c0f8806d080e00bc82c80e9084e036400f8251001e0d7400686e8805f27bc095813f0261009e01380228053008c45b802782b200dc85189ef10b100960538858803b0024071401b8206038c04e8141032100561368b5e80270c1417b8018801704f4704837f03e22432000c0250026006c005837b214a0094009801b00e2052c0da801d02aa002c1bd8029005e0e1401383830002151c50c8014805f14fc13d40298a0e429200dc013004a06d40aa801b06f2009c00e8001078a00240718029085600bc077803e805f16fc08540298322004c01281b502aa006c1ae801f003a030406f401b80c6004c01283c5024e047c004801b088e00ba00dc001036a0094009801d1b26006c762401d80d60d52009c11f1f16)) (q (ReplayFast.packedGroup 4 0xc0088019093600245af8097031d0026000800b0006004400c849b000e001485f800916ae2a540c7813b1ae10026011813706ee003445680db001206843f64003800601f4003800b0002006424d81130002063a001c00b000a000400180190896126c007c0971695000e003800b000a0004001800f06ce09b458a8b4d147616d427c86d5152e1cac39883251e4e3c8c3ad8f8f0802078c0d280ff04a6278a007c00b000a2d9c1308b5e800700040078a4303561cc43ce8b5500460ddc09b8127000212d42da84f901462a7c0658913081e000c1e083eb0209003e00280130045001e00580050002066c011800f039242dc3958f2700fa001c5b8822500c9003e000800b00220abc00c400d804624541bb81370ce620f445690a30a0e014a005c00f0046003409b8005062a0bdc000819b00161abc20f8bf111261a1c5f481090ee61dd46178163094a2bb401683f5030e20f45cb400b802a01f4002831500022fa45ca800505ee21dc3ba872d062a2fa40068015001e13d43be86890cce026c076807d0002298457e90bf05b20254023817b030e002c15e4015801a001418a8be9002e005400d4017800a003418a8be9004604dc00b80ad00022e5a00bc011000a0c545f480a109ea298a007c00d000a0c5401a81bb002e095c00782b7003a) (ReplayFast.packedGroup 1 0x606ec0058003006a00640878007060a001400080f7198e054c3958b55033200ac5a64007800a00040078b5e8007002c0028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28764 : (runProg 6 (evenMask 217) (s28764,get4 s28764 0) p28764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h88 h92 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u92 (R u80 Z1651 80) 92) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28764 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1117,Z5389,Z1117,Z1117⟩,⟨(R Z1976 u104 104),Z6066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7148 u104 104),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u12 Z161 12),Z4352,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u92 Z1349 92),Z5520,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2306 45),(R Z6356 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R Z7544 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4564 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5638,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2505 49),Z6562,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R (R Z7798 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z923,Z5248,Z923,Z923⟩,⟨(R u103 Z1808 103),(R Z5771 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2662,(R Z6772 u44 44),Z2662,Z2662⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,(R Z5432 u96 96),Z1149,Z1149⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨Z2961,Z7251,Z2961,Z2961⟩⟩,⟨⟨(R u14 Z265 14),Z4414,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u92 Z1396 92),Z5542,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2328 109),Z6414,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,(R Z7612 u44 44),Z3092,Z3092⟩⟩,⟨⟨Z555,(R Z4656 u106 106),Z555,Z555⟩,⟨(R u29 Z1568 29),Z5667,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6590,Z2522,Z2522⟩,Z3432⟩,⟨⟨Z960,Z5275,Z960,Z960⟩,⟨(R Z1840 u44 44),Z5808,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2719 113),(R Z6841 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4247,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R Z5462 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2211 u44 44),Z6182,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2997 u106 106),(R Z7325 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4487 u106 106),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1468 29),Z5576,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R Z6460 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),(R (R Z7663 u88 88) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5198,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5710 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6624 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨Z999,Z5313,Z999,Z999⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2777,Z6876,Z2777,Z2777⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4314,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5492 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3029,(R Z7503 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z408 1),(R Z4530 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z5607 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6535,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3291 128),(R Z7746 u104 104),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5225,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1757,(R Z5738 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩,⟨⟨(R Z1038 u88 88),(R (R Z5366 u96 96) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1942,Z6008,Z1942,Z1942⟩,⟨(R u103 Z2832 103),(R Z7011 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5401 u106 106),Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R Z6074 u44 44),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4366,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨(R u109 Z2315 109),(R Z6370 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3076 u28 28) u44 44),Z7552,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4595 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z5644,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6571 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R Z7810 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z928,(R Z5258 u96 96),Z928,Z928⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2670,(R Z6806 u88 88),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5442,Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z6130,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2970,(R Z7266 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z277 72),(R Z4426 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1404,(R Z5552 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2332 45),(R Z6422 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u92 Z3096 92) 128),Z7625,(R u128 (R u92 Z3096 92) 128),(R u128 (R u92 Z3096 92) 128)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4667 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5675,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),(R (R Z6602 u44 44) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩,⟨⟨Z979,Z5282,Z979,Z979⟩,⟨Z1852,Z5816,Z1852,Z1852⟩,⟨(R u56 Z2736 56),(R Z6849 u44 44),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4256,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,Z5468,Z1203,Z1203⟩,⟨Z2220,Z6200,Z2220,Z2220⟩,⟨Z3005,(R Z7341 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4502,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1473 29),Z5585,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),(R (R Z6468 u44 44) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3197 128),(R (R Z7669 u44 44) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5207,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R Z6634 u44 44),Z2574,Z2574⟩,Z3495⟩,⟨⟨Z1008,(R Z5320 u106 106),Z1008,Z1008⟩,⟨(R u109 Z1906 109),Z5980,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),Z6950,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4326 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z5498,Z1304,Z1304⟩,⟨Z2276,Z6258,Z2276,Z2276⟩,⟨Z3037,(R Z7507 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z447 65),(R Z4535 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5614,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6542 u44 44),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7752 u44 44),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5230,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u106 106),(R Z5744 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨(R u29 Z1056 29),(R Z5371 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨(R u56 Z2843 56),(R Z7017 u44 44),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,Z5411,Z1141,Z1141⟩,⟨(R (R u103 Z2026 103) u104 104),Z6084,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2934 113),(R Z7208 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4383,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1384 u28 28),(R Z5532 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3083 128),(R (R Z7571 u44 44) u88 88),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4614,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1554 29),(R Z5653 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R Z7823 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z932,(R Z5263 u96 96),Z932,Z932⟩,⟨Z1824,(R Z5797 u106 106),Z1824,Z1824⟩,⟨(R Z2677 u120 120),(R Z6819 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4225 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,Z5449,Z1170,Z1170⟩,⟨(R Z2157 u44 44),(R Z6140 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2979,(R Z7273 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z292,Z4446,Z292,Z292⟩,⟨(R u92 Z1441 92),Z5557,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6432,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7646 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),Z4686,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1604 u96 96),(R Z5688 u106 106),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2531 49),(R Z6608 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩,⟨⟨Z986,(R Z5293 u106 106),Z986,Z986⟩,⟨Z1859,(R Z5844 u106 106),Z1859,Z1859⟩,⟨(R u56 Z2748 56),(R Z6857 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4271 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,Z5475,Z1212,Z1212⟩,⟨Z2225,(R Z6207 u44 44),Z2225,Z2225⟩,⟨Z3011,(R Z7374 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z343,(R Z4514 u96 96),Z343,Z343⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5593,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6476 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,(R Z7680 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5213,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1723,(R Z5722 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R Z6643 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3505⟩,⟨⟨Z1019,Z5334,Z1019,Z1019⟩,⟨Z1925,Z5992,Z1925,Z1925⟩,⟨Z2785,(R Z6973 u88 88),Z2785,Z2785⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4332,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1328 u28 28),Z5507,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2293 u76 76),(R Z6268 u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3043,(R Z7531 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z466 14),(R Z4546 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z7771 u104 104),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩,⟨⟨Z894,Z5237,Z894,Z894⟩,⟨(R Z1788 u39 39),(R Z5751 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨(R u93 Z1082 93),Z5377,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z6036,Z1967,Z1967⟩,⟨(R u56 Z2850 56),(R Z7087 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z5422,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2042 56),Z6092,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2949,(R Z7235 u88 88),Z2949,Z2949⟩⟩,⟨⟨Z244,(R Z4395 u106 106),Z244,Z244⟩,⟨(R u92 Z1391 92),(R Z5537 u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2323 109),(R Z6402 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u92 Z3087 92),(R Z7598 u44 44),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z531,(R Z4650 u106 106),Z531,Z531⟩,⟨(R u29 Z1564 29),(R Z5660 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7844,Z3375,Z3375⟩⟩,⟨⟨Z941,Z5268,Z941,Z941⟩,⟨Z1831,Z5802,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z6823 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4236,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,(R (R Z5457 u96 96) u106 106),Z1192,Z1192⟩,⟨(R Z2162 u44 44),Z6150,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2990,(R Z7312 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z321 u8 8),Z4466,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),(R Z5569 u106 106),(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,⟨(R u109 Z2357 109),Z6442,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7655 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4722,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5700,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6616 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z992,Z5300,Z992,Z992⟩,⟨(R Z1867 u104 104),(R Z5852 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2754,(R Z6863 u44 44),Z2754,Z2754⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4294,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z5480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨Z3018,(R Z7489 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4518 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1487 93),(R Z5602 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6484 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3235 u64 64),Z7738,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5219,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1737,(R (R Z5733 u96 96) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨(R u92 Z1029 92),Z5343,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1936,(R Z6000 u104 104),Z1936,Z1936⟩,⟨(R u103 Z2827 103),(R Z6994 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3774⟩⟩,⟨⟨⟨Z141,(R Z4342 u106 106),Z141,Z141⟩,⟨(R u92 Z1344 92),(R Z5514 u106 106),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2299 45),Z6278,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R Z7540 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u12 Z475 12),(R Z4551 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),(R Z5633 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2498 49),Z6556,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,(R Z7777 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z908,Z5244,Z908,Z908⟩,⟨(R u103 Z1797 103),Z5756,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2646 56),Z6755,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3617⟩,⟨⟨Z1107,Z5384,Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z6052,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2859 56),(R (R Z7111 u44 44) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1118,(R Z5397 u106 106),Z1118,Z1118⟩,⟨(R u103 Z2015 103),Z6068,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7152 u44 44),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z4358,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1350,(R Z5521 u96 96),Z1350,Z1350⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6362,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3052,(R Z7546 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4568,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),Z5640,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6563,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R (R Z7799 u44 44) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z924,Z5249,Z924,Z924⟩,⟨(R u103 Z1809 103),(R Z5772 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2664,(R Z6794 u88 88),Z2664,Z2664⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1154,Z5434,Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,(R Z7257 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u14 Z267 14),Z4415,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1400,Z5546,Z1400,Z1400⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨(R u92 Z3093 92),(R Z7614 u44 44),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z556,(R Z4662 u106 106),Z556,Z556⟩,⟨(R u29 Z1569 29),Z5670,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨Z962,Z5276,Z962,Z962⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨(R u113 Z2720 113),Z6842,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4250,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R Z5463 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6186 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z332 72),Z4490,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1469 29),Z5578,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,(R (R Z7664 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5199,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5712 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6630 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨Z1001,(R Z5316 u96 96),Z1001,Z1001⟩,⟨(R u45 Z1879 45),Z5958,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,Z6907,Z2778,Z2778⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z5493 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨Z3031,(R (R Z7504 u88 88) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z434 65),(R Z4531 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z5608,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6536,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3293 128),(R Z7748 u44 44),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5226,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1759 u106 106),(R Z5740 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),Z6666,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3566⟩,⟨⟨Z1042,(R Z5367 u96 96),Z1042,Z1042⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨(R u103 Z2833 103),(R Z7012 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R Z5402 u106 106),Z1131,Z1131⟩,⟨(R u103 Z2022 103),Z6078,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2927 113),(R Z7181 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4370,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6372 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7559,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4598,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1535 93),Z5645,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6572 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7818 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z929,(R Z5259 u96 96),Z929,Z929⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨Z2674,(R Z6810 u104 104),Z2674,Z2674⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,(R Z5443 u96 96),Z1165,Z1165⟩,⟨(R u109 Z2128 109),Z6132,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2971,(R Z7267 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z285 72),(R Z4427 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1405,Z5553,Z1405,Z1405⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6426,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 (R u92 Z3097 92) 128),(R Z7643 u88 88),(R u128 (R u92 Z3097 92) 128),(R u128 (R u92 Z3097 92) 128)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4670 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),Z5678,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z6603 u44 44) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩,⟨⟨Z983,Z5283,Z983,Z983⟩,⟨Z1853,(R Z5840 u106 106),Z1853,Z1853⟩,⟨(R u56 Z2737 56),Z6850,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1205 56),Z5471,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2221,(R Z6202 u104 104),Z2221,Z2221⟩,⟨Z3006,(R Z7363 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4506,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1474 29),Z5586,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z6470 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3198 128),(R (R Z7670 u44 44) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5209,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5718 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6636 u44 44),Z2575,Z2575⟩,Z3498⟩,⟨⟨(R Z1011 u28 28),(R Z5329 u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5982 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u120 120),(R Z6951 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4327 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5500,Z1307,Z1307⟩,⟨Z2285,(R Z6262 u104 104),Z2285,Z2285⟩,⟨Z3038,(R Z7508 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z455,(R Z4536 u96 96),Z455,Z455⟩,⟨(R u93 Z1497 93),Z5616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2474 80),(R Z6543 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7761,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5233,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5745 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),Z6678,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩,⟨⟨(R u93 Z1070 93),(R Z5372 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,Z6018,Z1949,Z1949⟩,⟨(R u56 Z2844 56),(R Z7020 u44 44),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z5417,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6086,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2942,(R Z7215 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z221 65),Z4386,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1385 u28 28),(R Z5533 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3084 128),(R Z7572 u88 88),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u12 Z520 12),Z4615,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1555 29),(R Z5654 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6579,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7825 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z933,(R Z5265 u96 96),Z933,Z933⟩,⟨Z1825,(R Z5799 u106 106),Z1825,Z1825⟩,⟨Z2678,(R Z6820 u88 88),Z2678,Z2678⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4226 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,Z5453,Z1172,Z1172⟩,⟨(R Z2158 u44 44),(R Z6142 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2983,(R Z7275 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R Z298 u78 78),Z4450,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1443 92),Z5558,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2337 45),Z6434,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7652 u88 88) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4690,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5691 u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2532 49),(R Z6610 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨Z988,(R Z5295 u106 106),Z988,Z988⟩,⟨Z1864,(R Z5845 u106 106),Z1864,Z1864⟩,⟨(R u56 Z2749 56),(R Z6858 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4276,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 Z1214 56),Z5476,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2230,(R Z6208 u44 44),Z2230,Z2230⟩,⟨Z3012,(R Z7377 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u103 Z345 103),(R Z4515 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1484 93),(R Z5598 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R Z6478 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),(R Z7733 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5215 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1734,(R Z5723 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6646 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3506⟩,⟨⟨(R u92 Z1023 92),Z5335,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨(R Z2786 u120 120),(R (R Z6974 u88 88) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z5509,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6270,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3044,(R Z7532 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4547 u96 96),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1501 29),Z5623,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z6550,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,(R Z7773 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z904,Z5238,Z904,Z904⟩,⟨Z1789,(R Z5752 u96 96),Z1789,Z1789⟩,⟨Z2628,Z6696,Z2628,Z2628⟩,Z3614⟩,⟨⟨Z1091,Z5379,Z1091,Z1091⟩,⟨Z1968,Z6038,Z1968,Z1968⟩,⟨(R u56 Z2852 56),(R Z7099 u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z5424 u106 106),Z1146,Z1146⟩,⟨(R u56 Z2044 56),Z6094,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2950,Z7248,Z2950,Z2950⟩⟩,⟨⟨Z247,Z4398,Z247,Z247⟩,⟨(R u92 Z1393 92),(R Z5539 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2324 109),(R Z6404 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3088 92),(R (R Z7605 u44 44) u104 104),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z550,(R Z4651 u106 106),Z550,Z550⟩,⟨(R u29 Z1565 29),(R Z5661 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6586,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,Z7846,Z3382,Z3382⟩⟩,⟨⟨Z943,(R Z5270 u106 106),Z943,Z943⟩,⟨Z1834,Z5804,Z1834,Z1834⟩,⟨Z2705,(R Z6825 u88 88),Z2705,Z2705⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R Z5458 u96 96),Z1193,Z1193⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R Z2993 u106 106),(R Z7313 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4470 u96 96),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R Z5570 u106 106),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,⟨(R u109 Z2358 109),(R Z6454 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7660 u44 44) u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4726,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5701,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6618 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨Z993,Z5302,Z993,Z993⟩,⟨Z1868,Z5861,Z1868,Z1868⟩,⟨Z2768,(R Z6864 u44 44),Z2768,Z2768⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1278,(R Z5488 u106 106),Z1278,Z1278⟩,⟨Z2236,Z6216,Z2236,Z2236⟩,⟨Z3019,(R Z7493 u104 104),Z3019,Z3019⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4519 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R Z5603 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R Z6486 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,(R (R Z7741 u44 44) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),Z5220,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96)⟩,⟨Z1750,(R (R Z5735 u96 96) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3531⟩,⟨⟨(R u92 Z1030 92),Z5351,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1937,(R Z6002 u44 44),Z1937,Z1937⟩,⟨(R u103 Z2829 103),(R Z7002 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3793⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4346,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u92 Z1346 92),Z5515,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2300 45),Z6350,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3048,(R Z7541 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u14 Z478 14),Z4553,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1505 29),(R Z5635 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2500 49),Z6558,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3321,(R Z7778 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z920,Z5245,Z920,Z920⟩,⟨(R u103 Z1798 103),Z5759,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2647 56),(R Z6756 u104 104),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3618⟩,⟨⟨Z1108,Z5385,Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z6054 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7129 u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1119,(R Z5398 u106 106),Z1119,Z1119⟩,⟨(R u103 Z2016 103),(R Z6070 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2893,(R Z7153 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z173 72),Z4362,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R Z7547 u44 44),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4587,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5641,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R (R Z7800 u44 44) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z926,Z5256,Z926,Z926⟩,⟨(R u103 Z1810 103),(R Z5773 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2668,(R Z6798 u104 104),Z2668,Z2668⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4210 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R Z5436 u106 106),Z1155,Z1155⟩,⟨(R u45 Z2095 45),(R Z6122 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,(R Z7258 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u8 8),Z4417,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1401,Z5549,Z1401,Z1401⟩,⟨(R u45 Z2330 45),(R Z6418 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3094 92),(R Z7616 u44 44),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z557,(R Z4663 u106 106),Z557,Z557⟩,⟨(R u93 Z1590 93),(R Z5673 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6594,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3434⟩,⟨⟨Z967,(R Z5278 u106 106),Z967,Z967⟩,⟨Z1847,Z5810,Z1847,Z1847⟩,⟨Z2731,Z6845,Z2731,Z2731⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4251,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),Z5464,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2214 u44 44),Z6194,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3000,(R (R Z7336 u44 44) u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4494,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1470 29),Z5579,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3195 128),(R (R Z7667 u44 44) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5201 u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5714 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6631 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩,⟨⟨Z1002,Z5317,Z1002,Z1002⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5974,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z6910 u44 44),Z2779,Z2779⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5496,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R Z6246 u88 88),Z2241,Z2241⟩,⟨Z3032,(R (R Z7505 u44 44) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z441 65),(R Z4533 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R Z5610 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6538 u104 104),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3296 128),(R Z7749 u44 44),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5228 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5741 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨(R u29 Z1044 29),(R Z5368 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R Z2835 u120 120),(R Z7014 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z5407,Z1139,Z1139⟩,⟨(R (R u103 Z2024 103) u104 104),Z6080,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2928 113),(R Z7203 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4378 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1381 u28 28),Z5530,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6374 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7568 u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z517 12),Z4599,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5646,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2511 113),(R Z6574 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7819 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z930,(R (R Z5261 u96 96) u106 106),Z930,Z930⟩,⟨Z1821,Z5788,Z1821,Z1821⟩,⟨(R Z2675 u120 120),(R Z6811 u44 44),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5445,Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z6134,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2973,(R Z7269 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z286 72),(R Z4442 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1406,Z5554,Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3098 92),(R (R Z7644 u88 88) u104 104),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4671 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5679,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩,⟨⟨Z984,Z5284,Z984,Z984⟩,⟨Z1854,(R Z5841 u106 106),Z1854,Z1854⟩,⟨Z2742,Z6853,Z2742,Z2742⟩,Z3718⟩⟩,⟨⟨⟨Z87,Z4262,Z87,Z87⟩,⟨(R u56 Z1208 56),Z5472,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2223,(R Z6204 u104 104),Z2223,Z2223⟩,⟨Z3007,(R (R Z7370 u44 44) u104 104),Z3007,Z3007⟩⟩,⟨⟨Z340,Z4510,Z340,Z340⟩,⟨(R u29 Z1476 29),(R Z5587 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6472 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 Z3199 128),(R Z7673 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z724,(R Z5211 u96 96),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5719 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6638 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩,⟨⟨(R u92 Z1017 92),Z5330,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5984 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),(R Z6952 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4330,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,Z5501,Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6266 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3041,(R Z7523 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z459,(R Z4542 u96 96),Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z5618 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6546,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z7769 u44 44) u104 104),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5234,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z5746 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩,⟨⟨(R u93 Z1076 93),Z5373,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨(R u56 Z2846 56),Z7029,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R Z5420 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6088,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2946,(R (R Z7231 u44 44) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z226 65),Z4387,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1388 92),(R (R Z5535 u96 96) u106 106),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u92 Z3085 92) 128),(R Z7573 u88 88),(R u128 (R u92 Z3085 92) 128),(R u128 (R u92 Z3085 92) 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4618,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1556 29),(R Z5657 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R Z7830 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z934,(R Z5266 u96 96),Z934,Z934⟩,⟨Z1828,(R Z5800 u106 106),Z1828,Z1828⟩,⟨(R Z2679 u120 120),(R (R Z6821 u88 88) u104 104),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4227 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R Z5454 u96 96),Z1186,Z1186⟩,⟨(R Z2159 u44 44),Z6146,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2985,Z7285,Z2985,Z2985⟩⟩,⟨⟨Z300,Z4458,Z300,Z300⟩,⟨(R u92 Z1448 92),(R Z5566 u106 106),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6436,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7653 u44 44) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4702,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5692 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6612 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨Z989,(R Z5296 u106 106),Z989,Z989⟩,⟨(R Z1865 u104 104),(R Z5846 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2750 56),(R Z6860 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4277,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 Z1216 56),Z5478,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2231,Z6210,Z2231,Z2231⟩,⟨Z3015,(R Z7379 u44 44),Z3015,Z3015⟩⟩,⟨⟨(R u103 Z346 103),(R Z4516 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1485 93),(R Z5599 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R Z6480 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3233 u64 64),(R Z7734 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z5216,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,(R Z5724 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6647 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3512⟩,⟨⟨(R u92 Z1024 92),Z5338,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨Z2787,(R (R Z6975 u44 44) u88 88),Z2787,Z2787⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4335,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1335 92),(R Z5510 u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2297 45),Z6272,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7534,Z3045,Z3045⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4549 u96 96),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1502 29),Z5624,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6552,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,(R Z7774 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z906,(R Z5240 u106 106),Z906,Z906⟩,⟨(R Z1791 u39 39),(R Z5754 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2637,(R Z6724 u44 44),Z2637,Z2637⟩,Z3615⟩,⟨⟨Z1095,Z5380,Z1095,Z1095⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R u56 Z2853 56),(R Z7100 u44 44),(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4190,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z5425,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2047 56),Z6096,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2958,(R Z7249 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z255 14),Z4402,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1394 92),(R Z5540 u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2325 109),Z6410,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3089 128),(R Z7606 u104 104),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z551,(R Z4654 u106 106),Z551,Z551⟩,⟨(R u29 Z1566 29),(R Z5662 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6587,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3384⟩,⟨⟨Z957,Z5272,Z957,Z957⟩,⟨Z1837,Z5805,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4243,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),(R Z5459 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨Z2994,Z7318,Z2994,Z2994⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4474,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R Z5571 u106 106),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u109 Z2363 109),(R Z6456 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R (R Z7661 u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4730,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5707,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6620 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩,⟨⟨Z995,Z5305,Z995,Z995⟩,⟨(R Z1869 u104 104),Z5862,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2769,(R Z6865 u44 44),Z2769,Z2769⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z5489 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨Z3026,(R Z7494 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4526 u96 96) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5605 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6488 u88 88),Z2435,Z2435⟩,⟨(R u128 Z3242 128),(R Z7742 u104 104),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z830,Z5221,Z830,Z830⟩,⟨Z1751,(R (R Z5736 u96 96) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩,⟨⟨Z1031,(R Z5363 u96 96),Z1031,Z1031⟩,⟨Z1940,(R Z6004 u44 44),Z1940,Z1940⟩,⟨(R u103 Z2830 103),Z7004,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4348,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u92 Z1347 92),Z5516,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2302 45),Z6352,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3049,(R Z7542 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4556,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5636 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2502 49),Z6559,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3325,Z7789,Z3325,Z3325⟩⟩,⟨⟨Z921,Z5246,Z921,Z921⟩,⟨Z1799,Z5760,Z1799,Z1799⟩,⟨Z2648,(R Z6757 u44 44),Z2648,Z2648⟩,Z3619⟩,⟨⟨Z1111,Z5387,Z1111,Z1111⟩,⟨(R Z1974 u104 104),(R Z6056 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7130 u44 44),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,(R Z5400 u106 106),Z1121,Z1121⟩,⟨(R u103 Z2019 103),(R Z6072 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R Z7154 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4363,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1360,(R Z5525 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7550 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z512,(R Z4594 u106 106),Z512,Z512⟩,⟨(R u93 Z1531 93),Z5642,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6570 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R Z7801 u44 44) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z927,Z5257,Z927,Z927⟩,⟨Z1815,Z5780,Z1815,Z1815⟩,⟨Z2669,Z6800,Z2669,Z2669⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4211 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,Z5441,Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R Z6124 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,(R (R Z7265 u44 44) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z276 72),Z4422,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1403,Z5550,Z1403,Z1403⟩,⟨(R u45 Z2331 45),(R Z6420 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3095 128),Z7618,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z558,(R Z4666 u106 106),Z558,Z558⟩,⟨(R u93 Z1591 93),Z5674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6595,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3436⟩,⟨⟨Z968,Z5279,Z968,Z968⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,⟨Z2734,(R Z6848 u104 104),Z2734,Z2734⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R Z5466 u106 106),Z1200,Z1200⟩,⟨Z2217,Z6198,Z2217,Z2217⟩,⟨Z3004,(R Z7337 u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u72 Z334 72),Z4496,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1472 29),Z5580,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),(R (R Z6466 u44 44) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3196 128),(R (R Z7668 u44 44) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5206,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6632 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩,⟨⟨Z1005,Z5318,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5978,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z6925 u44 44),Z2780,Z2780⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5497,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2273,Z6254,Z2273,Z2273⟩,⟨Z3035,(R Z7506 u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z446 65),(R Z4534 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5612,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6540 u104 104),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3302 128),(R Z7751 u44 44),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5229,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z5742 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R u29 Z1050 29),(R Z5370 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u56 Z2841 56),(R Z7016 u44 44),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),Z6082,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2933 113),(R Z7207 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4382,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1383 u28 28),Z5531,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3079 128),(R (R Z7570 u88 88) u104 104),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u12 Z518 12),Z4611,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1553,Z5652,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6575 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,(R Z7820 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z931,(R Z5262 u96 96),Z931,Z931⟩,⟨Z1822,(R Z5796 u106 106),Z1822,Z1822⟩,⟨(R Z2676 u120 120),Z6812,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4219,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1169,Z5448,Z1169,Z1169⟩,⟨Z2156,(R Z6138 u104 104),Z2156,Z2156⟩,⟨Z2976,(R Z7272 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z289 72),(R Z4443 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,Z5556,Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z6430,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7645 u44 44) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4682,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),(R Z5687 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z6606 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨Z985,(R Z5292 u106 106),Z985,Z985⟩,⟨Z1858,(R Z5842 u106 106),Z1858,Z1858⟩,⟨(R u56 Z2745 56),(R (R Z6856 u44 44) u104 104),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R Z4270 u96 96),Z88,Z88⟩,⟨(R u56 Z1210 56),(R Z5474 u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2224,(R Z6206 u44 44),Z2224,Z2224⟩,⟨Z3009,(R Z7372 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u103 Z342 103),(R Z4513 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1477 29),Z5589,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),(R Z6474 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,(R Z7674 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5212,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1712,(R Z5720 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6639 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3501⟩,⟨⟨Z1018,(R Z5333 u106 106),Z1018,Z1018⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z6959 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4331,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,Z5502,Z1327,Z1327⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6267 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3042,(R Z7524 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4543 u96 96),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1499 93),Z5619,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6547,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R Z7770 u104 104),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨Z883,(R Z5236 u96 96),Z883,Z883⟩,⟨(R Z1787 u39 39),(R Z5750 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),Z6683,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3595⟩,⟨⟨(R u93 Z1077 93),(R Z5375 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u56 Z2847 56),(R Z7045 u104 104),(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z5421,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),Z6090,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2947,(R Z7232 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z232 65),Z4388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1390 92),(R Z5536 u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2322 109),Z6394,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3086,(R Z7590 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z524,Z4619,Z524,Z524⟩,⟨(R u29 Z1557 29),(R Z5658 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6582,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,Z7835,Z3373,Z3373⟩⟩,⟨⟨Z936,(R Z5267 u96 96),Z936,Z936⟩,⟨Z1830,(R Z5801 u106 106),Z1830,Z1830⟩,⟨(R Z2680 u120 120),(R (R Z6822 u44 44) u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4230,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R Z5455 u96 96),Z1187,Z1187⟩,⟨(R Z2160 u44 44),Z6148,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2987,(R Z7308 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z314,Z4462,Z314,Z314⟩,⟨(R u92 Z1454 92),(R Z5567 u106 106),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6438,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7654 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4706,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5697,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6614 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨Z990,(R Z5297 u106 106),Z990,Z990⟩,⟨(R Z1866 u104 104),(R Z5851 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2751,(R Z6861 u104 104),Z2751,Z2751⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4280,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1219 56),Z5479,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2233,Z6212,Z2233,Z2233⟩,⟨Z3016,Z7390,Z3016,Z3016⟩⟩,⟨⟨(R u72 Z380 72),(R Z4517 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1486 93),(R (R Z5601 u96 96) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6482 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),Z7735,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,Z5217,Z776,Z776⟩,⟨Z1736,(R (R Z5732 u96 96) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3527⟩,⟨⟨Z1025,Z5339,Z1025,Z1025⟩,⟨Z1934,(R Z5998 u104 104),Z1934,Z1934⟩,⟨(R u56 Z2796 56),(R Z6977 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,Z5512,Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z6274,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3046,(R (R Z7539 u44 44) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4550 u96 96),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5632 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2497 49),Z6554,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R Z7776 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z907,Z5242,Z907,Z907⟩,⟨(R u103 Z1796 103),Z5755,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2645 56),Z6754,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3616⟩,⟨⟨Z1101,(R Z5383 u106 106),Z1101,Z1101⟩,⟨(R Z1971 u104 104),Z6050,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2856 56),(R (R Z7110 u88 88) u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5426,Z1148,Z1148⟩,⟨(R (R Z2052 u8 8) u39 39),Z6106,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2959,(R Z7250 u44 44),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z256 14),Z4404,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u92 Z1395 92),(R Z5541 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2326 109),Z6412,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u92 Z3091 92) 128),(R Z7608 u104 104),(R u128 (R u92 Z3091 92) 128),(R u128 (R u92 Z3091 92) 128)⟩⟩,⟨⟨Z554,(R Z4655 u106 106),Z554,Z554⟩,⟨(R u29 Z1567 29),(R Z5665 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3385⟩,⟨⟨Z959,Z5274,Z959,Z959⟩,⟨(R Z1839 u44 44),Z5806,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2713 113),(R Z6840 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),(R Z5461 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2210 u44 44),Z6178,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2996 u106 106),(R Z7320 u88 88),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4486 u106 106),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),Z5574,(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,⟨(R u45 Z2383 45),(R Z6458 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),(R (R Z7662 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5197 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6622 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩,⟨⟨Z996,Z5312,Z996,Z996⟩,⟨(R Z1870 u104 104),Z5868,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2770,(R Z6867 u44 44),Z2770,Z2770⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4310,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z5491 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z6224,Z2238,Z2238⟩,⟨Z3028,Z7495,Z3028,Z3028⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4527 u96 96) u106 106),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),(R Z5606 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6534,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3263,(R Z7745 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5224 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R (R Z5737 u96 96) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6662,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3559⟩,⟨⟨(R u92 Z1035 92),(R Z5364 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1941,Z6006,Z1941,Z1941⟩,⟨Z2831,(R (R Z7009 u44 44) u104 104),Z2831,Z2831⟩,Z3799⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4350,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u92 Z1348 92),Z5518,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2303 45),(R Z6354 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3050,(R Z7543 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4563 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1507 29),(R Z5637 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2504 49),Z6560,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3326,(R (R Z7797 u44 44) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z922,(R Z5247 u96 96),Z922,Z922⟩,⟨Z1800,(R Z5769 u106 106),Z1800,Z1800⟩,⟨Z2652,Z6758,Z2652,Z2652⟩,Z3620⟩,⟨⟨Z1114,Z5388,Z1114,Z1114⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7145 u44 44) u104 104),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28764 ok28764)
