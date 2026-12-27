import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s32191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 963864888726962220) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758963909) (lf 1062934733740933134) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 140753461493782) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 878307491057238046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452175) (lf 6715425577628246376478) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 140748629696550) (lf 59928820162573) (lf 59928820162573)) (node (lf 24696946768) (lf 1044936279626022948) (lf 24696946768) (lf 24696946768))) (node (node (lf 12013723795) (lf 963877535526600768) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 666607513789169672) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224555201) (lf 1071971073677459524) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48930482233365) (lf 8264916047727113371672) (lf 48930482233365) (lf 48930482233365)) (node (lf 1400987) (lf 8265105214304626065460) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 130851413426190) (lf 1728715) (lf 1728715)) (lf 3350935))) (node (node (node (lf 1597587) (lf 107212853936152) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1008905283047260212) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1130517865746268182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 972878680487821344) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 112155286634531) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 7527172388865490616350) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664461493) (lf 1108016361223667748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876933) (lf 1008918479804039244) (lf 10268876933) (lf 10268876933)) (node (lf 3825655861) (lf 9298059827641410191404) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 130851010773000) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 1153040265150922822) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 7084369463003828371480) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091061) (lf 9298122883533751631926) (lf 16980091061) (lf 16980091061)) (node (lf 1810589) (lf 6789077440436839301140) (lf 1810589) (lf 1810589)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 10940022824) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 1135017067730141256) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 15570526240) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638233288) (lf 130855171833888) (lf 15638233288) (lf 15638233288))) (node (node (lf 11611119757) (lf 963877534184423468) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740181) (lf 963865983540641832) (lf 101716973740181) (lf 101716973740181)) (node (lf 794705) (lf 1130533262801600592) (lf 794705) (lf 794705)) (node (lf 1112522164304265398) (lf 1108016361357885478) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879251) (lf 864776900563173400) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 8264961095818015064110) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1153022668803866632) (lf 48934106505241) (lf 48934106505241)) (node (lf 3473695) (lf 1071986467645784144) (lf 3473695) (lf 3473695))) (node (node (lf 990878240020267148) (lf 8265060162915189489688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 8265105227498765598796) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 1044943975133790228) (lf 123710025179345) (lf 123710025179345)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 112163273539660) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 6641602572536254922782) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1130533259848810532) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 15973810208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 963869282075697204) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 1008916274136809512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 17181769883) (lf 14564352197) (lf 14564352197)) (node (lf 1711436585663037500) (lf 1062977067757174840) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7896026205551489900690) (lf 774702701744554008) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 7379517383576880857140) (lf 516123) (lf 516123)) (node (lf 123709622395033) (lf 1071986462813945864) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391789) (lf 1108015266275442796) (lf 3391789) (lf 3391789))) (node (node (lf 53328528793625) (lf 94568469332008) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559293) (lf 138004682309640) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 7969741119849947774998) (lf 1876163) (lf 1876163)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 819750800162471982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 85222083526676) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 127554354970656) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 963857187447791646) (lf 10268778631) (lf 10268778631)) (node (lf 16040452263) (lf 7896017198347805163550) (lf 16040452263) (lf 16040452263)) (node (lf 100344827885064449117683724) (lf 138004280049720) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852679251) (lf 1044943976207532068) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243022086067363858) (lf 1135012670153392192) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 105015642742935) (lf 7084369473998944649260) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 675614713043927048) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304157438144) (lf 1062977068562481220) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31338296188937) (lf 7379481339386699038744) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362575925) (lf 7527136373262611120182) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1071947980309053454) (lf 1663131) (lf 1663131)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 864774695835664408) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 918834390011314230) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 130852286808086) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 140749836845088) (lf 16577847527) (lf 16577847527))) (node (node (lf 1207006482449645572) (lf 123158389325864) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16308953267) (lf 7896125284738862252062) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 140754334285892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 8707691956389057855526) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 1008923970718318659) (lf 12147990677) (lf 12147990677)) (node (lf 3825655849) (lf 8265105209906579554348) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1044925282630533128) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 140753059233862) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 8264961083723387158552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 891794094777696276) (lf 15101321431) (lf 15101321431)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 107214061928494) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1008923974744932438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 16846274592) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 972891874627551264) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093893) (lf 1135001672419401772) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 1008905279020367912) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 140754334384208) (lf 6510223433) (lf 6510223433)) (node (lf 7986683961) (lf 1153030368606601272) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615582834823) (lf 1008892088639291416) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 8265006131814288850990) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 1044943974328483848) (lf 6510288921) (lf 6510288921)) (node (lf 3244321) (lf 1062977069904658520) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 9298167903037351002136) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 130857454174228) (lf 141302345474265) (lf 141302345474265)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 123156242333792) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 7527046288075924013086) (lf 12684992653) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 140748495478820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 130857722282016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171593) (lf 1135006070465912884) (lf 1171593) (lf 1171593)) (node (lf 65424767508519) (lf 1008923970718318632) (lf 65424767508519) (lf 65424767508519)) (node (lf 14161584277) (lf 140754334613612) (lf 14161584277) (lf 14161584277)) (node (lf 141304224719085) (lf 140753059119160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 900803493189976088) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 9297978767246163886132) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 882782497342226444) (lf 761883) (lf 761883)) (node (lf 3359023) (lf 1108019664321953908) (lf 3359023) (lf 3359023))) (node (node (lf 10625756967207516225560) (lf 105563585773608) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 581699) (lf 85221546655756) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1071964473520586774) (lf 1892547) (lf 1892547)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 963865988238589998) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1130517865612050452) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 828753594659684384) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 1134996726899245086) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 7527091324072197799966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 130854233006136) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 1153040262869221412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 963880277192015939) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1071939183813246984) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 9076861041537218084932) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210772) (lf 9297942723055982067736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 7527172402059630149686) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1071971070053580814) (lf 8389402717) (lf 8389402717)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 918817891968114712) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 900825489059938368) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 91269867290656) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 127556502716448) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 810742501865848876) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 9298167906335885885470) (lf 31339638464533) (lf 31339638464533)) (node (lf 183623811121166) (lf 130855172530246) (lf 183623811121166) (lf 183623811121166)) (node (lf 7986667575) (lf 1044953871946547238) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 1135030259721961539) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 7527082325669036064814) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 1044926382142177288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 1153056757825585222) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850667656) (lf 7896071238244798824472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 532543) (lf 9298077853035035983936) (lf 532543) (lf 532543)) (node (lf 53332555800657) (lf 140747420729364) (lf 53332555800657) (lf 53332555800657)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 105563585773603) (lf 1006706695) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 783713199668396062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013061) (lf 17181138976) (lf 119311039013061) (lf 119311039013061)) (node (lf 8389501005) (lf 1107999865461932064) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154370575) (lf 963877534318641198) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 1008906378532012072) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 138004682965080) (lf 15101206729) (lf 15101206729)) (node (lf 1693418338862694456) (lf 9076734934150581715000) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118208171532435) (lf 6420178589958019465240) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897432) (lf 8265042160611307880494) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564384969) (lf 1153035862943596552) (lf 14564384969) (lf 14564384969)) (node (lf 3326245) (lf 140753059381336) (lf 3326245) (lf 3326245))) (node (node (lf 10551816850382935736334) (lf 810734804814692382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 747682759421771784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 828744798566613014) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 138548935098435) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 6641611579735509680158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 972868789379727398) (lf 630859) (lf 630859)) (node (lf 16040935654) (lf 17181818912) (lf 16040935654) (lf 16040935654))) (node (node (lf 1712269) (lf 1008906378532118582) (lf 1712269) (lf 1712269)) (node (lf 93696104730989123407855638) (lf 7379481350381815316524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 17181818907) (lf 14564237461) (lf 14564237461)) (node (lf 9445872513900345000124) (lf 1108016362565845048) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945346069) (lf 1134990677302902808) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 8265006135112823734324) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1107962482066194444) (lf 1810643) (lf 1810643)) (node (lf 3522863) (lf 9076897092324469669996) (lf 3522863) (lf 3522863))) (node (node (lf 1368227) (lf 123155772080168) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 138004279689228) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1044953870872805398) (lf 1925283) (lf 1925283)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 864790094971142196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 130852286791700) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1107976775717404704) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 95668450738216) (lf 1006739467) (lf 1006739467)) (node (lf 1581229) (lf 7527136360068471586846) (lf 1581229) (lf 1581229)) (node (lf 130306155323589) (lf 1130522266879852612) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980549875) (lf 1108013062688784420) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 1135017070347386952) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713690646) (lf 828737101985218568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3482023) (lf 1071971073811677254) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507029) (lf 7527082313574408159256) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559197) (lf 7896125297933001785398) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 9076861011850404134926) (lf 16980386013) (lf 16980386013)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1134990677303123992) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 1135012669683630144) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 108862053597216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249700) (lf 140750642249760) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479093899) (lf 900827139401121836) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 1008900880973791272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 1130522267685158992) (lf 6510223437) (lf 6510223437)) (node (lf 135805189939383) (lf 130857454321702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84022336846697872777953286) (lf 774704908015599640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953443865) (lf 7084369475098456277038) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348809) (lf 7969822176946659196936) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375385) (lf 1153040265822011472) (lf 3375385) (lf 3375385))) (node (node (lf 1302683) (lf 7896107267041817853976) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8265060189303468556360) (lf 4228243487) (lf 4228243487)) (node (lf 12986944727638820388896) (lf 9076626827968315326484) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 109961632350275) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 918821190502776862) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502109321) (lf 972867689868099620) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 130856379940896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480967) (lf 864790088998453300) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 1008911876090232872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990867) (lf 15973810331) (lf 1990867) (lf 1990867)) (node (lf 2056435) (lf 1071975470918729784) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 7526983234382605828120) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 8265105211006091182126) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 1062977064535949320) (lf 119311441666201) (lf 119311441666201)) (node (lf 3309863) (lf 1108016364713328728) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459926) (lf 918821195871780894) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187618913452064) (lf 138004279656456) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 106994141370981130044981282) (lf 130851950297110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539297))) (node (node (node (lf 1122313) (lf 810734798842003486) (lf 1122313) (lf 1122313)) (node (lf 1360112928808026126) (lf 7527055295275178770462) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1053954476615417994) (lf 1130533259983028262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 1044926384021225508) (lf 16040902830) (lf 16040902830))) (node (node (lf 5570224147) (lf 900827140743299136) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 9297942734051098345516) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691524) (lf 140753998102555) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 25636552766) (lf 1044943978355015748) (lf 25636552766) (lf 25636552766))) (node (node (lf 31337759301641) (lf 7084324427007554584600) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 8265042163909842763828) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 130857454108684) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 29140078370853) (lf 819749700650844204) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 698139315632504846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 1108013061749260310) (lf 1876069) (lf 1876069)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1008900885000749100) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 130852286742542) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 747687700647411744) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 900806791725080606) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452267) (lf 7084360459103108497438) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 140754334040102) (lf 59928551661581) (lf 59928551661581)) (node (lf 3014736) (lf 8707691955289546227748) (lf 3014736) (lf 3014736))) (node (node (lf 14161207443) (lf 1008911876090232867) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854576788) (lf 6789068426640514777096) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17249042656) (lf 1044953873959813188) (lf 17249042656) (lf 17249042656))) (node (node (lf 31337759285257) (lf 9297933715856727310360) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 9298122882434240004148) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1107963581577822222) (lf 2056403) (lf 2056403)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 711652308504789016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1135006072613863476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 127553751924758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 127555697311776) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 112163272884264) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7896107270340352737310) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 138004682801220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549813) (lf 140753461608484) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957909) (lf 1135019267223158860) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558569) (lf 7896125292435443646508) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 1107960283042938888) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1062977068696698950) (lf 3227913) (lf 3227913))) (node (node (lf 119307280490633) (lf 7379517368183718068248) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 9298167919530025418806) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 7969669061156398088212) (lf 16980353229) (lf 16980353229)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 94568940011564) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 963882480913006668) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 16846225440) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1098987168514752544) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 1008900885470511148) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025331) (lf 1008901980485435432) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 138004682899536) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805122822326) (lf 140753461624870) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 87421443301511) (lf 900805697582202904) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 7379562416274619760686) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 1044942874816839688) (lf 5973401625) (lf 5973401625)) (node (lf 3490079) (lf 9076861048134287851600) (lf 3490079) (lf 3490079))) (node (node (lf 990895282651873428) (lf 9298077831044803428376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 9298122895628379537484) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 1071965572898013204) (lf 141302345490649) (lf 141302345490649)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 117658684194902) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 6715389548831227346974) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906121) (lf 130852889853979) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 134155988795424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 963877534721294388) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 963882476215304232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449555) (lf 17181925608) (lf 16443449555) (lf 16443449555)) (node (lf 1711436585662906428) (lf 130857454469176) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7896026202252887867526) (lf 810731499300388888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 7527091336166825705524) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 9076861008551869251592) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3440941) (lf 140753327947884) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293663) (lf 95667980976168) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559289) (lf 140747891343368) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1044936278686498838) (lf 1876131) (lf 1876131)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 864786796436258862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931077) (lf 882790749048438804) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 130852889853984) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 963877533244899358) (lf 13490004103) (lf 13490004103)) (node (lf 12819226767) (lf 8264952079822667284510) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 1062950677531951160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 1044949473765752868) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243022086067363844) (lf 1135012667535679552) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 6789077433839769534472) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248813248) (lf 130857454567492) (lf 17248813248) (lf 17248813248))) (node (node (lf 48930482233353) (lf 7527055291976643887128) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575917) (lf 7896071254737473241142) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1044936278149627918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 963870386285101110) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 140747891458070) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 891820483057057824) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 138549404860456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 127556637646918) (lf 5436399631) (lf 5436399631)) (node (lf 974963) (lf 1071957877524463654) (lf 974963) (lf 974963))) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 3825655833) (lf 9298122878036193493036) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 8707601867903835865096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 1071986466974695494) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 9297978751853001097240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 9298059838636526469184) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 972858889278324756) (lf 15101321375) (lf 15101321375)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 98966986522676) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1135024764311535702) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 134150821412896) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 127557308121120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 1135014320024813612) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859493557) (lf 1135006070465789992) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 127557845606488) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852466233) (lf 1044949475107930168) (lf 7852466233) (lf 7852466233))) (node (node (lf 118207768879239) (lf 1134992878205894680) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897460) (lf 9298023799943902789678) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973286937) (lf 1153030365385375752) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 130857454731352) (lf 3178789) (lf 3178789))) (node (node (lf 18144022421519) (lf 86871887904798) (lf 18144022421519) (lf 18144022421519)) (node (lf 864796144030826654) (lf 698140414741495816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474257) (lf 1108013061615042580) (lf 141302345474257) (lf 141302345474257)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 123155772080195) (lf 10134610055) (lf 10134610055)) (node (lf 15906349229) (lf 7895981169550786134046) (lf 15906349229) (lf 15906349229)) (node (lf 8560262138234951729288) (lf 140754334023716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930401964) (lf 140753326932000) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1712271) (lf 864791194952532022) (lf 1712271) (lf 1712271)) (node (lf 65424767508503) (lf 1135030259721961512) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482329) (lf 135255903092763) (lf 16443482329) (lf 16443482329)) (node (lf 141304224719037) (lf 1071986466035171384) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143619768341) (lf 918817891967893528) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548467) (lf 7379562419573154644020) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 936825693675978764) (lf 680011) (lf 680011)) (node (lf 3408175) (lf 140753999036534) (lf 3408175) (lf 3408175))) (node (node (lf 303139) (lf 109961632350248) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1130517865075179532) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1044943975268007958) (lf 1892515) (lf 1892515)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 25841275035655) (lf 1008901984512376878) (lf 25841275035655) (lf 25841275035655)) (node (lf 5839069255) (lf 127553751908372) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 891803990382395424) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490135177) (lf 1134993975838007326) (lf 13490135177) (lf 13490135177)) (node (lf 12953444525) (lf 8264961087021922041886) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323595) (lf 138004682702904) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 1062977066414997540) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 963880284506996808) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 7527136367765052981292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419557713788998) (lf 1153003977105915912) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3350935) (lf 140753461870660) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107194376) (lf 6715425574329711493144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1153040261392826382) (lf 8389369933) (lf 8389369933)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 963853888912908312) (lf 4630618117) (lf 4630618117)) (node (lf 1333096278779019300) (lf 918839887569453120) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 48933703852101) (lf 101165472088096) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1062957271447273504) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 819749701120606252) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864357) (lf 864785690750451752) (lf 64325255864357) (lf 64325255864357)) (node (lf 183623408467982) (lf 138004682817606) (lf 183623408467982) (lf 183623408467982)) (node (lf 7986896951) (lf 9002983976757023670310) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836387863) (lf 1135030264486920288) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 7896017207143898185774) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061472918) (lf 8707610875103090622472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195157) (lf 1044953874765119568) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850651272) (lf 8265006119719660945432) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 8265105220901695832128) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800609) (lf 6789140490831622602772) (lf 53332555800609) (lf 53332555800609)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 105564056289344) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 819741997224230942) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 17181925408) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389500973) (lf 140751447654432) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961448981879698046982) (lf 1008901980485607470) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 1135007169977434152) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 140754334449752) (lf 123159329734856) (lf 123159329734856)) (node (lf 206716105588792) (lf 1153035866164822072) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 118209782145171) (lf 6641539518842936737816) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532881048) (lf 9298059828740921819182) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564384921) (lf 1044953869933281288) (lf 14564384921) (lf 14564384921)) (node (lf 3162407) (lf 1071986468182655064) (lf 3162407) (lf 3162407))) (node (node (lf 105014031999119) (lf 819742004069449758) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568160) (lf 828747552714588168) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942032) (lf 891795194289324054) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 138551552606332) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 127554490163238) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 1108019656671526944) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1712265) (lf 1135007172595253302) (lf 1712265) (lf 1712265)) (node (lf 93696104730988573316399126) (lf 7527055302971760164908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443449493) (lf 17181925614) (lf 16443449493) (lf 16443449493)) (node (lf 9445872513899808129212) (lf 140753461772344) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143619768329) (lf 6420241640352802766872) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 9298023803242437673012) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1071957875779633164) (lf 1810635) (lf 1810635)) (node (lf 3391797) (lf 140753864867956) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 138548935098408) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1062934733606715404) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1071975468637028374) (lf 1990851) (lf 1990851)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 900818891990171700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 138004682407956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 140748628738080) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 107214061027368) (lf 9597722763) (lf 9597722763)) (node (lf 12886327468) (lf 7896071241543333707806) (lf 12886327468) (lf 12886327468)) (node (lf 114912724033677) (lf 127556503429188) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664576181) (lf 140753058955300) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339658901) (lf 963882476215304259) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 7527172396562072010796) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 891787497707929608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 7896017195049270280216) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 8265060179407863906358) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 1153051256509267982) (lf 15101304989) (lf 15101304989)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 89620802142238) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 918844285615964232) (lf 3154468875) (lf 3154468875)) (node (lf 12101460473106039095364) (lf 114359611818016) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108541542600) (lf 936857579513495584) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537246853) (lf 918828892922937388) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 1135001672419213352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663629) (lf 127557308735568) (lf 663629) (lf 663629)) (node (lf 135805928259798) (lf 140753058971686) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517546404981246148614) (lf 783712107270357016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543145) (lf 7379517380278345973806) (lf 4362543145) (lf 4362543145)) (node (lf 6510288983) (lf 1044936277746974728) (lf 6510288983) (lf 6510288983)) (node (lf 3424537) (lf 130857454665808) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 8265042148516679974936) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 9298077857433082495048) (lf 516143) (lf 516143)) (node (lf 1585320401323098144) (lf 1153022669609173012) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408215))) (node (node (node (lf 4764852231) (lf 109964250284104) (lf 4764852231) (lf 4764852231)) (node (lf 11611234469) (lf 1008893184392364062) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 127554355945508) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 1098997064119549984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222791) (lf 900818886352986164) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1135012667535654952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 16846274792) (lf 1728659) (lf 1728659)) (node (lf 2056427) (lf 9002983986652628320312) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145159) (lf 7895918115857467949080) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 9298122879135705120814) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 130857454075912) (lf 15101272265) (lf 15101272265)) (node (lf 3375401) (lf 140753462034520) (lf 3375401) (lf 3375401))) (node (node (lf 999903581552459918) (lf 963857192145567774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575609) (lf 1062934733338279944) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1107967979624333334) (lf 1892581) (lf 1892581)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 878300893987373086) (lf 40134926082057) (lf 40134926082057)) (node (lf 1360121175480811534) (lf 7895990176750040891422) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 1679437) (lf 138004682555430) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 8707610890496253411364) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 6715425585324827770924) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 140754334695542) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 25636552766) (lf 1071965576119238724) (lf 25636552766) (lf 25636552766))) (node (node (lf 48929945346057) (lf 7379472332187444281368) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 7896125296833490157620) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 140753058758668) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 864785696924631084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 936833944174329870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 140753058840598) (lf 7315693637) (lf 7315693637)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 1135001674567352364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 138004682358798) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 828752495148040224) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083657170950) (lf 900827138461597726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226791) (lf 7379508364282998194206) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 1130517868027969592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 24696946768) (lf 1071957877390245924) (lf 24696946768) (lf 24696946768))) (node (node (lf 7748434236364146507923) (lf 1008911876090257472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 17249042624) (lf 1071975471724036164) (lf 17249042624) (lf 17249042624))) (node (node (lf 48929945329673) (lf 6641611576436974796824) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 9298167918430513791028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 140747018076174) (lf 1728667) (lf 1728667)) (lf 3408193))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 864791194482769974) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 138004279771158) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 130854232195104) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 117653516083240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 8265042151815214858270) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1130538759554515012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 7674674288259443916838) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 1135019264605519939) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 8265060173910305767468) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 140746615422984) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 130857454583878) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007061) (lf 7527091320773662916632) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 7527172407557188288576) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1153003977911222292) (lf 14832738461) (lf 14832738461)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 94568469520428) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 1008918477186793548) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 129752774836256) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726091) (lf 1107994367903711264) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 1008900880973979692) (lf 13758734477) (lf 13758734477)) (node (lf 99517816152213) (lf 1135002771930857512) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 1130537660848177232) (lf 5436448841) (lf 5436448841)) (node (lf 7986913369) (lf 1071965575313932344) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985504407) (lf 918820096091717656) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 7527136368864564609070) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 1071964472581062664) (lf 6510288969) (lf 6510288969)) (node (lf 3522847) (lf 1153051260938453072) (lf 3522847) (lf 3522847))) (node (node (lf 990895282651873420) (lf 8265105198911463276568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 9298167931624653324364) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 1044949472692011028) (lf 141302345490641) (lf 141302345490641)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 117658213859395) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 7084324430306089467934) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769540) (lf 1098968479434702884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135037413930598604) (lf 135255500439584) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171597) (lf 1008905279020490804) (lf 1171597) (lf 1171597)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 14564352149) (lf 130857722667116) (lf 14564352149) (lf 14564352149)) (node (lf 1711436585126035516) (lf 1099005864776204344) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7896026205551489900678) (lf 819738698689347608) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417819) (lf 7896026217641687826484) (lf 417819) (lf 417819)) (node (lf 761939) (lf 1153051256106614792) (lf 761939) (lf 761939)) (node (lf 3457325) (lf 135255904026742) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293657) (lf 98966515908648) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1071957876450721814) (lf 1925351) (lf 1925351)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 900815593455288366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 891797948303196180) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 1107975676205760544) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 1008895937332641822) (lf 10268778629) (lf 10268778629)) (node (lf 16040583343) (lf 7084369466302363254814) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 1130533261190987832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 1071971071529975844) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 918844280247222339) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 7527091331768779194412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 7305586267904576503816) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304157438144) (lf 1108013064836268100) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092911641) (lf 7895990173451506008088) (lf 48932092911641) (lf 48932092911641)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1071957875913850894) (lf 1810525) (lf 1810525)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 900803493190197272) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1008906382558887990) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 140754333909014) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 936856480001851424) (lf 16040911015) (lf 16040911015))) (node (node (lf 1207006484530044938) (lf 138546787147816) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 183623811153990) (lf 138004280164422) (lf 183623811153990) (lf 183623811153990)) (node (lf 974935) (lf 1153022670817132582) (lf 974935) (lf 974935))) (node (node (lf 6641530511650192507012) (lf 1135024766928781398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 9298167914032467279916) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 1153011673687425032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 9076861042636729712710) (lf 3260685) (lf 3260685))) (node (node (lf 972878684850667668) (lf 7379562404179991855128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 130851816079380) (lf 14967038111) (lf 14967038111)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 107214464581684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 1135030261869674592) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 135250333057056) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1062963868517138464) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 864786796906020910) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 864791188308672552) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 138004280311896) (lf 14027432137) (lf 14027432137)) (node (lf 206716105818200) (lf 1071971072872153144) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 118209782161559) (lf 711652306692849688) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 7527172397661583638574) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438467608) (lf 1044949471886704648) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 1099005866923688024) (lf 3195173) (lf 3195173))) (node (node (lf 10551816850933027127318) (lf 774706007795662878) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1581121) (lf 85221278220296) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 140753058824212) (lf 141302345441489) (lf 141302345441489)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 123158389817440) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 8264916051025648255006) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769480) (lf 828753601303609382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9298226494919463764140) (lf 134156391448608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155209) (lf 864791188510081078) (lf 1155209) (lf 1155209)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836757) (lf 135255903395958) (lf 14832836757) (lf 14832836757)) (node (lf 141304224653533) (lf 9076861034940148318264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 963853888912687128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 7527136372163099492404) (lf 1548459) (lf 1548459)) (node (lf 1558296054108602394) (lf 1062926485121400844) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3457327) (lf 1108016366055506028) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 112160655638568) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1130522263121756172) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1071965573032230934) (lf 1990891) (lf 1990891)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 56628003282983) (lf 1135002774078980142) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 138004279754772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 127554489204768) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 1135014319085289502) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433773) (lf 9297978755151535980574) (lf 1433773) (lf 1433773)) (node (lf 112713566560397) (lf 140754334187576) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566517) (lf 130857454305316) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312403) (lf 1008916274136809539) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 7896071249239915102252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617969311018801217558) (lf 738665108095631368) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3416479) (lf 1153055658179723332) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 140753058775054) (lf 1843421) (lf 1843421)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 1008889885857701912) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 963875883843240000) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 44535120437257) (lf 107762541953056) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 130855037599776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 864785697394393132) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 900814488306286632) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 140750777180230) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1153040263003439142) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 711654513232298008) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639465) (lf 8264952088618760306734) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 1153012773199069192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277077) (lf 1071975472529342544) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 9298023787849274884120) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 53332287299617) (lf 7969822183543728963604) (lf 53332287299617) (lf 53332287299617)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 105563585798208) (lf 2617319431) (lf 2617319431)) (node (lf 11068532857727317475340) (lf 864777994169024542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 747687708499165220) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 127557845057568) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480971) (lf 1135002771931029550) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460773) (lf 900825483422728232) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 129757942603884) (lf 1728595) (lf 1728595)) (node (lf 206715971371064) (lf 1044953873154506808) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 100615985488007) (lf 7084261376612771282968) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 8265060175009817395246) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 1071975467697504264) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211559) (lf 9076861052532334362712) (lf 3211559) (lf 3211559))) (node (node (lf 855771350710796430) (lf 864778000343236638) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702560) (lf 1130517864806744072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214564909264) (lf 972859988789952534) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 7084333437505344225310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 138004279902246) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 140753863868448) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358739894408) (lf 900825483422728227) (lf 114358739894408) (lf 114358739894408)) (node (lf 101717107957927) (lf 7895990184446622285868) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 140753864188020) (lf 16443482309) (lf 16443482309)) (node (lf 9335178535360133824700) (lf 9076897063737167347768) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338296188951) (lf 6641602569237720039448) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564843) (lf 7527172400960118521908) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1071971069919363084) (lf 2056413) (lf 2056413)) (node (lf 3424565) (lf 140753999085686) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 783720903631814700) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1130533258238197772) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1153040261929697302) (lf 1990819) (lf 1990819)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 89620667891736) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 918833290499686452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 1130538756333289492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 891813885987192864) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 100066497314856) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 138004280148036) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 9076861023945032040484) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537345173) (lf 963882483530252364) (lf 10537345173) (lf 10537345173)) (node (lf 31339772813353) (lf 7896107278036934131756) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 972852292208558088) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 1044953874094030918) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507017) (lf 8264952076524132401176) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 9298077847537477845046) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 140753461428238) (lf 1810637) (lf 1810637)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 86871888125982) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 963880281889751112) (lf 7181033515) (lf 7181033515)) (node (lf 12101460469257547055112) (lf 138002668584992) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108541542600) (lf 972886377069330464) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988677) (lf 918841537910636588) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 864786790262095912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 138004280246352) (lf 6510223433) (lf 6510223433)) (node (lf 135805928259766) (lf 9076861025044543668262) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301523) (lf 810733705034629144) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 7527091332868290822190) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 8707691939896383438856) (lf 53332287348761) (lf 53332287348761)) (node (lf 3359007) (lf 1108013065641574480) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 9298059816646293913624) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 8265105225299742343240) (lf 516127) (lf 516127)) (node (lf 1585320401323032608) (lf 1044942875622146068) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 112161126056012) (lf 2617434119) (lf 2617434119)) (node (lf 11611234445) (lf 1134993975837786142) (lf 11611234445) (lf 11611234445)) (node (lf 128107668971721) (lf 138004279885860) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307900154029) (lf 1108004263508508704) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745353871) (lf 900827139937992756) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 918844280247222312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 138005085749364) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 9076770962947600744504) (lf 2072701) (lf 2072701))) (node (node (lf 6715326495144419672198) (lf 8264852997332330070040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 9298167915131978907694) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 1108013060809736200) (lf 15101272217) (lf 15101272217)) (node (lf 3457321) (lf 1153056759033544792) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140077751713934) (lf 1008893188419354654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 130851010732040) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 140747554947094) (lf 1925349) (lf 1925349)) (lf 3309923))) (node (node (node (lf 9740061028098481635332) (lf 864780749256523806) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1360121175480778766) (lf 8264925058224903012382) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 59928820162629) (lf 1098969578946330662) (lf 59928820162629) (lf 59928820162629)) (node (lf 24696946768) (lf 1153012775078117412) (lf 24696946768) (lf 24696946768))) (node (node (lf 12013707411) (lf 963875884313002048) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 7084360466799689891884) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691476) (lf 1071934785766670344) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3129406) (lf 1153030369411907652) (lf 3129406) (lf 3129406))) (node (node (lf 18143619751945) (lf 7527046284777389129752) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 140753461411852) (lf 2056415) (lf 2056415)) (lf 3473723)) (node (node (lf 88255274414891845003001860) (lf 900814493943660588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 127553751859214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 9076861016248450646038) (lf 7315693605) (lf 7315693605)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1026919682631049378) (lf 810743600907714606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369576645) (lf 698140415546802196) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 972867685371379744) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152083657170948) (lf 918821190502998046) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419407) (lf 7527082316872943042590) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 127555698122808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 1153022670682914852) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 1153002877594271752) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304157438144) (lf 1153040265016705092) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846101) (lf 7084333434206809341976) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7379562420672666271798) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1071946880797409294) (lf 2056395) (lf 2056395)) (lf 3440961))) (node (node (node (lf 872488965) (lf 774702703288090648) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 900819991501799478) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1062934734277804054) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1107986671322202144) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 123151745310760) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 140750642962500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980596) (lf 1044936279760240678) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312389) (lf 1135019269370642508) (lf 10537312389) (lf 10537312389)) (node (lf 4362543159) (lf 9298077842039919706156) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 6789140484234552836104) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 1108013064970485830) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007049) (lf 7896026202248525037592) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 7896107289032050409536) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 828743699054985236) (lf 16980353181) (lf 16980353181)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 95667981148206) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1135019266753396812) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 15973179424) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 140750776483872) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 1135001675037114412) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 864790088797028392) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 1130538760359821392) (lf 6510223437) (lf 6510223437)) (node (lf 7986913337) (lf 9002902921859335503928) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171548823) (lf 963856092365504536) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 7896071250339426730030) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 1153029265873731592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211553) (lf 140753461968976) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 9298122867041077215256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 9298167937122211463254) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 1071971070456234004) (lf 123709890961617) (lf 123709890961617)) (lf 3473755))) (node (node (node (lf 11208302727) (lf 117660831678550) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 7379472335485979164702) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 1107975678689460260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135037413930598572) (lf 17181769760) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026924173) (lf 1008913530995081268) (lf 14026924173) (lf 14026924173)) (node (lf 31339772698647) (lf 1135019264605519912) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443400389) (lf 138004683128940) (lf 16443400389) (lf 16443400389)) (node (lf 14020088509751603462204) (lf 1108013064030961720) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026205551422750854) (lf 864774695634141208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 8264961099116549947444) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 140753461379080) (lf 761931) (lf 761931)) (node (lf 3522861) (lf 17181819112) (lf 3522861) (lf 3522861))) (node (node (lf 1297071879269629976) (lf 100066027552808) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 565315) (lf 1130484879725854732) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1153022669743390742) (lf 1990887) (lf 1990887)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 918829991964803118) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 936833944576983060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 140748494503968) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 1008893184392585246) (lf 13490004101) (lf 13490004101)) (node (lf 16040452239) (lf 7379517371482252951582) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114897932) (lf 130854232195099) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 1044953871812329508) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 7969669054559328321544) (lf 65426781003847) (lf 65426781003847)) (node (lf 3187075) (lf 140753059217476) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846089) (lf 8264925054926368129048) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 9298023804341949300790) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1071964472983715854) (lf 6510321741) (lf 6510321741)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 900827138058944536) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 1135007172125491254) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 90170355646496) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 972885277557686304) (lf 16577781959) (lf 16577781959))) (node (node (lf 1207006484530044932) (lf 138551552344104) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 64324987412517) (lf 9298122870339612098590) (lf 64324987412517) (lf 64324987412517)) (node (lf 183623811153934) (lf 1062958374113345606) (lf 183623811153934) (lf 183623811153934)) (node (lf 974903) (lf 1044943976341749798) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 7084360467899201519662) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 7674593206973476683784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 140753461887046) (lf 3162383) (lf 3162383))) (node (node (lf 7969822186296669536392) (lf 7527136356769936703512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1107966880112705556) (lf 1843297) (lf 1843297)) (lf 3359055))) (node (node (node (lf 1105927) (lf 100066498150454) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 774706000279437342) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 138005219033120) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 130855843004448) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 900827139535339566) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 900819985864507432) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1062968269717995608) (lf 15101206733) (lf 15101206733)) (node (lf 206716105818168) (lf 9002947957855609290808) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615985488019) (lf 6346391613663047041048) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040857240) (lf 7896107279136445759534) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101272279) (lf 1071971069650927624) (lf 15101272279) (lf 15101272279)) (node (lf 3309861) (lf 1108013066178445400) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850933027127310) (lf 783713207050420254) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 35738356228129) (lf 738675560167014408) (lf 35738356228129) (lf 35738356228129)) (node (lf 1013431976714764496) (lf 9076861015148939018260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 138549405122684) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 9297933719155262193694) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 1130511269750145062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135037413527748780) (lf 135255903092768) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026907785) (lf 963877534855512118) (lf 14026907785) (lf 14026907785)) (node (lf 93696104730989123407855654) (lf 7084333445201925619756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 138005220016246) (lf 16443449541) (lf 16443449541)) (node (lf 9445872513900345131196) (lf 1153051259327840312) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301653) (lf 1008889885857480728) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 7896071253637961613364) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 130851279208460) (lf 1827037) (lf 1827037)) (node (lf 3506479) (lf 140753462198380) (lf 3506479) (lf 3506479))) (node (node (lf 1351843) (lf 117658213859368) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 127553751842828) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1071971070590451734) (lf 1925315) (lf 1925315)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 819754098697355316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1130533258775068692) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 130853024088096) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 94568939094056) (lf 1138699) (lf 1138699)) (node (lf 1581231) (lf 7379562407478526738462) (lf 1581231) (lf 1581231)) (node (lf 130305886871693) (lf 972885277557686299) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936101522781798452) (lf 1099005863434027044) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925139) (lf 1135017065582231619) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 747672307484590088) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3449251) (lf 1044949476047454278) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 7379508360984463310872) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 9298059833138968330294) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1071986463216599054) (lf 15101305037) (lf 15101305037)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 1008913529116033048) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1008911880117026880) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 138001863180320) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 1107993268392067104) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 864785690951942188) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 918828887084204072) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 140754334302278) (lf 5436448841) (lf 5436448841)) (node (lf 135805995245751) (lf 1062977066549215270) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 85772107841560) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 9297969756748374245422) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 7674674271766769500168) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 9076770976141740277840) (lf 3162391) (lf 3162391))) (node (node (lf 1286299) (lf 7527172385566955733016) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 1585320401323098192) (lf 1044936278552281108) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 107215269888064) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 900806791724859422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 828752501791981604) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 1062968266563715104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 864790095440904244) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 918839882200645672) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 138004548878444) (lf 1761491) (lf 1761491)) (node (lf 2072827) (lf 8707836081472738623544) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 7379409281792660979736) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 9298077843139431333934) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 1153040260990173192) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227943) (lf 1153051261475323992) (lf 3227943) (lf 3227943))) (node (node (lf 999886538786652302) (lf 900806797362266142) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047669792) (lf 127553751810056) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1153045214430691536) (lf 127553415413782) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 774706001822973982) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1360121175480811558) (lf 7379481342685233922078) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 15772246155) (lf 1062940781927301158) (lf 15772246155) (lf 15772246155)) (node (lf 16040935598) (lf 140753998102560) (lf 16040935598) (lf 16040935598))) (node (node (lf 1543675923) (lf 900825483422752832) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 140754334679156) (lf 16443285653) (lf 16443285653)) (node (lf 3129462) (lf 1153056756886061112) (lf 3129462) (lf 3129462))) (node (node (lf 48930482233367) (lf 6715389545532692463640) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564827) (lf 7896107282434980642868) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1153040261258608652) (lf 1810587) (lf 1810587)) (lf 3424567)) (node (node (lf 1351717) (lf 810742501396086828) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 138004682342412) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 130857454190614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 85772108062744) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 963869286773473332) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 85222217744406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 936849882931986464) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 105564055535656) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 9298023791147809767454) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1062957274601717828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549861) (lf 1153051257985663012) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1008918473160097859) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 8265042159511796252716) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 127552475889672) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 9076770970644182138950) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007063) (lf 9297969744653746339864) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 8265105215404137693238) (lf 12685058205) (lf 12685058205)) (node (lf 2072797) (lf 675621310113693716) (lf 2072797) (lf 2072797)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 107212988186654) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1008916278163537992) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 118757658394656) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638249672) (lf 127556636950560) (lf 15638249672) (lf 15638249672))) (node (node (lf 13758472325) (lf 963864884029186092) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 900815587817930792) (lf 101716973740197) (lf 101716973740197)) (node (lf 663625) (lf 1062963871671484496) (lf 663625) (lf 663625)) (node (lf 135805928128694) (lf 1153051258119880742) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615582834835) (lf 819740904289386520) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 7896026214343152943150) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 1071957875511197704) (lf 5973401673) (lf 5973401673)) (node (lf 3440927) (lf 140753059315792) (lf 3440927) (lf 3440927))) (node (node (lf 846763051944411276) (lf 7896125281440327368728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 9298167929425630068808) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 1071964473386369044) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490135))) (node (node (node (lf 4764917767) (lf 112160655638595) (lf 4764917767) (lf 4764917767)) (node (lf 15906218155) (lf 6420241643651337650206) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 1062939682415673380) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127590605) (lf 140751984590880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 918833285130903604) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 963880277192015912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 138005219967094) (lf 16309182611) (lf 16309182611)) (node (lf 1711436585663037532) (lf 1153040264211398712) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7895918115861830975622) (lf 9297870665461944008728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 7084369478396991160372) (lf 516139) (lf 516139)) (node (lf 14564270233) (lf 140753058725896) (lf 14564270233) (lf 14564270233)) (node (lf 3375405) (lf 130857723297900) (lf 3375405) (lf 3375405))) (node (node (lf 35736342749209) (lf 1134993977985957918) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 130852286693384) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 7969732112650693017622) (lf 1990885) (lf 1990885)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 864777994370547742) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 9297942726354516951070) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1107976778201088038) (lf 44535388872717) (lf 44535388872717)) (node (lf 3014764) (lf 7969822192339821985828) (lf 3014764) (lf 3014764))) (node (node (lf 14161191059) (lf 963875879145463872) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 7379508371979579588652) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070428668052) (lf 5534689829625983565832) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 25636552766) (lf 1044949475913236548) (lf 25636552766) (lf 25636552766))) (node (node (lf 31338296188949) (lf 7895981166252251250712) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056371) (lf 9298077846437966217268) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 828740400520101902) (lf 1826971) (lf 1826971)) (lf 3522875)) (node (node (lf 88255274414894044026257412) (lf 918828892453175340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 138004279705614) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 1153051257046138902) (lf 7852564549) (lf 7852564549)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p32191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc56317806908410c4e18983730629443e2918420a21b002c0af441b87e2106a171c06f083d0b7e171836b05bd442e2ca91098b52173a811c0752045441e0a385ad0a5d441608e85a109f9440e290841aa203132c87650ff88a643f63048636a1f738845b9839315f938861c6838907162c1a0b2c1611b4e061471041618306063c6d5401782ca005c0b050f99a3e38241188e22a1ef07bc0218204a1eb0ebc83d50f386660c7419689a0a1e30cfc19d8994a1df03ec09650ed8b2a19be2ad85ce8cd719bc2ee866aa1d720243b2c7e70ec943a638285d48ecf1e3c3b350e7847209ea872c6170419438e3218672a1c31a2c30986a683b70dbc1b485ab03b5437e2cc8704a1bb0bfc17c8384a1b7194c7cb50d9878a0c3286bc0fb02bd43562ed90d38bba19ca868c7a9100a1ec23b0d0d10ec107ee0f58031049e07ea361c6d70e0d1afe35f85e70d85434640288129fa706e47e9858a8baf045486445d58bae15bc2ea477f90360d9c3c7877ea19f0bc4866c8150eef1fdc3bb44df89be168408a84fca197168427b83d8a19316841ec50c78bb619ca0e2c1b7038943162d585cea187136434842c1858204b2860c1f30482008a85fc6210ce142f6174821aa17709cc33a50b9851a19ca85bc62b0ce142d61f4806108291fb614786768fbf1f7c3f650b385420e12858c2e106a53b5636386c51da942be0f8862d0bed42b6040874d8e9a42ae3ff87208f3b1e743fe871ea153115c31b50a78c4218e2852c32b067a2e1a401c3ad07a11c5640187150fa216ea851c8070feb1b4438bc7170fe942861c686e087f70f9c1fd509f8ffa1e7284ec5770b12128284dc2e9159d42660f581faa12f28c44eb81df128536860be8173031236825e5cc41182605f40b58bd700ca308a5e4cc07179605ac5e44c0782fa05cc603509587221b82849c6210c6d424612f8384a11f1a8c378508d88e2163c243508b828e16b40ee4fb5878e3ed283dd07b0b7542262ce84010941421e0da83b502620732842c1b5077203440e75061875a4182841c69f0d3217da840c6ad0ded41fe1c986570dc941f62de907b87aa123e3ea87d70f1507660dc81d8891312242b3848ea0f3164c3288f96a0ef145c3de873e8de7168c379507589823d1a839c6d70de21bcc345860d0bed108e0398422a0e316f4837c6fd20db3e243e7473b8fee1cea211c3f10a5218bc211506b83e20c04114505187e2414227ac4e709ea162a834c1f10c4e089a833c6070c7141962ce84a4a0c70a841875061871a0f52765cecb1e661b2479e505f803a057a20ec3f1083910fe21f904aa0bb0fbc0f7804b0045416e26b858aa0a7110482947338ffe1cca82ccc051806162a82bc6170096103a3ccc7cd0f3111163ff874c883b148c222841ca0ab111c829c62520954146291844508411d4607e83848e271c4c3a8504f804602960de80a484ff0a1413f8384a09b0fc420e504b87e2107a822c3f1208940ee00e81668e7b40ec39e50498e321d027d3c7cf0b791ece7d387b2a08f190c33850458c66107a821c6310451410607d815ca07f132c2e7503d8746070a81dc8110f9d40e60938115004540de0888121004540d62f686a6838716840e150338b3a13ea818c3f1084540be80f85bca05b0fc43198422a03b06dc80e502b8c9a094a395c7ef0e55406e0db901a8f5f20443d747358fbe1cd2814c5970941409e36b86f2a04b1ffc3c950238c6608a23dcc8110f711c6638c87b2a04320143b0501f9f261f423dfc7d70f7d1ef638b87bca02f06dc80b501d8b4a406e1cc81c4a0331e643e6874e9efb16947be50178b4e0e9c0e250158d2a0e4437150138c86199a808cf890df53b5e3298ed7031634f2807c80f0d0140363148670a017188c31b50098c0e1a9c2f38636a00f176c35e46419c461b2c72a463f8c7e176c32050058bce17b433850038bb6177433850019006194c38a87e30d093ffe37b8ffd8d06203e40788110fc11c7638e880f0df93fee310863e8fcb1c643f24ff98df63fde7c488009feb0f441ab82f09fe70cc41e84ff187620e2c1988fef8f1a1bf27f6c38b1f093fae18b837b05213fa60f981f507093f9e1d88fe59fc20f4a7f1c14d03553f867bf86fc9fbf1d4c3fe87909fbb1b5c1d286630de93f6e3628e549f730eac7dc4fd99f7e0f4a7ebcfbf07a13f561c6838b16413f4e08181d88ee720143b94fd187e60fd42c54fcf9f2a1a127e6c38d075e3f2e3298fc09f93194c12b4fc785423f0a7e2c38d14813f0e11f839d07093f06198869507a21b847dfcf930f093ef61cf8fbb82360f627dcc29f05e13ede09181b29f6b06e40a281d89f67181c31b4fb18e963ebe3fe87528cf33dfc1eb46778cee179433c478d90360f4438dc71b0f191dc638d87709f5b0f447d5c7830e3a203c3ed4fa98d5e1be23edc6af0ded1c3e38787db0bb13e9e3f388169f4b1bf47d1c27b1f43205c3b6c7e70ed93e7e1e087048ed320443b44f9d81f6008a7cdc1b903b53e6626b84fc9f2f1a043728f958fc63e4e40288029f231e0c7c7c8110e793e360da83bd0dfa073c7c5c8190e871f5c3a14f899022203a7c3c567095d3e161d88f838dfa3e061ea8f7f901e20443c14f7d836e032c1d181c49ef713042de4f79874e169c0e1c1b7023a070a1ecc1b703850f5e1ec835507ad3dde0da83af0399) (ReplayFast.packedGroup 6 0x72c0034fc78c2e012c7e3520587fa3c42835c07120d5480e023861505ae082a293c527206148068538f6ca3ff3db414491fd8cee3db28fdc0270101147e167820a8a3b147c28e858aa3f31824229849aa3ef012c8e0449b808a126a8efc60923bd47d630591f3859a082a8f7c2b323dd47c630183faa3df18040fe508d8c0642328f6c2a1062147ae1fe91e98f361c9c04051e7886e3d528f2c45d0c7d478e312844b0c7937f68da8d6302da06146fe910f1ea940168028720a3c346d46b1842f08563d0c87f8f10a3bf110420751dd8c66089a8edc25b070947660338094a3af00d415881fca3ab148c87a51d38c2a082a8e8c2a1078a0c428e7c56f0a5d473606284a2a397048c7cc51c982820412397c03d00ce470202cc60b0411001e02c872f0e6e001c06951c78af2173a8e2c79b0e2607f28e1c50b085a10528e0c6270c163f1e114822704163f1c10451bf8c2e082a8dec77f0df146ee30b8208a373099410451b7807a08128dad1b501e63d0a8dacf6101d236642558f2d228b01a48a251b389563cb28d8c11b073e46be2d283d8895300dc1fe44a3894615cc2545175806a0fe2276c0fb22ea435a272c4ed09c909861308647234546b62dd877b0fa146ae15082d8a35318c411342a98552430a8d3c2470bed46962f28664a347027412451a18c4242f28cfc36d0389467617b8162a33718ac8185199806a0ff28cbc597093d45ae08b81048d171a2c8b5519583ca2a928c9c03f0c12103a8c8c57b0ba5463e1cc83d8a31b0f0c0ea518b854604128c4c6232251461e1538104a30b16748c1c4fb23031604250517f8af6173a8a4c0670fdd413e0eb8579209d4476207861309f9445e2d581d6a1eb01a482647dd80d21f72827c1d503ae0dcc1ba857b020a413a847c47501493fae1e28feaa11b11fc1fd5005a04a0ff24dcc53b0a9226e23d0c7a122493f2630286369f73183c20748118162008a402d00522d51ffe2d58f9a8fef166c0e047ef851218b411347e78c6610823eec62508411f5e0f190f48fab18a488e47cd87263f22320c6411cc5126e1f7849a8f970fa488b47c980c24522160c0fd058105860c481608f8f1b5c84741ff897242320e7c1b5039d07ae0f581fe83fb07ac0fe43f987ce0fe21ffc3e707fd1e3e18d8fb883a306d40e841cd836a073210ec1ed0439085e0f68216882b0fa420a421983da08623a2c78f0e891df63eb877c8f6b1f5c3ea47ad8fae1ed23d2c7d70f591e063eb87a48e4f1e0439340098f9a00223d5c7e70f551d763f3875c8eeb1fdc3ba477b900a1dea388c8050e211ea640287a88f8720443e147498fde1d22394c7ff0e5117663ee85d88adb1f2c2b647c58f8e15b23e1c7c30ad91df63e4856c8ef71f142b643678efa0d9a388c77b06cd00263888008a2fb17b43335141836e45028bdc62b0835442e2a7910aa24b0184892431587e20c52171c3f105c543960f790e4a1871b6486141fb8bfa07ea845c1b921151bce36b86f2883b01cc20e505180e64142082c1bb02091a4636c8690849307cc124422783e2089a112c1f1044911e61f984789eef078c7bb41bf836e06fa0e0c1b70381071e0db81c6841b07bc106420b83de082a103c1ef040d08260f78208844707c4111464b8db6192a378c6d70de11bbe36b86ee88430fc421042ab83ea0aaa102c1ef0409075e0dc81d683bb06e40ee41d58372075237ac6d70de9103e1f7840e861701c418551578c5e455a891c071224544f60f9913ca27f01b489f505787de415a7eec5a31fb9126e24d840ea2f3135c2955177827a008a8bac0d5004545ce221904aa2e301a4818516f8c56412a8b6c44d07e2148418a449d8c1e12727e3c3c51f8d0bd617a8384a2d718a435d5043807e1164889430b83e20c2c821516989e211a2181c1f10605440e3179102a05b01d4816511da23a1aea1fec3e707f9086e0f6821aa27b191c89e516787420e128b2c30106a1408e0f89022a2c700a40c28082a0470c048115161813e162a8afc06f20610c0e3188302a2bb19142c5515b8f26020a3a9c1a10ea54566212904aa21f01cc88744e589ca162a8abc3f100e614a421047fd8b3a13f220fc3f100d2107a397c7fd0e5d4556212863ea2a700740714e8d83461d4e01d809482731d4c3fe871f00f9001e00381388ef320443bc83669d173a3474551518bca18e28a7d12101e93a36746912b8c4244aa8a6c5ed0d75452e3028084a2930b9c89251478d161af28a2c3f10c4a113c20f514383e2408a281c195012913fe27f85710a0545062d081c08e6f1ff439b449d87de011424e408783da021a887c62507e2112c887513f850e41a288fc5e90bd6008a3d0d11f0f41127624e840ea27b0a0412f80a1049142461359090a277181489a422983e208a287ec625088243f289cc4570c7d42f63028638810f187485e40858c8619a2000c0850002021a181c303045144de3108674a26b188c31c51338c0a449a898c3e7005a0ff2855c24707091e4e8558792a25f00b4299512d8c0e449a895d0030c7144a634586baa24f189c31c512583da187c10d51238c4e41aa890c26904ba0e123cfd0250f3d447e3e68758a23b17b433d453387ce17fc1fe45318a6215e4299504580ea411288dc5532233135c29751178c36144420a511581061c963e68724a2270674888c0650129)) (q (ReplayFast.packedGroup 6 0x2a5c1cd923ea4ab1304341501d840e2a8e30a86110de90f061e08fe1152e275c53bc0c320390f067f08aa10782204c53b8aa5152e1c042cc922315461ab492a92570dfd29de1cb8a671fc22a5c14b8655098e495c80743c1872e299c53b8fe1152e1ea41e08701154a4b2e2c78655098e490295dc23904ad0f061cb8a670caa3f8454b839b0782167c37843c18782169c4eb43c194ee3f8454b839b078129de053901713ad0f0634990211fc22a5c1cb8a6707820c644eb83d9020e0b4495d8a8487830f941e08a7704ad4b2632b85930dcd4b1e1d39026a58b194c95852c38b2641fa3b1c38b25761e141e8835f06ba095c15d87750ec54aee8108773257529de11c8a769fc30e5c7f08a669ff31ab47fc86e29fc30ec41c58fe0a583195495852bf87164ada95ec5a90ba54aee12b836305754ae63068084a5630ec48075249a49241fa943c3d10f0646567c4927c8e3b1c744004397872e4a1c1e692b1212e255c9459194a56f0ec47f752b1872e4ac295ac3ad1fdd3f867f092b4a1b3087c86c52b5a5660cec52b52b387620f42958d03d13ad4abe35692ad87621bea943c39705322a5a345c7bf0a2d0e5e1cb82990d164a1a955c3bd24f94aa626785970b9d4a9605e92a4a5232004942cf8924d70ef437e4fbb877a403a345cfbb053249ac84b868b250a4a4450d52a7865a0f42942c6931da20e7493c812305ba0a7415092848d1749ac14c9279212e157434552a58166008a345cfbb24d63b44345829501d6283431f8d8b81a2362a345d26b1f760a6493c8ed10baa1c142cc929f147612ec3454ed1867627aa767c2a105b91a2e8858ecf147a1ab4768868b1d994a7e26780c50cc6498a949c57b09494a461989290a50b4a14513526b872e4a2c935527b8f0a0f42935c1e324d53f5e1c68fd70dc53eee14c839724f6078c7dd927924d740f44dd4fbb85323eec94590969f7749ec9358fbb06320d5c1da8fac9f7749ac18c829925260e74942859b1f754a162ae9285099e4a7c51d52a387a24a867df86e4a50b43a42cc929f0b9e28ec2bd866325094a4e935829925254a7e23884bb076a1abc37d8815102e1ddc38c82f1039612ba94ed21909094a6e35a82f12533433437d529788e2121293dc299072e26b494b929924f640f493c5299873a0e945b58695175549ee14c927b14614a5e9358319076a1b3a936c3a324d949ce1c89272a52b184c207529385ca0d2a367c6af0df648dc367526b86320a641cb928724d64a2c944929187124a3e1d78feea51b12ec341528b874649ea944d097144e0d0c50d526b83c60ebc93c926b13762e547be901706862ee45df8b79071a19447e05287935a40f45185285818a1292941c4cf0b9d4a0626d8104a4ff1c6c3fd527d8d5a1bea93dc59b242549e651881e3147d49de4009014a4eb03440e8527385761dd440386e29f9f19447e786dea4e3135c296526f8182405a177c21105dd49b606081bea4d7030451f5269853e1abc10882ef0eee20543ed52678d5a1abc5c9526588e212ba931d17f0949498609182dca4bf202c92ec7b50b6d0e5e0b481df03c20a6484b83970b362ea2807d00f0df90e5e1cb9213212d0e5e1cb83a3212d496e2d58fb4a4b343ac1294367853e08441b3876d04ed46f635a829f2379495e1dd83bd14ed49569138297152d489e1e49226a4a714ec2df5251877a1bec7c581cea49f18bc20d524d8f6612b2925c471248549263568ff8a43f487c25752478bca18da922cf932029490e37e87b3095d4906238848aa47f04a41ec523d878603ac3ff523b9fee1b8a91cc6d1246f1c5c40a52359fee1f6a919c7a5103148c63be88189e3f14fc78f44e389c6162a917c59b231d48b635a86faa4571abc09a82f0a45315e427c52238b52488a913c0dd0ffd48962ae85950ba1488e2a785d0a4430edc3578ff92029487e82481d0a43b1dc43db47bf8f7e206220fc62f083d486e35486faa4331e9440552178c2a081a90ac4790b15484e06081c4a42313f427c920f80923ee2902c60d0d4e17b433251ff808e08128fec12f0d520c428fac4d10c7d479e3058206a36b166c80d5167840e08142ed800b044d456e2cd81c4a2a701cc8264f9d877e0d141f24f71832a435a7b6c60b007a08223eec44f0fb93d860358f9c9eab187c10c4f438542459a796c0fd05553c46035915302cd3bb62d681d89ac7358c7b6828f23f93af614f83b31d3b1c443b5827a9b9f01bc8b74533805a063c8ad85329b3300b480280828937185c228849a9ac746d46b191ff1d7a373c6cc822d1dda011c74e4d999e8646d46b18d9900a23cb4788802d01021c848128dcf0a663dc48f38f2d1e22373c30192031d393d0e8da8d631e5a3c447b084351e8610dc8f28f549ddb373c8ff8ebd236a358c116822f1d3a3bb48fa8f609e5b3d846cc920508a63cb2902c60921263db2900c029086e0ff28f0c043041146ce30390a69e5b46cc7a14dfd8c2e012c1044dcf9b9e3d848da8d63240a37f479691ff1d7a483c74e822d1eda18840148d9900a247849008080a40b47fc75e91b51ac6483c74e822d00523664028920122aa020a900d1550e4240948da8d63005248042fc86092409483e7b6920d8c16429a905c04723e9482630184a8a40f16b47cd51e7a36a358c01684f323ce0ff2347c68f055546ce22091b2800f) (ReplayFast.packedGroup 6 0x71293cd01700824c820abc15102ae008a924c4d70aa213ea911c3ef07e6127a84bc58f248141fe34d86a10bed3f363ed906d0b753e961e385ad02b2076276bc46f08ce18948184ed1878e05140ea4d278b5a051c0eb49bd8b5a051c0ec49b787763e924bdc3c702aa0752412c73d0b7d1dd60e782598e7a16ea12ac25906b2095238ec553264d13961e1870a89173bfc6a6842b1e2d0f060f18824872f10d46af42b987820ae40ef848b25a6425c7e68ed1075e0e5c4bd871d09ca26da38ec38b0b36133c061901722b61fdc4de839f132e3f0432684a3094a13c48bf44e589ca4a2415c44e589160e5c1e082b903be19544bd42b9a5a6122c84b83c11f9a3b441cb8b1109ca2e9406189ad22b60e7c5b583370186456c1cf8b6b202e2eac34a83870b36194c37082b915a9139669392d30782122c1cb8b11212e3f34768859b077a13946d98bab0b26488c9248ba689cb0f0496983bd1a4e122c4d683971622425c7e68ed10b361c741d390170dea029c24e84e508e212ec3ba86fd0aca205440b87bd0e3213e425784d703964b5c5d344e5a5a6122c84b83c11f9a3b442cd839716221c7480b80b11a4e0e9c37a93210dae11ec0db85c309ca191423c471d877a2eac2c9871d20fd36ce1d386f09a4f4b4c1e0848b212e3f347688d27073e166c91f477588e20f0425d86550ee9349e969848b06a60e5c969848b212e0f047e68ed1135a36cc5888b6b1dae03b46938ad49daf4b4c24583c1212e3f3476890170fee13cc87483c125a6122c7e68ed1212e1fdc80b84f3175626b45b58337072e2c4426780f3240a3b5a6d9d32f0176011c3fb4d2783f20ccc693817d031636cc2798e7e9f9b07840f189ac9da32ea40ef89ba89174b4c1e083971da249e424581e326623f32963c5a7258d4cc61d79330a643169c99053318d262c7c1c5932d014e030c5dc865526622de41cf811b07b2169c5df92c9101220343b2871b04b20f440fb831905b20a841938b94a6632c7c5dc86550d264cc45df85a72642041c1988762a66319541c592c910121d9499c82589f9b122c0f18b1f075e49e49999331202e3f345df5333a6662c7c0618bb90caa029c1c585930dca202440687650e3609641e881f706324cdc5bc933983f22b8299bc11b05bd4cd61c592baa6673de45df5331a5d22de2245d27909162e94995c0c32659122e93c8b110916195c995532f8c2a0832947c5a7251d122e93c848b26573de45d5448b97522c4493c847109724cac2c788090f56122c053932d823a4502995c58f20fd4ba61cf92e89f97163c92f907e9da30e5c1e092d31f963b42994c331064e2d82993c11d09f54c8e32a928989764ac27e5d2d31f96166c0e1811d0aba0e9c0d981c1262e00e40618579220a4a5427d4ed194623b444fe456d8e3615b2768c38b075e49ac40d871b1da20f427e5cfcb264a4c8c15683c1077a0c64969839714624a243ed8fd50f194c962cd8fbca6473f2c156831925a60f041cb8599251e0ef451889fd25120e2c7d6528f82364c827e5d2d307820e5c9478fcaa5e3030c80b528fa5e20c647bc89fd14360e3c9475321874e0f62978cf7914611dd624592850f4d0ae60fc86950726201c40487750eca4bd415c810706c64bc40e04fe18d2a0e4c32986e1100e20243ba87651fc14c7e7bf86faa63b1574874531b899e43a27e5d2d307820e5c7e5859b0aba43a408e80f103814c6606181c0a62f1c142e84fcb94620ebc71089fd14363f2c52050cf8fb61abc86753158b52155c2e752ef8b324bba7d1cfa30dfd4c4e1cc81c2a623164480a530f83f20cd41f18e80a61b1ed4984c4c10b6d4bf61cd87011f394bce1cd9026a5ab0ef435a92d4a5a74b4c1e0839725e64bf4984530b872a0d1c1f25309a60a2c8493588170fca19fc3288b1b14ee27f2982c70126094c1e0368222a5fb4bf4982c2970cee4c02981c239042209da980c63f1ecd4bfe34a86d0a5fb4bcc93588170eda1c041de829725fa2d4c11c92faa5fb205c3f286530cfd4be68ab87e7061d4bce97c839913fa0e641ca8a1b07360e1c520865325e61a5440388090eea1d944f583351fc14be697c81c313f94be697c86550ca64bf453b8f7917754bf614b8a0d25b30ee496c52fb81a209ea97cd2f9052e4bf497d8a0ca5fb0a5c53b8b4d25f70ee496f52f983860a5c50683b925ba28fa97bc3b90df94bd61c781f9066a0af2979c6530dca164451f52f1814e0942974c11b037d4b963088208a5bb131c807521f877211c4068921ea5b7034490ec27b243a12ba969c3c1072e4b6c96e81e107324b942cd91b525d2193453b92d31636194459092ef8e02409a969c59b0732194c32a92d30e022eea976c59325d74a4437252e9a5c20f02973c5930dc94b9658f8a7717724b8e32a92e1877a4b7e37e9257a4ae205a96dc3c1072e4b6a96ec97b077a0a5c96c8988a5b70ef44fe8297141a4b6637e823901a23e8a96bc5430d5a145a96ac1370dfe3e2c0e8476f8ede09ea969c64d0ca6195481380c317754b460388222a59f1844103476f8e861dba13ac21104e943262ca9222a12b0e648644fe183f2094c1b182b887830f04553839714ce194c1c98fe1152e4b3437289d707324252966c80924af1f9433f50958b1a164c0e280c315412a1634a909487830e5c53383c113ae0e3c54285a71fc2))) (q (q (ReplayFast.packedGroup 6 0x8ac639409182ba066c0d3857f0b0a02440f58605089e4d3c3ee41eb812205740d38c41199607ac64d81b9012603cc15c8433197507ae0f5815d0336069c2bf857703724cf49aa84430b9e0ae407481b90a8a308c5fe81cb1119024607481eb02ba1124302863f0122447c31c444982ba069c0d08bf3267a309a15ac63b185d07ae044815d82ba07ac0328c23234230a20aec65d03d616242bf85770b0a03b415a879902ba308c18284490a56410c5f4845f0aaa2fbe2508425011e311465f866905324d5c9b54be983720ae40798cbb26a632aa224c1eb0cba0ad461180ed03724d046658449012a0ae4079803f197610cc64d444997de332c2c481b70afe15dc22484430942173c65d8c9b08fe16d4522415d837606e40ae8c228f3306ec0dc815f18450ad60dd837706fa06e43029135056a057c31c87990c4e0c5a3ccc35107c630aa32ec1eb037606e460f806502be057418282b5188118ee01e8bda856b18fc2bf8585089e118c29541eb9802009401f803d007200ec60985dd0bca190c606824b0cba196c5fd8be9185e30d430180f3187611fc15a81eb0e9e1e648f884250c76310215acc09055a0ad49028c4a97f703cc005803b007e06e404782b90c7603a4825935926c6302c6588bfa981b300460985e50bba327c079800b007200ec01e803f037232bc04782b90c7603a4606904b26b1327e6008039007600fc07985890aee1284335858518a21ba42804c139802327c2c4803f0aee00e401d80f3094200f41b7837d1826317a657c58906de15fc2bb837d0942174c609c3e30cd60d4c37482e0981f18143344c0d8b1215dc25081b90572302c0b58bfb0c7e30325fdc16b036e06e49a18bfa981b06e45fe81cb12ba130c4ac4c0b9816303c2138c0d182618148f14c9f980200e401d803d007e16242bb80f30532128464f85db0cca32bc37487c706a532be1b7837d2161327e600803b007a0dbc1be8c9f0c1a42c264fc36f06fa19948588011002641fc1a94c018b1215dc07980e918020254076911f188a327c65784a1197e19a414a8095223e16242bb8caf0942333c88f8095084a15fc8718c4721da4daa667c57f0aee0fc4871935726c6173c6588463197532fe0dd81bd26b932be2bf857708b611649aa85cf26d2310264fc29705320f8c85e8c5f213a110c8718c77997632c45fe4c5f86de15dc33586690c1a1bc2622c1bb037a17bc2f88022980301a407480f3011618fc5f9ccbb17fa12ac6554bdb84ce4b92181cbf3060632fc6008bdb08c23352600cc01193e470c62f8603006e2fcc212900518ee32bc02b8c01193e470c62f803717e610941818cbf00fe33548f28c45199d3ec63c9916298ef2fcc1818c77197d31160c58c4498ef111c66a4c278b0a15dc27d451f8c2a147a600c303197e2fcc2298cd497e70c0c65f8c77266e309c600806f00c62fca613d33718ee0c0c65f8fb1184e01940398bf397b632bc2188bf29f630c0c65f8fb101e62f6a7d8d0a9025e31dc067807900ee3ec49bc50a9a66e3ec464f8c7700ea019c6578bdb0862335466786090c4e42a27d8c1b926660c0c65f8fb117b610dc5f9cbf319a946ee305863a9f630c0c0798cbe98ef31dc66a4c8b9f62426263bc303197e03cc5ed9055195e06e462282b908622fce8f28cce86070c0c5f990fd19a92fce9b8936e882b06ec0de81f100ea008a181d37118024df48dd8c5f193e180c01b9371180210545f980ed17b610d402891eb2376317c116823118ee33541818c8aa6eb180c01b90ada15a42629b8c41501ca2fca8ddc41517e612d48dd536fa6fa30028ddc265008616240db8577037a03348dd849e882b10548e1ccd50c164dc220ac41519a93396143936e882b33946008415227e31da20acc5f2702327c8e1937517b608b420a51c3a6ea4dec5ed4415a6ea2f6c02a802719ca30040dc80810e3e3ebc84f93330372110422b8caf199e187c89291c3082a08641728c270a0a09cc7885381a6ea2f6c0138ce5180210d4846879b227e1c9c63b805526ff08b4040537599ca03a46004ce5a6ea2f6c2558ce5195e18ac034904b089e3352181d1230c4e15fc2c280750606412c818844b0a5d4df62558caea6f710bc21a8caf26f3335487e8c9ea6ef147c10582cd09f94dd603c80cf26e7029c25a80f4a6e3429c672536f837a06e403680e2a6db3e441e9536b837606f40dc82b9011e024c0119369836e4d9e429881d03ca21a28eec07523b94d963b28788996312ac65853638b1215fc2bb858520b14d8618b8350a6bf1f6c7c59086a6b3326c9ac8caaa6bb17842f18022a67b183c01f845526794d6e2f785e1099a19a29acc42919954d5e0db81b910c220fc436885703c612e461d51378c8644da9aac1bb037a0fbc01f8022a6a7109c64d43f98f260fe29a8c1830562265a9a7d00b0a5d40d681a8666a69b3dec94287cea48f181492386688933183c24c534b8572311a9a4c04921dd126624c8084a17742ec10c534780ae10529a2c60f26794d0e0e58934a68306ec0dc852302bd4cfe3078451267b1264207533b845e063c041511f837606f488f53398c0a117431b474d8e9a01f299bc1b926670ae46224c658d8a3192998c52106214cbe1d783d28f8f167c1d087c69f8f18cc03a8fc6a5af0b3c10352d38c1e183427c40a38b42028c04d858b06e2) (ReplayFast.packedGroup 6 0x40161e383849fc3010c8dc4c67873e319a7e0c13703993dc62c0849e9eab0e7409480cb038d36ce32892e699cb0ce41eb4cd586f609c2667c2c504e132fe1cf83d899770eec80746cf876e1b3a051c1b7014532c602a933a995f166494f4c9f87761bf238ec4d70e39326e25c909699230cd47f0403180624232643c101233926e62a289b899030edc9164c7f8c2a4b5a63ec03723e131de0308f5498e710dc89745278c56149a638c0651ee131b61c992c898d30e8c9094c678b4248fa3e5c3f12205017e02f87ca98cb0f0c3ff42c9871a3f02137c61104dd03f616480fc98bf0e6c9774c5b8b4e36ca62cc45b23251f9e03a87e698af012c8724c4b877a3e3c7c48c4a98ab0f0c4de4c4b98560734354812f0a5d31162c784c70b7930fe2d5855d0ba130ce260900e98630f640e2809b207130be38d906098570ef437d4c2987621ab498f8c0e984f3e3c7c481cd05d61bea611c0c125d1304e29d81370a2e3ddc2b28258981f0cf41eb4c0da0ee0732605c39f0385301e09981cc980316ec83686fa97fb15941d886ad0d161bea5fdc145078e0c325fccf9b05712fce2d281c48f8b198c379426f808609bc106468f86b61f1207ec0fd0d1d2fbe03280fb032a058a5ebc5cd0e0507ae0f58bd697d301ac07141eb83d60c0a5efcc35187e10a461c4bd38c0600dc5e9489b8c3e01847d790ba913306ec0de88991136008a15ac1b703720ae426882b497a70fec80c909897a3114c9a247998842060c88a874e8cbb078c49a44218c06475a1bed02f0dc90216021865c800f0c0c0488085084244cc3cc837d000e2fbc5e7c6e9111b0f8c3824007a276001c21091330f3222345e7822d18fa1b1463f4bcf98ca319a446cc71045a31623ccc60504ce2f6c09d8043217a1794334909d099a18fa210c09103d746845ef413b80962f6a042c30302761844133808525ae001c5ed804b02bb011c27f413b81222fa2042c091010a0574643408581222f6c0f5800b17f5001e04885890aee021400384210c222f6c13380430096128409d879903d707ac5eb479988422f6c00587ef19b2184489344218122001c1be84212266321a210c091000e0df4899815c86fb1e645e78bd104562f4a003c00700162f6c0428091111a09b414c84210c0a44d431f86390c4e2fcc1bb837d0e1603d42b0806b26c11086446826d000e002c5ed808501221084224488d800e002c5ed8091111a2fa65f48448911b2234003800b17b60214048858907020ddc2bb8605234218fc31c84570c4e1284072829105360f8c5f9cbe317df31a41168c80911b001c0058bdb010a02440db81bd019a108422487378c0a04ea210c06d01e9001e042809103760dbc1bb857706fa06f4446800717b6099c021905d25ae2fbc09d86690cd6179432186f107c603d46728421209640c42ac85230a424d82210c1b908d22f5c65d8cab085e4d2a09dd151181d001e4468085012206f40dc80070c7e18e422b85e5223e2fbc334829504da03de07180f4800f02140488449000e089c8ee911f0122112467280f501ee01142344007810a02442248ce5111a0a5400385e5223e19a405f80f4800f0a5c0488449010a33941b7837d000e03d438587050dd203dc2b0855506a640c48b482e081ef024424e8420800f0244224808519ca07c40dd81bd000e0fbc011804501e9001e048844903e202140dd81bd000e008c1f884690841001e048844904520b94835829504e61fbc0428ce506de15dc0128bef0cd61bc42798421084a11a4818850517be31046118c0700a601fc38f8737000e04ec07b8bf8911b021404885db0bba183c3028611197e2fbc2248227111a0a5462f444988922f5a5f7c5890aee02fc250488d852e1084234870b0aaa40c2210cbd717e63102042c88d17de108422e84cd09a202142248bfd0bb617741138297052a1c2c62f4bfd97de108422e888d010a112404884d1099a1144078836f0aee2ff414a8299044e179488f8665009a13cc38586f097fb2fbc210845d111a0214224809103e21344266845101e206ec1b78577037a4d6c334866b0046179402684f3044e1bc414b870a810b1084266845d0c22099c0428cd888432fbc4468bfd0c222f6c133804723ca31040dc82b9037a06ec82e85770b0a326c2158cab0842321c96b850097fb2fbc44691e508922fee3f78cd897e706e415c8449193641142158caa97df22340058bdb267e2fbc8f281b90892310403a841505712fbe446800b17b611742248be999b218b414490e2911b02448f28bd683d707ac64347998f3208c41178c548f3331b41168c56889331cc1168c5a88430ddc1be8319045e31cc319914300ea41449988420882b32ac2158c9a83d708bc639415d97ae08c462d4091812207ac0ae914919b105763138fc8812307ac048863b0c7e05720f5c0910c7607ac2bf8577082a0574230845b08c6173c2c4857701da022c5f74415882a019c21281eb111a1e642bf857701e61122446d14919ca117c2318c76882b0fc404784148f33019c14b808f223e089a048c091190e18140f5857f0aee03cc64890930f3210940458463053211262e784488f3303b407986052126452c22d909c8cbb18441378208889306dc9b582b5856a110e42b81e310d90ad60db81b9107d07ae62081eb226630c20f5c091186608ac15a415d98b6)) (q (ReplayFast.packedGroup 6 0x8c46984d3b9d4e08b469d4e799d0239e41178d289d1f3a3c6a9822d1d61511e2a4854512d151161bd836d05c1510e151810f020951060a385590a5950fe2c8858f155950f61c5838d118d50ee82b82cf09fd50e62c8858f1761452e7f4914b070950de7df83d6a68b0e349a2933a97e7030c5f95435875e073e2de873d039d50ce52a8329151950c61d69061274e29baa17c5490da542c600a90b0a85b1684634542b898a1a12943c3b1250d50a695d8761193d421e0ef9086a84f38148f38e22a7734ee480a52b998b64ae49635403876e0e3ca014277847209daa12cdfd259e43dc25153e18aee4f8400354238b3e420c37850d3a14e18848695421993e3fdc6d950cd85e243347d44711853e1c42a0fd0f723fe06faa0ec6150d4d1c762d0871c8f3300b43cc541b8b4207129a9d353176d50662d084faa7ef031c08c81bea7c74f8c9fb8b70812302441384251a042094284bc59f204d0bbe1088329212e0bbaa0bc1b513b91e361c4878c9fdf0e2c7f7541587620e347f753ff8b4a04649ff54138f1a3202a08cfbf1005503e2a18c9f0d5a48de91b86d2a81b3e8413c51bd847246f2934c6ad1ffd0c7618e83bb24d146762d6919c81970e8c065540b87123e12a04c5ad2231501e90b92cf0ddd50160539016a80708e41b346e18ca61b829fbc3cd27ed500632982c8a7ff03240e053fd87120f529fdc38d0dc94fe63bb93f88e2308e41c78710a7f31abc9a046e18d2a1b829a0c29f063e4d029cfc3bd273e49f2157d0210e220abc1295163a2c62f1432a8b2ca2c719448b147c5874a1f129fbd3e3067a26729fac3a507094fce3088664a7e3102c02653ef863e0bc215bc107056d421e1de9086a7db26f435f53eb8bd617c433853e987124f72808d0110f054f9e1c88db2a7cb04d494d53dd87624f729f1c331066e26ca9f0c64d25e54f7e31285f6a7270f1c9c953dd86620f4a8dec3b323791fd640383370fe94a6e1db929aa06b183481a4e039da205147018bfa8417182c105427d866a2c1213cc27d06be09e29edd0330b0242229ecc29f102620543b987770e2e0aec17881710da13f061da8fc0a7af176c35351bf809646fa9eac6070d4d4f4e1fa83ef09f14f463578b9ea79f3e2437b53cd87c64e329e5c3b10df94f261c58252a2e30e848b886f4a78f0ef40e653c587421a8c2cf86f4a7871abc7ff5011876240428f0c39f23c14f069d1803d05b1478608d91e125d14efe244921925854ef63358e6aa77717a4314911500454ee62b28516a76f0e347c246c18bda179436053b58aa2135c819c40120654ece30686668407080c16f53a385b24e8c10450ab8db642aa9d8c4d70aa24ebe2ce840109f14eb62f28666a75705540a780228c5b18b4114505b8b3a416a9c6d38d18b54cc699893a68f7f1efc28953a9a7361e0a9d3c38b07a94e9639f873b032147869d191e105b147f61de8f8f1f1247f29d1c2d90c2a0b729d0c07302c5401615090048edf08e43b746e78b261944373517185b618448b8539f90321d0c603539d87620f529cdcf89193d4e6623e8c7c84f70eec13d539787863e6a9cac59d093d4e4e2d6815903b94e4631786bc9c07380c18851a9a6e246a4188538f8b0615d427d535da6ba388a9c6c2d126414e2e38587c6a7131c2c81351eba3d64df456c5387829243628dcd1b915b20cfc4d953859f123ea61d98fa8a70717a42f78670a7030f0c1f2537d86520cfc4d4537b802a088a964c3bd259249aa9bcce1b05d238a25cfc6ad173d4dc6150830ca6df07640358f9aa6d70e7409280c7037d4da640093639f1232029b0c7071cbd3d562d08f549c0718c403682269a2f0ef464081372591345668a8231045e380a68acd17045634529aece15045e347a9adc3bb24f94d6638183e4a6af1c0c9855355858a0e1273ec2a3070934d67568d35046239f29a9c651175d4d3e0328162a697019c1145345a03220329a1c29d05c14d0609882f0a0ef168483b533d8016088a99dc38d0dc51b0e3618c52a66f0e2c50153358cee39c2999c12305bd3eae1d883271f554c7e98f83d2a6634d9499a50739fa241ca993c70b1c5141fe351907ea5df0dd413852e787623eae7d583d2a5af011427d410b80c601ac0d54109833e0762002c10b000a0422964cf8b039947f661591fd03994a7e19d83d6984f0ec461352938ade4a4a91fc6db04860e12613c801101a309c828522d8f060f528bbc14322ed44ce329823904a5032e0659132a20b04f494040e18aa6135c88240df81c2037a909c401249148160388226a3e3044c0928022a3d70cf419389a8a3b70cec1938ad0a11b167484651d7875e0cf49b68c06a3870b7c6fe84fea3730cec19e896ea34f0eb41d78a7ca33b055c0ec510386f60db41c0910281bf037c0115193821e008a348c2a50d2145c616d82dd008e08228b4c7e50f11458e3298b24a2a3164c522514b8546008a7b8c59d08023dc427c476fa10a0ee43b751338b4a071a88fc12320fd44561228290a2073fa48d38384a1cb0ebc1d58a92a177010c02c4cd599aa0b82843d36d210d0afe1ce82bf23b542c600e8162a15311bc8b88464a13b019c111509786c609da846c401093d02860508248a0ff10042af84fea0ef04a40e34c318b4230c2835c33d1c513f661d58fd8a0a31c6c1e9502f8abe4c9a80cc71b07a9) (q (ReplayFast.packedGroup 6 0x1e6c642909f0e4e1acc5ea803d08c6444c8058c2100be331a359c05729b518a608394de8c2b021408385750b0618a430a85008c532f9c2fd8085006a2f5ca6683e909361b6c36c86d703de32f423e8ae7114622841fd864f0bee1e4430c8faf19b61c3c857862918ea337c359912497cf2f5ca6686db0dae2f9c9f98cc097cf0214083938f010a041c5eb94cd093615d42c1850117ce15442a78add09722b825f3c49b17ce2fac3568adf0ab612e45744beb8d5a2b8a5f3c6150db61b5c5f382670cd92f9e66b91891ac502165eb94cd093615d42c18be7240613e45f5808508fe2b742ad84c115c902165f58be72406160c2ba84f917ae5334208849b17ea021423e8add08d203b45f8408597ea335c0428bf097eb011c5fa860b09361b6c36c86d703de11f456e88a30aa2156c2fb8ae30c461ab43818cfa97d72f9c90185830aea13e45eb94cd093632f43058c1d1982532c2418fe117d5532e36b8add0ab61c0c6644c1d8c161b6c36b8664982f00cca654c118db61b5c9f94bf58c163f845ed8bf497cf2f5c6088be7299a126c2ba85830a024e3c60e8c1497cf11f423f8c17010a2f9a60ecadd0aa22b8c8c486ad18392f5e5eb853729b9538607781c488bf126c2be837908bd537e2ba85830a01536e0c1808288bf117ca69803d08be444a8f9c04723e52f5ea6d8bd71999536ea6d845d29bb15d42c184f924064e3aa6dc0eb0c16424c24d857d06f22fe4624449ba2aa126aa6cc5cd29ab1b5c38154cd8b0e15d42508085093d126ea6a93df084a52dc5ec8cad1bfa46fc82b8431085e092c156847b199a32f424d84f117e23054a66873598861cb60be80af000a1cd439654d5884a03cca6c94c929aa182c8498ca3084e330aa64d4c920ad53669ef84250c7e32b2a6bccad29ab32742138cbca993161c2ba813b216a12925ebc6d717ae338a9efd4c903de182c9ef54c9a992336aa69cd57188518ce36d86d907e218caa3dc4f128f553463648ccc84df0b5c13753918db24e42a67c6d90dae0b3ca0e50a58d5a33ea4d1d0a513460c9c4d65329a6522e1c1908b6a8f431e8474153df8db61b641f893dea99b009c0148be6a997120c1fd54c98db642daa63c6ad167d5316654842b17c923be35688eea98719744a494c193ba077c51b54bf8a46454aa5ec4cf081d475622691d4a977176c35d54b98db61b640f783ef0c2e17daa5bccad193a10ac5ec52d387364b4a1bec4c70ca20df2a5ac399037d52a63058267040d506e2ce9181a302140279ccfd525163f1278dc3b10b2252a23b7c0d10edd3bf61c9865306f9073e2c881ce9aaf076415c4d518b560f0c0ec4d4b805a17ec1fe450380ca00ec2814d479a8e3bf46a547578e561d5a69acd351aa23c842178f389aa310c421c8f1a9a6b355c6a8842d1a9534b669a822f045634b277ecefd086e3c826a3cd471aae10ac7834d47885210c46a3537f8186128a85dc02b26fd42d61328dfc9fbf009c03f4ea984ca42ea741c61f21690ffe1ff8fdf043938467028e11045a3462697c22b1a5d39ee1cc941a9a7b16042b984f89a6716a49384d2b9cf634ac69e822b1a6539ee7418231045e39ea741ce83045a3aa2a59c067044d52c632a8abaa95f15242df519d87864672a56c131076a0962969c7010de13e662ca854f1f31457696986650db64572a55c29f27c952a61c685bb18021f443ec8f930e364cec36383d2a4c30a841a19260a94f428c99d54a5871a194c95093a6a9471a04a50c7e50fa5527e1e9848f0b7d52760fc8e8aa7bb16fc24793dca93741b42df50118d5a0e2480893dca9330e2419892868cbf197c34f86f4a92f16bca4ac70b0f891dfe11c877f193d524e29d85baa92301b483445198d5a1462a47c3bb180141fe091907ea05f1684817547983be51e2a46c399270144160889104a2a316448a84c3f8b2a30fa293c0730a4d0d9e1d9836689db01ac2764c138d62304a1bec59106f94be603992f8a9170e142f280a0a9130edc59c5487907e07844105483a906272a837d06f0b7522060f08880a90b15244a7548383c224daa40c3930dc551fe96189faa327464c4294201840239e2a3ec01500160332189c6bb0625472608791c8a8f713bc16e5479875e301a86bc07121ad51de1e583848e7b1cf42de46338c6617da185c30b0a5551d63728f93076249eaa39d45d1aa5513ea278500a8e316042b984fca8df0e8437a546d823606caa35c3b120f951a62df848f07ad35ae2418d6aa8cf169c37a54658abe11b2201c46907de100c2fb5463876241c2a30c5910b1e2b9a83bc591148113ae1cf90768547136c15142a5854a13aa802c1b92009517e8f883d88a6b0fd42f985e90d7a14d2a2ecf0308563c729cec38d2739472626e91c8a8b7151442d54598a8a283294cc6070c160b6a179c3b725320bcaa2bcf91274d515680f86e2a8a71abc515545189f613f4352840ea89f415c16f544d8a8a2e9a8b5c0bf00450a8e151916aa3930a8c8e4544ba896078c29d8a34a89714ec4ed5449875e0f52a1dc2cd2875430e2c8858f148d13ae34e90c289c713ac271543393d2078c4e5519383c620ea758c04123253a9e51981e313b1197632e8ea713aa19760f2865c9d4f07844a04a53a8660cec1938a529cf3047c0264d3b87160e34502473d8e7a073212cc259039934c673c8d3b0456) (ReplayFast.packedGroup 6 0x32dc1bc83ef034606640d294c5192a314c1598d570ab219ea30dc2e1034a0b6a254d3d307de32a40178c6b006e17fc1f88cb706e20dfc2f48021003617cc1fa85010c360ab416d812911ba10942a884a90d761e443cd8cfb213e1c4c02f81fd185a338c0b1830108c6320c1168be491bb216c1f88cb707de006c00980952989186e0108013025a186c33d85511986237233dc5e90be61aec85288e28c3700bc63583ef195217fc1f88cb70bde17a4010801b0be60acc64a8cc5084a154425486bb0f2233ec7d7909f0c36017c616816306020b946418061043a09cc33d8cf2998b1b5c66186951231330e1f88cb707de32a41b88427298a53846644cc187e60fd467a8cf70b1532e6692822d1c3532ce68a8e10994b12841368666994741b42db4ca190ae077c4104c93921e17bc2f083f307ea24643328651060633a42c54c858afe174215acbe1056911962cc86d707e60fd4232488d911a0ae2614c1df185131ee7a08f2b0956365a637c4bb1e8130e61c68db3119f20042e5cf89279511960dc8c6e856b233c1f883ef056a134423242b597be17bc2f483f307ea30e436b85990ce231ec2e582b9056a31ba2e5ce71188e172a63dcbdf0bde17a433890c50572308460e8e4e98732f7c47c89191e721c142ea84b5099e41e448748cf9872175426885d517be233a61cc70117be0fc41f78c3908ca246430a82b90b2a431261cc701247a30e245ec6510ca622f261ccbdf09a2246415c8614919f03ac14b829918ca233c45c888505721dba61bc5a90a592fde1e1920697bf30e45ef8425186e2fdc63d4bdf986e10cc2148bdf084a0fc45fb80f31e2d31ee1f883ef1df210b477f4c6f8b56162a61ec3c9137930eea43886c987303cc5ef4c3797be0fc41f78c051e3a03cc79984271e052f7e1f783f117be301461ad45d086210dc77c4c118852350a5fac9210ca224ca5efc4250bd217845ef86371aa52f7e2f085e9084a0fc45fa842917bd2fd62f085e9084a0fbc31b8d4297bf18dc6a4473d876a1cf2567c6dd0e0521861e48f9a8c2b1b742f785e1182218542cb859b0cca218432884bb1c99185630a8acf18222f7c2ad8c110c2a2b3c5ef85cf0b522fd25efc6150bde17a442d859b18422f7c3388e4e984317bc2f483f10ce239025efc61507e60fd46108bdf0b1530862d58c1d910a12ac7c64c1b8b2e488a608c615159e17bc2f48bdf0b9619c47384bdf8bde17a43388c48959f06dc42d84d10afe43b230ac3f107de2b3c608861517be30e42138bd498233014621461598220fcc1fa85cb0c2a170c2e4858a8c2b0fc460286148b970fcc1fa85c50b96162a608cacf07e2391c608842917aa397a567cacf07e20fbc61b8e391c5630d42168beb1c5d305e1f883ef1c62109c71f4c1187e20fbc71c84271c8d30162128bf78bd2178431b4bd597aa30ec61e8beb1ca52fd62f485e107de18e48544acf97ea2b3c1f785c50b9630dc61a8fd097eb0fbc7164beb8b92170c7e84be787620f4a5f0c5e90bc218e25ebc4811c652f562e68c510b9a17042e38c531fa12b3e1f78e3885f7118431f42f585f60bd2457c5db0bca19a2451c0670ea5228602b802b215922362d585d08fdb1a8c93047958726194c2c886e48e6b496c9f646b38bf6305a30ac6151ca91aae3558dd30a1a3912355c50b0a12376a321d11d09f51856725842d1c7d160e2ca85ce88af50cc4f84443888620fa22ac643218e199201ec59925a500be017861508aa32e401e94b9237e160c64282cf198a1b1422b45838d92115e66386231979115622a845729aa117e31f8ce288af00f422986ab08ab00f48df802f08ae480c167845f099e415c229845529720dc42ba8c890d92337c5ec83d902c206cc3188c75045e24da22fc45f099e00bc01e905708a6333222fc02f29aa334a22bc02f007a185c2ba858308ae47cc27e4457805e115c01e802f0f2a52e222bccdd19121b2c666402f807a46fc1b8837f28f600bc01e845723ca5322017c03d237e37f485a861723e61854156824b197a30545f8845108be00bc82b8bd908f61cd2337c5af0e05185630a84b5007a52e4a64866f08b618845f0466f807a12d4a64857d0aea19bc355c6d70d55185630a8079096a00f4a5c94c90d661e5423687a18c56336a3cac6210c4633bc66886c919251cae8f987fc8d6700f430b804b0aea160c9bb4615807a1b5c30a84570ab61aae3818ce28c2b12d4a64803da7be00f4656803d0c2918a65fc8c428c2b182c31c86211965126e36b888c87fb1ad4567403d97ae00f465e803d17ae330c36d90be807b1b6c01e90bf007a1fb4042c4ab17fd00f65eb8085007a533466d860b1822339c23e85fb09363f845fb8033182e1e543cd872b0e4e0ff45f0805700fe12ac602913f18f608bc649920b183605f462443fd8c163f845fb85870afa15d42c18f6d049603a482c80990155021664e86db217e328a01ecbd7007a533436d86d7010a4fcc6504085810a00f464e4085807a2f5ca6686db0db21b5c0f7860b010a329431185f7115e19444514085893600f430591270d5e1ab43d08c6e807b2f5ca6683e909361b6c36c86d703de021401a8be70bf61854305803d08fa2b9c45188a107f617dc3c886190c42188c3278cef0d561c3a01ec6150c162f9c2fd8085006a041c5eb849b0c524e3c1fe94cf0f22))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c42d43f5898216fa15acc9f1f164212104c38927b9057e1a191d08027208415a820902be004c415801b07ea2214445854520223c6c43d8c2d11290fd641583b1056a082400983f5255a494440a88190f7a1ed42218535180216fc2b284ab0a2514d615a853b0411110e15a8209105620841d88013122615142218c0087eb20843568913056a08242a2882b0026110c2dd87d90e361f3c7c488cb193e0fd44604443856a082400d858f10ce4cac48e43f5852a23421f8c389254d057e00d815f19ee08220afc15f0bc206e4009882b00363c6c43986d70b3e3f442d68867202230b4426415f8bc2006c1f883f50a76516c5f188668027178415a815f0036004c2f483f10be6110c29a885b10ce1c2c35d86ad19a50ad615a855d0035057e00d801307e20fd40af844317c6219c0af801b0abe082400993830e1614ec7ad482b802620ac00d83ef07ea40bc42b482b8036004c47c8bdf10561574104482b802623e45ef801b0bd20fc42f985af0aa6240435d86ad198e1c2c798480781ba3b422f0cc67003617842f981c31906248230dc389065e0f4a30ac38d0fad119626483c19946327a0d2c5ad10c1006e00988210782082400d8615057216ac232885b0b36201c38281a48c2b0ad430a8bd51232119460e8c2080370f0410482b50bd220842f086370036310c4158c410b8e17047e8401b8782082415a801300361b5c2328ca1036e2fac41f401b8782082415a85e91042178431b80130e0a006c2e083f3897e3cfa00dc2b50a9e006c2ca81a51fa2201c46e43c19042178400985f30b5e0fcc5ef85630c360f0447385ad0b42319c67788e30d4e069230dc0130e16186a1f9c013104223e441781e50a9222041f9885a9103004c2d793830bdf1c3473843f38bde178480b83a7264249bc2d380c307e619a472b84f30de920fe15a801308ca3344650482182be004c38585e90bc218e49c18f6682bf156c15a40218aea15f42e9401b8026008400d81b9036e057c65088210c2a20fc4408c1e99df004c38548e78026239c42b410982124e02671c53b0b6d20961de8c070a7a2092649c3bf192533861a090628e7b0eec838413182621cf265ccca30fb52f863da94ae8cf715242db401397c2004c14b84b51ffa19ea652c5b720da4202649c34123d9306e1de8c0697c3004c2d080f12035243e6af822d1d7523be65c8e0e917b321c1c2477f87761dfa45cd0150a76497a424c65319751c5692f87948cf7327c424466d895636022e4c5910e2a1b9220ac5490b750fce45c8655121d004e5f0801327063cea1cbc6551975004e00984c10411004e9c185ef0bc20ad400987010b92170c2e682990cce306c45e830319ce3f42009c299002616642f093830b2e17bc33688bd1edd004e33d85a9002623bc2f485f30d76338a009cc93056a10541f9803d08ca17a400d801325fa156c15c8fb3012a0e5a649c2b50cf616a420a83f3007a11942f480210036324c97e815f0ab63ecc415882f110a244c0998dd6992717a42f986bb11de39da33dc5d3082b0fcc62f864d08ca1b5c15a84b50b823f445ea82b509a2479415c80f307e20fbc20a81ea87e717a415a83f30b8206942ad8fb319ee0fc400d801307de133c6498095296e33847e843f399ee33bc2f785e10042006c2e985a90b56057c1f98665053222f433d8dfe87e717bc2f083f307de329460d4cf78aba0ad267ac0c5094133be8da85ef0bc24a2c53b866918be22f407880e527060fc463d4ce9897632ea671d3831ee90e5e1f7839699833fdc96141a5834a3302490c3ef07ea04744904cd388263cc2430c0dd10c1249e23f847d1ad9232e1d793a6917b22f44658655124d334662d8cc989e64c82650cca1107d33167168d6b1c99305ea5185be91df1abc4774397998a0e5c787492d871a36ca440c133125920ae60b8e4a878322041e0882a910307944404cc79202104c47c4cc587e20fbc2454cc38f561f4a635c41309592fd699084f31cbd241e19886950d52529a247c48f07a5239e0f28820915316dc436d2450fa120de1a083e4900f17842f98c670d4d08261048703106d082641b8807120e21b480b80ed07c608244544837900e241c4368cc3100e241c43683990bde17845f9866517ea17a42f086391ec5201e403886c8a6b0fc42d681471f4a14d2403c8e710da0f343c68837023a201c635478d865e0ec43c686fc985b048c61648e798ce239a1aec3310d2a0e3480a9273101a0d748284cc3a58e17bc2f08a7724de19a265bc4bb248132d606184ea9953172c3c14ca7a7362002104c5e90bc2006c0098297044e0a6431c82091a6132567df932e99070e9c3534c6b87de0fd4a0c4933874e071a490c5a10a010b761ca82dc900f4c844998c531242164c6338907126614dc47383310d2a405440387170da9314e2d29318987736cc32888090f561222616c3ef07ea1a8c2cf8500980b10ac68f4be5872a0d1c985837305324e8a5f1c5ad2881238e36b81b70b4e3f4216ec2a106820b72389c4b91f95186e6028e6689530eec83741a5834a3f449e984a90c36314233dc82110ce04cc41f461b836e06e42f485e11876156c31b8ce0895306947e883ef07ea14041f78ca707e232d41bb81a303322f8c628855f0856355a0d2c37f06e200bc9e984a90c3606941f783f50a0106960178c6b07e2) (ReplayFast.packedGroup 6 0x2f8e0db86d7074e3fa2189c5eb03e217d41894bdf91621a544634bd9878a0a425eac29f27dd2b4e25d926495031a8c8e549978c4a457a45ec3c30b564dbc6a88c6503721b5c1cd8c5f0e020f9489e88bc839b4db40e649638542436246ec01500162372490c4131e3d24762d5874a8963104c2584919826614f412c4913879203740ea49018b1e078c1d7865710f523e63ec871b274d239e7c8908491c70e2c94348dd8b5617dc06c81d68eeb03443ba48d18a7a16ea460c6391a6122569cd87ce91170e642cd915b11020f62442cf9b26de13b2440cd510f96319243dc38d25420f52439c4fd269213e2426c5ab0ffe004c0ec483fa74a07323fec6950662529a10dc4d10ba900c621a8030805700ac11680551916086a3e5c09b0082004a3e4cf9b0f470da40e247a18b3216ac1d383d922b649e43ff81d90136004a3ccc06f20991e4e1c694488e9b16a48bc474b8b2e133c2e9472b827e0524415409f8c8a027c23c401380263d8236dc01323391b66009945e8d23004c8a546338026508a315c0131d6118a600991f08bf3004c9d545f7802645da06fc01301bd1496009910289db004c61841578026055a24dc013206d125600990388923004c952445f802613b2210c013209d107e00990c086e3004c8414311802617da011c01300450c3621a939880fb014c03e42eba096179423c42e985d6160482b91bf061a0ba47db8123059e1ff2174c617062243f471e830d1a360dc482b8495092238ec21c896905d203d489f8e1286e306140c78da923e63872188c30d20ae11d48df8311022e417471f90570922125403780f48623004c186857b20ae12442c184730b1216048df8617005e07bc3fe82cf0d3a3edc2fb8e3f1f8e18ac9ae8e59288e2b842a5896e861b004c82b8475237e012c0f7863f061a025401182a32392454c71f430d80d238fa175c01309de415c2398581237e185c0f7863f1c7e1f2c34885f70c563982174c20f20ae11d42c0804b237e185c17582e921fa346c1178e1d2416147c3fe42eb83de0bac0348e3f21263902175c013012a008c15191c922a618fc71f42e9a6ba147c39542b380d245ca158c047238107f67d892008347164460085bb06aa51520cec41f0a59017631f805c810f0c9484340858c0a199a030c0671d190176009802f18ba126c644845f0db61b641bc837f00ba2f64118802b00c231d402a80850346067466f830f05d2021c44e8755088a47bc66e81fd0f4217da0fec6d715a600bc62e802b0bf2183484c865319ad067636c837906fe455c317830d0d79021624d8c8908be01740308c75005e31745ec8231107e337c36d900d19b501862be837900c2534c5ec80610346021464e8435086e067465e408583e218cc6448c2502f2014c0178c5d005608c43098cdd0e9a47ba030cc8900c2455c3f3852329a2337a030c07103e200bc62e8bd9005632241188cad00ae068c030816901061c84812844523de33740428c9d0c0644c2042c02f0db20dc436b837f09ee184c16c86a680c332240d18bd9010a01820d1ccad17b210c4426819da9b23332042c02f18ba32241b8837f010a13dc16d8cdd0566265c0c784f1199902160178c5d19120dc41bf82d926a23052030c01317b232b402b802f18ba08c42be8379193a52dc3cc8c1501f601845f880410046310c04d8bf880c300bc62e823100c200c40758cbc806300c43c991fa80c315f41bc862880bb126c2be8379010a017403080e923b203cc822803f29ae18a2030c02f18ba322463a822b2222003c01d803f182a3274210874b1f5e427c0ce934f0346337c04380610d9232b48ea8ccc834714148ab8525195a33342148e82833b32240178c5d18ea08ac1bc837f05ca0c3c892915719590176042802f18ba126c644837106f20dfc612819d055a0b6c16c84f7007632748ec8603006e0c3463a822b00ba07f43a58faf010e1f2466f9391195906766128085005e317424d8c890b0e15f41bc857506fe067415982b119ba305427b803b193a47641868c7505ce03cc07480ed197a2ffc0ee8c4317e212840e5847f15210676042849b033a452466d419d984a32241bc837f061a31d4173899302ea310a042c49b01e632f40178c5d19120dc42be857506fe310c0428195033a0b6460a83d9199a173c15885b5144102161bc8c430afa355c0ec8c25093603cc65e802f18ba32241b8857506fe21ec64e8085199a173c0d685b509ee0b6c66e82b310e62a2a042c49b01e6310c2be837903b2355c43d8cbd005e3174644837106fe068c16c8c1505620bac65680e901090bae29b8c2500f232241bc837f082245b421e8cdf06221e8c1758f8924d62a0243dcc25197a00bc62e8c8906e20de41bf83f70866535c666916d0346337c18882d9182a0bac1588a8110e7072c0748bfe90cf006c501485b80aa42ea42bc4f105c1126e24d845e909b32f45ec842f195901f60bc807c907f0de41bf86a9061e426a07fc0ff1fa60da41ec482f89ae153c27c43ef87de280a12ac1f904a920ae00980b522d5204600980bb102120864108dd11a3205b46d348219b42340c0b58d0a8be717cc4b3833112c517ce19b833d158d0fe601683f9010117a6007910c8bc306cc17b81aa8a6b3a9c52244438caa280a1f7c9cd03c627ea00dc9cd03c224e2009c0131042006c1f7871d0aa6)) (q (ReplayFast.packedGroup 6 0x18c6ed80731c8a02ae0368609012f114c03bd0931cdd018e6d78e5d030a012c03c812f035601e472e80631c1a025c70c8077045a1894220896921fe10e472840979b06189c03a90ff1c8a01b62558e5080c7002c03c8ea900c601dc31390ff01e9018e7548bdb0822189422091df21fe0ba4832404b9b5e012c035806300de01b46ed8d231c8a38640b68029227239746ff84311b9e1e74741404b809644e472e404b989e31342228e0d20a639146708e19009636bc0748d23005206142188bdb1d5201641058d631ae2092c131825b1b9e1c8438f8729213e3a0c3558e331ca2120473780ab051e025c07181d30d2138ce229863e9b9f015403f4445888a44fc70c4445888a39142208dcf1cdd11160fd80eb1ca107ee0748d23045a10bc072885b1ae21c847378445051e44dc0fd8d629c5b414c7224e13a14e39ba708d1491cdd37fe035806f0d55375e32b93be9ba3164434a90a3202936e626593949b6b0e9ca3347a383ae07542b787a28a6710dc2994da9801e002c0b14da7872650dc3724da3926e272c0ef89e891f323e42df4a818aa62a02158c02f056130462188c109b430c7ca554ce1805e47da3a6c54f0e991e865f187a0905f0efc67047ed8b2a20ba030c46300c11cbe1d087ec8cbf168c32f438386ea0e0a24bc02f0e5d027e24b809e98c300bc63042af871e0aba6cbc32127b1362636b907285df0ecc17746318c624eea6c3c38f237935b61d693308db30e7c36c4d6b83c650d26abc3b326051b861c786e09a730cac91542bf805e0afa68fc3932265304e0f18c129a2b0eec7d14d0f863234c2292c3b526810e0e1c185249a174a143c14d058b2227cca3080c314ee4cac2758adb12e22b2c681c1e519ff0ec4654861a99f70eb42b384af243a1edc1ac9018891f123c2dd4cd98642336267bc6d727e933be267931c916350f4429928f1161336614f929a99af12ac72048538716210a41dc4d10ac24312339c67310a5207626885610ba919ce41d81df103907d666b83dd0bd6178c31c839b0dae17c40f981f5070a0a5c3398cd899af0a5c2f885eb0ce6178c642c6391ecd2fae19392868cf319e497b4bd986320f5a47ec3511a612276168834c90df0c9c44e485d83e207d435486af0d5a23ac47e814d078a0c5a272c1f103e62f62008c5f10bd642e41ee83690bc607c40f981ef052a21bc42e8271018203b4078801109ca3094420863917fd00462f585e303e22fac1e391170022233444f88eb042218e475c40118bd6178c0f885f503de00442cc90c50c721af46428d31113a0c9c3578ef0990b067c1a84beb8bd6178c1e586391cc220ec4208beb190a0bf40e58df6990b07c40f78c84992b034425d8d90990b33f46c48c2d845a361a5fdc01110a5241e25d900e90bb0f7442e486f87ba0da40f981ef01ca09c442ec86f0c9a214c00892b10cc612ec42e486f8be2178c9378f7d0cc921a60f981f5188e31241c248638aee3212425c0f30ba91f062678c14887f1c1461f401190de0e34008881d067a10fc9438862887f0f3421f863d8e0a43222a6c1df23ad10fe4378011103a0f349b38cad10d10ace1ce827084b34de473b401184b2213c15986af00210ace12c85eb0bea1af2008c43f00220964427832710de0eac0b481ef05660ab42a981231dba0b7c6dc8693000a1ccc3e0854d0b223f5a2a6c5050bd60064434854d22b21d32159c5e30bea1a9c4258c2d1de900464378259109e0c9c00882b310c510fe12c884f10c60c9c43782b3871a4a1a008c86f071a096442783ab064e0acc0978147107610fc4348197033e178c008859509ae442c27d84d1297910fe1e6919303990ace43782590c7a21a42c8843f109e241c34981230aa617ac66b84ff056606aa483c591064e0eac7eb463d8b5209642f585f50d7a446a21fc259109e0c9c43783ab109630b47eb425990de178c2fa825910c6053431e883b075e241c353884b066230b447988691fae155c2d4858d24e220bc21f9314920f07c40fa81ef06864dc41b4812305b123ce2c881e3071a0cc464a90148c7b09647d2886284b321bc0f881f504b220ec5fd925b028a0f1c1a18869062e212c2c8853b120d0966437838d0bc617d41d7825906861a9c4258c2d11e621a47fc850510de17ac2f185f50b2621742ae84cf19be100435d863d0d5a3da2479c1e30b223374189d01f292509661d7850510de0c4c09788f310d2078c2c8853b04b123ce28285eb0bc600642fa88f30d4e212c1988c2d0aba3b6c8188ec70a121aec77a48f38a0a17ac0f885f503ea07bc09182d906d21aec18748b391e622ca66fc5830b2a48a266ec5912675336e2a186b10da1335e2f585f50d7a14c2669c12f0a2933367c99310998f152465ec5910b7522c61c4838b116132b62a48f1a9267169c4994ca187a649fc3694c9d87260df2645c38d06f932262c894809907034496a4c75853e1dfa62ec923118e194445d4c4389a243b2620c5eb0bc618e2491c6530caa248a479c65311e530c62a28f50985b1a544374c25a32621a20b0c1610302062c0c68d0282c3058469c817f1a0905860b0817d1b6930866108c2502e605f46d14c25984234140b58d0e984306040c5817719fd30767bf8802982b165c9314bff9a3e38541168e0897e321bc3298842887f17ac00c843e97d707c40f78d311081) (ReplayFast.packedGroup 6 0x12942bd85d3000e0f6c1df83c31166111c35e8258800f03cc10b81f300220a640fa8c5d01da178c2f88667094a15ec2e98587000e03a40f881ef1fd23e6c1ef84471c52383c1158e1a842f004414c81f50b3a3172003c5e30be2199c2bb800683e717c42f58011052e19d414c85e307c60f841ee81f505d2199c145824f01e603b40f980071fd107ce2f185f10cce07c42c381f3042d0a2e45588970ca60c0c6738fe8849f178c2f581f103de2302003c589000e07ce2528c5c8123239c83040198ca6006200fc4c101a233ec6b54019898216447cb4011a7d617c42f185f503de004400c87050cce3a8c7b78c5d17f62fcc061839f1afa1a9c1278bdf1ee5006600880192796206c38d83b10536007c44b838b07a2210443783c517c5007e008829b0bd6178c31c86d700324f2c40d871b07624fac00f80e901da405c2728853109e0c8c1e8401f83e207bc687801f070e4ada00fc1f103de11846878fe9256e0f14458849680234fac2f585e30c72007c36b83a51ece00441858fe908c203b4048401f8bd6178c00f4019a7d617ac2f18019003f1c146424019a7d600641d083a511ae22d42f585e303de227c31c81f91d29006636b93eb0bd600642fa801f05162f8c1748fe910d206e40f98c250ce603ac071931510ba1aec676428ba7d6006400f83a90dfa205c3b6837710fa0a2c46680e301a217f46ce801111690a2e9f585eb0bc617d414584e50c721af447586af1ec917f6068845d847209ea1bbd3eb0bd617d41e483c70d7a23ac357845d1ee907ce0f881f303720ddc601887d052203444664533924e35a2185c6d700220c2c4204531998a249c5eb409183e607bc1b7809088bb0f7422e44978bd6178c0f881ef0c7223f2230c1f103de3104224445d80220a6a22dcd2d1d5a3a1c1168d40888f116c46384470ca222d445d8a771085116e491865308b6242453b8bf088b724bc0f18890889f08ac75d444790ea078c461444583e207bc7618ea3045a359a208c3932586195c92c430d921e3a6a185c1b707463fa2174c5750aee3fa2173c6af00690b163568034856348ec95542858ca2164c1d8887a84df0e4c86d421798c231e41158c8c83fb194c44b41fb8ca63dba055c70d1cd5025e1c58083864e4ad203fcdfd02b901f624d904080ef450c185406d8b461bd2033c55522110186356927d0a8648da02fceb30dd23ad202cc309060e0e12029c47f084e31f43cf805e806b00d4732404b8bda19a201ac0351a4618fc230844f1ca2391425580e91b0500d60258e37006a10dc21a80591cb900d601a8e19009638dc0308e6f00a636bc033920d1c19019e02a8603045a07f2029ce6f00c2014c71380351c32482c70691b3009638dc7398c730f361c9c42d4063859e52a2030ce6f1cba00d470c80611c1a4794728822d009638dc31091a1214e358c31f85dd061a112c3c8889b1c8901863058e1280b347947284053806a386402a804b1c6e00b4117805300b21d543ac90250e4a32c40418e5d030636bc279912f1ce5014e0298e0d009638dc212842b1c8a18948dd4059806a38641178055009638dc01691e900a638340258e37005a016472280611bb6443c0398e5d20aa31cc7288e7300c617ec6b194a905ae36bc8ba8ea908fe35c2031c04b1c6e0fec8cc847d08fe36bc6b1826f1ae101860298e0d006a38641178055009638dc173821704e639bc89b8d630d663aa46b84059806a38641178c7704e601646b191371cdd01660258d4b1c6d014e0258e3700a6016439090252411016601a8e1900aa012c71b8053045e00b40404053806a3864117804b1c6e00b4212842b086e391472e8625221e376c7d98e7323de1d3c392807c806b01b402c8e111a46012c71b80531b5e00d489f8d8300a20184390902500ed01868aa807e80b3384469180531b5e060c0b68e272246376a029c06d00a6189c0258e3700c2348c031845d088e397472286ab00ae448c9028e2700b214cc8338e7280c7018c8f28e5c80c7014c28287e70c4e1aac033920480c3014c282806108c21f7472e85030d55014e031920b1c1a01b40298d2308c2228a029c04b1c6e00dc8918ddb00a601dc3cd872723ca397421b817b00fd01de0258e3723ca44b472e8c731ce501b672880672922477403b40638c7e018c6918e27189a10940368e45089601d48ee8e5d05620164706913f009638dc3018d23031e360c0288d9880db018c6918e270c4e1044033949120d248141128d831bb625ec0bc806d08ba06c4298898d01a2256a02ccc4d189e08c4706804700b2082c14282c51f85019e1448e6e80c707c4033803b20d2018c28180fb08c2113c01180d71ca201de04b8e4480c7019c8348627269647440318461089e39441748e4480c7019c8348c4d092e38340308e5d009638dc14a8063082210a42988adf16ee07e458e404b9cca012c03b8d228097012c73284f1015638349058e5d1c4e13dc3658e728157399405590fd1c8902ae73281fb045a02aa0fdce6503f602ae70c913f0156360a174d13f012d07ee0258e6509e23974218804903f639448fc8bd11ae2358c2fe824f114107ee73284ab03f6360a0e9c61723e5012e0258e64812f12ac6c14063a08a3912025d1390c12012c0318d2280ef1824031c45b00ed012e02580630c12025c6c18e51095638b2031c04b1b06))) (q (q (ReplayFast.packedGroup 6 0x21c425a84890db21eea21dc7f9091211ec2d483e707da0fac3ce885f0876194424287a710221f0a21dc4cb087612242d488710db6152c41c889f0f49217e26588588ff312ec244c5a92552122442f46db87ce0fa444b44898b3616a42e791b50876132c36d890d07ce1a3c2a584888db716a42cd92828d1f4c4c41844899c5e47e472a443b8b52132c1f383e911361b6c2cd85cf096a12242c3887105721a3c4928c672626237c41883370d2a152c36a843b0f031e043fc468fa36a029c25a88b507d60f9c2c984870f560fb43478c3a916b161c3d2c6d9112512262d486db0b36173c25a889b0a2a0f9c47d928b116e1954456890b202e029c24487a50cf922b61f383eb0b264a7496146db8b52226c36d48718b321c042e846db8f3a204426586da8f3b16343ce85d090230d843f4885e8db70fa41f586db10221ec41d484b3095a033c25f8bf88f3b14543ce870110a91e763ce8870913716a49544515915a1452445d32b12352226267910a905703541b88c528a2b132c415890d0a2a222c15c4515899620ac48688591112132c2d585a91106244428a90111135222e2d58889a55214dc445888891670ddc011840b09f522c63518fdc915b12fc3aac3e907d61d52455c41b209a176c005840e8f7f14fc3df48a98efa1e2c9ce48a38a7e152c419489f9a4e051c88d84d705c714b431782e2913720b499288da83eb0b940fa48979c5e395487e8e3c912319343498db49113153c488482b87621fa61f483eb0976493437e47a58f4a1fa2408c3ed07d620423eec38d2841132e268882b0fba0f3426880670996222444588910a6e208c2ea87051ef220f2033c55500ce437c2ea48918a86222e1d887be83eb1afc0fa47bf87da0fa435687bf24f922161dd88758976490a3eec875099622143ee889310831c0442047dd8b0e1f744384885899621d41f383eb108a20f42cd928b203629dc43b80a7110e164c440d2c30cae21f640487ab091921d6265887f108b1344415c5ab21d91f76380839b0b320f0c6a885ab07ca17440cf855511791eee1f383e907d6224c2c98651090a434425644cb8996210438087bb0db21d623ddc4d109961b642cc83e907d649ac40a88170f7a1c6425987bb0396019c3a7851b87da0fa4356851a8f77132c2cc84d100ce4b24097926b10361c6c46586d90ab61eec0498bd903611eee40c8743077a1eec65792f110891eee4188c0712351b661f483eb0db11d5692693ca8db312ec926926a89971d5426587bb0db224aa3ddc4d1105616340334515a8f2150c39f87bd0a29132e3aa87bb0b361f7436c855b036a49ac40984cb0db6164c48d47bb8ab606d436c88650b5249ac40986db0b26217442f46d987d2150c36c87ba90d30e3499747bb836a0fb41f585430ef61eec28a48538b36173a426c5930f97194443d44cb9efa21742bd84cb18ce1004846903519bd1d5642687cb0eaa132c434855b10ba15ec2bc8a7710a521be409926a90a711ec40f8853206642348448123018a40d2434c55b109a1f2c3aa84cb21d11d560da83ed07d6310c2b788690eaa23ea434c1b510d2406c91780a710de0474418486f87ce0fb41f585930f861e9c328848c90d306d41f683eb10be1d562c9875490bb165c81f485b812606aa429d3af10bd213e0da83ed07d61f0c3bd880110264cec3628c2a909b20e462183bd0b5224ac2ad92ab10361c6c049884d01a2235414a8297119222b44858633065a0c64474946d10e1213695588170e320fa41f584b29087134488548418ab6086a415c1b507da0fac3aa4811a4621bf20d7c093035d1f7626880668f9713441e6879f8ab643a23cec59310bd1d563be881924d51b663aa86d88f371ab43aa85128eb323ec97888548eab1ef440a92aa8e9f246c97888648a2b0fb41f481330a290bb62d6927080570bb4015472b8d265202393c54928d11c967748d5f045e3aea38fcf0f08563ca236dc3eb07da1dea36cc5650d5a144a355c683101e49aa353c32706560c844ca4691871a3f6499d46758b321bd2299c577233e0292298c5310a6519ce2d5846103b118ce1c583d0849f16449104037806e093a318c3b1071a3c6c2c883d30d921b2c91d92ac8c57051476881a901aa03641bb40ff836e03fc2c5462981da189e12280a48417011c10546218746071230bd26f25e222bc963407d8c1a19141454007800e01f22fcc0070f9517de00388dc8beb001c39545f1800e21322f5c0071101178e00388848b0f001c4454577800e2042276c0071055004e003801289cb001c36d449b800e1b62201c0070805125e0038632892b001c3154491800e18a2230c0070bf1117e00385f6888f001c31840df800e037a222c0071b11108600384ec82af001c0ab4377800e126a1b8c00709290c4600384908617001c22f4303800e1082174c00706e10a2e00383108047001c011425983c252b2127d2090c06471210bc1bf03820da42b781d883fb0e24a3541fb8b22151425e88a883eb1ac401a41f38a9241ea0f8ce931d6e08b46ac41ef81da2ffa008c0cf136d001e2f885eb00220a5c33a81f3000e11140f985f10bd6004414b86750532178c44b81f50cce07ec455400783e617c42f58011052e19d414c85e303ea199c7b7800703fa22aa003c0110532178c2f881f50cce03b407981f30bd607c42fa8c5d042e) (ReplayFast.packedGroup 6 0xd9448d448590da16ea1b2c5a1097231a47e588be8577164481e932d014e21dc45f41ff8b224cac4198a7717e623fc1cf81e50f362382065c7a50eaa0644065892b0a4220cc3a784b92642041c09482bb11c1032e29081910eaa032c0ff8364887b526c93541ff8bf207fc2d386d7073206dc1f383e909ae463c80b92790bae13ac05880231b6a137c27c8e2b013e14720ffc3e707da0fac80b80a7087a06d40f08a771062163c0ff443da02e029c1f383eb14ee221c2c7848686cb1d54065889b1126122429088390322163c45240cb8a4206443aa8365121620e40f280cb124a163c21e40cb83ca0ec4065812919fe23a2065c5a503ca032c90988c9122e12f447c43658a4206443aa873b06ca4bc41d883e707da0fac26587a70b1e16dc3e787d10f861ea4242864d1b6a13dc2798c968f4f20c40f285bf0fb2127438d861b11bd132e25c883103ca127467f88de887b0cf426543658a421cec08381910eaa20a421e88fb0972127446c82bb866e163c1f383ed07d616dc3e787d10f861dcc3d4835b06ca121444882ba887b11ec21e473ba6421d52290c52103221d543d2873b023a0f9c1f683eb2642242c62a918f296a224c2c685a5014e06d449281ff8f861e9c0ff4521879a1d543d285210e760474990843b114d14860c887550f4a078c290873b9ef224aa290c1931ef2224a0c9c147137a349c1b983690326085c246c3d9017615c4082881083270464086881083231d543d2843b125206440c98835091a241421d8f7912624cac48f8883265a10ec05380c111aa21f2246c43b0eaa1e944948191087614840c9c43b0e7624c40c98905285a231424687bb9136223a246c43b07ce0fb41f581b514ee247c44186570f861e9c24680a71cf5064e21d873b1262077c0c9888f0b5a2184469838d25691cee21d901724f21cec48281df111e02c42d6815701ca075a39dc43b0bf2223c53b86d9123d149635785250eee1eea0c9c43b064a077c4788fa5111d064621d892903221cec44b81931069225e0c8843b2626127444b89048e7710ec494873b106a10ec98988a78aa64d8239dc1910876064e19f88a6832310ec0c8888f0326241439d89310f03342c434473b8876064c482849d0e732394294c3891fcd13ae2798780893b135c2d088c30d464f1409484eb093a14020c9c43b0326148698988348327425421d8191111e06d41f683eb0b4204a447285210f861ce40c984f118d2231462b8e0703f2229a0c9c10703260f9c717843b0aa2245403d88a68a4310ec08a85a1036e0f9c1f48a772036220c2bb89310dae137c7178e2b09e6147404f8db489bf13c427b8e3d1b6a106424e4191887616b446684df202e0ec41e688c7020e16b421d8931071a0f4c3c187871f121cec094811d11ca20d40c8812f0a42486c88c4521887624c41f384f309e21c1c34a8f1489bf10ec4638fa511e20f9c1f485211c7a38bc21d8fa511e201042d686af006a18bc27b85290d7a075c26f88108a4313c41f383e91c56148417348d58cae2312463c5ad0876231c466c5151209231e1e6843b26421c1c46688c7106923362a98e5e918f0f342d0816920d63e9465f834c8bf316b45fb83c3202e4c842fc81d89187169c26b86a3025223062a884fc917702c40ab48b58b421644a1681c1014e217a452c3ed07d606d40f091ac91470fa41f584ac913f5044961489b8b5a1452423c4dd02a2044c8c54755887621ac3d28865113620f43aa884691370ef444d48558eaa215244dc43b10d60fa41f586fd102e1c6426084ac908f21541f483eb0b5a0f0c7cd81a5019e211c64f87b309651efe2c887be912f0cc4472487d87ce0fac43e93fa910710ec2c88593123d220609f81490aed21e6882881108be07523d1c8110f4521de1f383eb1101217e1f383eb10b321dc44088868db706d436d45e3838a0da440881d50f92050c2f1845e9023036406a80228217042c0ea47f98fd20f1c2d081d51f36053c2bd85770a661d623f4c0d912f51efe1f683eb036a078c8d644cb87da0fac2dd84cb0f9e0d6c3e1475589821d52189c591062640523cdc389065e132e1f683eb091e0d848d64487899616dc66184868f0313dc717475986e245022f1c57b0a65146e06c882a8a2b0e641e185e2899710ec25c888e887b1d64485443b8876132c1f385150fd2146c488931318ce20cc45188e1066e1e6c4958695114a0f9c1f4807b087a1e0436a479ba36a1c0462f8cd1093a3c1a28dc5150fd2146c265931318ce1e6c3fc853f07da0fa435687bf0a260ef43dc882310f21fc419b92fe8ff30ae4441939f10591e6e8da84cb07ce1e6c3808c5f19a212747838e390a7e0ae23cdc9170f36224a3f4c51b0876132c42c8865107a1e6e1de87be8a37145421d8d510b0e04bc432851b0f7a2054913935b108d145621d851509960fb41f488f711fe215429f86ad0a261ee43f8879b10fe319c46c87e907520edc3d088ed1216496c34a8829066e1b423f4c515087623fc26587bf11ed1e6e21d851511fe0fb41f484cb11ee14fc3cd47bb902a30aa3d2c6ad07da0fa428987bd102a1bda3cec4cf218910ee2a7843a8db70fb41f587c2891329dc492443b887616a428a8489255223ea244c5150876122443f8fa511da0edc3f444898a2a10ec2d483bd25521fa447d443b8876166c2c385a90b9e)) (q (ReplayFast.packedGroup 6 0xdee1bd8cce8ccb48fc33248bb805e4d5245bc3bb291122d68df91d309f11c7e38f8d5e915b15cc05248a9848609c2449c14d02bd1e4e38d8792818f052c44940b7816e031a453c37526de107a452c6af05dd228e2c885b729421a0a44bc5af159d224e0a08022911f327c445c5491945221e20c846691070ee4068856c90ff151443ec4bd0b6d21e6a068c9e81fb41b4a57404b81fa3cb46da85df009521de0b68dba90db0e2419892b690d732a460747a187921e82063c0c70045219642a848890bf193495843e989b60fa242cc291048e19a242ac58f1485213e330865b051520f63578b8a8d0319543404839876e403a41ac58f178520ce2c784889063177c8be482d8aba160a3e6c3a327ed02e687587cc8013002405c482b849e2cfa414ca11145608444f7482784b6098c1c248238d5e531a40fc6af173117660828022817302e42ec470f81721c3a004c0b900111efe067812f222d14c62988cc48f7705ec6ee47a78d264bd2157cf9327f642842b482ae80330e4c00c47a5866e37423cdd41f0eab07e43a7c74f1c1d0f9e1f38ba08e9f0f8c702473b8a921644242473986464ada393c0cf025e463236dc2a11c051b66983822300e24632348cc9321ae20ba04dc59b22b60f6402083c70ce6026c3ff468fa432326a2e4c0111da115b625c924a8a4b0344842904915a514861d88f81193d04262d583c307361c0445e810910e10aee19e82ba8a3b0cf439344b3875a41f2244c4c128c510ee2608efc839f0ee426080d1039d105e3c187cf10020f4c65e86cb19b90fa608a903287cf1afc1734379897e1a0a176c59d09da102c8c1425187060a420d7c55f035d07fe11c81f904a2204a085c0cf0965032e322902681931b1437140b983fe10ec43581b7019614dc1f485210216223c05c86d70b4e0e9c62d92c70f8e070c34c88e5106a0cdc2a1854b1252245426b85ad0bf2162c03e841705da3b240ac834c817307fc21d89310216223c43580cb0a6e0de449486ad0a8620d40e180c9023a0dac1b483a3073e4cb44829105118a239495680b90d2a204c48f8f9318d90de60ff843b0216223c290886b019614dc2d6868f0a2a24140c988350a960cf448a81930b5a145426b85a118ce0de47d2848909f60d348708ef6821707fc21d886b0196042c41a83e712620324482884f2656220a1f3c1ff0876042c28e8834821714840ff843b021624140ef833d07ce24c43e3873887cf07fc21d810b120a077c065854b122a14841f3884f1106100471c410b887607fc43583990a4a042c4984525887607fc43583990196152c48a8543125214841f487c711ca405c2eb85770a4a106404588f102b615b2290c1ff087621ac2908a770e1514860ff843b123e07fc21d85210db2223a290c43b03fe21ac2908931074e032c29b81c3106a150c2a589290b922452347c1ff0876032c29b86a90d5e50240ac88f08a4307fc21d886b01961b7438380c9106a150c49487bb03fe10ec36e870710d60e64085c43b03fe21ac2d08c67038a239429088830db649da064c1ff08764c4c43540b9a7fe02e4064845f0215071e1d180c1038d178e26693da8adb15b40bb817b1a3515b66e9818b1a19148621d81ff018621aa0eec5ad02ae077228ecf7910d507fe0ff885503fe032c29d88650a3a3154290883c8a3b07fc0658549103d032605c80c900450fb62bb901687d710042668d3d094107fe2d081ff019614dc28e85e30a8a152448b8839023a484c492858f2626242c070871d09ae0fb41f58c67207a23a48708e210662441c44981b503c615b499745e39ef2032c2a4854503fe147429b882d0a42208c2e4c3792641148693584c1102e1c64451451d8a3a152429d8f791065147629d892a8577194c6d341ff819607fc15d44eb83864cb41b58369017602c443c42bb8a760aea26fcc53018616949ff810d0bc50aee2a488330576222a0ffc1ff0b220fb41f581c3207a4cb40708369070e029c34989bd0dc620043e181b50186217a265c31b0d21123604481aa83ff032c2a481fe86f316b426b8115024e0d9405181570046106417643658b5a135c2d081b703ae3e6c3e4815706f245821adc0cf042f08e44db41ff819607fc4188217285a209c32b88ac842f07fc25c883083ff2fcc53b8369105207fc2da8217104616b49b7882b1f35085e2c883ed07d606d445441ff94ee20a42c883ed07d607fc41181b503c61f0c7d341ff94ee20a41d88bf306d20fac2d68f9b0323033c92140cb8f4a1d540c880cb03fe0d6c1b28217091a49b4413448d86ca314c10b87131061085e629859107da0fac10b848d036a1efc3e1880103860e1c1d183990dca22dc32b88fa891b314c45a4217828e26f4693821706e60da4246436586ca137c02485a1022a047426544df8b421c7408a8127099720a43df8823090f16b440881d711761f221b2c59107da0fac53b8365036a1f0c400868f2586132c38e8486899713dc0708487a85a209a1adc1ff090e0d6a244c5a109ae2302243c591114a0d962c883e707d629dc24394b5014e030405d8364890f29dc2c883e707d639ec053804101820d9605884e510b10d6e2c888a503fe0d6c0f28c6710fe23647d2824f11d90d6e2d08591114a07fc1f683eb235a0d6c2e48f1b10fe16b41b288fb0186146c3e443658cae50b445b41ff83fe) (q (ReplayFast.packedGroup 6 0x1c6c32a8a0510d227ea5ecc2950081096632e854926be289419e858f04b216ec3ec871b144a2f9c1c589f887a719742a4858f0b761f6438d89d507620f4c1c589cc97af0d4c71485f38be60ccc8784bd1852e01022ebc3991cf6175c2bb415783c2055a20ac7db1529055e2c7841481cf25140f089d88083010407381571106262c0f08a0f113629e25bbc0d1136d2a0614c897c9107130428acffd193d055e44180e702ae2fdc0678fa50b5a131c28a8a09076e492a0abc88302ae254449d8a81202e49bc05389730caa2d7e935923319352a06441815712a226445408973167b4a443ca4a8182ae220ca16893a82af010444184c70b1e07844e78a81202e49bc0538a5f0caa326c3d487d102ae16da540c0e7110601040f089cf14fe19445408a5f0f2a20243d58e7b1263029c64d488381ce24c4441495784720ee423892da91072cf42638c9f102e1f9434089571106253a4abd42d12ad2cf60738931008207844ab858f098e327c40b88190fca1ed43408acf8b6e50b4a42495781ce01044ab85af098e327c40b87e50d020a644334acd898e0e5a447c4c7111d2a0614c80e6878312e41e049ef99461bda4d0c4b9197125ee0978bd48e230eec38849699f9a4c445488a8702520b720acc1591925010602080e712d2262c26094af0f9e3e2493587db14f23e9459e496991b2164464f82b510321ed426085bf0a92270c4ac85f91289255e073893197ee24be067856c808301042d78703266924962a2854912ad1a96492847884071a94095820292570e444e849298ca219544c144518ca219545374041808216bc25c84d308a1249e93589ce88a319dc72741578a922542020c4b90082249c0ab85490cee03c472c8c171ade11442418e34924f010449180e6924b19241c24041808224942a481578b1e055c3e78c44924b154472441579f12327c9a689508083039c36b81b9078616b45fb81d901aa055c2cf84d70812162c92484790c8a0104298492381d62fda48fc38b071a2c9a470c4bb0d0122ee02488e0816f107c05b456d877615b21f5c3b7219d007e0f1801e82cb16741f5416182c20592169c2d311750dee1ce837a8a3b079428e4673878e19ca0fac50503e9246e2008db88e5b078466341cd875e0732013c0270e5924661958cda922f078448c490d985e206a0f9c59103e523362c888cc83e70e340f940e78982039a46dd235258522de2a484a881ff03fc0f084b9153107f62a4906e81ff12e44d740e781ce22dc07f81fd11b61222485c65127f507f60fe890b01fd07f648680ff116e039c4c5858f03fa12744c249158b1e283a486c0e7116e03fc28e893a81ff22dc07380ff168a29d447ec58f269922de45b80e70a3a03fc07388fd0b1e0ad454c48fd81ce1cf245bc8b701fe039c15a883312b1090e120824308f1227e5c792c31611211e192884682bb415c0ae40ff91fa03fc073889f122a2d5c4c583b11219245648a88950b7a16447f68b26922b1cf4488d42d2185243e50a92c313e924361c689058a920cf4a4f48fd91fa2412485c0e70a3924261d693a6920b039c44f8a0f128a03f464f489f81fe039c41945b98b961f3a07fc5b9287203fa2dcc5af113e28cc2c780ff916e039c2a485b90f9e3e247d280fe91ff0e8435086ee916f261c4d780e70b1e1cf21b2c38b1005039e45b81e303ca0d94073895912a223fc4af942d18ce253c4a98331108d23fe4a883ad24de253c1c58c9f1036127438d8ff312a5039e1b285af1f4a23f4092815b069a1c1c76980a38b5a135c10680a301b2039c3ac48fd8b5e227e47f809e86cb22dc0f285af2986251449d85ad1f4a0d9449f4847871a227a1b2c327075a1abc2b68c9f019e205440d81d70eee1c6c0978ff4841b16842d6836501761f22092c5ad108e049405d80b11022055c0eb41258b5a211c09287a302ae204410648b7916e3e9447e81e114ea2a642a4858f078123f64d7898711062552092c39f024a06fa45bc5af11fa078445b8a3317122a642a488ff1972027ca1c48b791fa163c44580ff916e1bf204fc5ad0dae4b1c2d3901724f2027c07f848691ff1c1c2d383a724f2175c24348fd916e16bc4d7898708e2490c44180cf12aa16b47cd83690e1630cc3268651212e26d247dc549197122b635789a0841b3e6c1ba88ad0f91010e1068047008624ca0eed30703b920de1df883691af163c46b41dda7264dec0ee402b8c3a00aa43bc8771bcd23e62c283848ddb1bb432d921491ef11b42338609214d23c62ef900683bb4e4c99e81dc91d323a427d48ed8c5e451a475c4fb09fa23a634f840e91cb090405248e19f7213dc37a48df8b221112325c59f109e1bd432582e8889f3a2c2278d37045a3a92227c2311a5d08ae7118e09045638520c3cee9089e3a6a0b2c1651a0234640c38d1c8ea3176c8d241bb83761d4246ec5910b1e270a05bc023016e029246dc5910b1e2d5a46cc4c10e79235e263873c91ab167c54048d382464ed2466c38d091d232608b9032888b151452040cb81961112463c591147114ae297852b029645ba171c1470b5a0b8c88348c59c62301471f48c3807e01240d548c1869a056c99346a7875e4ff20adc15b0d4e23020adc6a71185054e0ad81530045230e19e8331132523064d0833716bd22fe1958acc81c3038438e48bd8ae2473a070d29501c1) (ReplayFast.packedGroup 6 0x319c0678b7b12f646320fec0e703fa12be29e83c30d5a130437b89ef102a205c2b385650f7a1c6428b84af025e033c0ea46c38b3e18c6351917083fb039c09880410842290a073c0e7026218c40f08a59067e01841dd81fc8c6304c4318881510321c5c3a18c1b14b20cfc4474631993e0a5c9cf8a7881cf039c0d1839b0262010455481e124de2c8c571833f18ce1e6c5bd40e78262039c39e87d2834704c402081a303ca07843188bad153228cc2108b891b4221a2318c131008218c43fc888b0a7a1b0c5ce8da118ce2dfa361c59105321b0c6408b0d0e2b130438a488b97862e6414c83b716461bf47fb87948ff3430c5218a290a7a1a2c64047598ca613047cb46c38b221a2e98688188c63010409886310842430c521853d09823292318c1a303c204c4556829914d21e544008f89193e07f614b8a788347010409881fd0b222f0c86181a318ce18c20fec131008207f4361868b026223443ec871b0eb22ec46728ae68eb34edc633813106262db2361c1310d16291c9db8a328d1704c402081fd11a21f3c7c4868b193e1d62345c8d10fa23e4c3e78f890532327c3ca829715e507f65e181fd09122eb20fec43b05322c8a0d1c1310082068c2c8943f273e2f0a0d1c1310d1607f43618aad03464edc54c41a38d8604c446887d11f2614f40d141fd808204c455483bd03f91a2e86181310d161f4e098804114850ed61da86b1181918c65bf84211b422e7209acc81026a18c20d1caad0d5a25a40d147a58a7a1e923e1d01114391d6614b8b568e7b4e7c4ec468b8d862762210c7e90ff20354210875906e20dac05d857708c24a02340c0e5202d18861ce90048a6751fc51c449b81ba21843f489130ade15ec0a7853309350ade06083a326d618840df87e90aea044c20f900482630adc098467b97ea316a318c6b50d150d8e09a86b10a2d04c633d858f008218c41b18131098e1f0c5c58681168e21842b787db18d2204c58a87a91f2619549618c9b280a2ed2340c4c7193e205c3f28681285a2c52098c58f098e04c429e86c30b6e2a349b187ce82632a6c5c581e102610d8e318867b0b1e01041b184c10f861fa448b8b4712260a540a78b150aee006480b8bb486c7163c26387c30e7909661c7833303f2095412980a706c6096239ec4c70b1e2a6c0f083bd20e118c62c784c70f86010439e8297098e163c44586308e7b1cf40f0867b00822d7c3e947c38a7a1f0a3e9c2990b1e131c539853d0b6e1f3c7c48c9f052e131c2c785b70fa61f9448f4a73898e29ac32a8cbb052e29ea39ec67b0b1e010439e8b5f098e31143e787d11f121ebc1b08c450f9e3e245394b5f8fd2175a39ec041052e1cf2447c6ad285d1cf662287d30fca131c2c7873d0532223c361891f8d02297a447c4c70b1e1cf49a68a7a8cf719ec29e850f8b1e247a1b0c4710dee1bf4256850f06c21dea33dc041146a0104263858f111e0a4c5008655294619ea539c2970c61247e25c87c38b6e1f3c7c487af0dee1bf423887c28f4b1ab43d249178ada033c3fc461b9902186a318c7db0c612416640935b1411223e2c7888f1421230640c84b924b91f0e25683610a1e1f0a162c6bf05891b0e1de89168c63327c59f461ba6b629ca24ed35b14150826356948e81ff0ee448b4041841203fc3188945093a266402081a512b2186c5e889af1a164fa2318c20901fe2f444d788dd1386032430dc0ff17a208244d7804103c606944ac40c9871a0ec478d8631082e1e147c48f9301924ab2123c591294908fe197861a841301040d286c3047e03fc10488c124de091c1c58389093a2c02123c24703ca2412123c3ab075e2a42104c5af008208fc5e888c124de0e9c36b86c303ca06dc07f83b10e16316c963860d0cd2091c5ef820907162416260890484130794580854909820822460c6c301fe2f6448f84c10d860ec40f289048d872f4407f80410d8607840d28a9890d3319c5b646c3808206945e880ff15321524260843c8c370c945b1423f808203fc5e8823f01ba4e4c2d78b5f052a2f9a11fcbd10b5e010407f8b5f0e1627645f8823f0f8e230211fcbf117a216bc385804101fe2d7c361823f250a1e0c51987c70c3508fe1e2823f10d12fc61de8bd10b5e010407f8b5f218607f25f3ca33145227fc19e838b25cd2d7e0d285348e5b1cb459ed01f0f2925a63498968959f1c5ca1748338fb62c2207fc0ff0b5a218402040ff81fe2cf45e88955159e131c419865d24de4b044a74833967a03fc5e8883312a92b3e4aa83b112be2b3c4a792c3100220347c4871b255a131c31986c91f952b3e4aa838d0b1e092c263890b06fa202c32e87b5159d2cf647e81e301fe2cf45e8865d24de405c4bc8655014e2d7a59ec8fd03c603fc5e8865d136a50b459e897897c70ec49d34bdf878a42ca434cc511e862f5a0abc38b14c103fe07f81e502ae311207fc15717a2163c2a485bb01fe16da0abc157056f131c28e4259856e24ca0abc7d104b2055c5e88f930f5221a454f926f202e299405392ca90d34b0ca168a64824f049c08a83d381ae036c011425983c223f20abcbd117b2055c12c83d282af2f645e8815707a7275419e83d28c370ebc30d88cb13ed055e02083c517b22f4432e85af0d861c2c0ab8c5117ae0a8443483a105070e141418e7090d31f3c3358e6b10d20c648fe48698fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2211dc21300220a6c11e83b118d2308c2c687a9071a1944a1092a304762cd23d4c3b116ba2bac5c292f71efe0fc2344c881035108f652687dd1425084e0088213047a0a54344477b81660c44063808903611a265398b48847b2c5c32a829b047a2a744038b8d097620e211ed2e3162d084e008823d052a1c2c11e83a524de084c344877193e21d165098a2d0dcf22947d4468993ba3ed42b790270c9a4a22109d26f0762084a221c3b1282508f67bc80f884770cb45614215819e1cf2109c917142503e62219288801312ec23886510b2606d41dc8ad3243a1ec43db8359047608f43d48f930ef61d143b88cb7252e1b9c0e88279006617fc34480f9042608540044bd189aa14dc28b4b9d915a2d225ccc59325452d7e0788e8a95c702240114a818542478253dca13115a280a4abc0d115a5222e198863290eb0cc440147f9821e047c01147bfa2a25292358c55322f10d5619d8ac881371a541c882b080231ac4008888b0136161c4a2922718ca033c3fc81c906a9026e35880111116026c4ac8a810f7e270c93588170fca194c4ab910a8f7f16a42cc829718be1c044c5864d0ba64bdc40789568137222c358801101360a6414b87be8fa7203ca1547bf95c624a433586770f7e21d453d91b522161f4c05380ef096a13442e68dd71ac20ae421b8f5295c716a42cc829718be1c044388677115e174c99c8f6692470e4c49c47f98b52166438089230ba51efe4c1895f115a2642358c01105321efa1aac7f90d620d5439e46b19b66508440087af0d6129ee49a83bd122e24ea43ac9291edd1efe008888b0f7e161c63280cf128a251c84088170e322b4a3fcc67b13211efe008888b01361efc4be895924d6205c3b685fd0ff11efe3df8875126a24a453d897f138e0e4c9764a7b94f6252a43ac29718be00f438088af0c1a19a42f686bb0cee3dd4356887510d222b44ad47bfa36a029c5718c6716be164c3df88090f5624a465b4b5f92be12ec4948fba95c70e648da803d0e02185c8658cd10baa134407782b90836351a53dc3bd110a24e24abc4b50cf92216660927c8f7f164c961901512e9042e40a88170f7a1c6420985190a2604bc2b5810b222d0d5e19d83d0864f260c96c895e85e34da4961401191160044178928b12890bc6442888b0022255c9138a73130d09ee1938fa910361c6c40b876d102a1ddc357880306b20d5c13d87bf05e12216008888b12ae489c442928b12764a2c9e5893f114a24da442c3c7110a1ffa4abc957135e12ec4aa83bd08e2490c0688295130d255e94589452516255c14a893a92af4a2c1d6891712690046445801112ad221625d80cf0762492a008d227110a26bc4be898b075a08e400889a527361e0c19386328023489c4c583c700221ffa442ca7b244e261c1dd888512f129ee91392890caa25cc539cc9f138b205c3f2928c923f247c95d49c1a5224b0a4abc95712b226bc1d7897d2796206c38d8633067625aa4abc95712f712ec35549718776245e23884bb122d25a697b896187120cc460e495792aa4c8c4a7491fa6ca0d9225bc471096e31aa445c88b0532241a48bc0d12485229640b876d102a1ddc452490791160a5c4c0898f138223ee32a8ce8915b12ec4ab488b911627044d9894924de30e44e4488b93662704991898090eb1ab44bf48698d5a26323e1c6ad128d0e7e1cf8cbf022615dc0e2423fa04240aa04dc23f0f86026c43489490bf210844e281f5135121a604d89490136257411f89c124de4b8c4c047c3813626cc38587c301363fb44c0462585420b8204dc23f01360a5c3809334813708fc43488750c4a261c4a083a7202e222c4aa809b115a00d435f888f81e2442a445c525135d189643a8625131625f49d489088c4b189449c8875202e19dc25d80f11c9d189643a8625127624243c487e511c1189643a8655202e029c6b6862490eb21d44bc922712aa0ef44d788858caa241a43ac3b119524e9c94f896090d34a2c4a093cb10361c6c94f893690cb00d47ed8e628cc30e9433086070de9207e77f8f33086e35323e1c295266918969448986850b11bc3128466847f08fc1428702847f0a144e089c90ca24ef414c823e850b08fc14282990f8625f43298393128a46d405394290ff30a5c4c547c3847e0a1414c86510f8646d42c380a7052e1f4c1c992c3100220247c48765257649ac4a847d392e650841c88c6712e91f0e49c92c310023e2414b8c9f12751cf623888748d63254463280cf15a50a164e18285053219ac49482971cd2252c86a91b51fc20f8c85380ed21f225c233dc47111090a1614c89c30cd624a4735423f847e0a144e489b5251612be7f68982850b08fc14289b3135e4a2c4bc92c310121f9494588e112f10a1611f828513824a2c7f6897c847f252c4a08285128907f63588dd0834716449fd412987161532073c1310082068c07381fd047e07945d68b8914663684990812916d908fe0988041095e04d45c48a2918ce08fc2948b62826b14f41db86b5026a159460044af975a21949378fed164507f609880e703fa07940f08a3308422a620fec0e703fa068c2d7870b0a9219ea0fec1fd01ce068c09885af0e161f1c3e18a3283fb039c098804110ca2eb2073c1310082039c0fe84af0e791e6e34586f68e7b2e6452184c10fb620543bb8b99076e207c47d85672486) (ReplayFast.packedGroup 6 0x8cc4d9831f053e1e9c04f8b17071e2d241e78b170caa28dc80b80a72851094604f825104650f3e5d7827da5e228da128c421146d08ce04f89b303ba53042d383a717e608cc13e8893115e2e341d385a723d61c2c35786f1271a094213ec9b3171a2dc418f83a70b4e1c2c1a686af0de2185c128d1471ded08ce119809f03ba26cca6083c5202e02c41d38bf32642169c38592b90de2185c09383710d3e1a6410f82508467027c58b81dd136653041d38bf3175e2e7454e41dd813e08cc2498b170786077462a83cf068a201c33b86db1c4a09f455c41dd8926027c58b8297092608cc04f8b1713020f0c57b8677077612dc58783cf157207741088e16896f3e9459489171571124e11984b70df20f0c2498c55068e0a5c36d83ce89271be425b823303721edc56983cf17ee16b40d280d509ca1d5405f86d709251ece10b898e8eab19dc3d987548f6f12dc53d86f88eab19dc48389f1067e389237cd38b096d124e9e2905b092620e225bc2330df212dc62a83cf0c573b441a280e90c551be63aa82970eaa1be42d182330cee1edc1e78bf701b2033c1cd80e9069e40741118cb3042e2b0a3dbcfa50f6e26744a4cb3517022b241dd8917867e01823dbc7b71ce20f8c4a4896e8df31d5414b890704661d541e1891715a628b41e786af076e16b437c81d9102a04bc3bb8bd514412b4e2fc83ce922f241c11987550842288433b87b7866e38943d9c3e31ce11e9e0d293e517651d5604f8b7106a6252456c46cf8a8608f2119c9170d9e08cc3aa809f153a0a5c53e8a5b0e5e2b4a367c2330eaa1b3c14b81690106168c449864d25c11b3e1198755251e1eda1e7c6bf27a200d2119c755013e0f3c54e8233052e29f2119ca8b14b607e419a8949068a2a4c1088233270a1d6a1e7c3cf052e12de04f8b7115b207e43858e0f23ce399a22bc4cd0abe3dc21e7c4b708ae0e6c1e785a314ee1ecc18c83e30de21e9c34986ce879f1d547bc83ce896f1d5422b8345096d1ece510894913e112de25b87b3129307e419a94268eab1d5448bca6d013e2c5c14b82b515ed1d5648b829712921d5453e891714b629ec569c6e71525252648b875514fa2a2c4a48aab14ee2772551c6771d4525261c782390caa277480b80a704ae1f8e81087e30cfd1d5648b8297122e1d544a4935f0f4d25260088a7712912a0619b8b668eab245c3aa8a7b85420d04361491fa5c629123aac917052e1edc48b8297122e29dc48380430ede2cd456183370ea9245e9c5891688af027c22b4917813e1d8c4d944578ede2d221e7ca7b08ad027e04f83cf1405227635193b09073168c351812b081646021e7c09f079e4cdc1d886fd10361c6c19e92b28ec71c2c5eb44b78ec62a2a22bcaab0ede2d521e7c09f266e0f3c22b84b71071224e1d093889123315c96784a69117024c26680f4896f0f3404f933707621bf440d871b07a24e2c06e8ed1096d0f3e04f83cf266e20e68ed92b6879f3fb404f93371122115c1e383cf0b970d0c36d43cf9da2033c7d283ce896312fc25843cf8b960f3c41c881710361db438d888b08ba2cd241cc3311071172e95987830ed24a1c22e8b5888af3fb404f93370b961e0c1d883cd06ae115a448c09f129121ae35488929073327c59a47bf8a7e32823dbc76f14251ece3b78ac2896f0cc44ce435586620d5212cc4ed01e9027e04f83a704b22fcc5924259874e2fcc25b40f984b207e407c44b7871612dc04f83b10f662aac2108b9b064a110c3198bc10f0606949cd8b548f670e2c25b87b183be3e123d3c76f16811d8e3b78b34896f0e9c1e68bf301050c8e25f8684857b08e44849365279103e644882bc813f0f3423d808302d203e48f5832326462c3c536870b0d5e280c62d809f26421afc44e8ef681f303e41918a6d0842280a07cc655079a1c2c191847b01060cf407c86d7036e0e9c9638c5b2642405c349860d020e029c33484b70ec6191c2108a7d17be2a2a25bc38b123d0c8e1e6847b0106077c4354043874e169c5518042862f3204171c7b3096d0b261718d26847b1ab491c935a844f089c18b42138ff206a2041c01104262ebc1d18bc5071a08f455582c9052a2d543848083052a2d541c68ed1019e19dc64f8879103603a438d8ae51ace08bc40142c9847a2aac5d78bc5071a1ec48b1866b0e12095633b8f6e847b2f1412a823d03922ebc1c68521207a14d212acbaf075e2f141c68b2522c61e9c1648b9b04aa2df45728fbd0646163495142c9975e2c943d383af05922df43d4c34315011e9e1d781c90a6a1efa12ac38d06360f445228785265a4084053825515c90abe1c6831b055e49ea1d1c213175e00443d38aab07461ea2041c08317351ea6592838b0f521ec661e880717822fac5cd47a987622c941c58b55047217245cd939b0f060f4418d8b7d251e29123d3c213175e00440e487a71ef214d23d3cfed164a0e8e9378a44847b0a545aa423b8ee64c849478db5020e1e9c5be42138022084c11d8bb7047a36cc4008f8907462a74a108b49187a201c5d98c8117190e8e109823b176e004411e865125d908f61c8839316e228dc6118b168477084c11e823b0426004414d83a3187229321d1c3b118d20e8c61187cd018215cc2c681bf021a02dc5588a8b14b60e34328832d254502de06088110f46050c05b423b842608ec11ec29522c6)) (q (ReplayFast.packedGroup 6 0xd561aa886d15160ebc0368b85071a342c1e8416588e6128c9d98164874708e42e4420d878a47f207cc51b0419020e03683cf01060a6414b8ab915d62b245728ac3071e5082041c06d01062df45b884932511020e0368083079e0e8c14a916315722bac56c8ae501f20e3c34f43a380da020c1d183cf80da188c1e78299052e2cb45828b2515ee0e44a1043cf80da020c07c83cf170a2df45b8838d0b26124ca3a43cf810603e4311806d079e0a548b18b2d164a2c5c1c8869e879f1a0404180f900da1c241e78eef079e020c07c806d0e121154779468180da4d4c1c4808301f24ada311c06d049619ac8b18681052e188c36d8b8516fa1bbe96692c28db701b412591630cd607e43818e9e8c47081c86a86228d0301b412591630cd6020c38480f90d023a7c0fc8b8516fa2dc487d869f8b2651d2340d1e71ec5188e8f38f5e8bf314846a945a7801e002c0b343ed9d263b841188d5887470fb41d14521903e10cc21c8d42896f01ac82f8be8892b36ac6cf817b1a01124e3288b8487db2bac3288ae481f30ccc07c8ad8879f0f3c041408b811e022c01143cf82d20d4a199c33306722dc21d1caeb15b22b245728ac3075a0e341978b98862f4c1c84e80f480db01b414c938b062e0a64036431780da0a5418b42438486162a1b3c3890a410c5e385831702d24f8c33b83531de50c460a4813f06210c5e0368299062d0bbe40b876d102a1ddc177432b806a3c9c7868f3d084e0ae218bc06d292a0e8a129cd2723922042082c45f0ae215bc0ec81d706e603644088495020909469e081a8847f3e846ab423ba8fa03341bb92d683bb0a9c088928081f30cbc564409f8eda0eec97d406d813e0a5c0ee80f900da4a3c3a280f900da4a3c4f841dd81f21cbc036c0f9013e01b41a2832b013e0e6c03683e3280e077459a8ac303f22a8a0eec09f073601b41f1940701f20d1433b81dd18aa08ec36d86bf04720e3c0fc8c631d420d9c5cf423b8d7e2b245688ae90d5e33e46c341dd83ba1b6c11c838f03f2318c1b3823a83bb0eec0ee423b95260ee411c825101a21bcc873823f0ed5077611c8a5b15920c5c0da80d1071e3a72036c06d065608ec59a8ac303ba07e4129423b80da0cac11c809f0cee03e411d8c550d7e4f444db8ceb019e46340a1813d07da0f3a11dc06d065608eca0b83ce847701b4195823b01f10cae57b862315710c5e564829f15a101b604f80f9073619dc18b8b0515ee2ae419a8c9f1dc6094c40b863f0fca024c341867f1a7e12ec326822d164a01b48968eaa862f0c5c59a832b15850c5e04f80f9073608e42e484b70926168c80e8b77062d12de07c82390b9208ee97880430b4e08ec18bc4b7062d08ee97b92e11026193432a823a849b024c12644b795160cd452d43179516296c0fc83168927247c4ee432b83f20cd4129c6771dc6479c742424d8abe06ca0eecb3506422d0207cc09f052e027c07c81dd04a612dc24985a3078606e41cd86d7049a0f8c97986f10cb20b0c1c2913d04922fdc858918c849b19dc3a28ab912de2b0c568823906561abc1268ef0892712dc04f81dd0cee03e424985f90e6e0f8c1e181b907361b5c97986ef11fe15bc161863929163e6a2fcc3e31ecd169e55c8ac311f62b92249c6770926169c9be87371dd617e432a8af70c471b9c58745f996aa1b9c5cd45a795a22b9425d93c2892719dc2498bf7019e169c9be8ee28b4f2b0c33d8ae4892719dc483831f1572124c561425398ce03e20eec09f052e12dc3b880f9013e4f340ee901701da03c4340809f14ee241c2d380f9073e12dc33b825309ca4df40398d8d1d9a12ac76244e589ca06240ba8d1089cb34fc0b98de4896f03e453d809e863f0cfc771425394b62b0c64a8ae4844b0d0415092990c72449c311882e81f3027c14b809f01f229dc0ee822513022c1457b886707860eec25b8b0f053e0c7c9f28b290b5a076409786af2199093668a82530d7d089604f82250bf203e42d1839b203a19dc53b834f0d3e13945fb80cf01ca093459a8ac90db71b9c5b3424d849a0c7c540424d871e323c7428d7303f209345618ebd15a1089604f80f914ee2884a0b85f90db608944ee46db871e263c63a89a88bf3027c07c8a770b460e6c80e85f91f4a1a7e33b84e50d3e2522272c99d12de13940fc83e31d4517e653b8a2114ee19dc2fc869f93e20cdc0fc86179d460f8c74245f992ba263c06887b289cb25bc0fc8335062f3a048698e8481f3027c14b80f8844b0ef49358a2d27f2205207cc90701f208945828af715720eec25b831d161d089604f80f9120e13941128a13148a0eec249821517ed089604f80f9078606e41cd86d70bf24c8480b804300960e1413091a3069e36d42ee85e509ee332431c822501e203b42378d3115c22b94568831715d113967d2849316aa2d6425d926889270eec64f88170fca238457289171781094e0678bf681f303e45368a8b14fa2aac1c782390caa296c0fc87e304a503e607c8b2512e22bda1e7ca1313e22884a018a2c81f3241c48f9321202e041c053926b1026205c3f2877320420f3c59a8ac3071e0cdc07c43cf879e23845be43cf8ee640841c7833701f24aec32a8ae484fb365c37d4251968222b45cd4233847226dc0678cbb26e650a204fc09f046605a413e80828467027c119938b16e108ce04f8251171a) (ReplayFast.packedGroup 6 0x8e405c879491671e5452e48a381ce26fa44fc545146109d611c8274913b239c484487d8a92250243bc59113bd2146073895a8f9b1644525466f8ca60e4c97543f583e6025c1fa885103ca078c337895b1816276a337c85103c616bc3378c670cba277c3e685450572234c3ee85348f9b078c63387cd13bd21464288a9b03c226c46058a3490a316bc3378c670cba21dc4ea8a3910a2151415c88d30a6a50cc004c0d1001121de6338a390f9b1304451466f8cde235432e477581ce26c21fac3f5056a07ca3b0c01f03e514761dc877487eb025c63389db012e07cc63383f513aa277c2608591071a12ca1fac09703e6235402088b100821d8428e878b0f6a227449283f48ec325542a493c50c9a1f32337d28f196a010228ec3ad274e0f5c19e894e83e701fc04b8a710a3a078c5978a07262607ca28ec66f05321472337c07f165e1d8403f851d24de281a28ec07f140e01fc0f9851d26262cba28ec1f300fe2bb404b8a710a3a2cdc9958901166114767bc81f280ff07cc04b807f0a3a19bc14c83472626048c4fa824d05725164396c5910f2a132492f466f83e6147403f8299068e048c12693130b2227d4a2c8b3d0b7514760f980970a3a19bc0f18c0b139d19be6338a0a8a3b07cc03f8c0b0b220324505407f83e6025c396807f142a046e08d94b5017619bc5f2407f8a3a0a64947807f0e5e282203fd28f068e1f6c35788150f7a2354508813700fd20f62608cb88e5b07cc04b872d107a078c5a5928f141520f628e8a7e8e5b07cc04b872d107a20bc5a58b5b075e1be42c68fbd142920f64178a7e8e5b07cc3968c0b14291bee2d786fa8e5b23540f9451da51e273a0f9c1f3130a039c41e81f3130a1474597445799464aaa0f9c09703e6115c0738a770e5a1fce0f089ce8e5b039c53b87f310ee0a64396487781ce0a6453b8a7b26be28223f9ca77139d1f5e1a091fc83e7025c0f942bb87161f5a0f9c82f03e621dc07389511322262c0f18c8a83e716bc417861505761fcc7aa893b10fa0ebc0f98a1490fb32b453f47f385763d5450542bb8b5e18544178cb510fa0aec1d787f30e5b27d43968a1490fb29d44c38aef0e5a2d2a3f9c991048e25ca15dca7f12a2297c2c882ba8c2b32d4a6141598b22185204bc09711061fcc0ac8b2f2626281a0acc10502b221f2194c6770d7e2b0459f882306523bc243ec10514151fce44180970fe6261443e8883012e1fcc597883d94ee281a3f9c89f0082039c4c5886909821fcc41e489f913e32d40acc4c11ffe4f0c35486ad14120564508489f996a282a43ec131166121de4c381311689219e2f393d6822b2fcc62980c306d2108428d811503aa4d3c07a483d8b1e27ba41ccf7d01cd060e43b818302f236920b7cd131a8205bc68348298bba092222dc45b23ce1c923e6c4c1182d01fe09186a30b3e4f1416f92e5027601fc5e8850084ef1bf440b876d04ee28023d6c53b28991dce7ba87718d5a20f23aac4bd14611d163da87ad1f0e16da2e4c7cf0fa23e247c98c81113e2e22287c8170fca495213bc82904ed068e29d8ca326b5043626093c50c9a32ea04bc1a3012e0ec40868a0709be02dc598825315d9043604b81a3130a07940738a0725e21d8204bc1a30a1e172404b810d1ef228742c787548b93143c1e685af0e16068c26f8677193e41d440b84cd0fca0de450d450f8346172402080e71332143c4cd45c98e8a0f342d7870b25e21f1449e89f703ca0cf41c58fe6812f043404b85c9122202dc50e8755943e12e429d8ca48b932c0c580850f8a76143a04bc3ad0472025c2e48b6916c622145b24745875a1dc47be874503ca25d404b842113251d161d6874503e61d523b8c93d144607940f942098a760822086c1931a4e24bc50e40b7a4da31a43e6810d0ae602da3aacfed160d094e32a92dc8347094c0d18755020a245450781050b9628243b8877314211d560d180e708af319c49d41a3996a1d542e58a09079a16bc0d1938b1429068e3ed88190f6a204c7c9859119ba068c349864d08ae2834a2c887c8eab1d541e6882f8b5e4e2a3aaccb5127607943aa47f38a9214ec4c647e38a761c4a129c3cd0b5e1c2c12985cb020a1dc43dcc6bf0cee1ecc3dbc6770d7e514c7ba47b38d5a3dd23d3c58f0ee714ec4d047718aa6047a2e5c3c70b95094e1e685af27161dcc0738253071a319c3b847738ee63df428e894b071a327c40d871b10060cec49b47738ee6039c3d34773996a1dcc69d81e51f091e9e1d6804118ce25144a58939110a251a3b9c94b003224e23b8d42112891dae64f8cc11485094e633894a820b3ef497480bb0162041208fc253023e094c0a3808d03551d863798b368eab1bcc50a47458de6267a11ec69304791476260851c8df7168c33188928df3524c8ca87ce8de7164406446d18b220e3436846db8b5e26e42b18e5e8da314ec83d469f990227e2344d25f12151a0634a86d10fe21fcc3dc8f932771188e1dc92748bb34cb408e86888927167445944558bea077427643558732507a199c08d03421762041c083066629dc510806d01060ccc53b829706aa0a6450143cfa1ee22421aaca4d142627c40fc8c9f0ec2347a199c33301060d547be8a3686ab0ccc5b8806d176e2c5c6488ad882cb10040b2908886670d54036886d170a0e340418ac91442137c4ce8333256d))) (q (q (ReplayFast.packedGroup 6 0xb9c3978247274e1e0c7c78f77025e06bc3c28f93057614dc222872b2385091e13f8a0113c20a3c94f4231841a0ebc173801f18160a0c11893a70f063e3c12384bc8463083400f8c0b05ce27e41188a00841b007c605829707ea1cbc4638f7b003e08341fac2e7003e302c14b83e5944a04dc51a42e7803e302c09188d505ce0f941d784d70aa64e9c3c3878b0e2e1ed47bd858d2186341427e833b276a1a4c46f86d487cb09fc5028f7b0f261f62173c01f18160a5c46a89fb14721e5440587b5052e0b1e4638f7a841b1f3c1508343041909fe2c88a0484633f0439f87bd182508666af8ee904623a6a09cc8d502464f1435181a905be169c9724029803e00a401bc91310c215ec06e808d0c52117a014c2970b5e4e2c00f8913006e065c0cf8807079226f435f803510c215f406e8297037209cc0b485af0e0e34946c28db100a200a416382c3059e0b2c13f8e1b11de187409c8218858f16bc3838e5f0d8a39d201bc03705070a5c4174037803e0a5c2d787071a4a38a440383c9137a1afc01a88610afa04140dc80370506383c118840285070b541638282806f38a43638e74803f0ab400f8295006d02ae020853b10a101d61d786f8806f00dc03a82e701ce23741fc94930fa21f647c9871b08e602ac1f283f51196260c485897c87cb01d417380e711ba00dc1fc94930fa23e4c3e78f8f08e63f0430382a1055a007c1e287d6815701d417380e70cd616bc4a2892907ca02aa303c9a512ee4b0c4d5447392b2257c961894e87f3039c02089bf12fe32744e342e787ca20ba147c78b0f6a524a101c2030d7e0b9c4d3407588e601d40b2c63f1ccd01d6156801f016a0a3c29b80750c0e022a03ac473099a0a3c29b807501ca1f1c0b2407588e634941478537055a007c2668425016a11ec6c280f500a202fc20086071c7211bc233802307f23aa403a88ee851f11cc2668e531cbe0a3c074844d0c223612147c473055a007c2008e390c360a3c738461b9a4a109423d84cd1b0a03d402883f91cce3aa447782891ce118462558e468c0f136c4644605850a11bc31c86070c0a3dc22d8c757015102d612280d708ea02d405245a3899a422225eca4b1f8228ba24fd3b105a24ed21eac8b3149d0c8e2c7894485bb51cc61a8c111a91060e2178f1c82df060c0b742c5897a122a101c505058905569c58706806f0ab400f80dd18ce11cc3e38037055a007c14b82950b4500de156801f079200dc0ea412b8ade15e41e481b90256080c280804d0cce0b1c855403788e60b7428282ad003e16bc3e3803702aa053c14a84ed039e1184095840b0646133436d43238646158c8c240378b3a11cc16e8505055a007c1e48da9052e0d447cd86db1c5215ec2128401099a422424f8e3901da2f6c6928e0f046200da191c32300e60f522d1c0e70b62248c2d145b181ce237426085bd0fa23e4c2d18db3087625f22d1c0e711ba12244da44738b5e0f94385440393e610ec4f042dd85ba0f961568297003d0b76633882f05ba1f341f280e70eea03244e343e5905e0b742d7870d0db613342608e5287ab100484484a3206211cc2ed8666864710040e79089094611cc41893b30cce506c2ed86050256045c2018461269d0b7615681a5003d08f6a508322839f0914847410d817207cc04b810d003d04d62638688821b043416e8c67039e04d41ca85af0e0620dc11e43b590fe0ae216ec10d039e319c09a823d05420d0414c86c2847b320c49f41cf821a319c49a413598ce1972086c0e7021a0e5429e85af026a0efc150834107ca1c0c2d18a770532520c8b8833f047904d60f080e7021a29dc4e983bb24fa1ab41779482821b07940f085af0c2a04c454c401f803e02e404b810d06820efc1ca85af26b20d0415083950a0a1a8c9e282dd05b618443488299026a19a4457914c823716444a5410d823602e404b8c67021a24d209bcfc1026e3e3c3e79253292615942d883b482b30e5441b411b8172007c04b939f01ce0e542d7811b077e0d040ac88b126b1056608d8341077e039c1ca85af26b204d61a082a10b3a18c208dcc67026a274a07fc7cf1f12186a00fc0b903e6025c08d882f003e03fc63381cf0a7605644a541cf875a1b444af40ff92aa073c4da401f81fe20e400f887711a21f6438d906113bd03fe41c88c701fe275208dc0b903e6025c4178c67023625041d68d3b07aa1e0c7c790851269046e633811a920f13245d5411b8236164443b88c7140a0ee4a2b9478823703fc08d43f592f226d477e84c7196a26ba08dc8d10fa21f647c9871b286229943ca8a9e821b345c49f40b9821a0fd40f9809701720a6448381e11222247c08d8a010032292a48fc90703c2244494792d9140124464bf894714ee22b44df40b987ea0a640f988d7012e07cc1fa810d120e247c4888b23124a2f0c05c80a725d2290a492d28f1485247e04b81f307ea043448388a3122329dc3b78a00920f24445548acd120d244653b89da920f0a645354901959a273245bc21113c1043608681f30a1e4bda086c3f5116e043211fc3bb047e1bf247fd0010f2923ee0468ae2916f0d1c2d788d50aa6048c7db8703011a2f92086c3f503e6025c45b804114ee043447f88fa916f240445b8299129d22de086804114ee21dc45b4901821a23fe0208a770032277a47dc2990035239e32693c48173) (ReplayFast.packedGroup 6 0x7f2055cf890fb62822014c9f503f2278a012c2ad0156043414b802918ce02ac0128591105e046c0f28a38815700a4012858d1f7a163c15680ab218602e404b81391d4d02e62c68fbd2186235442a85b30b1e0a5c5198ea7122604bc5fe40ab855a02ac04b8029004a16347de8591017202fc09c820d10ed02fe2d780be817316bc1e681e3017102ae0148025052e02ac2c68fbd0b2216bc05c81e3017f4e2c46340b9a716277a055c0b5052e16bc01b88611226050c09e812a80b71c6c11e402581720094073820900b6253c05581b512b1016e05c802500820ab4086815f005216bc260870b00b6126c05485b70f8e089429d87748153039c26080410f9e1f447c487af27961dd41b089ae80b7319c2d7815f0e1602e402080290f8e08943ba853b0269009615680b9021a16bc014815f0c2a037448981a5016a11ec139820901fe118401280bf011e158c4dc91530e16364c6bb8f210132016c06987310e5202a2047c0bf099a023c07a40ff855a02e408680290b5e057c30a81a5196a4e2c11284c101fe16dc2a4853b136108960f289390576252a0d4c5470a7226c207fc7cf0fa23e247c980ff106505563ca8bb4826b13042db81550b9208945da40b981720ab404b8913027a050c430803702be16bc09a80b5025713b49c581430ff2117c09e857b0ade15e4249840b033e14042538e7905aa04aa09ac2ad0172025c430857d0ade15e406e8913006e04141e481b90b5e04d429b81231f6e13ec27e82c305960e14122845f0476102426980f482ab1f3c7c4869f140104d615680b9012e201c1e489bd1226050c430856f01ba04140af85af02aa08a409a871303520aee26092c4826b0aec09a89fe857720f458442298cd61afc5028a4b0d5a358c32a8a46835320f45c441558e160e8444986f1115e411c34d86a1070608a414840b998ce00a40af82ad035202e4143807f02aa0ac623282b882ab00a40af82ad035202e4143815506860a3e091824c850f1414a254155855a06a405c815f0412157c4e986b50a0a16bc35f81551eb906a60af802904120a3c05a828705420d0c0d44287850e0a3c01482090b5e057c1f785af0e160ac418c82bb11a60ae431f8c308577512c15d89da8563294c76f8ee92896234c31f4287805208242d7815f07de0a1c18c83430a6e0aec4ed855905610aee4718a8d0d5a48dc6404287851e02d4014820902be0aec15081a9a70e1fe4a1985af0e1606a431f8ee9067627520d4d387078a02d404984cd035204fc2fa80231116101414384a3061e44ec39242bb805208240af853705760ac615c84c90b6e1f3c7c493cb05610aee2d7870b0ab2276c35f8a530d5a3bda158c83d15190a3e014820902be16bc1f78ea7051e0d0c2638655036a1a14a2587e111fe23547c48414851f0a3c014815f1d4e16bc1f7870b0caa0ac415c85451eae491c7a842b181263eda147c02902be3a9c2d783ef0a6e06d2141c5a728fa40ec0664251a046448c235423d87160d5a0afc2ad02be0e541a3823d04a2225c9c04251841208f400c82ad052e02e403f83950b5e1b743818f9d193e1ab453182ef149d08f61a385af047a4a3c12887032919094611e91b1251e08241568a6f155a0a5c3d4807f152a0ecc129423d855a08f40148209068e0ab414b80b9051e01fc1288395050608fa147c5370a723edc04982b885070ab414b807f0412240410480290e5e0ab414b807f04fe0ab414b807f08ca41fc15c423f8b5e1c0c7ce8a95047e297213fca91047e2962128c2ad047a0d1c1048029055a29bc09188d5049a29ac14b82b90a76119403f423d852e025a112c7131759082663382250052078c1de85af03920fbc1048a390726530c156823d00fe02e49ad853b110a0ac440c8ea70d261ed42db911f0ea908f62d781c900520fbc0f182091472530c11e881310323e4c3da853319123a9c349911f076908f63ed92ab185628944358a34844b0ab40af8209041b0ab42d78297017214141a3839503921c0c7ce930b06e6048c5f285a704a1082641782ad02be072409cc3470d464f14397813883ef130435541b58caa131ca5185b682bf0a5c08640ff8f2a28e2014c1f7055a00a404b80ff036a21dc0af40ff803e302c07f858f278a19340da82ad005202e404b801f13b241fc4eb84c9047903fe1568029017214ec1568029012e06d400f872f017203fc2dd41b5855a00a405c853b036907de605801e836b007c605820903ee06d4156802900fe231c44e827e83ef0ab401480b90a760ab400f8347072a4c4c0da8123005202e428282090b22083415083bf235609341289077278237f497c8225118906d6156801f18160a0c9e2864d0e5e1a8c1d0802900fe0ee40da8123017214141f2828f047224241c582bd0f061de40fb9342851f04dc4fc4283855a007c39793c50d4600a404b834702734ccc31d813884130ab4014851d00fd057e15680290172082403f402982be007c0148283181627341c5828f10ee03244ef428f803e302c3978fab13a50a0e0af8029052e2994141843b153d08f611e9252848f0edc39e4231939a4c4c532420d945e04dc52541af976a04dc5c7415f803e302c09182e7041a0ebc118872f068634ec12393a70f063e3c7bb812f02be06bc354828f0f9a341483b833b0f7d0a3e00f82310686048c1068c0b075e)) (q (ReplayFast.packedGroup 6 0x326a1c8b6d090a2ec205cc0c901724b0c40487ab0cae066408e8931228102e6064807504ee06640148025026e0ae405c831b175902e60498025033209dc03a8b6d01722e2408e91410abe22040d5413783f62db2064c19901920c6c0648277033204748a080bb01c1032609b819904ee01d406485af05de2ed4335870d0caa14ec2af8f56826f00a40cc827700ea03242c782b90f5a130c2db87cf1f123de454f92ab176903267bc8bb080eb08a403a827703320094177824d0192163c0128e2103c604dc3c587b50b7a16ec2618537039a089209bc1c30193009471083af03c62c1c20b8f8f023a45047bb812f01922c0c09b853b15f623340ee83190aee02242ec424d960223cc59341cd8126047412681ab06320732114c07504ee00a4534858f004a29841148a6b063a0bbc537830f0d2a0d7453384cb020e024c2ac8fe314c50c7603a8029045229ac0cc82ef061e0ae418dc11d0e3a03248a084090162031a187c02900ea009453081fb14dd0bbe7bc8198845301d4014827714d2163c0128a6103323de41148a6e83870ebc0f193fc819304742a984d7038645040d681ab06d602c4044833280eb01d413b8199023a154c38e9141008a02c407080c710b501d6014838b04ee0664012830f023a3de48a082ef075e01d418d80c9023a45047bc8b8307ce0cc40ee8881091e15dc29b848c80eb00a413b8199061e3de408e914105de009403a85910b1e40445bf42ef814e0094a1f82ee8637164441a430f833209dc014802503c604747bc9141287e029c177c2ef061e08ec554430f84762a1c356853b0ff90bbea1f8aaf0a764abc40c87b50b6e12e455642cba76e2c1a15ec3a7258e196424b4277a6560662129c63f1c11077609f81dc8477195c34792c2844b23cc59041cd825e07320ccc2cb13f608940cc830f05961dbc505422583320c3c1658029044a23f451980b50a6e13040fe934d102e159c9648719095a142c51a831b113d089626082cb033200a413b41998b5e00a41f7830f03323a9c1de825283330bbc01485af07de0664753858f0369066618782cb077a00a401285af09820af40fe823b0ace205c15c92430e32072c2568413044a154c38581991bea0534512430f859600a44ea42cb85960c3c012940b13ed0c3e18782cb1a16232a18dc093080213349da846708320dda187c2cb076200a401289d107123e0a177c0290b6a009411d854505710b9e2c789d885ab157c2f142cb8052009410485af1fe20fba15ec68b03f908ee266823a84ef16fc3e7823d9f1207f211dc2090b5e0fbca12949d286508261048a18844b276c0f18a348413078c4e841fda4d62752095c40909fe485c02640ff853e0c6c94d40cb8a721cb2014c0ff025600a406580bf09d628ac403820881ff00a411280970256032c0fe80ff09d612743158904845312e445c4225900e04ac01480cb09d627e43f18a28825700a4095824f012d0826500876b142104ae0958029019602fc0128913025e08240a28b028413051446d8b7a825700a409580b9012d04ae09584eb122604bc0128208805313ac05f8225005228ac4038a0107462842112c2250052032c2758229047618ac4fd83a3141508ee50489f9159a28a2114c807052e2892112c029019607f6275823b0762244c403812f145214ec93e8bfd118100a606580bf09d600a41db8a0104a6290a05fcd2701b203541bb80be827304bc0a240bf828e154c42d8138805332044098f9302560b9406584eb004a089404b823d005207f4487402989d6032c09580bf012e0b9428286bf004a167c1cd86770db240741148028847b283c18e89ec817f025c17280bf14650896489812f04130a5c0ccca19028b0c8414f83ea8257032c2758025190220543bb812b041102fe2c7853b017d04ae35a8913025e1e3c3d38a1c819700940958097028a032c1128199023620aa0ccc025028a032c09580970b22130445c41458b3a3ed476887e9028a15ec06a845503ba0f3c0118377011a4fc2065c4df0196066452582258b5a051c2a984d70a5a441c09c88ed276107f6517831d13e5066626f80250256025c06581990a0a1afc2d781fd0cee089436c8229145d066626f8a148197032c0cc423ba932025a104c135012d032e012812b09be16bc33b820904760eec0658c5504ed032e38580cb044908ee1048025025619dc04b84df0b5e141435f82250736197c36c820704521ab44fc89e703f23a82114c6b519d63b046c388b6844b1afc38587728413009409584df0b5e0f3438582090f6e032e36b859d0372032a104c5af079a1c2c28287b88333009409585af0cee0664104822518aa1afc4118f7507c60ca2112c6d70b3a06e45a3870b01950826012812b0cee025c26f85af0a0a1afc104839b0cbe081c014420d8a761e6a014c6ad00523a82104c5050d7e19dc38587b283331b5c04b859d09be06e42d783cd0e16526450880cb8b5a26f40a3855309ae14b4883905b06d218bc065412b8b3a21844898037016a04ac2bd8143027a117c0cc84ed0816224402641fd804a388464f881b0e36200c18d8a2e8273135c16441358712034a095c861122602d42bc8143027a124a08dcc9f01ff333440940b98a7602e2069c31b088502fe482881910361ed438d85b7017e12e44ff40bf89720e3c5078a3314520c6c40140b98642) (q (ReplayFast.packedGroup 6 0x3d45f7803b08c1026e9788f7d0842034a03ac9b503c6257a025c94f03c625e2020c1350152000402080e7009609fc4e382970ca2131c65d898c809704d400080e7045202a40258297021a01d404d415f821a0a4c0af409b8452266404d89c2826b02a414b804b000204d413f84c70d5504d6000810d0096039c09a926f202e029c0d1898b133225ac4be935b071e07fa0d1c0010096163c073823f035d04d6073823300ea2512054c0a901ce00040d18135003e26640209011137d068e02588fd026b012c0f180a98096000407389af0b1e01d4173404b8002039c0548959009601044ad8c450fa21f3c3d78f89098e163c1b040a9826a0004025804101ce1084101404b81ce000405483cd05320a5c01281c3026a079c3a39025009625644a8894f129a131c11c81f9042a10444af404b8002039c0208299004a012c114823f034625f413789c283470004073804105320094025823f06aa0a5c73d85d7014e03c407280ed03fa0824745918d07ee482403984250c7e0b12025c23f07860e640db829705321b5c80b9321084203c40258385234609842ee85e50d8236d41a7863909e63b2a09ac0a9052e0a6400080e7047e010409a898b034626fa09ac00101ce08fc1198041039a068c566897e8153083414a80250152000402080e70b5e04d41068295004a02a4073800112b225544a7894d12a6163c32a83890762131c19681f92546257c10ad01700862d7a09ac2950842244c1a48da9047e04bc1028135132a25d49918998826b03fc09a90f303f23a1c74580f1202e1c2209ac96d12ce04d44b2420d815250b414d420984120e4461d4209872e260a0fec98b132208ec4b941a38466068a0e6c04101ce2634434820c8153000402080e7128e000411980e7015208fc67140ff92fe25e407f897681a7260c4d589b50716034a0e1c10d012e254a0cccf471ce216d47ad40b98cee41d203fc45f17d100a60da86f48007167c27e88bb09f100060148299005240f40018029052a282c00088d7193e28cc40c81c30f6a0b1a001c2ef00fe16440e6807f0b1e000c17781c3044a245203fc0010911000e000800305de1d82001c02901722744177807f075a000c43b89df071a0df49a284b313b21a4c264911f13ad000e01488b113b231143ec871b253e272a000c029207a00040cc89d500063a9c0148971052a282a0ccc00103c60ec40018ea7098e4f2c409881910363e4c3da871b125a277c0cc83f1286506662c785b713a20a1c46a89da800300a405b81c9000605a426081991466079c3a48723005202dc14a8a0b08e2163c05c81690cee327c2b683c1102e206406787191da2349c2568a25146a142c28384130a120a7c3be8a3105e6024c108800117b906660018199187200a405b80b904124f2a0ccc029052a02dc1d884c10b5e066438581fd017e1edc10a8ed083fb163c2dc8ce2800700a47be8003061e143c0fe430f8762143c37e42ef852a00a2001c47b00523df400142ed8a860d8a173c0410ee90ac66108494815b002c056427f8082228a13ac3b304e909de29b852084a700bc413424d871221d211fc4c1002108ce07383228463201c2e5422991ba00420fbc169003d0436156810c80ff0ab403f413188f604c2073c16901cd06d636b86ec815f0e9432540ad801e0bb2001c029052a072406281990dba092c0b485af0e1219dc0da81e70e8e1ca46be80af000602b20dac199005202e41c885910d2a233c3714199805206640da81f714660a545078225993e0826014829512c2283a0fbc02903860a540e6c8831429070ea4b8028836b02e4104419980520ab405c8ea70df628e40f189de81730a5404b4075898e06ba014c0b900ea0f3401481f7046105160a289f8826f119c4cb846e8193024c2af84cd0802181205cc1f700ea02e49898029004a16bc06480930abe04dc38189d10332383c0fc89ca8333081487b91ff025504de03a80b9262600a4012839b0b3e40744e881c31395032605c85af0c7e03243818e66819300940148075262618fc4e8839b0b3e407412640b9819202e411281cd071e01d401480250b5e1c0c09b83df03320f546538a50826f46dc8b3822907be116a05cc225039a01d401485af052e1c0c7ce80b90b6a08cc648823f14fd02e60148075262621dc1c78025036a02e4049855f099a08a4a128136846729744248a50845329745288653046502e615c80b90e5a29fa112c0c90b3e01d41cd81cd0052009480e82530a8a0ae4112822914a22b3452c422983f20cd411490d30c2d094e1cd931304a6157c11282e7036a0d144e581f9066a39fa0dac1b51972131c13f8a7884a718fc126c9cb045307e49878e9a844b024c2af865f08021334142863908dd06d60da8a90839b00940148075262627420e1c1f9066a1d3a0d7c53b08ad06660fc83351d0d04de0fc8e9081c347fc8db81b281930a5c03a40b9856212a203ac07501720664064853b0a8a2c5418d8b10819301d401280b915fa06647bc8b192622202c3da82771626163c26385b6817302e403a8277033216bc0648f7901c219ac38686551cd5038629d8545175a0c6c5d240c9833209dc08e91410176032418d80e081930094014827700ea02e40cc8f79019250e408e91410b761f447c992c3153e2dcc0d781dd110215dc04481ab0abe2b6c87b81f904a5) (ReplayFast.packedGroup 6 0x1062fc8277103e10d4781403b8b52155c98b4033925a3e54a15402585ba34c456a401f80024f4200dc6530ca22c4a00ccf2d28ed000600f801b03c607940008025003224d44a381a5110624ea00cc033003e01047be80250002006c0f2801901f209ba00cc033003e01047be8001003607941e68019009500ce02085a5003e3df406180d3004a000400d81e5079a01d44e38983034a16b44c8835b0f9100960208001003e006c0f281e3079a16bc07f94c3196a034c7be83b112a601d4a00804a8037006c000802500660a5c2c8801f00760784021809702bd010e021803b0f4a046c5088fa5049e2822021c01f0076046c3f9403b9276046c0544033804a000400d801f0b5e530c4a08033143200ec50581a50f4a28d201dc01b004a00cc08d8a18804b08ec04d80e71efa010c04c801b0b222fcc0d28387004a1d6458a40258136039c7be80250132006c2c8803b009e1c5457e404f8036026c0738f7d0186026402188610af6368421085a3009d010e11d809b008202647be800100361b742d78709008602e457784cd168603e40d4872c8087010433b85af0dba1c246298097072216441dd86fd10263e4c372864d008612d40cc84f126fd010e1dd80410dfa204c7c988190f6a19dc2d786dd0e123df42c88f470b6e028c29e80428137010404c800101fe0aea04cc0411efa000400d8591003e02640f0801914c902664aa866f12f1006e04c801b14720a5c00f8001034600cc511809b14963e941148139145d026e00f800103fa068a00dc09901360a5c055801b03fa19dc04b80cb1412284409c82288197327c4098299019628ac35f9453140233ac38840cb993e205c3b68bf70452033c097845d028902ae00d8fa503fa220c508401b803e000414c801b0156220c3f940ab800224d496c893a8137026400f85af0002250443e94c30066286404d8a251b4228d40d28a0b112a327c40980ab13f61c442b493088157525c020409b803e16bc00094c3008221f47d287e9146a026c05a891301ba11840478a31209a104c2d7870b0ac63c8204dc01f0b5e00040fe94c2813308ec069801f0b5e1c24000804117e632d40d789b51efa0e1c5b98b1901322e3c6d0829f176a06945a5867719e21dfa04cc01f000210840d740338002026c086401f8066000400f403b8a7a03fa019c03b052e00ca02fc2e9055100ce00085af0ec600cc000803b00be0a5c4a0405f800200cc01d82951fda24e2019c0cb1fda017c04c80cb006602ac0fb82ca819708ec01980ab03ee039c065823b006602ac0fb809916e616442dd87d11f260a1c3ca8afc819714f42a38b6f047e2daa04cc1ff015500ce0558cff047600ca02fc287015500ce019873b0155013e5c380cb1611010e0aa8b14806702ac073803b0086013c01980ab00be2e3c9af8a9e80bf02ac0fb80e7018624cc0b485af0e160d340ad854918b613cc76f404fa5e2013a019c4210065013e0d28bb48067010c05581690262039c01d85af0e1615240198a9f176a08fc483827e8067030c05a82e504e60af462d92c712661864110869309ee13cc0938371009e3c1c6bb805f1b26026401985b10439010e05580e71b42010c9788b8e8087108402140fda79e1fc2021c0ab1b4214f40fb81690262039c01d82730b5e1c2c09a8c5b258e1f1415e83a700861a4c30c8221016a030c8d7837109e613dc0278d771d22017c78380330c060ffa055c0d3000208ec00f80ab133e1bcc4ca40ab847602aca05823b008200044da89b1047e07ec4d640ab80020c4c0e6403b898203f40fe819103ce00ec07e85490b7e28443e78fa50155064611d81e701fa025c68181910076282a0c8c6770322079e149803b858a00ea0c8c0e70b5e4bc42f7403b81fa07cc130800103ce025c01d83bb0ace251c5fb84c1032109860f9826101fa502c04b4261800225020f9c23b03e600040208f7d04c1045607c8114857703e44d84261993e243413041f38476000402092f11efa12bc4da40fd81fa0aec4e780fd057600044a881f3047633fc53a42bb85760b161dd86fd103213045f042bb800203f40868953000224d4000823b06ce255207ec2c5056a0aec26080fd124d0b1615a82bb03e633fc020823b058a0b1c11f8b430982151c21e42c7847607cc67f8b46858b130441242bb856a0a4e000893b03e6000411d940b130d08fe06184cd047d0a1e7be80e684ff03f4935426f803225fa130c43b12f106be0d789b4847f168c23a93b50aa210041f4808b110e0dc211dca77008108ce3569452841715bc2bc91bf041613ea114c3c31dd908965f994c28347068c4a541d592ae4124311406fa09a454c03781d4842b117c0eb420d8b4e230a104c13f230d080e2b584ac83ff4bc407341fd81fe025c19b86ad21022b3c40a41c38cc6473207fc041000200ec04b809b01fe29dc9788f7d132a267c15d897481ff000401d8097127a026e14a80248077026c0e1804117e60da47be8a770a0a000401d851b096a075409788ff084203fa0f3c8d91275026e0208001038629dc04d41cda02226d20e1d4990a0a00044a087c30a761e6c26086f70aca205440c87bd0e8a1c9c28b415f800216bca61815f13a106be0f081e5153d068e0f089de826b40449cf8a9e81a74bc402040a9821a24f201dc04117e60db41b48c530186141428d908f03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x24e40f4855d068e20b409187471f6e1ccc17d80051b95045e172839502d20bb469c891902c6135414e8693022e0b846fe8500848f03244e681fb0b56315449c824713fa153c2a5837c848f07ec06489cd0b56155442e89ff1f4a27e463280cf048d074606489cd03f60cdc190893924b627e2064c0c913fe07444fe84c50d55074606489ff03f613441de910b1402271493e40c983a224e41bf80c913f90dfe1de81fb0b2e074449c84cf262a0dfa0e8c1fb0706156c0fd838309a20ef41cb8a010266150c35692ab102a20643de87430a3207442558f35100a3cda1cbc84303f50e0e4fe84bf0d550dfe500811b8d5a046a1bec1fb10e24aa4502866b13fe19441bccf491ff63d4a1b9c29706e5037e0dc82811cfa037a1b9c1e301520a64198806d065232d40f2801313820cb216cd25721010a9e48d857b220109262ed93ac844f194c3288af284072afc2688202838b27fc3298a46837f11445348653155906ee5e48c09179a05b460f411986fe00bc16c40139136004a080cd4f02e637ba018c22d0061004e080801302324632009c013016202ec14c8a770b0e117c08c93970ade463c07d93a101e201b414b867706ba19ac63d411981ca004e1e18399037e07142b7939703b2035400981191b5104062c383990fd204040df81c50ade4e5c06a8491015104063f48297078602ec2bb80c10162118408082a7049217b42f286bb044d04061e18399036e06ec9cb81d90202004c1c28575231d06ee1e183990ade15f40dd918e86e31ab449041f3864607cc8a887ca86cf073415d82bd22a21944000887a840302f41004363898a3f3a1a7c1e104220c4a199cf3f1cce3d8c6bd84810a690b3e0cd833284c700041c692a2840f01b43848085861a079a031ce4f03da382c3058085224e385c1178e25241636b40c28e59227238d42fd85ff1cd2018c73641ed845a385c89f83631b02396431f844b19ad0216727860b224e385c11780851c4a0ab49058ea92952081c8df8dad0a62128c1318185037e39640f9855b14750216305816903da08bc712920b1b5a06140b68e591bb2478c720861f227238d4042806b0cd902167548d6f0c16311c23f83fb0f221e5c84f87df268e14146438639226a179c2f28035010a39b41678c7f069e4f5412d82fd19ed021634386970e1e1b743278e6904ce02121b1c18f02f638948918dd886c31b5c1d090050c8e4f12000c001234d01b6000806c80230004008435d8002458a1adc00123d50d5e00091b8869b0004872434980022602198c00115ed0cb60008a7c865300045ae43238002293218ec00114590c6e0008b94862700045c6430f80022e8a179c00116510bbe0008bbc85d3000452442e780022eca165c001178d07a600081e8858f000455242c58002277215ec00115550aee0008a9c855300044d942938002240a143c001176d09fe0008bae84ef00045d4426f80022dc2130c0011391093e00089ba847f0004587423b80022cb2114c00114d908860008b24843b000458b420380022b0a0ffc00115b107f60008aea83f7000450141f7800228fa0f9c0011489079e00089f083cb00045aa41e38002284a0f0c001169107360008ab0835f00045df41a980022ee20d1c00116f106660008b508323000458f415fa65a04740ee855d0162220447d81aa82ab3de4382414591e2402a04dc001145a16a42a7809b144a05144388a2e828b000404d8a25145a05144e98c65019e153c0008a2d244e032c504867b145105160008a2d0a9e16a4954910b145213443288a270fa649aa04dc001013628bc0a2893f09ae28b42a7815513a600045169227019628243ee8a2882ab00041d8838d145a16a40ef8c4b2459026e0008a2d02aa153c04d84d1144e056e9e5880f06f1055600090c9145905160008a2d0a9e16a40a292a909a228a45138155145e00ce328803282ab23544368a16828b00048858a2c8137000451685990b9e16a40008a2d14561ab435f8701144a16642e790c5006a15e44e981df127e026c09cc123026b1a8c27e411b882614fc25f811a82630d4c0c38da317ad049e2b081b081ff34943dd8e5e81f300045db80ff01f2153c5da410b882612fc78c40f980022edc0938a9f244e2d2c07f853701f22eac356810b26b5049e07c8bab097e104c07f8537021b0ef4356811a81ff03e45d580ff176a14fc07f810c82371bfc40a88170f7a1c641018512821b2ed438286ad1eb620147ae40ff800218f45db40f980022edc268879e81cf013c069c001146d02e64e892270171032e2cb879c8173288c50e87dd140d013e04d804f1fe2287a055c7051239026ea4c804f07164a1c19d89e48107165c67a404f809e020c00083b1293202ac5e38b2b0136496c9138ba104f62d6a04dcaaf12d2026a055d499119e000452493e719de290a041c0010106013c50f83b124fa204c7c98a23071a36cc6778a1c81530004041409b852a2d6a027c04f000221b403685990aba32bc04d80ab15122dec4b880a881570004036855d195e0a541d8927d102e1c6450389d112ae287204dc3b10bee496c14a883b209a1afc04d86ad1242286a054c2951665026e5b2827b166502661bc91690499025e39e8a0e809f013c4fb40758802423437484f8809f5264500404b80963d3477286c91ed1012e76a8f4f0d963b9a021c6551531) (ReplayFast.packedGroup 6 0x15ec2b7900300da1c2400f806f202602140328ffb012a00fc01c84a709a60fca042c91310c2149c0368709003e01bc7fd871f1bfa028469a84d3196a0a2404240a1834a158a00fc0a100da02dc05f8231020a007c33b803712260a5c0a1819f0e123fec316872503cd007e05f80a100da007c1e19356803f01bc050806d0e12007c07584bf1e8d036679780c988260ba200fc0a100da1c2405f82311a4e007a05fc0a1015102e66ad8f2508563c2a05bc06f014201b405b8c55187a051c69382c90e1219dc06c80d509ba3d6c47d80231ace230c21b8f12816f028405b83c300da1c0c98580a8816f01bc050806d0e1202e407380b709be0d7433584d3097e3d1205cc0a100da1c24118801f8d7e007c31f8f6a814301bc0ad809b8142157404d40a18aae028204dd2270cee011c92d85f7209a01bc35f83710d7e03245c5406f8136025c05c83ad021201bc13d8b932932289c6338b6080df026c0378599017e054408b80b90212042c04b4117a4f2121a085c117144d01be05c81090136025c1d6804700dd042605c805d01360f1c3ff80cf24b6025c9e5881b042e26dc38d823706b2200c2108119128618841978a1a817302e404d83c70ffe033c023809707761bf440b876d08ba2c449458a30817302e404d40bf8136025c2d581d907520f1c05f81d701aa036402380cf2796206c4db871b06b20f4418c932901d2084c4d140bf813616ac0ec83c70173011c04b8b871f52229456a40a38baa437c2e740a19a4e0b242b880eb2189026e04d819901420a540c840a18146028413b40a387620f3404d819901460c6c40380ab86ae3fba051c06d035e194c04d819901ba0f2405082770146093c845803712260bbc09e814325620bc425a82590351028e0508277075601b40d78393064a3eb2050c01303ed026e03681af01360c6c1d981f7002609dc05081910472194c15781a3020a32d412788470351028603681af03ee004c13b838d01360c6c1d98c691efa02dc2c681a9049e194419292a2813710840fb406f8156025c023806f17562e943288ce880df025c037827b172101be04b87dd04f62e5a023d2271aa23194009884501420f0c037809b0b563ed406a8673008e053c33b863f01b20f340e48e611e4a03a46ad8057014600440f484cf09da1d2479d8d790e4610bc7ef40a383123b8c18280b8808f19dc31f8e611e4a251c02380e91ab5011e0be81891b923b8c024804706023c2c74a8eb9085608b456f409b8142489c42286770c7e319406a80d91aa20f0c04b86bf014636a42f88095017e39846e48d5b02fa026a05fc63f01731ab47b240a398ca16ac075882c814348f4885409b92da1b9c4d34097812e211402e809b108a165463280d501b216ac0dc8fa52216135c267858b08f20bac2f685e50d7a1d3204dc097013621141e18c650172489c03783e301d618fc05086770216262418f8abe814319dc4c6831f1581026e04b859518ca16ac07585d2812f028426780b9022a026c4228097244e0ec4051898d02362622051ca1107620cf403040a18136025c05c8011108a489c1d893cb102a205c3de8719067a3fbc05180a114224a2c57a40a3941a4a2c57840a1897e150420984b1095a033c2b58cd3222d026e91388451686025c5a386ad01362d1417186f68137489c4228b43012e2d1c26786770216046c1d4806e812f02e404d8fa5244e025c2ca910b0a9e13445a1854b017d025e05c80970137222400840978a9e3e9404b910b0146026a04bd10b09a2032c91383b109ae028c50680972796033c050881503b6285438b80030d26152c35786cc817f489c59c86af0b56173c33b84d11eb205147a540b9908a02e42fb925b244e157405f904d0d7e042459f94c71241042633b80c98d5e18fc7b240b9908a489c2758a0c81434f2c409881b1f261c6c4969227076202e4507928b024a064c5798b310142004205cc92d1f4a0e3436e83b11006093405c812504f628a205ccfa5039202e45b18193064a0042050c32f0c6500be01781fb014203244e685ab023227ec4388a050722354409781091272074434a816314023e944fc83b70d5e09f20b1c6ad0a861a0208cc10912721e340174109819227340848c5513f630f44fa81fb24b627e408bc3b704f50426500802f019227340fd925b13f20a7c0e8929b025e3544a4c89fa814307ec05085cd0a6e00bc06489cd0b56442c4168a01127236840e886ad13f20f1c0ec812f0d0228143808108814314dc01781fb0192273461f90c9127228040e880a1021301841d889fa814303244e681fb1aa204bc01790c9140204240e886ad0d022812017c02f022e1c140fd80c9139a489c4fa802f13f60ec44fb81fb019227342d586d7074209ec4fc83c7200a0d840508f9a822f045c50281fb0192273448e89ff244e27d401787dd13f5045e06489cd03f600bc4fd89f70b5616641d085d3204e12d442f402f83f603244e689f7048e2804356811713f2496c49c85430dee07ec2ca82a1019227341a08247021228145008d51025e0e5463285ab102620547c987bd0a2e13542b28163005e046402e82db0bd613dc2ad91010d262fb464c89ff09061b7a0b1c1b9200a162c14086490141045e0fd80c9139a27dc1238a010d5a31946a8806b079a16ac17283b7190207d435f88150eee1ef438b8595022e)) (q (ReplayFast.packedGroup 6 0xce3098674803310dc6ad40098916002421a84271a9100266a1842f1df1000e004827e80030a64000855f0aba18fc03680a90e1a308c2ae855f03ee15742af85531ece45ec0648f2880030a6400081230152000c657931a80070004091811d0032000c5398299009e28ca001c299000204740918019009e048408880a90006065c00f8295168a25ec53a401f9022445a00cc0010006065c09180a90b2a0a5414c910b219216a426b92710a5e1344317834b00ba1adc17c82ff020619dc38280af0b1233da001c001024602a42ca811d022204840018295053206c4097801f009e442c26b877b028e031c0a5814d096a133c2688241044618fc45a8d310066006452b8add243e080a00cc4f70c7e048c16e904b0032219a019c63f242209c41d28641057227b40198ac501322b2a00fc001024602a400f88450135007e000812301520a6414a811d000606c4097801f01f232bc1d285950032009c2688c4300ce01fc330820b224e18e414284f70cea1934056844f09760b645d640ad829e2b5a03fd46508de108c03ec4f70095009e5d28b4303aa2a5a00cc3a50dae165408881210246109431f88bb05ba454c03980c7029a1fb420f81bd0d32006200fc0a90dba43a426784d101d618fc21f810b0dba43a425a801f165e2d142c9869506c5007e00f8ad716da2a6419a8d8a803f487c49590788003000c0d98003035601f42ca859f053202a43868343000216742d085730ade007c001829525a2009c47280d501d63c4402f840700fe0ccc133820680ff44d487e86b080bf13fc142906708dd009e03e859501520d0c18c80010b3a16842b9856f003e009c00182950532031c071805e800301f42ca859d0b42167c00f802700060a5414c80b301e209b40d5845f000101f600f802700060a5414c81c700fa031413480b301e2097413681b30356117c188807f00da0006000870d064614d425d810880ff310c2bc857d0afe13f41e5838505860d2a03ec01f004e000c14a829900fa21142688c43036606ac88580f50afe01fc78882410bc20bf467b90e880fb02b400f82d5038e009c0018295053202a414781ab06320d0c05e807d28e213f426d80e3002a239406a816681c701b438692d100fe117c07a800103ce114c1918535061a4544328813b04c6366c15d80d103c101f6036829901521c3414a828f06864b441ce80030d3a147c03e807f01ea079c229830c80fb005400e824102ce09c4408875100f902f6054801f051e0d0c00181ab073a01b4056840705aa009c14a8299023e135c06384fd037a090428f82c304e20f2c0a4407d80fa0292000c06d06ce000413f852503c1000600081f2815b071c00f924909f615e42c0805f803e310c036829901521c3427f869305aa009c001828f0356094428f805f096a03ac472821503ce23bc191853522a23f3a02fc13701e9009e0018295001a002c05e8409040202a42ca84d101ed007e00182950532039c013800b017a007c0d981ab015a038c36b83a50c7e19dc082804d081a054402f82230696235435f93c5209a0a9431a884e80bf0c040a68305209a18d402f4151874a196c454405f80be0a2a082d43b237e096c1a584fb05ee0bf447c40f7a18a03da056c4cf0159038e00181b301ce009c071943b02a1038e14c80e7004e002c00f8003036606ac21f863f01c60ae405e81c7020a41342d3834306020c14027815b02ba35246ae8509146905762188eaf1d1208b44f4415b9d1e27a20a4c26b0cc9041631f85a909ae05341a5805d073a040c138864d0ea2457482581eb199610c465540e3803e0a6421f8003003e039c01380bd001600340e382950532038c07a84cf020a05240a8d1bf02ba13ec346941c829306ac0d9804d029213f40ad900902a1056e0a6834a82a3169c027830117fe27a20a4c4d709ce169c31f8145860a2192082c00b035606cc00783430c7a059a081c3810485007e036801e81cf167c2ca801e804f0414081801f81520ab400182990c7e1c346af8e671b9a009c269801f01cd009e125847b018a009c6bd4103800606cc081857909fa13ec309840f099e031460a8bcf0ba9040e9548643000620b431f80eb01e24aa40d58105038e16042c2810309b2135c47291530046117c0a4807102a20e740a24151800606ac081882d01e203ac2c088e5004605240d982990695053e52a89711579051602e81b328760514138944509ea0b7415c8bff13d505167dc875105ba1aec15c8bff006a0ff456f410580060a5414c806d0c7e06cc0d58caf0cee23ac2bc85810206136426b882d22a603c407588e50046052403886bf069618d442793c480070224046809301e603b40748105028a16641d2855d105a0464657857911ca000c1bb88e8828b041407982992639046e2b99190823315cc8bf4117917a4c5202cc05925a1042e5d288f5152e2d0c0048ad4820b024c00f863f020904267298f450ca214d2082c06d01e6024c14c80e78e1a3cfc73384bf0571036603d8d5e817f4c9465a8010816f0ec498f40a1866e058a042c78309ae153c6254039815201bc01c84bf0a2a0dca01cc01f00de00e433b806d0e1212fc7a380f31ace056c154807b03fd00e601c806d0e1201bc4308913034a15bc8a98f2f010a359c076850303820362042c431085e3d6c7b391e51e8d00e614a891310c2) (q (ReplayFast.packedGroup 6 0x15c77191451d89015e0bf817500ae140c6e491451b85015e6fb91451bd90156766817f02ea371c6f78c430a05014601480f3052a19dc0288c430c7e3cea028c029003e0a5433b8021188600ac219842700a2451487a80691e961d4c2918dc902d637da028c63f1e4900a600f82950cee00a40288425086a18fc6ad4051988600aa014c295004219dc00f80291a9e04040c58f350062109421594bf1e3100c62ad802a8053007c14a8677003a00849458001053203ac2688029003200ae03782b8803318fc00c80b9083a3d2a014c1d71b460ae403d8d1102ee35548f28d5a803f0a5433b801d0042092c71a8c47003e00a4712802b1c9e03cc07584d1017a34846c094bf00a2390421580311c2e4b440388307061241a412990f900a900ae7128c47052a092c0158d21086a00c470b91dd25a201c4183830920d2390412990f900ae01569ba8e0a806300b41258055045e02049ba87211c16409413282671ade1acc7344029803e0a5433b802100020a640148e4f006200ae074802a80630a5433b82990002008400e801f0052393c6248c471c6a34841a9835122ca0bdc17e8e17057e448402a8e0b006235ba014c67701e6134469080291cb206146d6835306a218fc1688144803f0a5433b80211bb201fc00f8e2480ff05e4690805381e603a4727802b9b0239848a28cd6803f0a5433b8021003e03cc06a80298b9a39c200fc2950cee376414c80a31ce20a5433b8e4f003a000414c83510e0a0d4c8858e350d460e946248c47049639b433a85ff04da097c1338d6f21ba0bd470580351c2e014c0158e411a42113487a401d8532007401480a300fe012400e8029003e00849458001052a0a642be857f0b5219dc05680b303a60b0406580c901ab3964690817b1bb103260648da28197000400b830b05fa453a064c0c91a2205dc6aa40c982e6062c6ef822d1bc237c43049126816702b414a86770b5201fc014801d003e008494580c9016602f2064c0490002005c18590ef09ee03d41ce82a104ca0b6a05ece591c4a063c69040b3817a02ca056c029021602b205ec18d02ea37ca059ced902ee3792056c07f18b203b400e8029023203a447285a9003e31c414a86770ade0084000829921d20e9445d808b05460d4c2f98ee280ff007401480c5003e00849458001052a0a6403f80ad021617cc62c85830ade16a427e8693016602bc05e40c58ae2471a059c6771cc102b600e8029053202b203fc299003a00a4010800100fe02b62ca85830af204d4874407f86a60582014c55b0166007400f80212516000414c80ad01da03a401f84ef23b2165427880c506a20d4c014826720ae1294a37807e818b18fc278803f012a01a427780c9073a3b3c065833f018a388a065cda301960cf445f40cb9c3e38742558d7e819318fc8df85f301ce18fc11580c59b6e05ac6f140ad8166008400082990b2a13c427784e1015a415c062835100520d4a062d44f0be62082056c4ef09e200742ca80b3003e0084945800105323f7438285d3015a0d440b740b3803a007c010928b00020a5414c904309e2156c31f910b002e17a405984ef20ae103c01483530be603da059c0c5096e03d2056c0b304ce02b2059c0ad04ca4a4c82b40ad8c7e00a41a985f30432039a014c39d0c49007600f80212516000414a829901e2133c2689057003a1734014854f0c7e17a4056840f0bb648140984029803a170426884cf09de171c2e680f101e6007c0108001053213c482b84e1005209ac30780e305be0b841508350805301740b7810305660d4a00ec4cf09a2415c07880f3003e00849458001053200a404c8049241e13a420785950bba182405985c500ba040c138836f073a162c096801d08f102ce2ca80ff1b4603644464029899e134482b80f101e6007c010928b00020a5414c80291f72103c2ca85db0c12184c90280b30ba243242bc8017019213f4439837b073a051416d40b3881e184c2ca8fb920ae171402e80b302c216541a9946f0e0902ce27490ef02060aca014c0490bd205847cc90c906a61c145e793c4803f00040dc85ab003e03c407584cf09a21ffc0eb9057020a0f1c7dc8595001a36a42a784d7219206d48ae401f803e032c14c80b30b5606e42ca84ef09c2174c38283a5005102ce2d580a2803f16ac14c800d003a02cc06a801f01ea410c05140218532000400884cf0b2e03140108267094a046c8e691bf278a1c1203fc705023500860008011099e00842cb80c50942046c0e1807e8197032c48e8299022100860008011004244e40854021a516000449b80010022008408f80010532042c1a88111030d047e00080110532047c95481110e95047e0008011099e031494980010022198c135802125160a640858705126e061c1a984ef0542215a010c0010022133c2cb80c525160a5418b811f0baa008408d874b094a15fc12f826b05ea24dc10c803f08b2476208fc00100220a6408581118e0a13bc7ee410b899e0a6465790e8821314242858df8820b0da497740f78bb646fc2788821240a34c4073cda31c45038e2ad8353002213c420785f31042153c2f440c9861a368a063cdd902da36b2057c3b1015d02f651a86cf141502be0ef806113b502b61ce84ef267e13c482b8cd48137077c519409998420ac404c816d030a375204ccd1d02e2342203fc2990e09) (ReplayFast.packedGroup 6 0x23c04a8083064a00140d28199193e206c38d942d06ca064204ac08f1f4a0262047c2ef0132093c0028095011d026603681af058e0ae41e683570f0102566d08c670345023e21080828117021c0e482b9260a023c04a82ad01164a2c0024095810e0252047c08f012b00149458c6715fd023e0e482b90a9e135c2d48c4b0f061a9c0008b1081172c4457f90111639021e4378f932586021c03681ae810f072415c80051f264b0c935881b0e362f8c23d82b503920ae40438f7900224e7c80b808b111e2e9a045c2970e0243245a7408796a60a5c5d5408583920ae49cf8b1c80ff02640084035806a371201cc57b0ba100d66e084271b79001603789d71a1601bc0fb8005148200d415c870114624a7c4f5403580de275c15c81f7000a290401a8a3100724bf44a1807f273e28f203fd0c903ed00e603781f70572432403f4035806a01bc15c81f7143640448648a3c806b00143e38a40800b07dc043800502d200d44eb8085146200e450d83951aa231941e1805d011e022c506408f81be0a048028da8811700140438a3d281e0cfc4f54005806a275c0428a3103ee00e450d83c30b56021c51e894324b60d1c39a86ad00fe07a43a38733000a157441681231f6e0bec6e54039810a28c40fb803513ae35440978087147a00e44a1925b19b2020a01cc085146207dc01a89d71aa204bc04380a1147900d60438a3d03920ae401a8d17010500d60e482b9010e28f40428a310dba07dc955939f0d5a20644a18743068a4f1c01a812f0aba06c40d683150246286c01c86951cb6142c721408783ee153c0428a3103ee16a49548a3b010e275c15c82970a4a2832043c0851462011c0fb40858dba3f140fb83b10116250c04282b9244e283464f881b0e3627ac19c83d0810b021451e808b12861b747e286ad067a02da042c087010607dc7d289d7057216a404589430dba3f1419e8085265d022e0fb80870106496c4eb808324b60ae404540878dba3f140fb806f0572275c68b8c27010e28f449689430b5228ec2ae92a881170ebc36e83cd109a33bc51d408380560c6c0458083170d022e03782b9052e2cec0478b9100de022a047c31b099e023c15c910b00fd023e023831a8117149454740839fda2c2c9458a2681030074a61407f8d7e499c01a4069a44e0072031c1e30b264cac0f24059871a0e4c10e4057852e19da02ac347015100661a180a8802f022416740038006005c00c40538bbe52ea01cc867225100de2cc806c806317a404a402d805a52c4573402d8ca6194455b4029850e0ce400e81cd0052342c1eb402983be00740e6402782fa05cc6d2402197761954590401f83461a540d7401d8002007400f829a803b0074013838d004200e400083b12796204c40d8f930e3624b41108029047e00b41a4832507a100b605a80dd1226023c22f4029805200ba013c021003e000410e4021803e037400e81a5122600e401382e700420aa401683130052034a016c01d003e0bc46d0827f04de32d406940219da2050c09e831305e2008413f4029893602a2013c01f004e0ec4055402792260074329839301ba00dc0a1813d27964b1440984b51f2603d437284ed0aee4542010c4ed1115007600f806d050e000411d838b03fa0a6c010833b01ba0c3c943801c8043000400f806d03fa0a1c11d838b0e71007e0368021003e0c3c1b986e703f9007e036801f0151008601083730ca60eec96f402180260a64017401f8e06056200ed393059500666a98003002e10b46a440178872060a001cd4d1e6610c478b4001852a0a6400b806d000219dc2f74001802e02a41ce806d00020a5414c8019044a004400e800303fd00760ef832d039a1f7415e400385260a1c0f080030575006600b806d00020a5414c86770e12007419183571de60d447d2801f03ce00640f0940f05cd007ea0a82a8803b005c14c806d052a19dc3848cf3037202a41ce8001049632d49b58c69018249b40898125056e1e8c2b7830b114e0d6c02c934f27423bcc76180f51ace3cbc16882cd09a63dcc75184250c0208b445040198672505200bc01d00420a5414c8677003e15ec2d485ab005200c402b80531a42005c0168e4f09a2170406a8e59025e00640c78027169a19e4550402d803a007c2bd8057002e00a401882950cee00842d485ab00a63484016928b049612d421a80551c16099407a8e611ce2018c4cb85c308ce27aa02ac43517a607b473040178042007c2d485ab003a15ec02b805300520a5433b80171c9e11f423f8e6904da35ba00bc021003e16a42d5801d0af6015c0298031005215fc2be82950cee000407885c11ade035405e8483002e0bdc73482fd2121014e945829900a201540294057899e020a029c00105324a2c6d1829500a6275419c80ae80a7077c51a8a0b0266487a018c029003e16ac2bd82950cee0074010928b053203cc07680e90106014c02a8d751b2200c4241805703be072c90f8a0a80af4ac44ea40558976014604d89d88063283c06889d88053007c2d585a90af60a5433b801d00424a2c00082991c6a368c0188d4501e603b40748f011b1e239401490f509563bea014c08b00a23c140c08177005101462e18f128063062c03d80311e09007e00f82950cee0074621863f1e1500a66df80fb1bd1007e00f82950cee008401480f300a20154621802b084e)))) (q (q (ReplayFast.packedGroup 6 0x273c026c65325c1003e14b804d0dba00040078249217a19dc7b3400f80be0074267811b052e19dc007919722723d9a02fc2970002013411386dd0cd6017c0368d630d5a2b0457a882319220564599406d852e017c02686dd000219ac11387d51edd017e02686dd001e0a5c000801d0b5215543a5863f00bd0136007801d052e00040268c5f15f2317c0238a7f00da2d6c2d485550e9618fc5ab86551ec501b61de8c5f158a245c4c8856100c50136007801d009a156c31f404d80da0074026855b001d01b614b80010492438c7b3404d803a0a5c026811b008e003c2cc803d257a19dc03680ed09de40a42ae807f806a0044018806f9bf605ac730406d852e011c00e804d0b324af4036803d001e000403791dd09de0022037c7c7259e0c32036ca5100c62b02026c01d0002133c33587c700020074267866b007a18343348645001e13bc36b85c101e603c414b92cf244a13cc2718011009a4f845e58898801f007414b80010baa086c43180f101e6133c31f806d00de19ac45786d7073600f4438860d0b5219a404285ed0c8e3ee4907800f010e1f1c1ed838505563e7417b807e80df46d462f8a1480db1b7402fc2270cd63d8a02dc2390c46027c3a04059867e1ab448b854306be1b4c12b87670ff500a619d92be803b02a4633806d000200740378373014200a41a18123002e01b400e81e70e1a020419183ef0ca6016c2af8059035619ac29a8d65258620243f28f630d0a448c25a8ebf00be08b46fe8e9e80b7194c31f80b30d0a034c3f5834d00b502ce6af80bd01663c3c7948dfd22860c32040c06d0e1a059405a80598abe1004266805e80531c34014808102ca02d424f80591cd6092485e8e6680b30164329821d05e60d242a68228816b0d749de40a180da01bc1b9870d0152319c0508357010238a2050c0a918ce01bc1b9828f00da079c386863f1dd20cec069406f84e602540548c6706e600040374097872600ba037c01d193e205c3b6802f0bfa0b12031c0b900de02fc086401981a616642d480190b9e12d465d867d012e08f43f040198a9e034a00bc1a70032005c1f1884a807f00fc2ca8642802f069c0cd80170126018c050809b809e18fc87a8a350116201404d407b83f22db403d8ffe813701bc792406381e6024c0d38019011a018c0d080c5013502b635f8771065502860d3819b0126006407985a9018a067405640398ae600e204dc59528a101e61e9862680c700640d38089033606849548579099e43a402a84ed2886461c1a54055899e175495485790b2e1f0437484fc802f00640d0859b07b20dac3fb81a701de02c406280168033006402a800100c601a4036819b06320d2c04d83b100f208a40e6838b07a21e141518f9311f64b0c05a82bc80f3024c031834b014201b40cd80788143066c04680a081370d2c031808d0126066c04d80a185460f4a04dc069057601b403cc63f0e1a36540b281cb1bf5018e044808d0182066c0d0831900f2018c189821d03c20d3c11a875b0ed209d4067809b01da0c0a031c0c1069601b418c80790762018c07692e91a760c7410883d10f121d7411a406380da0cc4194838b00c60282060c19b01820d2c04481e71f7a4ba42bb85712885030698981e6800b10dc00240bf897e001205ec435000902e629f8004816f10c400240b3885e0012057c42b0009024621480048117024404540ad8aae045a041c08301a9013e1e6804e8157167c09c4047808e007204bc097003900de01b946e814717a487740a18ca64a8a014c261005207f204dc0d105750256000829a812304246f885111e9d022e6f58f1d0a1a3c9a032c6a50b1500c60328030810f06cc0b08010810b001431b841b05b9009e04280271acd02160638d208107020c0c581771a21020e6f981731aa900d62ad84ef09e6001487a803480830104237800480f7131400240339f7200cc207406f88260012015c07b0009000e23680030009002623480090009007e16e80048027152c002c005002629dc00f802b152e0ae4009806f174e4e7c99589ac80df007c009888904ed00ae00f801304ee133c26f811480431b8434a87f4802700840d4801f04ee004c16382b90056008400f829704ed00ae2928198804300840158c6700de020c96193e725162bfa037c8090f562004015806f236a029c01080850b2632da042cf8900de004c9358aa0805701bc009802b154e2eec94580871641020e6338a8516e901be00f8ba500562eac010801f25161bbc588402b8056007c0418701174a02145a1806f0a4a2a5a042c083003e1c045d287a101162a5a010c08300421c0400f8ba50caa4a2c5884021a5160082041d28b01064ae403782b91ce1020e03782b9251619ac7358021804219443298b1a803f00ac7f6801f000a020c05f928b0056502c57f4083803e0014945859b00de0ec401580912642405c083833d010a14dc04a8a6726be19e441f808315e204bc04d838915fe0e7c4b1821f0c7e2ad416681ee813700ac7f34085803e021404cc5a9202e03c44294085803e4a2c0378095010a299a04ac02b1fd902461e68705000a007c94580911faa0ec4015833d1fc9024600f928b00564bc495c8e70811f16a42ab80a2803f01bc16383af057201b40d7808f01220664002829503224e9ca5286530f0a16347c98fbd003e4282047c24f0132) (ReplayFast.packedGroup 6 0x26a013c02301d2010400180db01ae03a400e8001221607741bb88ab004e0f4a011c0370076008c000947d01da0394004801d012a0f1431f804300ce3b5a021c63f0882182402288f7224e445406640238012007401d80950c7e024c07a80d701b6019c02181dd0045010e004803b012a18fc04980f501b6102476b403ba3ea007201cc009003a47d4874403782be007201ac65516d900b6002801d002200b42ae808901e603b4074801d0002031408c803511f61fe4104403586860a84052862706ea0db49e08195235100b6008800506863edc00bc02d0021001600e80110aba0012003c02b250d00160088005000e03c499640078022001400e85d500120552002c017000a210c00e4005802e00440028007001223541a54025807227a2002c017000a442c00e400580120074000866b01e6005c008863f006e00d40028dfd03e21c140124035800200d201bc0370ae200ea01bc5a9228601dc61b4017800e00440008057008603cc00b866b006e22ac01a863f00c500de00080430cd603cc31f80350009005e008800700ae007402180f3008e0024000803700d218fc35f8233002d01a61a583a1041a00ca00bc0171e4d00de8a9841b035622bc01b834a80c735647a480b71e45015e0038011003a1344021c01d018a00241a580ab21d100166ac8f09000a3d2201fc04314c900e603689ec801b0db48018290800f0044003800d003a00e42ae800901e643a400e4039812618fc00480950112023407980ed01d200740238599202e00b406281190c4e413447d8039015a013c087945080730ddc01f402d8aba0072006c01d0022157400640258cd600b47b1400d8022001c01286bf00190096008811d010d003600e81b1008e021c07d816700e201cc0358001050603d4268863f010e0004012800d01c20b5c025402580fa021a006c63f001200947db804e800f00740088047001200042d48557012a01a4070805f09a203cc07880eb0c7e06c40a58141000e003412280790b0200e423b807700c634c414883691f3e456c01987ed0dd2015a003c14b0aae001c043406da64600ba02fc00900bd01a60048011012a00742ab91c900d203a407680f311f604643134069803a155c7db405793da00bc991805680c70a3429584470ce1017e047801c80b7002404a4057946627a432a81f0806f0b4401b4047801201a404a403d8002025c496880d0e360ce49594035805e19540e240318012000400d80f880570e2c01740278abe04aa00bcf4f01223c32007c0bf0d05002600b8031007a194c013804700124b844ec4009803a0a5c0078017004e0024000866b005600f4329803104aa0f741f08c91008e456c04f8c6701ca03b401a8a86807b000401780270002011c0188a690056003c00e82970732456c07280ed0dce2c341df809f006b034433b8879185a33f2018c0090002009c3358017003a0a5c32880310732456c078867718dd00c600b86510002025c9668db2805700240008027005a005c023800f003a00ac01883932576029c8da8393284227b2018c75f0eca3e2440492c325ee2962015c001004e011c0078ab712e2293a00bc017004f00740078c9f102e1f9433f806d0d05005e01380170012011c007801d000200ac0df89df0732456c05880bb0dce0b6454a8153155d00ae00b812f001e016c00b812f0012003c00081d5164d009e0048047001e000401340178012011c0078001002e29dc01792d913bd005e0048047001e000400b802794ba009c55d40178012011c0008017005e277c9718a46802f003c00480010cd6005c00e83e307ba0f84023829722b6027c07280ed01e200ac0df92f7102e1db40188d31196618fc86984e5024e0042018c20f01a209e2015cd2b07da47748698c7a804f22b4573401780ae0024023800f003a000400b8327103a4c0200bc01d002e03cc2ea930108c63d9a00bce011ce205cc6b340098152009c00b8009052e19dc31f802b1ab5009e0188017003a1c0462f803d052e19dc2cc800101e603b495e85d5023613bc8148737004d00c600b8169003a1c042cc8047006a03cc95e85d50ab600c201ac01d052e19dc054803d0c7e356c01a88711e9616a405b91531e4900d6a5f8f25015e017a00bc0350012007414b870118be00f400080f301da18ec2ea811b09de40a439b88af002252cc00b8186806b007438082970cee00f401a85d5015218fc6ad8f3b017a017e2778f0a806b007414b86770e0213449804009803a317c326803d0c1a0a5c33b87010736011c000800909a203c407984cf236a22bc334864521921f1c01a801125fa1574042820d1f7100d636b80350106028427981ba806b05a436b80a30bd200cc04280a103d6311c0be8c188013007462f800100121cdc38085d50b324af414b8677007a011c2ad84ef0aba01fc02f402780de00d2004c01d0e02046c2ea8599257a0a5c33b803d008e156c27784f30aba18fc81480ed001241340398027129a018c4b640a990820072050c5c109c5027e058801d245e06dc14b800106aa3f8441482d280bf22bc7e4841b0011003e14b801d001e1c0402f804714fe000457c92e10d56193432a80bf054e2d5a02fc047052e000402f809f14a2297c6488c6714e1027e02f8297000229dc11392e080bf000402f802e81031aac036c64d054e02fa02fc047052e)) (q (ReplayFast.packedGroup 5 0x400592a90cd6003400a4005803a16a400885cf09a2000400592a90cd6002400280f900360052002c0030026077c0024013803a134400180130072395200ac0150005002e008801d0b52005c954800a802f004404c801c8017000c00480470016014400b800100563e1200bc0091466002e0048001001600bc32a8018801700742d48001005e1954621800a802b004c1bc40118a9e0072007c33d0005001e0078003001200040038011077a245c4f440118d5a000c2a18010800b000c02389df000a2762008c003008e002452a833f0021001e19e8006802303f4369400f8022319c0078015000604a400483bd122e2b1a00ac00f18ce000c0048001002230a457e40118006003c19b83bd00c1003e6338003008e0004007833d2932055c943400f808e00243568c671506000453280030a86003c010803f25e203e2007c04700120004532838f0006150c356802101f2405c053805914a9003600e864d0062030c3e0400b817e4ac2002c03d1395000e00e80030aba0014004804712aa002c4da801111ce4b82005c009000a00044bc8047009a2552002c003003a4f2c40b87e50ab6003a001c01d0006001400484cf25e243a2001c00300160034008c009000225e44ca801d000a133ca12896703f20d4c19a8e8522563a02006c003008e24d4970864d00060024000800b12f24f1432980f88017000c000802f005224da001c0050006007426785d5018a002405587048007002400e8005099e000c08c80c50baa165c03a90e8800718fc00e84cf0baa002400180e901da022404a81cf06ee01543824003803a165c26793150012000c82291530f3206c404a8035069500160048001003a0044002802d002e00dc011802709a203cc0758095002a013c005800d003e411401a401f803e3ee4031400d800208140048095003a00c4006821f0fde1f9c00f840f0c26014c025802506023d2c045803b1d2e2c540fc8b6e801b0f1401a801f081e00340194035a49e45ec8a98fea80170f14005904d003e315c4618049010e0c040218063006a0102021c60f09322162020cb15156602e47474035806a010474781f91d1202dc69440418caa2b5a01dc0b90d8a2c5403d8e98802b05340d580150016012400f9045209645bc35c8fea802b05340d591ff078a00ec00f9045029a06c402e85a90b2a432426b87ed22361ae417c870520961bac00a80650892009201dc14d078a103c2ee90c91a6642dc822870505220db40194027803a442c01380370002008c0768041008a033404e800328fa039402d83c5233640b414840278012025400e8119006e002401380f50c4e024c47d805f027e) (q (ReplayFast.packedGroup 2 0x260038001000a002458a8047153649ac40b87e5001623845d6400b800e00240028047153649ac40b87e5003a020433f4005803a16540058011003a16a4001804700024aa42e780f1000a456c1c3800d00261ec40df4013803a16a400885cf09a2000400592a90cd60052006c01d0b5200442e7800509a2) (ReplayFast.packedGroup 1 0x9001600040178c670012003c00280070006011c000800d14d62c0c0ef8528801b0024005c00f257d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32191 : (runProg 6 (evenMask 217) (s32191,get4 s32191 0) p32191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h39 h52 h56 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z5096 u14 14),Z926,Z926⟩,⟨(R u106 Z1749 106),Z6150,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2531 49),(R (R Z7394 u55 55) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4212,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1177 88),Z5235,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R Z6446 u64 64),Z1940,Z1940⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z7516 u52 52),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u106 Z2187 106),(R Z6749 u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3306,(R Z7744 u55 55),Z3306,Z3306⟩⟩,⟨⟨Z578,Z4961,Z578,Z578⟩,⟨(R u93 Z1496 93),Z5638,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z7078 u55 55) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5122 u14 14),Z980,Z980⟩,⟨Z1815,Z6264,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z7437 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4277 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5268,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨Z2990,(R Z7562 u55 55),Z2990,Z2990⟩⟩,⟨⟨(R u106 Z500 106),Z4604,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1417 60),Z5471,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,(R (R Z6789 u55 55) u80 80),Z2223,Z2223⟩,⟨Z3352,(R Z7781 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z605,Z4991,Z605,Z605⟩,⟨(R u93 Z1533 93),Z5696,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7177,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4126 u14 14) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z5155 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z6326 u52 52) u80 80),Z1847,Z1847⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7457 u55 55) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4348,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1336,(R Z5334 u84 84),Z1336,Z1336⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6612,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3049 u124 124),(R Z7628 u55 55),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z542,(R Z4910 u14 14),Z542,Z542⟩,⟨Z1440,Z5527,Z1440,Z1440⟩,⟨Z2251,(R Z6838 u64 64),Z2251,Z2251⟩,⟨Z3464,(R Z7808 u55 55),Z3464,Z3464⟩⟩,⟨⟨(R Z719 u80 80),Z5024,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z5802,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,(R Z7259 u52 52),Z2466,Z2466⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4156 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,Z5209,Z1131,Z1131⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨Z2778,(R (R (R Z7475 u52 52) u55 55) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z343,Z4447,Z343,Z343⟩,⟨Z1358,(R Z5377 u84 84),Z1358,Z1358⟩,⟨(R u106 Z2164 106),(R (R Z6670 u52 52) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7718 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R Z4937 u84 84),Z561,Z561⟩,⟨(R u29 Z1475 29),Z5588,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2286,(R Z6874 u55 55),Z2286,Z2286⟩,⟨Z3528,(R Z7835 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z784,(R (R Z5073 u14 14) u84 84),Z784,Z784⟩,⟨(R u88 Z1647 88),(R Z6016 u55 55),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2509 113),Z7325,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z5103 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1753 106),(R Z6174 u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2551 113),(R (R Z7405 u52 52) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4231,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1181 88),Z5241,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1947,(R Z6512 u52 52),Z1947,Z1947⟩,⟨(R u49 Z2901 49),(R Z7533 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4546,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1403,Z5443,Z1403,Z1403⟩,⟨Z2197,(R Z6764 u80 80),Z2197,Z2197⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7754 u52 52),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z582,Z4969,Z582,Z582⟩,⟨(R u29 Z1501 29),Z5654,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R Z7103 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R Z5129 u14 14),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1820,(R Z6278 u55 55),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4296 u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1293 93),Z5279,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z6568 u64 64),Z1976,Z1976⟩,⟨Z2999,Z7583,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z504 106),Z4675,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1422 60),Z5494,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2235,(R Z6800 u52 52),Z2235,Z2235⟩,⟨Z3373,(R (R Z7786 u52 52) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u80 80),Z4997,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z7193 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4136 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z5178 u14 14),Z1091,Z1091⟩,⟨Z1851,(R (R Z6336 u55 55) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2726 113),(R Z7461 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z291,Z4363,Z291,Z291⟩,⟨Z1343,(R Z5347 u84 84),Z1343,Z1343⟩,⟨(R u56 Z2047 56),(R Z6628 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3062 60),(R Z7704 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z546,(R Z4916 u14 14),Z546,Z546⟩,⟨(R Z1460 u84 84),Z5537,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2261 60),(R Z6850 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3471,(R Z7818 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z724,Z5049,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R (R Z7279 u52 52) u55 55),Z2473,Z2473⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4170 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1135 88),Z5213,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1867,(R Z6398 u64 64),Z1867,Z1867⟩,⟨(R Z2783 u120 120),(R (R Z7479 u55 55) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4463,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1369,(R Z5403 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2171 106),(R Z6688 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3195,(R (R Z7722 u52 52) u64 64),Z3195,Z3195⟩⟩,⟨⟨Z565,(R Z4942 u84 84),Z565,Z565⟩,⟨(R u93 Z1484 93),Z5596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R Z6936 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3536,(R Z7840 u52 52),Z3536,Z3536⟩⟩,⟨⟨(R Z800 u14 14),(R (R Z5077 u14 14) u84 84),(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6042 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7358 u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5109 u14 14),Z941,Z941⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z7412 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z4246,Z182,Z182⟩,⟨Z1200,Z5249,Z1200,Z1200⟩,⟨Z1951,(R Z6518 u55 55),Z1951,Z1951⟩,⟨Z2942,(R Z7551 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z489 106),Z4567,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1409,Z5454,Z1409,Z1409⟩,⟨Z2209,(R Z6775 u55 55),Z2209,Z2209⟩,⟨Z3325,Z7761,Z3325,Z3325⟩⟩,⟨⟨Z588,Z4977,Z588,Z588⟩,⟨(R u29 Z1507 29),Z5663,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z7148 u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5138 u14 14),Z1003,Z1003⟩,⟨Z1827,(R Z6298 u80 80),Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R (R Z7447 u52 52) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4318,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1321,Z5305,Z1321,Z1321⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z6586 u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u60 Z3009 60),(R Z7612 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z518,Z4703,Z518,Z518⟩,⟨(R u60 Z1426 60),Z5512,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2239,(R Z6812 u52 52),Z2239,Z2239⟩,⟨Z3384,(R Z7796 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z616 u80 80),Z5006,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5723,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2446,(R (R Z7201 u64 64) u80 80),Z2446,Z2446⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4145 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1116 u24 24),(R Z5194 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1855,(R (R Z6346 u64 64) u80 80),Z1855,Z1855⟩,⟨(R u56 Z2748 56),(R Z7466 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u39 Z320 39),Z4400,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,(R Z5358 u84 84),Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R Z6640 u55 55),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7710,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z551,Z4923,Z551,Z551⟩,⟨(R (R Z1464 u84 84) u124 124),Z5546,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u106 Z2270 106),(R Z6862 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3496,(R (R Z7822 u52 52) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z750 u47 47),(R Z5060 u14 14),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5978,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2484 u80 80),(R Z7296 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4183 u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5222,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6422,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7485 u55 55) u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4495,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1383,Z5421,Z1383,Z1383⟩,⟨(R u106 Z2177 106),(R (R Z6697 u55 55) u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3207,(R Z7728 u55 55),Z3207,Z3207⟩⟩,⟨⟨Z569,(R Z4950 u84 84),Z569,Z569⟩,⟨(R u93 Z1488 93),Z5603,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),(R Z6944 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3543,Z7846,Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5083 u14 14) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6080 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7377 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R Z5116 u14 14),Z959,Z959⟩,⟨Z1800,(R Z6218 u55 55),Z1800,Z1800⟩,⟨Z2575,(R Z7421 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),(R Z4258 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5259,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1962,Z6544,Z1962,Z1962⟩,⟨(R u106 Z2978 106),(R Z7555 u52 52),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z496,Z4584,Z496,Z496⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R Z2214 u47 47),(R Z6782 u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3335,(R Z7772 u55 55),Z3335,Z3335⟩⟩,⟨⟨Z595,Z4982,Z595,Z595⟩,⟨(R u93 Z1529 93),Z5674,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z7165,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R Z5146 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z6314 u80 80),Z1836,Z1836⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7452 u64 64) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z282,Z4332,Z282,Z282⟩,⟨Z1329,(R Z5322 u84 84),Z1329,Z1329⟩,⟨(R u39 Z2032 39),Z6604,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3045,(R (R Z7619 u52 52) u55 55),Z3045,Z3045⟩⟩,⟨⟨Z533,(R Z4906 u14 14),Z533,Z533⟩,⟨Z1430,Z5521,Z1430,Z1430⟩,⟨Z2247,Z6832,Z2247,Z2247⟩,⟨Z3432,(R Z7802 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5015,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5756,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u47 47),Z7246,(R Z2457 u47 47),(R Z2457 u47 47)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4151 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),(R Z5199 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1859,Z6374,Z1859,Z1859⟩,⟨Z2768,(R (R Z7470 u55 55) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z331 72),Z4427,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1354,(R Z5368 u84 84),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6658 u52 52) u55 55),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7714 u55 55),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,Z4928,Z557,Z557⟩,⟨(R u29 Z1470 29),Z5572,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,(R Z6869 u52 52),Z2277,Z2277⟩,⟨Z3505,(R Z7828 u55 55),Z3505,Z3505⟩⟩,⟨⟨(R Z773 u80 80),(R Z5064 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6008 u52 52),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7303 u55 55) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4203,Z141,Z141⟩,⟨(R (R Z1171 u24 24) u55 55),Z5226,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R Z1920 u103 103),Z6432,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7495 u52 52),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4516,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨(R u106 Z2183 106),(R Z6709 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7735 u52 52),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨(R u93 Z1492 93),Z5612,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R (R Z7023 u52 52) u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨Z894,(R Z5090 u14 14),Z894,Z894⟩,⟨(R Z1734 u42 42),Z6102,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2522,(R Z7386 u52 52),Z2522,Z2522⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z929,(R Z5097 u14 14),Z929,Z929⟩,⟨Z1750,(R Z6154 u55 55),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z7398 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z4215,Z165,Z165⟩,⟨(R u88 Z1178 88),Z5236,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,(R Z6448 u64 64),Z1943,Z1943⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64),Z7517,(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4533,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u106 Z2188 106),Z6753,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7748 u52 52),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4964,Z579,Z579⟩,⟨(R u93 Z1497 93),Z5641,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z7080 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R Z5125 u14 14),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6270 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7438 u52 52) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4280 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5271,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z6556 u55 55),Z1973,Z1973⟩,⟨(R u106 Z2991 106),(R (R Z7563 u55 55) u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4614,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1418,Z5475,Z1418,Z1418⟩,⟨Z2224,(R Z6791 u80 80),Z2224,Z2224⟩,⟨Z3353,(R Z7782 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z606,Z4992,Z606,Z606⟩,⟨(R u93 Z1534 93),Z5700,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z7181,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z5159 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z6328 u52 52) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z7458 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4350,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1337,(R Z5335 u84 84),Z1337,Z1337⟩,⟨Z2041,(R Z6616 u55 55),Z2041,Z2041⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7629 u55 55) u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z543,(R Z4911 u14 14),Z543,Z543⟩,⟨Z1442,Z5532,Z1442,Z1442⟩,⟨(R u60 Z2252 60),(R Z6842 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3465,Z7810,Z3465,Z3465⟩⟩,⟨⟨(R Z720 u80 80),Z5027,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z5805,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,(R Z7261 u55 55),Z2467,Z2467⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4166 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1132 88),Z5210,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1864,(R Z6385 u55 55),Z1864,Z1864⟩,⟨Z2780,(R (R Z7476 u52 52) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),Z4448,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R Z5384 u84 84),Z1359,Z1359⟩,⟨(R u106 Z2165 106),(R (R Z6672 u52 52) u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7719 u52 52) u55 55),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R Z4939 u84 84),Z562,Z562⟩,⟨(R u29 Z1477 29),Z5589,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),Z6876,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3530,(R (R Z7836 u52 52) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z787,(R (R Z5074 u14 14) u84 84),Z787,Z787⟩,⟨(R u88 Z1650 88),(R Z6026 u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2510 113),(R Z7347 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z5104 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1756 106),Z6194,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2552 113),(R (R Z7407 u55 55) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4232,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1182 88),Z5242,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1948,Z6514,Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z7540 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4547,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1406,Z5444,Z1406,Z1406⟩,⟨Z2198,Z6768,Z2198,Z2198⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7755 u52 52) u55 55),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z583,Z4970,Z583,Z583⟩,⟨(R u29 Z1502 29),Z5657,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R Z7122 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z5132 u14 14),Z991,Z991⟩,⟨Z1822,(R Z6290 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z7444 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4306 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨(R u39 Z1984 39),(R Z6578 u52 52),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7584 u55 55),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4687,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1423 60),Z5497,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2236,Z6801,Z2236,Z2236⟩,⟨Z3375,(R Z7787 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R Z613 u80 80),Z5000,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),Z5715,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R Z7195 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z5181 u14 14),Z1095,Z1095⟩,⟨Z1852,(R Z6338 u80 80),Z1852,Z1852⟩,⟨Z2731,(R (R Z7462 u52 52) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z293,Z4364,Z293,Z293⟩,⟨Z1346,(R Z5350 u84 84),Z1346,Z1346⟩,⟨Z2067,(R Z6630 u52 52),Z2067,Z2067⟩,⟨(R u60 Z3068 60),(R Z7706 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z547,(R Z4919 u14 14),Z547,Z547⟩,⟨(R (R Z1461 u84 84) u124 124),Z5540,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2262 60),(R Z6855 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3488,(R (R Z7819 u52 52) u55 55),Z3488,Z3488⟩⟩,⟨⟨Z729,(R (R Z5057 u14 14) u84 84),Z729,Z729⟩,⟨(R Z1604 u127 127),Z5966,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2475,(R Z7281 u52 52),Z2475,Z2475⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4171 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1136 88),Z5216,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1868,(R Z6400 u64 64),Z1868,Z1868⟩,⟨(R Z2784 u120 120),(R (R Z7482 u64 64) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4470,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1370,(R Z5410 u84 84),Z1370,Z1370⟩,⟨(R u106 Z2174 106),(R Z6693 u55 55),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3197,(R Z7723 u55 55),Z3197,Z3197⟩⟩,⟨⟨Z566,(R Z4943 u84 84),Z566,Z566⟩,⟨(R u93 Z1485 93),Z5598,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R Z6938 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3538,(R (R Z7842 u52 52) u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5078 u14 14) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6072,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7364 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5110 u14 14),Z942,Z942⟩,⟨(R u39 Z1770 39),(R Z6210 u52 52),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),(R Z7414 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4247,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1229 88),Z5253,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1953,(R Z6520 u55 55),Z1953,Z1953⟩,⟨Z2946,(R Z7552 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z491,Z4568,Z491,Z491⟩,⟨Z1410,Z5455,Z1410,Z1410⟩,⟨(R Z2210 u47 47),(R Z6778 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3328,(R (R Z7765 u55 55) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z591,Z4979,Z591,Z591⟩,⟨(R u29 Z1509 29),Z5666,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z7157 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z5139 u14 14),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1829,(R Z6306 u80 80),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z7448 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4322,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1322,(R Z5316 u84 84),Z1322,Z1322⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),(R Z6588 u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u63 Z3012 63),Z7615,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨Z1427,Z5515,Z1427,Z1427⟩,⟨Z2240,Z6813,Z2240,Z2240⟩,⟨Z3413,(R Z7797 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z617 u80 80),Z5007,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),Z5738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2448,Z7204,Z2448,Z2448⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4146 u14 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),(R Z5196 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,(R (R Z6348 u64 64) u80 80),Z1856,Z1856⟩,⟨(R u56 Z2749 56),(R (R Z7467 u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4403,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1350,(R Z5361 u84 84),Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6652 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7711 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z554,Z4924,Z554,Z554⟩,⟨(R (R Z1465 u84 84) u124 124),Z5549,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u106 Z2272 106),(R Z6863 u52 52),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3498,(R Z7823 u55 55),Z3498,Z3498⟩⟩,⟨⟨Z767,(R Z5061 u14 14),Z767,Z767⟩,⟨(R Z1629 u64 64),Z5986,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2485 u80 80),(R Z7298 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4184 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z6426 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7486 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4506,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1386,Z5422,Z1386,Z1386⟩,⟨(R u106 Z2178 106),(R (R Z6700 u55 55) u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3208,(R (R Z7729 u55 55) u64 64),Z3208,Z3208⟩⟩,⟨⟨Z570,Z4952,Z570,Z570⟩,⟨(R u93 Z1489 93),Z5606,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z6988 u55 55),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3564,(R (R Z7850 u55 55) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5086 u14 14) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6082,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7379 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z5117 u14 14),Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z6220 u55 55),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4260 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5262,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1963,(R Z6546 u52 52),Z1963,Z1963⟩,⟨Z2979,(R (R Z7556 u52 52) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z497,Z4599,Z497,Z497⟩,⟨Z1414,Z5464,Z1414,Z1414⟩,⟨(R Z2215 u47 47),(R Z6784 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3339,(R Z7775 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨(R u93 Z1530 93),Z5675,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R Z7166 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4122 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R Z5148 u14 14),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1839 u52 52),(R Z6318 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7453 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4334,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1330,(R Z5325 u84 84),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6606 u52 52),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7622 u52 52) u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z536,(R Z4907 u14 14),Z536,Z536⟩,⟨(R u60 Z1431 60),Z5522,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2248 60),(R Z6833 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3434,(R (R Z7804 u52 52) u55 55),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5016,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5759,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2458 u47 47) u64 64),(R Z7247 u64 64),(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4152 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1122 88),(R Z5203 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,(R Z6378 u52 52),Z1860,Z1860⟩,⟨Z2769,(R Z7471 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z332 72),Z4431,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,(R Z5371 u84 84),Z1355,Z1355⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6660 u52 52) u55 55),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7715,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z558,Z4931,Z558,Z558⟩,⟨(R u29 Z1471 29),Z5575,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2279 106),(R (R Z6870 u52 52) u55 55),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3508,(R (R Z7829 u55 55) u64 64),Z3508,Z3508⟩⟩,⟨⟨(R Z774 u80 80),(R Z5067 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1637 88),Z6010,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),(R Z7305 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3765⟩⟩,⟨⟨⟨Z161,Z4204,Z161,Z161⟩,⟨(R (R Z1172 u24 24) u55 55),Z5229,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1924,(R Z6436 u55 55),Z1924,Z1924⟩,⟨(R (R Z2839 u103 103) u127 127),Z7496,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5431,Z1391,Z1391⟩,⟨(R u106 Z2184 106),(R Z6712 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7737 u55 55),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4956,Z574,Z574⟩,⟨(R u93 Z1493 93),Z5619,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R Z7026 u52 52) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨Z906,(R Z5091 u14 14),Z906,Z906⟩,⟨Z1735,Z6138,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z7387 u52 52) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z930 u84 84),(R Z5100 u14 14),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R Z6156 u55 55),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z7400 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4216,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1179 88),Z5237,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1945,Z6504,Z1945,Z1945⟩,⟨(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64),(R Z7518 u55 55),(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z455,Z4535,Z455,Z455⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7750 u55 55),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4966,Z580,Z580⟩,⟨(R u93 Z1499 93),Z5645,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R (R Z7081 u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R Z984 u84 84),(R Z5127 u14 14),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R Z6272 u52 52),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7440 u55 55) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,(R Z4291 u84 84),Z244,Z244⟩,⟨(R u93 Z1287 93),Z5272,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6564,Z1974,Z1974⟩,⟨(R u106 Z2992 106),Z7580,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z502,Z4615,Z502,Z502⟩,⟨Z1419,Z5476,Z1419,Z1419⟩,⟨Z2225,(R (R Z6792 u64 64) u80 80),Z2225,Z2225⟩,⟨Z3357,(R (R Z7783 u52 52) u55 55),Z3357,Z3357⟩⟩,⟨⟨Z607,Z4993,Z607,Z607⟩,⟨(R u93 Z1535 93),Z5708,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R Z7187 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z5160 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R Z6330 u80 80),Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R Z7459 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4351,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1341,(R Z5338 u84 84),Z1341,Z1341⟩,⟨(R u56 Z2042 56),Z6620,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3055 60),(R Z7701 u55 55),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z544,(R Z4912 u14 14),Z544,Z544⟩,⟨Z1445,Z5533,Z1445,Z1445⟩,⟨(R u60 Z2259 60),(R Z6844 u55 55),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3467,(R Z7811 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z721 u80 80),Z5042,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z5809,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,(R Z7266 u52 52),Z2469,Z2469⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4167 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1133 88),Z5211,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1865,Z6390,Z1865,Z1865⟩,⟨(R Z2781 u120 120),(R (R Z7477 u52 52) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4451,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1360,(R Z5385 u84 84),Z1360,Z1360⟩,⟨(R u106 Z2166 106),(R Z6674 u55 55),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7720 u52 52),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z563,(R Z4940 u84 84),Z563,Z563⟩,⟨(R u29 Z1478 29),Z5592,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2298 45),(R Z6877 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3531,(R (R Z7838 u52 52) u55 55),Z3531,Z3531⟩⟩,⟨⟨Z796,(R (R Z5075 u14 14) u84 84),Z796,Z796⟩,⟨(R Z1655 u80 80),(R Z6028 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z7349 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R Z5105 u14 14),Z934,Z934⟩,⟨(R u106 Z1758 106),Z6198,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2553 113),(R Z7409 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4234,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1183 88),Z5247,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1949,Z6516,Z1949,Z1949⟩,⟨(R u113 Z2927 113),(R Z7542 u55 55),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z486,Z4555,Z486,Z486⟩,⟨Z1407,Z5445,Z1407,Z1407⟩,⟨Z2199,Z6770,Z2199,Z2199⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7757 u52 52),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z584,Z4973,Z584,Z584⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R Z7124 u55 55),Z2329,Z2329⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z5133 u14 14),Z992,Z992⟩,⟨Z1823,(R Z6292 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z7445 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4307 u84 84),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6580 u52 52),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7587 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z506,Z4688,Z506,Z506⟩,⟨Z1424,Z5501,Z1424,Z1424⟩,⟨Z2237,(R Z6805 u64 64),Z2237,Z2237⟩,⟨Z3376,Z7789,Z3376,Z3376⟩⟩,⟨⟨(R Z614 u80 80),Z5002,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z7198 u55 55) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩⟩,⟨⟨⟨Z87,(R Z4140 u14 14),Z87,Z87⟩,⟨Z1101,(R Z5185 u14 14),Z1101,Z1101⟩,⟨Z1853,(R Z6342 u80 80),Z1853,Z1853⟩,⟨Z2734,(R Z7463 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z298,Z4378,Z298,Z298⟩,⟨Z1347,(R Z5352 u84 84),Z1347,Z1347⟩,⟨(R u72 Z2069 72),(R Z6632 u52 52),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7708 u55 55),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z548,(R Z4921 u84 84),Z548,Z548⟩,⟨(R Z1462 u124 124),Z5542,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2264 u42 42),(R Z6857 u52 52),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3489,(R Z7820 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z747 u47 47),(R Z5058 u14 14),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1606,(R Z5970 u80 80),Z1606,Z1606⟩,⟨Z2478,(R (R Z7282 u52 52) u64 64),Z2478,Z2478⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4172 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),Z5217,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1869,Z6406,Z1869,Z1869⟩,⟨Z2785,(R (R Z7483 u55 55) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4471,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R u106 Z2175 106),(R Z6694 u55 55),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3198,Z7725,Z3198,Z3198⟩⟩,⟨⟨Z567,(R Z4946 u84 84),Z567,Z567⟩,⟨(R u93 Z1486 93),Z5599,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6941 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3540,(R Z7844 u55 55),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5079 u14 14) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6076,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7366 u55 55),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R Z5113 u14 14),Z943,Z943⟩,⟨Z1789,(R Z6212 u52 52),Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R (R Z7417 u52 52) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4248,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5256,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1957,(R Z6532 u64 64),Z1957,Z1957⟩,⟨(R u60 Z2959 60),(R (R Z7553 u52 52) u55 55),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z492 106),Z4571,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,Z5458,Z1411,Z1411⟩,⟨(R Z2211 u47 47),(R Z6779 u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3331,(R Z7767 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z593,Z4980,Z593,Z593⟩,⟨(R u93 Z1527 93),Z5667,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7162 u52 52) u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z5142 u14 14),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1831,(R Z6310 u80 80),Z1831,Z1831⟩,⟨Z2626,(R (R Z7449 u55 55) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z277 72),Z4326,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1327,(R Z5317 u84 84),Z1327,Z1327⟩,⟨Z2030,(R Z6598 u64 64),Z2030,Z2030⟩,⟨(R u63 Z3018 63),(R Z7617 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z522,(R Z4904 u14 14),Z522,Z522⟩,⟨(R u60 Z1428 60),Z5516,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2241,(R Z6817 u64 64),Z2241,Z2241⟩,⟨Z3417,(R Z7799 u55 55),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5010,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2453,Z7241,Z2453,Z2453⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4147 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1118 u24 24),(R Z5197 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z6350,Z1857,Z1857⟩,⟨(R u56 Z2750 56),(R (R Z7468 u52 52) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4415,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1351,(R Z5363 u84 84),Z1351,Z1351⟩,⟨Z2083,(R Z6654 u52 52),Z2083,Z2083⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7712 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨(R u29 Z1468 29),Z5554,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R Z6865 u55 55),Z2273,Z2273⟩,⟨Z3500,Z7825,Z3500,Z3500⟩⟩,⟨⟨(R Z771 u80 80),(R Z5062 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6000,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2486 u80 80),(R Z7300 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),Z5224,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),(R Z6428 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7487 u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4513,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1388,Z5425,Z1388,Z1388⟩,⟨(R u106 Z2179 106),(R Z6706 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3209,Z7730,Z3209,Z3209⟩⟩,⟨⟨Z571,Z4953,Z571,Z571⟩,⟨(R u93 Z1490 93),Z5608,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z7012 u55 55),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3566,(R (R Z7851 u55 55) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5088 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6084,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7382 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4050 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R Z5118 u14 14),Z962,Z962⟩,⟨(R Z1813 u103 103),Z6228,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R Z7435 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4266 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨Z1969,(R Z6548 u52 52),Z1969,Z1969⟩,⟨(R u106 Z2982 106),Z7559,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4600,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1415,Z5467,Z1415,Z1415⟩,⟨Z2217,(R Z6786 u80 80),Z2217,Z2217⟩,⟨Z3341,(R Z7776 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z600,Z4986,Z600,Z600⟩,⟨(R u93 Z1531 93),Z5678,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7169 u55 55) u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R Z5151 u14 14),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1842 u52 52),(R Z6320 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7454 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4336,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1333,(R Z5329 u84 84),Z1333,Z1333⟩,⟨(R u39 Z2035 39),(R Z6608 u52 52),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7625,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R Z4908 u14 14),Z539,Z539⟩,⟨(R u60 Z1432 60),Z5523,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2249,Z6834,Z2249,Z2249⟩,⟨Z3460,(R Z7806 u52 52),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5019,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5774,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z7251 u52 52),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4154 u14 14),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1124 88),(R Z5206 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1861,(R Z6380 u52 52),Z1861,Z1861⟩,⟨Z2770,(R Z7472 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z334 72),Z4432,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1356,(R Z5373 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z6664 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,Z7716,Z3158,Z3158⟩⟩,⟨⟨Z559,Z4932,Z559,Z559⟩,⟨(R u29 Z1473 29),Z5579,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2281 106),(R Z6872 u52 52),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3512,(R Z7832 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z776,(R Z5068 u14 14),Z776,Z776⟩,⟨(R u88 Z1641 88),(R Z6013 u55 55),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2507 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4210,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5230,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1936,Z6438,Z1936,Z1936⟩,⟨(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64),(R Z7500 u64 64),(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4530,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨(R u106 Z2185 106),(R Z6744 u55 55),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7740 u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z576,Z4957,Z576,Z576⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R (R Z7033 u55 55) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3594⟩,⟨⟨Z907,(R Z5092 u14 14),Z907,Z907⟩,⟨(R Z1736 u42 42),(R Z6146 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2529 49),Z7390,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),(R Z5102 u14 14),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u106 Z1752 106),Z6170,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2550 113),(R Z7404 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4219,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1180 88),Z5238,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1946,(R Z6510 u52 52),Z1946,Z1946⟩,⟨(R u49 Z2895 49),(R Z7521 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨Z2191,(R Z6763 u64 64),Z2191,Z2191⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7753 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z581,Z4968,Z581,Z581⟩,⟨Z1500,Z5653,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z7091 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R Z5128 u14 14),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,Z6274,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z7442 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,(R Z4295 u84 84),Z247,Z247⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z6566 u64 64),Z1975,Z1975⟩,⟨(R Z2994 u124 124),(R Z7582 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z503 106),Z4616,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1420 60),Z5479,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2233,Z6795,Z2233,Z2233⟩,⟨Z3359,(R Z7785 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z611,Z4996,Z611,Z611⟩,⟨(R u93 Z1536 93),Z5711,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R Z7191 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4135 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z5163 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R (R Z6334 u55 55) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨Z1342,(R Z5341 u84 84),Z1342,Z1342⟩,⟨(R u56 Z2044 56),Z6624,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3056 60),Z7702,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z545,(R Z4915 u14 14),Z545,Z545⟩,⟨Z1451,Z5536,Z1451,Z1451⟩,⟨Z2260,(R Z6847 u64 64),Z2260,Z2260⟩,⟨Z3470,(R (R Z7814 u55 55) u64 64),Z3470,Z3470⟩⟩,⟨⟨Z722,Z5045,Z722,Z722⟩,⟨(R u93 Z1591 93),Z5855,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,(R Z7268 u55 55),Z2472,Z2472⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4168 u14 14),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),Z5212,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1866,Z6394,Z1866,Z1866⟩,⟨(R Z2782 u120 120),(R (R (R Z7478 u52 52) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4452,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1368,(R Z5388 u84 84),Z1368,Z1368⟩,⟨(R u106 Z2170 106),(R Z6676 u55 55),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3183 u61 61),(R Z7721 u52 52),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z564,(R Z4941 u84 84),Z564,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z5593,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),(R (R Z6880 u55 55) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3534,(R (R (R Z7839 u52 52) u55 55) u64 64),Z3534,Z3534⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z5076 u14 14) u84 84),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7352 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5106 u14 14),Z936,Z936⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4235,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 Z1184 88),Z5248,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1950,(R Z6517 u55 55),Z1950,Z1950⟩,⟨(R u113 Z2928 113),(R Z7546 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨Z1408,Z5449,Z1408,Z1408⟩,⟨Z2203,Z6772,Z2203,Z2203⟩,⟨Z3318,(R (R Z7758 u52 52) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z585,Z4974,Z585,Z585⟩,⟨(R u29 Z1505 29),Z5661,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z7133 u55 55),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R Z5136 u14 14),Z997,Z997⟩,⟨Z1825,(R Z6294 u80 80),Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z7446 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4308 u84 84),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6582,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7599 u52 52),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨Z1425,Z5510,Z1425,Z1425⟩,⟨Z2238,Z6810,Z2238,Z2238⟩,⟨Z3382,(R (R Z7793 u55 55) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z615,Z5003,Z615,Z615⟩,⟨(R u29 Z1556 29),Z5720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z7200 u80 80),Z2435,Z2435⟩,Z3680⟩⟩,⟨⟨⟨Z88,(R Z4142 u14 14),Z88,Z88⟩,⟨Z1114,(R Z5193 u84 84),Z1114,Z1114⟩,⟨Z1854,(R Z6344 u80 80),Z1854,Z1854⟩,⟨(R u56 Z2736 56),(R (R Z7464 u55 55) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z300,Z4384,Z300,Z300⟩,⟨Z1348,(R Z5353 u84 84),Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z6634,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7709,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z550,Z4922,Z550,Z550⟩,⟨(R (R Z1463 u84 84) u124 124),Z5545,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u106 Z2269 106),(R Z6859 u55 55),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3495,(R Z7821 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R Z748 u47 47),(R Z5059 u14 14),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1612,Z5974,Z1612,Z1612⟩,⟨(R Z2483 u80 80),Z7285,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4182 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5220,Z1140,Z1140⟩,⟨Z1870,Z6412,Z1870,Z1870⟩,⟨(R Z2786 u120 120),(R (R Z7484 u55 55) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4492,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨(R u106 Z2176 106),(R Z6696 u55 55),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3206,(R Z7726 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z568,(R Z4947 u84 84),Z568,Z568⟩,⟨(R u93 Z1487 93),Z5602,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R (R Z6942 u55 55) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3542,(R (R Z7845 u55 55) u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5082 u14 14) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6078 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7373 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,(R Z5115 u14 14),Z957,Z957⟩,⟨Z1799,Z6216,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R (R Z7419 u55 55) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,(R Z4254 u84 84),Z194,Z194⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5258,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1960,Z6541,Z1960,Z1960⟩,⟨(R Z2971 u42 42),(R Z7554 u52 52),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z4583,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨(R Z2212 u47 47),(R Z6780 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3333,(R Z7770 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z594,Z4981,Z594,Z594⟩,⟨(R u93 Z1528 93),Z5670,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z7163 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z5143 u14 14),Z1042,Z1042⟩,⟨Z1833,(R Z6312 u80 80),Z1833,Z1833⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7451 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z4327,Z281,Z281⟩,⟨Z1328,(R Z5318 u84 84),Z1328,Z1328⟩,⟨(R u39 Z2031 39),(R Z6600 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3041,(R Z7618 u52 52),Z3041,Z3041⟩⟩,⟨⟨Z531,(R (R Z4905 u14 14) u84 84),Z531,Z531⟩,⟨(R u60 Z1429 60),Z5519,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨Z3422,Z7801,Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5012,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5745,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7242 u52 52),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u24 24),(R Z5198 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,Z6358,Z1858,Z1858⟩,⟨Z2754,(R Z7469 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z329 72),Z4426,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1353,(R Z5364 u84 84),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6656 u52 52),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7713,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,Z4927,Z556,Z556⟩,⟨(R u29 Z1469 29),Z5557,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R Z6868 u64 64),Z2275,Z2275⟩,⟨Z3501,(R Z7826 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z772 u80 80),(R Z5063 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6006 u52 52),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R Z2487 u80 80),(R (R Z7301 u52 52) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4195,Z139,Z139⟩,⟨(R (R Z1170 u24 24) u55 55),Z5225,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u109 Z1917 109),Z6430,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7488 u64 64) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4515,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨(R u106 Z2182 106),(R Z6708 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z572,Z4954,Z572,Z572⟩,⟨(R u93 Z1491 93),Z5611,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R Z7021 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩,⟨⟨Z883,(R Z5089 u14 14),Z883,Z883⟩,⟨Z1712,(R Z6088 u55 55),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z7384 u52 52) u55 55),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4051 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z5121 u14 14),Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z6234 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7436 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4270 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5266,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6550,Z1971,Z1971⟩,⟨(R u106 Z2989 106),(R Z7560 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z499,Z4603,Z499,Z499⟩,⟨Z1416,Z5468,Z1416,Z1416⟩,⟨Z2220,(R (R Z6787 u52 52) u80 80),Z2220,Z2220⟩,⟨Z3351,Z7780,Z3351,Z3351⟩⟩,⟨⟨Z601,Z4989,Z601,Z601⟩,⟨(R u93 Z1532 93),Z5693,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7173 u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4124 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z5152 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z6322 u80 80),Z1845,Z1845⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7455 u52 52) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4347,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R Z5330 u84 84),Z1335,Z1335⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6610,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7626 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R Z4909 u14 14),Z541,Z541⟩,⟨(R u60 Z1433 60),Z5526,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2250 60),(R Z6835 u55 55),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3463,(R (R Z7807 u52 52) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z718 u80 80),Z5023,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z5781,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u47 47) u64 64),(R Z7253 u55 55),(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4155 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1125 88),Z5208,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1862,Z6382,Z1862,Z1862⟩,⟨Z2777,(R (R Z7473 u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z340,Z4435,Z340,Z340⟩,⟨Z1357,(R Z5376 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R Z6668 u52 52),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7717 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z560,Z4935,Z560,Z560⟩,⟨(R u29 Z1474 29),Z5587,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2283 106),(R (R Z6873 u52 52) u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3527,(R (R Z7833 u52 52) u55 55),Z3527,Z3527⟩⟩,⟨⟨Z783,(R Z5071 u14 14),Z783,Z783⟩,⟨(R u88 Z1643 88),(R Z6014 u55 55),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2508 113),Z7313,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4211,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1175 88),Z5233,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,Z6442,Z1937,Z1937⟩,⟨(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64),Z7515,(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨(R u106 Z2186 106),Z6748,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7742 u52 52),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨Z577,Z4960,Z577,Z577⟩,⟨(R u93 Z1495 93),Z5623,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z7071 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩,⟨⟨Z908,(R Z5093 u14 14),Z908,Z908⟩,⟨(R Z1737 u42 42),(R Z6148 u52 52),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2530 49),(R Z7391 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32191 ok32191)
