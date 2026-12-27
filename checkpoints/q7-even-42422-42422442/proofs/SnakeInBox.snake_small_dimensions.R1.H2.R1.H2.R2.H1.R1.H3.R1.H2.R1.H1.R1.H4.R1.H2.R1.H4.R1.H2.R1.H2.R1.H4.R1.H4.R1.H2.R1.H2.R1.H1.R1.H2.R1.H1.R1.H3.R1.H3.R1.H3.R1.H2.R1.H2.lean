import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s25818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10940039198) (lf 90117) (lf 90117)) (node (lf 3825606665) (lf 7527172397661583638574) (lf 3825606665) (lf 3825606665)) (node (lf 4899528713) (lf 1044913185855242254) (lf 4899528713) (lf 4899528713)) (lf 130307497500845)) (node (node (lf 9740205143286557491204) (lf 810743601377476654) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 16844718112) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 140748494503968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664461493)) (node (node (lf 1220741) (lf 100066161770526) (lf 1220741) (lf 1220741)) (node (lf 3825639449) (lf 1130534364192292972) (lf 3825639449) (lf 3825639449)) (node (lf 598041) (lf 7231952429390097743908) (lf 598041) (lf 598041)) (lf 3178761)) (node (node (lf 253979) (lf 138552156323916) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 8707691939896383438856) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1044943972181000240) (lf 16443580645) (lf 16443580645)) (lf 3375437))) (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 9298167919530025418806) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 9002749779680795328532) (lf 114912455614601) (lf 114912455614601)) (lf 132507192058031)) (node (node (lf 13624500363) (lf 918839882200670272) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 1130538757407031332) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 1044936275599491104) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7986913385)) (node (node (lf 118207768879251) (lf 117659287601196) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 6789068426640514777096) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 9076689887159191650340) (lf 8389369933) (lf 8389369933)) (lf 3277079)) (node (node (lf 999903581552427150) (lf 8855148807692109463576) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140750441922744) (lf 8781695088973470040072) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 140753863868464) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 1130504670667014152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 8707601875600417259542) (lf 15772246155) (lf 15772246155)) (lf 62129454063665)) (node (node (lf 9961448981879698046982) (lf 963882476215304259) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 138002668585008) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443400341) (lf 1071971067906097184) (lf 16443400341) (lf 16443400341)) (lf 1711436585662906428)) (node (node (lf 7896026205551489900690) (lf 109963242962996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 1071931485487104008) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 828753594659766310) (lf 141302345490641) (lf 141302345490641)) (lf 3457327)) (node (node (lf 125906229502117) (lf 810731501045317656) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 8707754992490189996044) (lf 13758963909) (lf 13758963909)) (node (lf 132506789388489) (lf 8707908145663846449220) (lf 132506789388489) (lf 132506789388489)) (lf 3211631))) (node (node (node (lf 2617434119) (lf 774706001822973982) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 1130504671069667342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 9076734915458884042774) (lf 130305886871693) (lf 130305886871693)) (lf 1085498367919587536)) (node (node (lf 14161207443) (lf 86871619387416) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1130531062973005892) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 8560036937906308562980) (lf 135804653068487) (lf 135804653068487)) (lf 141304157569248)) (node (node (lf 31337759285257) (lf 112163071557696) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 7674593206973476683784) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 9076861025044543668262) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 3288653861) (lf 8855446045267516456984) (lf 3288653861) (lf 3288653861)) (node (lf 127007083520135) (lf 738668407435853838) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722466349) (lf 9076861048134287851600) (lf 62129722466349) (lf 62129722466349)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678277678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786848202788) (lf 963865983540903982) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535120437257) (lf 1153052356020912142) (lf 44535120437257) (lf 44535120437257)) (lf 8855504637150434525356)) (node (node (lf 900803497552822404) (lf 1135002774548742190) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 138004547862560) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 1044926379994693664) (lf 53331750412365) (lf 53331750412365)) (lf 974935)) (node (node (lf 17044108140563) (lf 10603839518) (lf 17044108140563) (lf 17044108140563)) (node (lf 466969) (lf 140754334679156) (lf 466969) (lf 466969)) (node (lf 761931) (lf 8707691955289546227748) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 1540244) (lf 16912449614) (lf 1540244) (lf 1540244)) (node (lf 35738221944865) (lf 7674728314962298044424) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676933) (lf 1044949469739221040) (lf 15906676933) (lf 15906676933)) (lf 3359055))) (node (node (node (lf 872488965) (lf 639043) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1008916274136858696) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 738672804677025814) (lf 128106595131529) (lf 128106595131529)) (lf 131957436235950)) (node (node (lf 9887797121270128132100) (lf 1135012670153392192) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 1130511269750145062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 1044942872669356064) (lf 132506252353737) (lf 132506252353737)) (lf 7986815033)) (node (node (lf 100615582834823) (lf 98967723868206) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 7231799291609604079624) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 9002947946860493013028) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 53330676293657) (lf 7527046284777389129752) (lf 53330676293657) (lf 53330676293657)) (node (lf 614467) (lf 9076861008551869251592) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9076689898154307928120) (lf 15638257863) (lf 15638257863)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 783709902542848024) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 1130531058946473992) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 8560036930209727168534) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488242360368)) (node (node (lf 96217938911367) (lf 1135019267223158860) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 138005084799024) (lf 101717107859607) (lf 101717107859607)) (node (lf 16376283284) (lf 1071986461069115424) (lf 16376283284) (lf 16376283284)) (lf 1153060609606975676)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 738665108900970504) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 1044926379994775590) (lf 140752589668560) (lf 140752589668560)) (lf 3424565)) (node (node (lf 1026919682161262724) (lf 7896026202248525037592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490495621) (lf 7305586271203111387150) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542600) (lf 8560226107782356140102) (lf 128108541542600) (lf 128108541542600)) (lf 3342703))) (node (node (node (lf 10134560903) (lf 900806791725080606) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 1130494775867523092) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 1153056754604359702) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691)) (node (node (lf 10268876947) (lf 100065759117336) (lf 10268876947) (lf 10268876947)) (node (lf 3825655861) (lf 1130531063107223622) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 9076545771971115532324) (lf 999917328870719638) (lf 999917328870719638)) (lf 1157563658807279808)) (node (node (lf 2214797321) (lf 131954281152576) (lf 2214797321) (lf 2214797321)) (node (lf 4362592287) (lf 1153012773199069192) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 936849882931986480) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 3825606695) (lf 810734799580200990) (lf 3825606695) (lf 3825606695)) (node (lf 1035937878814244998) (lf 7674584203072756809742) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057873101) (lf 9076861061328427384936) (lf 132507057873101) (lf 132507057873101)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 7527172400960118521908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094345) (lf 738671705165398036) (lf 7047094345) (lf 7047094345)) (lf 1957999)) (node (node (lf 109961364447364) (lf 1008905283517022260) (lf 109961364447364) (lf 109961364447364)) (node (lf 93091568007182266614972436) (lf 1130494776941264932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62128917192783) (lf 101158828245024) (lf 62128917192783) (lf 62128917192783)) (lf 135805995245751)) (node (node (lf 47832447000599) (lf 138549069316126) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 6051171642093026263048) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 7305793448880598712356) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 18144022421519) (lf 131956428636256) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806208975238779502624) (lf 1153029265873731592) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369543845) (lf 1071984262045827120) (lf 15369543845) (lf 15369543845)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 9298167929425630068808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560226109437932765320) (lf 140747554947094) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946257)) (node (node (lf 11610988677) (lf 963880282359513160) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 1130533259983028262) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 936857579513495584) (lf 1761491) (lf 1761491)) (lf 958521)) (node (node (lf 118208171532435) (lf 112161863598126) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 738665108095631368) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 8781695104366632828964) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 352291) (lf 6715398552731947221016) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1107962482066194444) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 9076861034940148318264) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 1105927) (lf 864774695835664408) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 1130538755527983112) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 140747555078166) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192107217)) (node (node (lf 95668115988618) (lf 131954482479182) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505322647) (lf 1130517868027969592) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986667591) (lf 140753461166112) (lf 7986667591) (lf 7986667591)) (lf 210014640652350)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 7674584199774221926408) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 8560118003799113007142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 88859811120685952352403462) (lf 9298023787849274884120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 747675606019473422) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8781695123058330501190) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1134993975838007326) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 1130494776001740822) (lf 4362477613) (lf 4362477613)) (node (lf 1062962225558880396) (lf 882795691481792544) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16309182643)) (node (node (lf 1220755) (lf 10201186328) (lf 1220755) (lf 1220755)) (node (lf 3825655833) (lf 1130531063778312272) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 891802890870849572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 101715094462613) (lf 117661166649416) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 936823494652854280) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1098979471933243440) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 7046897703) (lf 1080950779504345118) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453701) (lf 9002749776382260445198) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900154029) (lf 1153056760375722092) (lf 130307900154029) (lf 130307900154029)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 7527136373262611120182) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 7305649324896429572116) (lf 114912455614661) (lf 114912455614661)) (lf 62129856700463)) (node (node (lf 11476770955) (lf 963870386754863158) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 1130531060825522212) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292552) (lf 127550328537120) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 135805928128694)) (node (node (lf 84023517546404981246148614) (lf 105564659515436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040857240) (lf 8559928836122088685576) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 8560181053094384680996) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 104464276177038) (lf 6715326495137909162008) (lf 104464276177038) (lf 104464276177038)) (node (lf 141300197728441) (lf 1153030365385375752) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1071986461069115440) (lf 7047274535) (lf 7047274535)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 1080981565829988430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 7231862349700968775702) (lf 1663051) (lf 1663051)) (lf 62129856716849)) (node (node (lf 918828891447050372) (lf 1135017068199903304) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 140754334040102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1107994367903711264) (lf 14430134419) (lf 14430134419)) (lf 2056435)) (node (node (lf 118209782210711) (lf 131953073193006) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 882780298318970888) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 9076861023945032040484) (lf 14967038111) (lf 14967038111)) (lf 3457321)) (node (node (lf 1466531) (lf 8855220865286147522584) (lf 1466531) (lf 1466531)) (node (lf 11953832472922519257092) (lf 8560036924712169029644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 8707755023276515573828) (lf 1908841) (lf 1908841)) (lf 3195235))) (node (node (node (lf 4764803079) (lf 963853888912908312) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 137998104920076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 1153022669743390742) (lf 130306155323595) (lf 130306155323595)) (lf 141303419347177)) (node (node (lf 10134659219) (lf 1080981571400237142) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130537659237564472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 6789149506826970382372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224686305)) (node (node (lf 3825410071) (lf 123157516910646) (lf 3825410071) (lf 3825410071)) (node (lf 1548469) (lf 9002749773083725561864) (lf 1548469) (lf 1548469)) (node (lf 1876163) (lf 8560226090190170095654) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 1035927981531652258) (lf 1008889885857792024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 1071934784021987342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1153052359779008582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 900814488306475052) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1130531059885998102) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 1062939679260966944) (lf 61028331806735) (lf 61028331806735)) (lf 16980549875)) (node (node (lf 1253525) (lf 138548666662936) (lf 1253525) (lf 1253525)) (node (lf 35737953542169) (lf 1130534363923857512) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 1071946878650023972) (lf 5839069209) (lf 5839069209)) (lf 3482023)) (node (node (lf 101165338640532) (lf 13690847308) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 140746615554056) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 936856480001851440) (lf 7852564549) (lf 7852564549)) (lf 3227975)) (node (node (lf 7046832165) (lf 9298059827641410191404) (lf 7046832165) (lf 7046832165)) (node (lf 5436416071) (lf 8560036925811680657422) (lf 5436416071) (lf 5436416071)) (lf 139104396091597) (lf 10939990040))))) (node (node (node (node (node (lf 155653) (lf 10603749406) (lf 155653) (lf 155653)) (node (lf 7046897713) (lf 900815588220796974) (lf 7046897713) (lf 7046897713)) (node (lf 57729259986953) (lf 140747018207246) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965)) (node (node (lf 110511187370119) (lf 819750800632234030) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 138001863180320) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 91262686642208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980549813)) (node (node (lf 1482901) (lf 105563719991326) (lf 1482901) (lf 1482901)) (node (lf 4362543129) (lf 1130537662727225452) (lf 4362543129) (lf 4362543129)) (node (lf 1549291054145536024) (lf 7305739405685070168100) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3211529)) (node (node (lf 12684796045) (lf 14362001486) (lf 12684796045) (lf 12684796045)) (node (lf 12819226783) (lf 9076626821371245559816) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1062958370958917680) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 1335443) (lf 13690830915) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9298059838636526469184) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 9076536755975767752724) (lf 128106595147913) (lf 128106595147913)) (lf 131957436268774)) (node (node (lf 909820592747806859) (lf 963875884313002048) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 140754334023716) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1107986671322202144) (lf 123709085556937) (lf 123709085556937)) (lf 974965)) (node (node (lf 87421443301511) (lf 123156845821996) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 675614713043927048) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 8560226089090658467876) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 35736342749209) (lf 9297870665461944008728) (lf 35736342749209) (lf 35736342749209)) (node (lf 140750441906360) (lf 9076842994153359736840) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 140753998102576) (lf 6912794663) (lf 6912794663)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 711652308504789016) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1130511267736879112) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8781388851895389683734) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13577312605488510992464)) (node (node (lf 9961593105863866925062) (lf 1080976071694614604) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 138004279394352) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 1107999865461932064) (lf 16443285653) (lf 16443285653)) (lf 1711436585126035516)) (node (node (lf 7896026202252887867526) (lf 112162266251316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 1107960283042938888) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668560) (lf 882796790993518630) (lf 140752589668560) (lf 140752589668560)) (lf 3506479)) (node (node (lf 810742502000967812) (lf 7896017195049270280216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 9076861010750892507148) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 1153049061109858372) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244399))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1130512367651176462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 9076843001849941131286) (lf 130306155323589) (lf 130306155323589)) (lf 1153054011731804368)) (node (node (lf 945853788350218387) (lf 94568200896536) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 1130533261996294212) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 8707610890496253411364) (lf 122609976533143) (lf 122609976533143)) (lf 141304157569216)) (node (node (lf 1677893641) (lf 12885540928) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 8560036922513145774088) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1153052357631524902) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 3825524773) (lf 9298167903037351002136) (lf 3825524773) (lf 3825524773)) (node (lf 127008023044231) (lf 6789140487533087719438) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792233005) (lf 1153051260938453072) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 11677491246) (lf 1106053) (lf 1106053)) (node (lf 10920940896786177097736) (lf 1080959575597367342) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 7047028805) (lf 675621310113693716) (lf 7047028805) (lf 7047028805)) (lf 9298240007368015970476)) (node (node (lf 109960357789828) (lf 819754099167117364) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 138004682096672) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1071947978161569824) (lf 62127843434573) (lf 62127843434573)) (lf 974903)) (node (node (lf 17044108140551) (lf 117658348077086) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288719541) (lf 140754334695542) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 8781478931584518651940) (lf 778267) (lf 778267)) (lf 3244301)) (node (node (lf 1540236) (lf 123159664394326) (lf 1540236) (lf 1540236)) (node (lf 35737953509409) (lf 8560172030501967134728) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676901) (lf 1062963868517138480) (lf 15906676901) (lf 15906676901)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 1597518) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1080973869248528456) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 828744798566613014) (lf 128107132035209) (lf 128107132035209)) (lf 131407344877742)) (node (node (lf 11610988683) (lf 1135012667535679552) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 1130512369261789222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 1071964470836232224) (lf 131955422757064) (lf 131955422757064)) (lf 974905)) (node (node (lf 118207768879239) (lf 100067235512366) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 8559964864919107715080) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 9076734923155465437220) (lf 778327) (lf 778327)) (lf 3244321)) (node (node (lf 10625756967207516225560) (lf 774702704026288152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 1153051256106614792) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 8560226100085774745656) (lf 15638257831) (lf 15638257831)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 810737553325326360) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 1130533257969762312) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 9076545764274534137878) (lf 59928551661581) (lf 59928551661581)) (lf 13577312604388730732592)) (node (node (lf 783713206178758790) (lf 1135019264605519939) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 138005219033136) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154513055892) (lf 1108015258624950304) (lf 134154513055892) (lf 134154513055892)) (lf 1153060609606910140)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107765) (lf 6789140484234552836104) (lf 8389107765) (lf 8389107765)) (node (lf 17181712592) (lf 1098969576328527910) (lf 17181712592) (lf 17181712592)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 8855256894083166552088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 8559964868217642598414) (lf 15369609413) (lf 15369609413)) (node (lf 131957033582792) (lf 8707800060372300988486) (lf 131957033582792) (lf 131957033582792)) (lf 3375473))) (node (node (node (lf 11208302727) (lf 900827138461597726) (lf 11208302727) (lf 11208302727)) (node (lf 4362477615) (lf 81367081902100) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697860) (lf 747687700647411744) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443662547)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 1130534361642156102) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951382) (lf 1153012775078117412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 3825475609) (lf 138551351017536) (lf 3825475609) (lf 3825475609)) (node (lf 532543) (lf 828737101985349640) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1044936275599491120) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 3288653833) (lf 819741998834958366) (lf 3288653833) (lf 3288653833)) (node (lf 8486466154191170060422) (lf 8560027918612425900046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873069) (lf 1153052362060709992) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 9298059832039456702516) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 828743699054985236) (lf 5436416009) (lf 5436416009)) (lf 7584211051)) (node (node (lf 1006739467) (lf 1080962874132160564) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 137999715532836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 107756703318048) (lf 62128917192781) (lf 62128917192781)) (lf 135805189939383)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 6124958618387998687240) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 7674728330355460833316) (lf 2056415) (lf 2056415)) (lf 3260687)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238511067168) (lf 7674737322161552801800) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9003074085041038983332) (lf 1099005860212703280) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 1135019264605536332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044945627757707400) (lf 6125057705276382412822) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946225)) (node (node (lf 13758472325) (lf 963880277192015939) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796951) (lf 1130534359494672422) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990867) (lf 1044943972181000224) (lf 1990867) (lf 1990867)) (lf 860217)) (node (node (lf 118209782145171) (lf 11677581358) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 747672307484590088) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 9003056033251550101540) (lf 778271) (lf 778271)) (lf 3260711)) (node (node (lf 1351843) (lf 7527055291976643887128) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 6789140486433576091660) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1153056756886061112) (lf 16577781959) (lf 16577781959)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 900803493190197272) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 140754333794312) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 7305739397988488773654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419363561)) (node (node (lf 95668115988614) (lf 1008923975214694486) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 1130531062167699512) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 1108019656671526944) (lf 5839052823) (lf 5839052823)) (lf 210014640521278)) (node (node (lf 31338296188951) (lf 112162400469046) (lf 31338296188951) (lf 31338296188951)) (node (lf 1581245) (lf 8560027915313891016712) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 9076626837863919976486) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 100617059360903) (lf 918817892102406168) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 78068547059726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 9076843028238220197958) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 810742501865848876) (lf 13355835527) (lf 13355835527)) (node (lf 7583703085) (lf 137998776008726) (lf 7583703085) (lf 7583703085)) (node (lf 1062963875027648652) (lf 891802890870751264) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9224480056519836713138)) (node (node (lf 12147925139) (lf 117657945423896) (lf 12147925139) (lf 12147925139)) (node (lf 466999) (lf 1130537660848177232) (lf 466999) (lf 466999)) (node (lf 6510272585) (lf 936838887815643172) (lf 6510272585) (lf 6510272585)) (lf 3227907)) (node (node (lf 101715094462601) (lf 123158724870216) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 1044909887320358920) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1107986671322202160) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 7046750217) (lf 7895990184446622285868) (lf 7046750217) (lf 7046750217)) (node (lf 4899528773) (lf 9076536752677232869390) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091621) (lf 1153056760509939822) (lf 139104396091621) (lf 139104396091621)) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 900819986267308086) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 7674584206371291693076) (lf 128106595147973) (lf 128106595147973)) (lf 7449731119)) (node (node (lf 13624254603) (lf 1008906383028650038) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 1130533259848810532) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226540220488) (lf 129749620228128) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1112522164304265398)) (node (node (lf 84023517546408279848181766) (lf 109962706092076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565532897432) (lf 5534689829625983565832) (lf 105565532897432) (lf 105565532897432)) (node (lf 137453853360330) (lf 8707755005684329529380) (lf 137453853360330) (lf 137453853360330)) (lf 3277077)) (node (node (lf 122056462221454) (lf 711652309242986520) (lf 122056462221454) (lf 122056462221454)) (node (lf 106115624304824) (lf 8560226073697495678984) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 1108015258624950320) (lf 7986864231) (lf 7986864231)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 1130493675550572552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 7305649325995941199894) (lf 5302231115) (lf 5302231115)) (lf 62129722695761)) (node (node (lf 1171471) (lf 1135017065582231619) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 138001057775664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 140750776483872) (lf 16309182611) (lf 16309182611)) (lf 2056427)) (node (node (lf 118209782145159) (lf 138550143057966) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 891787497707929608) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 9076870031144286797860) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 828739301008605196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 1153030369411907652) (lf 7584161865) (lf 7584161865)) (lf 3244397))) (node (node (node (lf 1543626759) (lf 1080947480969371672) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 1130533258238197772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 7674737329858134196246) (lf 114912724082829) (lf 114912724082829)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 1135024762163740739) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1130538758749208632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 7231871364596804927524) (lf 135804116164807) (lf 135804116164807)) (lf 141304224686273)) (node (node (lf 18143619751945) (lf 131953610063926) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091061) (lf 747672308155727880) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 8707908129171172032550) (lf 1876131) (lf 1876131)) (lf 3375425)) (node (node (lf 1035923583015338118) (lf 1080947480969461784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768159698950) (lf 1107963581577822222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 94563235029036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 140754333909014) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 1071946878649925664) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576181)) (node (node (lf 10268876933) (lf 94568603549726) (lf 10268876933) (lf 10268876933)) (node (lf 4362543157) (lf 1130537662458789992) (lf 4362543157) (lf 4362543157)) (node (lf 712729) (lf 1098968476816900132) (lf 712729) (lf 712729)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 117661435084876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 7231952413996934955016) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 1044942872669356080) (lf 7852564517) (lf 7852564517)) (lf 3260743)) (node (node (lf 3825508361) (lf 819750794927980590) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874311) (lf 1153012773601722382) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091565) (lf 10201096216))))) (node (node (node (node (node (lf 90119) (lf 11544059948) (lf 90119) (lf 90119)) (node (lf 7046832137) (lf 7896107279136445759534) (lf 7046832137) (lf 7046832137)) (node (lf 5436416069) (lf 9076689875064563744782) (lf 5436416069) (lf 5436416069)) (lf 9298240007368016167116)) (node (node (lf 110511187370117) (lf 918829992434565166) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308953267) (lf 138001997414432) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 828753594659684384) (lf 1712209) (lf 1712209)) (lf 1135041812513980596)) (node (node (lf 12147925125) (lf 109961766567966) (lf 12147925125) (lf 12147925125)) (node (lf 532537) (lf 1108015258624950299) (lf 532537) (lf 532537)) (node (lf 778333) (lf 7674674287159932289060) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 12617678988) (lf 15033172046) (lf 12617678988) (lf 12617678988)) (node (lf 864796144030826654) (lf 1153022668803866632) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241445) (lf 1107994367903711280) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 918844280381472840) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 828743699055116308) (lf 128107132035269) (lf 128107132035269)) (lf 1080995317913796782)) (node (node (lf 1155085) (lf 963875879145463872) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 137999849750566) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 891820483057057824) (lf 132505178579145) (lf 132505178579145)) (lf 7986913337)) (node (node (lf 100615985504407) (lf 131952938975276) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 6051207670890045292552) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 8707800041680603316260) (lf 6510338127) (lf 6510338127)) (lf 3408159)) (node (node (lf 53328528793625) (lf 7084324427007554584600) (lf 53328528793625) (lf 53328528793625)) (node (lf 565315) (lf 1153049057083326472) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 7674728341350577111096) (lf 16040927463) (lf 16040927463)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 1130512367248523272) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9002749780780306956310) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432)) (node (node (lf 9961593105864873598982) (lf 1080976068271767619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015777091735) (lf 138004547862576) (lf 105015777091735) (lf 105015777091735)) (node (lf 16376283332) (lf 140751447654432) (lf 16376283332) (lf 16376283332)) (lf 14020088509751603462204)) (node (node (lf 7896026205551489900678) (lf 12080234548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 140746615422984) (lf 4362575917) (lf 4362575917)) (node (lf 15101313232) (lf 891803990382477350) (lf 15101313232) (lf 15101313232)) (lf 3375413)) (node (node (lf 1026919682631049378) (lf 7084369463003828371480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 6051198666989325418510) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957033582820) (lf 9076861041537218084932) (lf 131957033582820) (lf 131957033582820)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 810737553727979550) (lf 4765048839) (lf 4765048839)) (node (lf 3288719405) (lf 1130531059349127182) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 9076861016248450646038) (lf 114912724033677) (lf 114912724033677)) (lf 1990771)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 140754334285892) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 8781397866791225835556) (lf 135804116066455) (lf 135804116066455)) (lf 141304157438144)) (node (node (lf 3825410069) (lf 117660629778496) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 8707610875103090622472) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 882806686598234160) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 2617548809) (lf 9298239960631389061144) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575462789314) (lf 7231862345302922264590) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110016382146554406048989228) (lf 1153055658985029712) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8265105211006091182126) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 6051207677487115059220) (lf 4899512329) (lf 4899512329)) (lf 9298226494919463764140)) (node (node (lf 900803497552822404) (lf 864790095440904244) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 138005219033120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 1107976775717404704) (lf 53331750412361) (lf 53331750412361)) (lf 7986667575)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 6124949611188743929864) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287955020955674) (lf 9002839860469435924516) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293453)) (node (node (lf 12617678988) (lf 131955757547606) (lf 12617678988) (lf 12617678988)) (node (lf 11806208975238779568176) (lf 8707745983091911983112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 1071971067906097200) (lf 16443547845) (lf 16443547845)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 8265105225299742343240) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 891795194289324054) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1974385)) (node (node (lf 13758472331) (lf 918844280247222339) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 1130517866820010022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 1107993268392067104) (lf 131956429430988) (lf 131956429430988)) (lf 958569)) (node (node (lf 118209782161559) (lf 105564793733166) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 8707538817509052563464) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1153035864822644772) (lf 6376054815) (lf 6376054815)) (lf 3277089)) (node (node (lf 303139) (lf 7895981166252251250712) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 828739301008474124) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 8707800052675719594040) (lf 16577847527) (lf 16577847527)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 819744752580083736) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 1130534357481406472) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 891795194289455126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192107241)) (node (node (lf 86871016292486) (lf 117653516173379) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 17181925424) (lf 135802102669463) (lf 135802102669463)) (node (lf 16376168596) (lf 140753326932000) (lf 16376168596) (lf 16376168596)) (lf 1139548161054703804)) (node (node (lf 13745439023113) (lf 138550545711156) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 7231862342004387381256) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1107976775717486630) (lf 843877) (lf 843877)) (lf 3359031)) (node (node (lf 1368103) (lf 7527136356769936703512) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 9076473702282449567758) (lf 13758931077) (lf 13758931077)) (node (lf 131957033566408) (lf 9076734941847163109446) (lf 131957033566408) (lf 131957033566408)) (lf 3408241))) (node (node (node (lf 13355786375) (lf 86866653634590) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 137998641790996) (lf 7583703087) (lf 7583703087)) (node (lf 936861435992506508) (lf 90163174998048) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443662515)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 1130538759688732742) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 828752495148138532) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 3825410057) (lf 112163608428616) (lf 3825410057) (lf 3825410057)) (node (lf 4228309039) (lf 882780298319101960) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1062950674377408560) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 7046832167) (lf 7527172388865490616350) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575395639430) (lf 8707601871202370748430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639757) (lf 9076870070726705397868) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9298167918430513791028) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1107966880112705556) (lf 57729796874249) (lf 57729796874249)) (lf 7584211023)) (node (node (lf 2885804043) (lf 1135006070465912884) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740197) (lf 1130512369127571492) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 108856349163552) (lf 62128917192777) (lf 62128917192777)) (lf 135805928259798)) (node (node (lf 84022336846697872777953286) (lf 98967589650476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565532897460) (lf 639585917098639368) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 8560172045895129923620) (lf 1728715) (lf 1728715)) (lf 3293455)) (node (node (lf 86441664369572614550798350) (lf 138554572243056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11806208974138999439392) (lf 8560181037701221892104) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1892455) (lf 1108013059601662000) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 8265105227498765598796) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747592) (lf 738672805482364950) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 963880284506996808) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 1130537658029604902) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728659) (lf 1062958370958917664) (lf 1728659) (lf 1728659)) (lf 1693418338862825528)) (node (node (lf 100615985488007) (lf 117659421818926) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 74770012176392) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 9076843009546522525732) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 1368227) (lf 783709903281045528) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7674737355146901635140) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 1543577607) (lf 918817891968114712) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 1130493675819008012) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 8560117995003019984918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 1008923977362178134) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1130533261190987832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 140753998102560) (lf 7986667543) (lf 7986667543)) (lf 210014103650366)) (node (node (lf 2214797335) (lf 12214452278) (lf 2214797335) (lf 2214797335)) (node (lf 16980123837) (lf 8707601867903835865096) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1153022670817132582) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 127005875364007) (lf 8265060162915189489688) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 891790796242812942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943819) (lf 1153049061244076102) (lf 16040943819) (lf 16040943819)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 819749701120606252) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 1130504671606538262) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806791) (lf 936838887815544864) (lf 61028331806791) (lf 61028331806791)) (lf 2007157)) (node (node (lf 10268876933) (lf 123155503644696) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 1130538760359821392) (lf 3825655833) (lf 3825655833)) (node (lf 794711) (lf 1044925280483147812) (lf 794711) (lf 794711)) (lf 3260675)) (node (node (lf 101715094446217) (lf 131954818023496) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 1062924286098276360) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 140749836845104) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 3825606693) (lf 7379508371979579588652) (lf 3825606693) (lf 3825606693)) (node (lf 57729259987013) (lf 1153011674090078222) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823949) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 7896107283534492270646) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 8560027921910960783380) (lf 110514274869385) (lf 110514274869385)) (lf 110620845065368920025317422)) (node (node (lf 11476787339) (lf 1080963977066709046) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1130534359360454692) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078771788) (lf 130849266073632) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 135805122822326)) (node (node (lf 87421443301523) (lf 112161729380396) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532881048) (lf 666607513789169672) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321741) (lf 8781541981979301953572) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 122058542669974) (lf 7895918115857467949080) (lf 122058542669974) (lf 122058542669974)) (node (lf 1153027620231151800) (lf 8707800026287440527368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1108016358136594480) (lf 7449927751) (lf 7449927751)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 16912769148) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1130494775062216712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 7674584207470803320854) (lf 15772262603) (lf 15772262603)) (lf 62129722695729)) (node (node (lf 43432789794827) (lf 1135017070347386952) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104703966975552176150) (lf 138001863180336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443400389) (lf 1044949469739221024) (lf 16443400389) (lf 16443400389)) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 100067638165556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 936823494652723208) (lf 2056363) (lf 2056363)) (node (lf 6510223393) (lf 9076897052742051069988) (lf 6510223393) (lf 6510223393)) (lf 3391789)) (node (node (lf 3557138469) (lf 7084360455804573614104) (lf 3557138469) (lf 3557138469)) (node (lf 11953940559313576148996) (lf 891789696731316236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 925801) (lf 8560226106682844512324) (lf 925801) (lf 925801)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 1134990677303123992) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1130494775464869902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 8560181045397803286550) (lf 130305886871749) (lf 130305886871749)) (lf 141303419347153)) (node (node (lf 14161191059) (lf 1135030262339436640) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 140754334187576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 7305658340891777351716) (lf 118211661586583) (lf 118211661586583)) (lf 141304224555201)) (node (node (lf 31338296188949) (lf 138550679928886) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548461) (lf 6789149491433807593480) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 9076843010646034153510) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 1035927981061849222) (lf 1134990677303214104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 140747018076174) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 8781695128555888640080) (lf 68727060930637) (lf 68727060930637)) (lf 3375485))) (node (node (node (lf 1122313) (lf 1080971124496269356) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 137999715434528) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 1098968476816801824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662517)) (node (node (lf 12147957909) (lf 95668115193886) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 1130538761970434152) (lf 3825639449) (lf 3825639449)) (node (lf 794697) (lf 1107975676205858852) (lf 794697) (lf 794697)) (lf 3547567)) (node (node (lf 101165338640520) (lf 123158993305676) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575583) (lf 7674674271766769500168) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 140750642249776) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 7046897701) (lf 7896026214343152943150) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453641) (lf 828740400520232974) (lf 44535120453641) (lf 44535120453641)) (lf 132507057627309) (lf 13087473688))))) (node (node (node (node (node (lf 155659) (lf 11543273516) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 8855337970971087274030) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874309) (lf 9076861011850404134926) (lf 57729796874309) (lf 57729796874309)) (lf 9298240007368016167084)) (node (node (lf 83572078723204) (lf 1008901984982138926) (lf 83572078723204) (lf 83572078723204)) (node (lf 8929043885775664726162) (lf 138004279394336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 936839987327189024) (lf 44535523156041) (lf 44535523156041)) (lf 2023543)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 1130538762238869612) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 8560118002699601379364) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 1212556) (lf 16107044942) (lf 1212556) (lf 1212556)) (node (lf 1581121) (lf 7305793433487435923464) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 140750776483888) (lf 16443613413) (lf 16443613413)) (lf 3490125))) (node (node (node (lf 1089541) (lf 1335374) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 963880277192065096) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 9076861015148939018260) (lf 114912455598217) (lf 114912455598217)) (lf 131957436268718)) (node (node (lf 1206988890263601156) (lf 1080969471201927232) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702322458773) (lf 1130504672680280102) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 936856480001851424) (lf 132506252353741) (lf 132506252353741)) (lf 974953)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 6789077433839769534472) (lf 417835) (lf 417835)) (node (lf 794719) (lf 8781587017975575740452) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 53330676293663) (lf 7379472332187444281368) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 9003074032256896827400) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8560172056890246201400) (lf 16577798375) (lf 16577798375)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 783715955561054232) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1130517864806744072) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 9076536757075279380502) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488510795824)) (node (node (lf 96217938911371) (lf 1080976073842098252) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 138004682096688) (lf 135802505339063) (lf 135802505339063)) (node (lf 14094467220) (lf 1108013059601661984) (lf 14094467220) (lf 14094467220)) (lf 141304224719085)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 6125057697579801018376) (lf 8389140541) (lf 8389140541)) (node (lf 17181712606) (lf 936839987327270950) (lf 17181712606) (lf 17181712606)) (lf 3391797)) (node (node (lf 1026915284114751620) (lf 819738700300075032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 6051207674188580175886) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 1153051260133146692) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309935))) (node (node (node (lf 9597689991) (lf 819744752982736926) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 1130534357884059662) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 1153052356557783062) (lf 130306155323533) (lf 130306155323533)) (lf 7986913395)) (node (node (lf 1243006692703223812) (lf 98966247473176) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772813337) (lf 1130517868967493702) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 9002758795676143108132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303352131776)) (node (node (lf 31338296188937) (lf 123158187999296) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592303) (lf 9002758780282980319240) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 891813885987192880) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 7046750245) (lf 783713201815928862) (lf 7046750245) (lf 7046750245)) (node (lf 963880284776317062) (lf 7305649321597894688782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091627) (lf 8781713156148537688168) (lf 139104396091627) (lf 139104396091627)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 7084369478396991160372) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 6789077440436839301140) (lf 57729259970569) (lf 57729259970569)) (lf 9298240007367613317292)) (node (node (lf 109961364447366) (lf 900818886352986164) (lf 109961364447366) (lf 109961364447366)) (node (lf 93091568025198314593337364) (lf 17181925408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434569) (lf 140748628738080) (lf 62127843434569) (lf 62127843434569)) (lf 7986667575)) (node (node (lf 47830836387863) (lf 131951999451166) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 8559919828922833928200) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 9076626836764408348708) (lf 1827027) (lf 1827027)) (lf 3162383)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568160) (lf 9076680864566774104072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 1062977062656868400) (lf 16443547813) (lf 16443547813)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 9298122893429356281928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 1107967979624333334) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856946281)) (node (node (lf 112711552835723) (lf 109964249645128) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 1130531060959739942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 140750642249760) (lf 131956429430984) (lf 131956429430984)) (lf 7852597305)) (node (node (lf 100615985488019) (lf 109962840309806) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 1153003977105915912) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 8707908128071660404772) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 319523) (lf 8855211858086892765208) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 936825693675978764) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 8707908139066776682552) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 864780748853870616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943850287122169870) (lf 1130537656016338952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 1107967979624464406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419363565)) (node (node (lf 95667109314694) (lf 117660831105102) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 1130512370469748792) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1108016358136594464) (lf 1761367) (lf 1761367)) (lf 210014640652382)) (node (node (lf 1677910037) (lf 105565330604086) (lf 1677910037) (lf 1677910037)) (node (lf 12953559221) (lf 7305649318299359805448) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 140748628820006) (lf 843811) (lf 843811)) (lf 3408183)) (node (node (lf 3691372583) (lf 7896071238244798824472) (lf 3691372583) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 738668406630514702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8707908146763358076998) (lf 7449976939) (lf 7449976939)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 1080950779504255006) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446959) (lf 140754333892628) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027697804) (lf 828752495148040224) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577880243)) (node (node (lf 12147925139) (lf 112160387203096) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 140754334302278) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 882795691481890852) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195139)) (node (node (lf 84122774184073) (lf 13422411848) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 891787497708060680) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1071957873766367280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 3825524745) (lf 900806792127774750) (lf 3825524745) (lf 3825524745)) (node (lf 1646665) (lf 8781388847497343172622) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 9076897092324469669996) (lf 139104127639725) (lf 139104127639725)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 7379562420672666271798) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 738671705970737172) (lf 7047028745) (lf 7047028745)) (lf 7584210991)) (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 1130517866685792292) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487368) (lf 114354578391072) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 135805928259766)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864792845495992472) (lf 7305550239107557474312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 7674737337554715590692) (lf 2056403) (lf 2056403)) (lf 3326223)) (node (node (lf 86441664369572064459407374) (lf 6346391613663047041048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 8707754990291166740488) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 140753058463792) (lf 7047274567) (lf 7047274567)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1008923970718318670) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 6789140491931134230550) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856913457)) (node (node (lf 13758734477) (lf 1080973869248479299) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 1130538757541249062) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1071965570347876384) (lf 16309215443) (lf 16309215443)) (lf 2072827)) (node (node (lf 118208171532423) (lf 123156980039726) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 828737101985218568) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1153049058962374692) (lf 15101321375) (lf 15101321375)) (lf 3326247)) (node (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 11953940561512800755778) (lf 7674584201973245181964) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15503777959) (lf 8560181070686570725444) (lf 15503777959) (lf 15503777959)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 83568118751256) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1130494775330652172) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 9076626829067826954262) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363537)) (node (node (lf 3422740499) (lf 1080981565829988419) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 1130534360702631992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 747687701318516772) (lf 65426780905495) (lf 65426780905495)) (lf 1720439936224313406)) (node (node (lf 1677910025) (lf 117659958689846) (lf 1677910025) (lf 1677910025)) (node (lf 12685058221) (lf 8781388844198808289288) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 8560172046994641551398) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 819750800901554310) (lf 963853888912998424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 936826793187606542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 9076861042636729712710) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 864785697394393132) (lf 13355901063) (lf 13355901063)) (node (lf 7583834161) (lf 1130512368188047382) (lf 7583834161) (lf 7583834161)) (node (lf 44535523106831) (lf 1044925280483049504) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517)) (node (node (lf 12147957909) (lf 131951596797976) (lf 12147957909) (lf 12147957909)) (node (lf 4362543157) (lf 1130533264412213352) (lf 4362543157) (lf 4362543157)) (node (lf 712777) (lf 1062939679261065252) (lf 712777) (lf 712777)) (lf 3449251)) (node (node (lf 84122707067016) (lf 138551887888456) (lf 84122707067016) (lf 84122707067016)) (node (lf 516127) (lf 1098953083654111240) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 891820483057057840) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 3288637449) (lf 9297969755648862617644) (lf 3288637449) (lf 3288637449)) (node (lf 40136939708425) (lf 747675606690611214) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 13690830883) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 8781388850795878055956) (lf 128107132035271) (lf 128107132035271)) (lf 132507192090799)) (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 1130537657895387172) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078771784) (lf 135247849455648) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1112522164304265398)) (node (node (lf 100615582834835) (lf 11543363628) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 666607514862911496) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 9002902910864219226148) (lf 8389402717) (lf 8389402717)) (lf 3211543)) (node (node (lf 122058542669966) (lf 8264852997332330070040) (lf 122058542669966) (lf 122058542669966)) (node (lf 140750441922748) (lf 8707908112678497615880) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 140753461166128) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 137997836484616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 8560027923010472411158) (lf 13758980235) (lf 13758980235)) (lf 62129722499121)) (node (node (lf 43433863667727) (lf 112163272900684) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 138001997414448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14161584277) (lf 1062963868517138464) (lf 14161584277) (lf 14161584277)) (lf 1711436585663037500)) (node (node (lf 7895918115861830975622) (lf 105565196386356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065187498) (lf 1044909887320227848) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600452128) (lf 1153056755543883812) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457325)) (node (node (lf 88255274414894044026257412) (lf 7379508360984463310872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 8707691942095406694412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 8707800059272789360708) (lf 132506789404873) (lf 132506789404873)) (lf 3162479))) (node (node (node (lf 4764852231) (lf 774708756708950046) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 137998239137806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 8560226081394077073430) (lf 112713566560397) (lf 112713566560397)) (lf 141303419314385)) (node (node (lf 12013723795) (lf 1135039058432458864) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1130512371275055172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 7674593222366639472676) (lf 135804116164759) (lf 135804116164759)) (lf 141303419248833)) (node (node (lf 2214797333) (lf 109964048269376) (lf 2214797333) (lf 2214797333)) (node (lf 16980091053) (lf 7231871349203642138632) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1153049059096592422) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 8855401009271242670104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 6125057700878335901710) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 8781713142954398154832) (lf 68727060930605) (lf 68727060930605)) (lf 3391869))) (node (node (node (lf 4899151881) (lf 1135001675037114412) (lf 4899151881) (lf 4899151881)) (node (lf 12148170899) (lf 137999849668640) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 1107975676205760544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980549861)) (node (node (lf 12147925125) (lf 98966650126366) (lf 12147925125) (lf 12147925125)) (node (lf 466997) (lf 140754334580840) (lf 466997) (lf 466997)) (node (lf 794649) (lf 140748494602276) (lf 794649) (lf 794649)) (lf 3383707)) (node (node (lf 101165338624136) (lf 131955086458956) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292335) (lf 8560117987306438590472) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 936857579513495600) (lf 15906709733) (lf 15906709733)) (lf 3342663)) (node (node (lf 7046733833) (lf 7379562416274619760686) (lf 7046733833) (lf 7046733833)) (node (lf 7047028807) (lf 936826793187737614) (lf 7047028807) (lf 7047028807)) (lf 139104127590573) (lf 10603487262))))))
set_option maxRecDepth 524288 in
private def p25818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ee25d80f109913bfe26181889dfb154c3124efb8d2e1a5416984e89df30b342744ef78a6e15126cac097019935ce6b98d949deb06dc10a80249de709144964ef186f60e6a777c0190add3bb62d183d7874e0f5a775c3a700ca0f62774c27d067d3b9e0da85b10add3b962d8806b03b53b8e769878c9dc31dd43ec87009dbf005c00e80cc9dbb084c12c4edb88ee25ba76cc5a50b893b5e1b3838c9dab0d1c35f43bb874a0eea1e9c3a707a53b4e3ec87749d9f3b3c7698c8903c231da769c1f903da31aa767cc6d1932079c6414e1b82b605440b38c0e85330d2c35f42358c9e161c36386070dc61b841a88ecf0a8a08d428980d31caa386c716868505320cfa768c3a50ae6101c1dd4ecf8dc60d440698e551c3638b41098685054608e2766c6830d913b2e21d851d089d18a61c086289d930f042364ec783020dbc08681929d8b06041b980bf03293b0e33f86790add1b2e1a685e30d85142629f839108ab1ec43d9876288a31144284845487471adc36486cb0cd2161c2b743a1836600fc2c782a3039102461d1832b0741023e048800b011d1bc600486f10ddd3b062ea84429d7f026c22d80b89d7b137c28d43ed80ee0fb275dc53f0daa3ae670587aa87db0ebc27285b307d93ad62728eb49b2b35ac3558d949ae71acc3538d729d6f06d416481dc897b12f428d4eb585a63a62759c5810b893ac62d98eaf8cd23ab6166869a9d570a1419f4ea9875e107c2d483ea9d4f1dac1de4ea581b2050a751c3ad036601340124ea18962146a74fc41b1d293a7610982388f7f1f643df4e9b8b2201341e747718f521dc274cc6690d353a5e20f8e958b523a3a749c0db067d1e6e3e2879a9d23027c06643e7875e0f9a747c3af07d13a262d785b704b539f61d78e888e4739f43914e8d8c22097a393c6f90e4d389e00e813c8f17389c3c54e8b8ba2188a744c5b707d13a1e2da81dc9d0b037c09e4e8381b204f2740c4a30a8939fe1ae83929cfb1fb43d54e7b820203c401240fb81da03ec0124e798aca1a1273bc21304bd39d62d98e73875e0fb2738c7950a7d39be1d785b707d939b60da85b703bd39ae1a9839e9cd3128c236470b8fa61c2a733c355073d1e263f687888e371f1438d4e298d6e1b2a4ffc7db0ed51fae2db81dc8f771eec3e9876c8df31be43c5473d8fc21cf23cac7df0f591bde37b87948f330d4c0c546ff86a2390a323c76b0fb61e6230cc4a70946121430c897513fe1b74733892f06ea185c4b789770a5e1b543f586ff0f96191c2ef8e289ccf24bc1348e2893ff27fc4af826f125d27fe4ff896e9ccb0d840c549ff9cca0dac1ba89fe9ccb185429786d50fd61bfc3e585bd0c9122e633b834b0d81186625384a312ea186445c8e63869e173272ec353073522e625184a70c321b741a98e5d0b9637fc723818b08ce246c45c85df0b7a363a45cc8b91426070c730c5bd037a33d272fce4d0c8d39764ba8dff04e6246a335c6b90cd6146a72dc5ad0c453966109825a9caf154c34b45cd820606222e5c5cb0aa6173272ac55f0aca188a729c5530aaa188a728c52f13e9393e2d686969c9b1fac3f687ca8f9f1be43e74e4b9c161f72716c351073538ae1888e088c33186425384a30a821b8c725895f12ea38b435b8e331bfe0d840c581891c8e391422d80ad0a3603740128e3712de246c482852f0c2a0d141b581a30daa23b43f580f70dfe38ac4a04e4b894e128c4af89751c5a37fc4b7891b068a3812724c2df0672098a716cdff1c59391e059818a9c8b06dc0dc833e9c8339041c74e43842608fa720ce010da9381630a8e049c5b38b44ba4e3f887e146a71ec6b706be180c3664e3b86ca1bea71cce11071927e61a3834513f138de064819e81c303840ce4e358eba1d1e3f087469c670ec41d9851a9c6309f4717c21306ae0cfa716c2751235389617d8677071a1afc708c7df0eb926fe18382fb137d269e1ac80f703111ca64b780bf12091bee13d82ba8c5304940ce4619894e128c242861912de25d41b1832b0c2a14bc36a87eb0fea1bfc37d875b0e5218a41bd838306fe257c48289510302064c177810d063e0e3c13a89a68c5325bc4ba8363125e18a44af837d120a02fc708462984de185429786d50fd61bfc3ad87cb063e1acc32446279c020c7a069c6270aba18a2068c0d1002a034a30cc4a7094615042428e250c3138ae17d875b07191d963fb838d0dfb1bf43b247b78c2e1a2c36846cf8c2a14bc34586ce8ddb1bb43db85509c4f1f443f949a78686269a30cc36312ea257c4b78e27120a0e041c18951125e0bbc345861904de14bc36b87eb0dfe1d6c1c683451c5337fc48d4e278656068c1c988ec9c4b0d8c19b837d06f20dec4ba896f120a254449785310c2a060405f86d50fe61fd437c86fb0f161ca424081970872044c28d84b112e1388e36a8e21849e1fcc3a0c7d10e81387e30b8e1d8a661b524fac6150da9269e6ff8189134e03dc4fa4e1b86f61b8a70cc0d90049385e25884c88fbf1f843ef4e158eb6384e3f687229c2314c40c0861506ee1b540ca8e0f8fea38363d987289c171fb43f54e09869e0e6a703c357047538161b5852f0daa380e1c88e018fd61fb43ad4dff816e37f61ae818a9bf71244292853e872b0d841c9c0f903110c7e1ca831f072537e60c0852906d2064a6fbc43d08d537d617683650725) (q (ReplayFast.packedGroup 6 0x1fb43a9832881af12d4071400381ae000c0368b5100f23db205ec5a91d6d000e06b8d17000601ac66f806717d233cc12285a300d230f463a800782aa001a001cd2301ae000c66f8f6716a1000e5a88003003201d4038871d00ea30f40388be9000616ac68b80510032134c0ab8a970efa02f40008c1b0eea0c6418d81d9052e0a7c1bd8243067e094c693847b1f02045a3bac2b105961dd4695477d874e2a5c04087050eb21dfc16e81171a56349c1658319063607641a7837b04a60cfc14b828118361a6c26780bc8e3b16ac68b8f5b187a2d445f481490b5631d438e82b103b2090c7bf80068e3b30f45f48c7503221dd469582cb03b22404377c383033102f601580d5017a0202001c00300d6153e66f877d1a09000e6828b51000607bc66f40039a2e2d4403a8c3d09a601c45f48d0502da0144377800318ea064479d859d0a9d1bbe68b8b5100e22fa4682816d00a2020438287590efe045c2a7cd270b563d2c7ad41158562045208bc59d08f60f5a05ec7010fb21c7438287590efe1c0c3ed86ef074e0f6408b83d50a9e02f400449cf86fa06624e1c03d01111dae334869681af1dac5a88d2301ae26b61d785a908460fa23a5c1b50fd513be01e808684170e2c13989cf1c5a26b206bc76b16a2035c0a48087007a306c0af8c74818303043bc40d79a461dac5a884ef1a2e2edc2148d1301ae05cc043800f007a082c47987198962131a105c4cf09a23d140a140d78ed62d4468b83a7187a018c26980d70b460f643bb87db0e321d2c0438027007a082c60d474b89a60e9c03183d90eee1f6c38c81751836035401b80e681af345c61e84d300c6348c3b58b51074e337c06b81b50b5607740ba82b10596306c69580d51e710a462c086531db1082e06a80e681af345c61e84d300c6348c3b582e1074e337c0da85ab03ba0ac41658d2b09da0b743bd820b0d461f1439c8d290e421f4408c874b01ae03541488c1b054a270a7c7c53906fa067a388c5a71d31001e02f83a709a606441ec8f3b0ef2001c060c7d30e2203025dbc08b0f8f00f401d818689df13bc682816b18e915c6784814307023c32277cd0509de15c43e384291a2615dc5db8d249f03030c696cf330ef12ede3558d2d1a5619647c547c79a0a2edc2e444ef9a0a13bc61e8f810f8d3e362c08f8b8b4e17127c0c1b50b563e040ee4f6386a60612277cd0509de1f1a5dbc5a71ec513be68b806309de34141d381b50b563df40ee81db1a260ac42698f79183600f4043837f0b5631d4679838b1a262edc17f86b11a5234b42c085c50cb23494239844b12c238ac4a14f838b8a15bc10d861f04bd13be68284ef0f8f337c3bec1e919e513be68281b50b5607747c18d170b5606d40ed824303ba0ac468284d300c60e9c3588d291a5a16042e2862d0cb2194c6928d270b3a173c1ec877d0ef61ea43e287c70e42187408d847b031e13ba7c4c03b01153e1e19782589f0b134c1ec4f83987a3e061698f629eff16747a64f7d8b563dee2148f729ef300dc06a83bd02321da47bbc7d90e393dc616681429ed30a7c18e4f65853e0a5c19f4f5f8b9e17927adc5c50b96160c21747358e6a1df275bc5831ebd136e26d851a8ed7348c3b58f6d0ae206d42d581dd0b8a17241588f691a563d946828eb7187a3dc468985771eb634927b8c41b0eea345a7b4c5ab1ee13d5e02c8f489e871b1c371476b8ed6348a3bac1570b3e1dd2753c1b503b91dae7b68f690ed63dd468985a91ec6341475b8ea718791dae7ba8d13005a3ddc66f80571eae1dac3ed87031e8602027bbc5a91ee306d47b881dc9eeb16a420d8f738b061722753c15700aa0e9401680810e061f6c7534f7185963d946824f6f8efa18743d487c69ed3345c7b28d051ed23db666f8f6783d633ca3bac059074e134c1ec87750ef61f643e287010e423d9a7b5c09900493da602c83a7036a16ac75b81dd187a0ac41658d2b05ba135c3ba877b0fb21f14380872102ae3d9e040800302313d961008cf29ec71aac6954f618ba218227afc41b0b853d7616581dc9d4b05c47524f5b8cb234b27acc24719e53d5e1d2802d07793d5610d833e9ea700b42bc4f518cd21a527a7c5ab1d6d3d366938f4b8ca634b27a4c3a70b3e13441ec47358f521cd27a3c51108d518ae2b2862a9e8b0b346954f4382d231d22bcc3a50af20ef2277cd9517d113b6276850f09dd3d0603c8e7c9e7f12c42754f3d8cd216342b74f3985ba3ce408c4f3b874e0f6408b8f399e5e1dea16ec59f09ae0f6216dc2db06660b7279bc05b0322045a79ac5810b913cce3e987109e63002c09f43e5875e0f92797c7c50e413cb603983e89e5714d42a247eb80f21faa794c1270a7213aa793c0f909913c9621285830b8527de1a38343068a27da0a2c16d02c6304a0a0c145002e0502791c2f70c1d3c860d9804503850b9617e82e505ee2712307c309060a26f2305c60f0aaa182a78fc4a308e53c763f2873f8fa21cfa78dc6e30a953c662c881ca9e2f12fc28d4f158ba21892789c6690d093c46334858d0d093c3e1958f0d8a6e067a785cef71b29077e1c0838303bd3c2606c813e9e0f19a47274d8d812e02e234ec6b70dc91a6634c855f0d39362e6c58d8d0c5e3622070c0e10a353c1607881889e070dec73b476786ba08ea3abc7f706521d9c3ab4f0185761fc43a8c7d70ea1) (ReplayFast.packedGroup 6 0x3f062d3857f0b893efe3c884a09f37000c6398c3b03223e6a622cc431f6231127dec37b07393eee2d78e729ea316cc7a84fb989fe13d44794fb798661a9c3568ce91d62339a7dace751d952fc67d88bf09f6711e473985af19c934c623c8e730b5e34c2079c0f301c53b460198ed09f6319a46894faf8b7a127a7d6c4d519f93eae19582de9f4701043e3c583079d127631f849c8b3316642d18d188f27169c2e447178f8e023a24ec0c5093a1c5c3c94f9b9f2a05544ec8f9d13353b6e0cc83810706075a3ebc35303111f1e7c98edb17ce1f1c5e384d30fae25c27cbc5830b0230e46228f91806e15e279cc4d1188d3b6e7c987d70f8e000c76d8f971f4631ca76dcedb18751f6e7cd8c728faf000c3eb87da941324240cc87d9865606223ebc0030fb23e4403687d71e7127ee504811313f53dfe035808a9ef3169c7a84efb928a0bec4b147d99f261f1c0018efb0fb23de40c88fab1efe34727d5c90903323ea619583928fdb1fb46838cd903da33b27d3c4c70a2a11b27cbc1911f2e3e744824fa58a2215127d1c47709a6289a7d0c4d309aa34827a7c7910ed91f6e3ed806d0fae3d3a7cfc3cf0b1a1322702c2751c093e7629b819a9f37134c6144f998d66340a7cbc9731db63e5629e8c729a3b11e423b8d1c9f2701b41f34ecb9d96343c3538d069f230fe45f34f8580da1f5a7bfc5a51ef53de61fc8c3a9edb10fc0514e4986fe39227b4cc3f032231da7b3cc33032231aa7afcc37032231ba7aec44907753d6e1dd854d07ad3d6666e8d0303d233c27abcd1919ba07b467847c78f8e3bb27a7c411080a34527a2c62d1e893d3679d8e9a9e97165c1eb4f458f22127a79ec5970c820f5c79dcee3093d3ce62088bea9e5b190431c8d309da311247684f238b120f3a765c6ab1d953c66320863f1a5d0b5e1bf82d69df70fe46394eed80d2022a766c6530b953b2e3598d348ae303642b84e3b86b2062a71bc47708ea2fba695c4d119f91fb63f68cf503d233823f6c1f10406335a3f0c5b103b51f6e20283f91a211c6e158814080131c6c00447d988220fe468c43eb8b6e0faa3ebc5a907d51f4e0a78f788fa316d477d47c580c63cea39ac59d0e6908d62e882348f670eb4695471d8c661c723d8c3ad1e790b761d382dc8f530e1c79147a78d6e3b323d2c4891d9506560c08194837f06b40df43b7874a0eda1dcc3a507710efe1d283be8f470b8c71d41978302065a0c9c181032507460d781d087b30e9c1ec47a1870638da1eac3a707a90ef620583bc8e771ecc39d47878f661ec23acc7b30f0d1c5e3ac87168e0b1d6438247158f521c52386c7a90e191e163e887848e731f4439c47498fae1d2237ac7e10de90ca63f083288f071f843c147558fda1d523a6c7ed0e991cb63e2872c8f231f4c3c8472b8fa61caa384c7db0e111bae3ec86ea8a1b1e9c286479f8f4614323aac79f0a191cee3d2850c8deb1e8428643298eaa0ca2108c73b0421002637a80088de71bcc00446eb8dd60022772c5a300ca11dc1eb4ec58b5e0f9208bc05f022d3b062008f569d770ebc7964eb783663c6274dc0651dd93a661d88ec09d0f14c47624e2d86f638b2339c6b90ce5076e0da81da83b306d40ec44438762110a6fcc1a71bf1072e0d981ca839306cc0e441c5836607120e3c1b3038d075e0da81d68bb31aec2ec46c98d6e1b221f5c3af07d50a1e0dc8286838706cc0e146cd8d6e1b321e7c3ad079d0b4e03a82d28eeb16cc3ba4e7d80ea3d3a736c0791cd938c61d68e9a9a5711941e74d2986720cd416b4d2786320d3c18d4d258962139a272c11d004909062728eb0847b08f419782408e431c843e287129a4701b47394d058b663a3a1dec037077933ce2d78e8e99bf01b473e49c38ba21812129c37f1c61077603581b51dca16c4129825503b90e661cc8f688007270c00186b30d4e341469587b919e6337a3dcc06b0f711cde3ac873683bb077468bc2c1067d33ce67980029a2716b434a4cf383da33ca63ac5271d7530f6043800d019d0b4e0da82d31d0d077e0da81df03311ee60da87b8877b0e942b983bc98370e9c7c24be98b6a0b2c74c4bb780f239ba5a8c3a507792a5e1668698938733cc001820516a11f260da87c88fd706d416587ea8f930b243f547c38136146a3e0c0731ce51ee62da8f5c87d319a42da869487b7174c28d429f81aa053c08c40039a460a7c2d483af00060fbc1ed83e916a11df60ba89c287b73d9c1ed44db89c2136a3bac3af00ee13941f543db9a460a7c2d483af00060fbc1ed8cde8aa3173c30e85510f821f6c3dc47338b52153e1d783e980da0fa21edc07907d10a7e14f80511a2e0e9c691873316a201a40358067187a337c5f481af0b460f6c2d285a71a4e34ac126847b09ae0adc2a743db99e61ccc5a88d230006345c1f785c90afe34942e5829f00ce2fa40358cdf00d230f40288f4d048a168c0d783a708f61cd43e187c90fa61d643bc87310e2e0f6c0e8811301891cd623d85cf0c661872399cd170802000a2a7c1d10e6a0f6a14fcd1700060fbc691854f08020fcc14f8b511a26337c0208f7b035e01942d1808d0b4a169c0a4817302ea349c6958c3d1836134406a82b702321c843e287331eb20742387c7d90e1d1d4e3e987c28e3b08a42bb844b1ebd153e68b854f053f000c691840107e62d447be8d12852f))) (q (q (ReplayFast.packedGroup 6 0x54e6378c770d521abc63f83e918f9046e00181df00ba01ac38b83ef02a616ac21481db1d4e090c15887110d0e0b4c2d086111a76017c23b853d023633b46808d091ebe111c24e411b80be1ac40b58c450322134c2bc872102351686121800308ee14f437785a10afe1de47a285c48e231c5c1f7805d03be054c21485ab0006017c3888d3b0a7a1c4c6878ced1a0234247a484470c7e3efc3bc47138d621aac69e8d3f0b02194c2e247118e2e01740ef815300d616ac75381db06fe000c02f847704be0cbc1cd83ef0a7a1c446878ced1a163d2431c8f3a8e231aac67e838b12c51bbe23b853d0b421de479987910af2127c62186311881168602f811707aa134c621415383be01740358717000611dc1f78ecb0a7a16d416981db048616846838cf50716054a2d0c5970d66001c61b45719e7a15c20d5c05f19fa30d42bc8d2d05b9054e61f8f6902a615e40d5872d0e251666693818883bf01742cc854d1a3216840ef86ef1a05077e2d58c7300d639f43dc81de8b4301742cc87170a9a346421483ef02921684377c6b10d56347c7bc8d208b43340c73e81750e55166602e85b90a9a343435387b91a41077e61d81df032205547d0899c8af3016c79b42c5858a31da2b8c6b30d4e33b43dc8cfc8a9b01740358e6e858b3f2435387b918fd07461be839e80bb000c38b83ef00ba2f7c5f081d117ce0b145e7853d1e9a38dc2a68beb08522f9469d8bed088e267a2a6c6a70d5a2fc2162c6410c7e18e45f58bed1a762fba0e8cbe1084607b45f5405d80ba017c00184770e2e0fbc0e88cd718d60b14670842919b614f42b8849f0f1e1e344ff8ed307ae045c2a68ce51a760edc2238ce28ae3000c31f863919c634ec67242c598d6017c23b83ef0b2e19041eb87790f2214f424f41d18006017402f84770b321c5c1f785a31dca1de43bf8f330e6e0b1421485a1048a03142b886ef00be3b943bf87370b4609140e882b108ee1de47998571018a030c00087910eee27fc2bc870f093e14f43888c288e1f18fc31c870f0e3634ec0c88c788e230adc388471b9a763102387cc7b0322310a377cc71032230e22d0cee50efe1cdc3bc87911e6611dc6368cef0a7a3f1424f84470c5a33dc2d087c5186916862d1805f0ae2090c1268cf90b4a3c52162c71707de01740018ee50efe1cdc3bc8f330b46017c23b8599058a0914062857103da3da22b8c71b01890b1667a8c6d0e2e0fbc02e80031dca1de43c8847707a214f42168fc5093e1114316863b0c6a33dc67c8cff0b12174430286c70d5a33ea02ec71707de000c02e8cd718d6337429e842300da3ecc6708641093e1e343878d310d4e1ab47db8ce919ce016c0c88fb1018a0924672405d8b321c5c001805d08463e546398cf1048a0b1461d8f9b02aa064468e86ef1a76152c7ce8d1b0ca618fc4d042c58e2e166402e84231eb233c41228c7300063e5421480690e6213ec0af8c19007a0b142b88f0901b2234c46a8a0d07061682398cd1100063e541f787311a3a34ec68d84470c7e267e2bb84a10f1e27fc1db473180063e547e180031f2a27642a2850f098d1bbe4cf86ef136d16867b58258846b394c76c405d80ba000c38b83ef046a3f1c216806d18423b3c29e85a119ea30fc7b4824502aa0314389870f0e5a1e340d58277093d16860f686a71cea33f211ac7ed1eae017400185990e2e0fbc6108ecf0a7a282467a8245046a050418d837d033e14dc51b84fb13b108d600182b1059a34d42d086a303a234cc69b87310f22127c78c82351e5928260f686a70d5a33f47588cfa8e37063c38d81d08b331c5c00185991412108c66e84771306134c2688c3319d205cc66c86b11ef2339a504c59900061c5c1f78ce1141211dc02f859707ae1de43c88c1c9413166438b8cdd083a34c466d8173183d166638b814907de34ac0b981750b32108c214872b00063b943bc87910eee27fc23b8c0c8e57000c61d8f9519e231cc60c8d11032200dc5048d1d1a76346c22383b91e9e1caa69dc5a50afe19342e2472b89420ee413b876d0e5606aa2cccd2b02ea05cc38b814907de16646958173183e3f1c68a81ed19dd34ae001871707de1fb421184291eb211dc7728d3b0ef21e44695853d18da07a46374d2b80063f144c1849f088e18b469581e90c723424685857f1db134ae6958fc119ed3cde0c880c49a7733bc0f48d0097e32fc45f94c0d80063f3424f862d1306134c79c8c0d0b4e3e5c2e24a3581aa3cda388cc7f0e2231f2162c0031a222ed42248f090ae23a9416282cd033e3484288846d0d1228d2622cc45188d30860368c209a633f2c6704d0d9f323462611cf4f0935307e0018717076a10b40368c21183e33847b386b319b205d45044c2188f234c473986a70b6634ea60fc717076a10b403683ef183e3da450481751f69307e60f86ad0d4e31fc7a88c7c983f1ab435386b300ba000c29e85bd093e1e3c3c689ff0e1e0ef460f81751d9634347af8fb1018a09346854c1f80ba30346108c2303223ec4062824d183d34ee2d78d3a8f8b134c0aa89d68b33000c77287790f220f442cc84770f8a30760018fcd1f5d1f1661f8f69183a134c06a87c49f9b13d44c14fcb8d6633627e4cc770d6631ba7e3c7170006107468c8c7318761a9c35681911a42347c2618fb11a3a28227e2ce9b1dc612627e1c57113b1) (ReplayFast.packedGroup 6 0x35842b8c5ab0b910b1600482c517510f5e00483d7175113ce2db81da87af08146cd40298b3a0164014847509e60f5a028c009175201442a6cd39058b07dc6cd411780a6045a028c00917520b146d880511ac207ac6cd42c580122ea41008d9a80a337b40048ba91b3608140288de91bc216142d582c50b8901460048ba9160e08146f48585056639f40e4805100f201c463282a11bae301c61383fd0056053408bc11709e73b84040449d80d6021a162c65f1be1095e2c781c8822b0d5c72140c18242038a046c06902e60232030c03f00d60aca004c00900d2366c58380611a7200fc3778db1040607a4279406183f207840fa8de91ac239f46d8400980122f0c01d80c11bae01b403085a11bd101860608dd700da018426782c50ae101866cd82570182375c0368c6500c2301c02d8009178600ec08a83ef083a37141d28573010e1d2c15887d30dd6309a1c5c48911e104560608cdf1bad03066328061180e00245e1803b018204547bf8d60822b134c02d803b1b36168c0f68de9022a1dec79781e91b62023c0a48175199628d4613411589a60f6408483f31bc237142c187b28183366c0608de9022a095e0f68d60822b0fbc63284d3180e016c0608de90b2e0f643bb89ff00d604546f084271b8a0ef461386eb010d0456632854d180d03066328c07085615346f0406180122f0c01d8c651b36019c045808707de04546b0806104ae375c26985a307b21ddc4ff81e91b6205d461381e1018234e46f483a1085237bc7c88dc484af366c21181ed1bd104560338009178600ec0438097036a04546eb83af0b6e1d2c01281db06fe0a0c16c817501ad045603381df1bda00245e1803b01160fbc04b8c65160e018c269859d07b21ddc4ff80c11bd210a415985ab1b8a34e40ed857d00720eec12884450ece02e2084c4d307f20f62004c009180e042403380a51b36022c020803f1b8a34e411e82231236101420583f31bc212746f441098012301c03380a51b3604246eb841d084610846e28de91bc211cc320844912fe19840f681df1ac1042663283d109a613b408480c11bd104260528429085637146f08473089225ea060cd9b040607e412b400998ca024c00483ef0212063c08a80c1007a0e2c04340c180b6366c036806b1bae358426985a3048a03041ec438b8176366c041817519963b6c0cc8db1071635841c1837d1de5045605d80a503320cac0c2410980123194084808501061bac61380d5005e0452375cd9b160e05d46d881f5040607a469c84f39bd20acc6b041158106024c0528115030d0ace2d585851d4e076c0e48253038d04560a4805b1b3605d46658db103221ffc401820303d21bc46f48d610e3e16ac08a8ea6821300240498c6500b604246eb84ed09a623cc0aa8cca844f16440e44109814a107421184211b8a37a46f08473074a00cc2248ed1103e241c477876902121baa004c009011d08864b888ed021e24120d6c4fb11d9029e29c8f3e8013366c05d80a518ca0024613803d02ea332c6d8838b032206b448180a706a20e6c073c335047d029e6cd8c65199606441c5890301ce34e405d8b05014e089c11082b31c56070a159c36306f60de447e890104920acc3ab86d0835b06640cd8f9d06fa14e44af896709e62592073c0bb014a06ec111823d014f24644e788fa801305246cd809318ca016c05280d5005e002469c823d035a088c40380a70e161bca004cc6501aa00fc045806d1bae13b407383a709a620b400447118082109c045470f8b22071a377c06902e6021a354c06d0b43108c045457980da26b22b8ce6f1ac1153608383d108ee134c2768982893b3a5c6eb43e986b2062216ec03916a10b160f381f104af34e46d883a10d5a37ba12ac0370771082e2fe866083bf095c3f040c580c6306a02ec0c500ba1c5c1f780030a9a2f9c0ef82c5178e018c269820b0f722fcc16e877b1e5e095471b89d702aa2f3a12ac06b0b623a9c158829f09de2f12105c0c50a9a2f9c1628bc709a6000c02e81df17c605641058e3713ad082e5f1806b0b62076c5f0825504062fac1f489df04162f3a1f4c65317e90b160628717000601742a68be705a62fcc5e783ef058a2fac73e86ab17c50b161698bf309a214f42cf806b058a16c47538be10592080c5f142c597de38dc31a8f3b07a5077e06281df178e2f3c38b854d17ce017403583ef000614f42698983131638dc2a585b103b63a9c5f0825505620b145f58653131a09cc13b892112ca0d441ccc30f07350b1626980630b2e080c1ec8be30ef605d4797829f1789077e062805d02e60b4c5f186ab17e50776019844909361e3c3c689ff1da63d6a0d5c05f022e09247c041538c8218d467c411b843615ba062c05d00d61c5c1f7800303be0f4423b805f02361ee40628a7d18fe167c1eb87790ef61d4c79782c50b5639f40ed8ea70fb630a4351824305620a7c63e8c81182216040ba83990b8a0774636865918f61cd463c40c580ba046c3dc81df00be000c23b806b0e2e0fbc0a985ab1cfa076c12181ab018a1de41ea84d31e71031603585ab03b6090c73e8f330f22031429e870f093d054e001805d02361ee40ef805f08ee1c5c1f7853d0ae234d426889828237077c001847707a2017403581b5023631bc0a985ab03b63a9c35886ab06fe31f463f85810cd20b4c7c187db119d)) (q (ReplayFast.packedGroup 6 0x9bc4924e7992263d1449c4dfb9cf2181a63ecdfb18fa1eaa7a2c275125906ae23d81aa9e7b17447734f3b85961a5a79cc09301513cde3de87710775076e2d581da9e670da41c747a786b61e9a0e2c2a3038917d62f485f50add3cb62c485870989175635d85d50a353c6604f80970a360cc40c54f159cca010c7544137826204dc0124ecf894a17e425883c11d9e13146fb8ec29de7086412f46818a3a343a2f3c5f30bce15ba33dc67b0d0215ba776c3810a723b9609c819c824b0e0409281989dc314e4093819a9db714e4093819c9da30dd430d8e229d9f16fc1ee842c9a6302cc0c64d2f8a2a14442754ce39b7a2e6c1fb8dc897df19447b042219a6208845f7472986c21b222e6c3590b99088611089050e52257c0d3897284c32d5469781f319c50976130833504b933761398cdc990314b46404c7198e21b0a765c0f9098d34a6694825a9d3f177c74f47298e5203e40bf8179030e00ec7764d038916340a286c6fd0a191ca64d387289d6303dc7544729872a1ca2754c36103113a7e13a8d028e531ca4698c22112bd309e33b834d0bbe1afc3f187e50e921cfc698472985c21ca44fb8e9f12ee1ca448d890506d2309c138838c984f25043ae87df0eb6382c48283690cee22e4362850512ea25b42538f2b184e25c274fc729120a0da4170822112ee246c31689f71e36121413a85df071a1d743b087df0f9e1afc356864a9d2f14d437185469d1b392c7284e218c36388436b4e6f8b6a0762730c51f1171397e25c80e29c7312444b74e3786aa38a270fc3551c3b1b741cf4d9b8a660ddc3478d9a844337bc1104e1986a60e62704c07103ad37c61bb8e1c9bdf0d4c1c94ded86e6387a6f0c349037a0bfc1494d3f86f638aa110c9050e52088447681a512e634fc6f04de98dba38a269fc3531236177c69f86dd12ed37863948905044223b40d289730f320d4c48d8de91bda25dc1a68de10d7e19dc2e689409bdb1b7471484670a9537a648d862d12da37a44bb86dd17e537a61a685210d8637863ee8e0b13ea25ba6ebc5210d8537161398e608eaf1a2c13d87570da536c60e9831897eb09a45fa4d9b82261b5c7078196844324146cd835312ea1b7c51a896f125e14c405f83730c361b543fa8e0d032e267c1104c698d1631a26cdc973034a23b26b0c0bb1d191d0e3a1824e9a7f176c2ef8e2912ed34f62c581c48e8738343a14d3986f23972699c6df133d34c613981bd045e34b6193828c9a5703940c242998cee0a62693c58f0b161b32690c3110121347e1078269046134760528e649a33121468546c58bc614843624d1186c238a2365c5210d95343e21d84529a1b03e40c34d0b8a6a1522681c36b0c2a14bc4ce45eb8bee17ac2b74d0186d633a62958c2699cb0dac369439986f20e6266fc67718751ca6394890499bb16f43254cdb9c16332e29389d699030ddc6134bf186be2fc263ece0b13eb14c41bb89f498f30bdc13b838c98ef185c36a4c718e761f9a632ce390d81311629989d6988738443614c419bfa062402180ab01d2009261dc27b183930e60e682b8983b0d2c60e4c338b1a0f3a394c72912be39fc5f74c2983ca35225f8c6d917e1309e34486d2984314c405f8196983f08e42c581c8983b0a3c3a487e30d81306e1a88a34983312c42744c11839e0ae2606c6890d162872240c43b09011ca639483510725301e038802497eb185c4ce4bf38956152a394c72911d92fc62fd8e28933b397c36a4729834a25cc6fe835d014a37fc4b681a312be2fc41bb85330e5225d44b6896f095610ec30a848b0a921b7436a89770fde14842ee878308a51ca629983770dbe15241cf896f090a0dec1bc843b125e2544394861b021a2672393c72709012fc629a84fb12e12fbe48281a311d918a629b862897db3c741174be786aa28d25f2c3770da62f8e7078194979f16cc1f2478b8f1611f25e3c52f08762ea25e2c61b0da926764ce848097871fbc3ef88b897531b543c58480960f1a2c6f94b059c961b023acc7590fe928de39d87f4946b0dec1cf4a0d8d1e1b4a504c52f13af0dc434586d2939f143c262499f8a6a151a4cec727032d23563ac87e691a7163c0e2481f86f239aa3ffc5870d0a159430247e186f20c2c70447db8092070a16cc1070d0e0b623e2c07707cd1ece1bc830f07391e361bf8d1704c51dfe0b78f088ea723c447280bf11c11cde01f81c68e6b108c7c2473180de3862396c44907711cae06d82868e4314e40ce471f808602e238bc07319e50f5e32a85c683bf01c40ef4027808a071a004c0091752009c6cd871707ae37a40fb871f1a7115ce024857285bb15f416e471f8b0a3b6238dc66d050d0a9e024858f054e072238bcd9b004e1c5c6f486531be11c5e004820517511c4e20c85a08de70d740c446f18b0610942d046eb809a0aca2d0c0470f6515ce2c2854d8542072220fc0791d3d0b1603b8e9484ab15f41dd41198b52107a06ac57d1eb9014621e85d8804f37b40048ba900a20f5c6f482c5004e2f0c022854c804f0f5c6f48027001600245d48d9b03d608040fb8d611b6234e42d58e7d009a01247538c651b8a309c1588055029a035404087030e0227fc7bb8119099e09546f08ea909a6375a12ac009175200a412a8dd6883f107c75d42559d2e37842248254858b0b1469c858507de00245d48d9b03d6) (ReplayFast.packedGroup 6 0x42ae345824aa13342643ad50a986d64282853c2b7141930e63ad8e0b19d11d5e345837105d209ec0c08533141a04243ab87f1017608343a88c3904b142962698192a14716a42b74a6b94d60ca2733c37d1ccd428617d838ea13f0dc43478f010b1d37ee2c38dfaa12f162c84b509d8476011484dc585039142667098f56a12f00fc0e442d99c26382c16c83391ac142561b2838e9ac30ddc6b0509384f61fbc3f887470ea20a3c0a782baa123154c342508f809a089a846c5810d09422e0078017010d422611f823b210f011412b5085884213a21cec35b054a0e72841c37b1ccd051e0a38176a1030dac728507f868a08ba809d07b202602e283ec25f04b601c46ca507b802a002c05c50798a660ddc0c9507786b61a0c3664f5786ee3d5a082c3cd020a131a83ac4710a2a132a12ac3ef04a941ce22888d50d9541c61c78e151cd93bc61a78ef0a0df08640568f6ca0db02e40c64d2b814a34aa835c61120d302ec12e50678782131a832c07504b9418e0db81b504b519163e786449e3b3c7435f4bbb9ada33b41158bba97c737c41bb853317c51b5e34786d69eab1aec7aa50618962417e1e084c4a0bb1574303505b9c1637c281fd03f04b904d609a812f00490a0635c8280a0b3097c12c85b11d4d415e00580cea0ab003404342a5854a1ca2829cf4f092d03fe1ac80fea0a30d141c842d98a660ddc7098e0b05b1326e3058c9a9c4314bc710504f8fea1b5a826c7f51c1a3e12820d0410d85412e1b58390a09301bc09e424b86da382c3a6824b052d411e0338086a08b38441c85043888e0952127c3750c2e093a820c5050da940fe2da869683fb07f46a44b4796ba2d1c0fe8b62a07b145c26342a5854a3aa281bc6e70f4d30a681b8cf518522dca81bd03703e607fc66b4ba98a5e2ea281dc06700d6096211bc23703191ede1b687b6a0732de46a781e519fd40de5a481e716b540d636d85fb1a21028e28880ab014540ce100820503d63542818c3f517253ebe1bb8faea05f0674037819ea05b021c813803d030940ae3ee8e0b0b1d40a66418bd3049a3272813c03b010d29068128a4104062922812ca3f1576081c561502380d204f2810cabb154a07bc51f501f8076022280ec5a70d2d3fd629683770b1e044c7fa4c3d80ce30f280dc1cf05e22d7280cc0690285405e3a882bca02b07042e24faf8426096472c80bb0c223ebc7ab5013801e050a808c06b1d4d3ebe7078df09c5f0e0c71745f78bee3eba807c10d057539be083819c9cdb14cc76341d79cde39b40eb807509d940361a386c0a017142c369424b84961b4234fc5ad0d3d0e8e71983a2a01317e47144bc58a5e2f12803c047098d40167eb87f69ff704ac1ef84ec9feb383c0c942d9941a0b640c94f9b83723fd26b0cdf11ac23d5a272cf9b1fad048e09184e49a63019c04542b989623c9a125c32704960ae2064c0c91ff503fe07f8d30a0070f0438c47bb833e025c7f245e58f761792077c0ef01fe0092800c02101993ffe09b819c9ffb10fc7f2411b86720cbc08d4ffb818e00927fcc0eb00493fde0ce80e102853fd613f80249f9b0f047e684c48e873a1c1b987429f3301ac7cc4ff393f60aba7f8cd230016010473984349fdf096c7f7825e8e3f062438f818a8237391408d833e9fdf01c47534fed831606240218d8c85030a0419f4feb875a0ebc2164fe98aae154c34d4fe79e9a3b1a7f2c19d033e01bc0674fe3803a050a691c4371a4610b27f0c06b03ad3f7e1e0846a9fbb0f042664295852a0cfa7edc4b309893f6610b80509faf1bf41c74fd586ba02dc11f4fd386ba02dc7214fd1842e17627e7c307071d3f3628a846a9f9702dc0c64dd78bba375a390c3830e413ebe1ab81c118ef084c11d461f8c3e18842b74bf586ea2fd2613c37518ed2f962588eca8d031224340421185fe309a084c53317c900a61fe802881ab018c0844031806203520d8c1b1042128362998fae8b1f0dc45064255807209520e2c58f03893d4e2068f528eff01a43bf46c5869a1b12712c37d1e191c6e1a38e248c3b11ec319859d0492173c30e429b85361c6a387c04d0e1d37a61aa8de89f4710a47d143eb80f20faa75bc04d1d6d3f1e1bb8e131c163f1a7e4c37d1db53f1e2998faf03261a1c08384ea9f871474249853e9f8334b41164fbf8a6e151a7dbc18b1e2a02e27dac1890316025c73d4fb3820206327d7c3770da528362958a0c9f43129c2a14f9b8a66384c7058193056a1b4a620c35d18813e66033825c9f2f0c1c18f4f95865608ea7c2c52d021e064a7c1c26f1dad399e36d8e669d733ae4369499d86d6185c137899c9f03067c1104c0784b6097c04b8c06857f17f411f42bd857e0c9415e471b81b61c6a7bbc4290e652c5658a8f77040a07cc5fb4f77980207ac5fc4b1596262c540f68b189ed72c4c0f08b109ed32f845fb81e516293d9e23186049ddf006c7774f6188323d7a738ce710d853d7e2318e3093f701144fd41dd8afe07727aec12d02f13d6e0b7808693f7162c11b81c693cf093423d89fb13cd3d6615084c89eaf14cc0ca43bb9e9e0eea7a8ce871e9b38541c744f380f213ca3c7c533188a383c76347098322134c485449b8cb61712002c475089200120eec6590b8900161f88033093607743c780050e1202a27a2c5ab0b8939e673c8f45123209a44b44f4584ce)))) (q (q (ReplayFast.packedGroup 6 0x2af20e0c1c107de023a0e0c33722b2019c034806b00363d8435d833d0d720cec0d981c114c62aac53b82b515d216142b78259157e169c12282df15da0adc49542b5a2b23d840358aab03e20ad20e0c3ff03810ad67b08517228a0e847ac41c1a2b20cdc033851300d206840358f61067a0cec28b82590382456c2d385a505be13c41f482b5158e297c55289e714e50ad619b833b05be144c0d082b514e207a453a42b5856a29740f48a60856b2b5c5538ab71566135c15a824913f92b5e4f381e915ad0fa62b983e8a2b70cdc19e82590a2606845328ac314f2456c1888a87032243aa8adcaaf03d22b4a0e0c337067a4564033806b04b2006c35d86b9036615bc2c281c1158638ac8705159807e0fbc04545c78cb6171a8a8c33103113d861f791511a0e3d828a8d151229e105c5709157a29e06cc2c8910d155e07ac5614f61a2a2290c1f7914f149210447b08a46a2ab1a845274f618e1e164419e83311ec245028a8c40b22a1454e51e81ed147d45468a7840d14920fbc683514f836616148514ad98d5a2b62886c6bb0d720ebc886514d8d662b628a5c51709892bee3588afa95fb16d43558afc9ecf1aec35b862d0c8218f45238f67149545262008ae8a1471aec35c83af2145281e30a8a0695bf100c2078adea28f451c521840115bd451e1f9840d1489407635c901ca28b0ffc567514387fe102c56f51418b4208fa32bc6570a8944fe35d86b903660eb42c8856e876f15d422383b695b71acc3538ada8777111c2bb83bb0941414e821844720a51b261aa86c8968f01ac5a3513d8b1a385a89dd13b132a178c4bf513b8bc2177c4c0504f8a660dd4743861b1c1a413a89cc61718e914261b485290a1139c61a685df1ce142560ce82208af70bbc84a41bf8a6e0df40ce4035806a15ec0df51378546421a89ad135173210346dd513587e610045c8513383c6353a79bc06701113bae2d18eea8067112c0198f370e391bb62ce86eca2630554593512f8a2a1312896c535183107ee10081fb19ed3ae62938eb8a257131428785469fff0df47ff46c98dba1b221edcf2d0c0a1aec1ed50ad84f642b284cd099063d44a613a9050a24f09d41c6512586aa1b6c804512385c60e32890c5a907c9447e17d876480a317b4028511d8686428288dc0bf0e4d065e1bb8196a223068c888452d86de14b25e2c375178944662c08f44980f418c6034fc186923f02638c34718e11f4e1d287d29ce3147c738511785420fa27cdc35901de3e6c157511583f207846ac40eb89fe265a060c0eb0181444e5b881e51a8d44461b48f84a21f0e1419f510d8b6e15ba885d07b0315442616984e6a20f07fc0f28d588bb332f464b82051679087610e85d8846f0d5c15082369d733ae429f51058a4e3392881c52706d61422880c01d001e02e287fc1e103ee2d82825c1b3209543f61358764852b30a414a8ac3147e07cc552502586d631d2520ca41204943ee27e90fa81e712d407950fb89fe23b264ccb35193207cc64150f98bf641da520ca41040208145694b5b81de062213fc27f16b5412e0db823a89730d1c82540c189720302873d0e711f543de73280971f6d43d62c08585055543ce08384e8a0670dac822435b86b619ec366427fa06609fc0f6820316b909fe8198b6303d22dfa079c27f01e518362ad85690c19030613f80c0a1e323ec13889029ff3147c28e89809a93010c7fc4d0780da2d1e01f808a853b00fc6984295853a0a52103cd07040e35240f381ff168d081e683820703e22d1a6a4cb4b03e63362683cd071a92078c0fd8b469a9335440f28b7e9a0f341c67081ef16a52d6e8788d411a92081c5ad50f1a1e22dcc0f88b6aa1e307cc0f78d6aa1df078c63650e39262099c48e50e1a1c64382876d0ab098d322e124824519154386870892ca08b0d1c822900ca1d723f41358902a1d31f7c36547238a7e1c8c0ca50e78d962442872d0e5034a06a448150e591c2069c47550e384d609c44894fe3802a3f8a870c265123114b62968113032d1d961b5876519d141c60d190708c8b19143f950df9d861b2286ecc271c96375a86dc4b11f8d436672586c28fb73c843ed8184a1af0cfc1608258859f01bc09f40f5816203d40c240df859e037a82ac06720aa033282bc00d20ad43560b9819ca1a7003400580cca1a3072400b8557050d433e01f8086a19b06f467640df81be432e3378286a0173aa4074900b0249432605d8124a17f03d485f509f8226427a7ffc5391ffd3f2e1ae8fca9f670d740588fb2a18f079c5cd42d986fe0b6283ac7db20e92eb65d68f2118dd43161268d4e851f0d0c14750c38bbe1c6a860c049047142fe0598186a0173c54064424b9c16402c1254d8d9cca3c547db8d8d1de542ae0238d8c8a17382c855850b13ad19a63b5866921213ff62888ffc8653083c1a48328a09b148445c500f8bfa3f526f2c27b05ce403a315c55f0c55378e1bb904d19d11ffe6f187ff1bc907461a981d0a17b0d7c19f50bb8b161812065c01f0032032a85cc01d002e033a85bc2e7057542d62638f1109911a6e259869a8cdb19b434246718ce212e4143508986be180c8448e3ca0e30ddc83850b386fe3962720c36b1c813c0621080888daf0dc436b868f02223c026b0ce131c163582858c34321511b5e29586d6a15709ec85550af8696375a856c111213d) (q (ReplayFast.packedGroup 6 0x128c25482a7118e22fc52786230c2a2a2a153c6bd0946159c2ac84a90c0a291c1d685e30bba21f4468835d149e0cf4153823a949f12a42b385610c460ebc00d83b10766008452b851b1976334429b847b019a2f72523cccd1512295a156ca4f055a0ebc54283f507e2291c54342ad94a2293c52b83af080a291c1564a5787620ecc2a0851a94a3293c1d783f31975293e51583af075a0fe46524a4787de15842ac83af149e32c45238cba949f0fcc1f785610ab20eb46578ca7148f197c2e14a1b94360ebc1d68a46949b103c8184a47948e2e1c1fc8b88948f10141f98b929437103450d4a459c162f12521c3af0036004c1d684a9010e10ba520c383033928ae5208a2b075a15045418e3294830eb4653456b8ac215ac34a4a3986d60e3a515c3ad195d286e1d783ad082610046da42c38586345a3bec06b0ef9282e0b990188d5f0d4c51a45b1869a177c28f86c28b2b165461684d51971165626984d1185d11be7cf84c6855b0ab465e83ff19610ab620883f919650936048839b06aa1b820e0c5d11dfa1812014c02903820a9c89f908f055a2b441518af30d5a1a8c12642ad8d561acc126caf50b4e2bc20e0c2a70b221c3c19e833103820a9c2128427211e09341518a40853b18642a3424d854e164428b8a75054e0934212829d15b22b4a14ec2a7049a109457d86af2299093615383310b221c3c19e81c19ebe4502014c029054e44fc0e0829d0b6a07c61268aa503e22aea14ec02903822b6a14acabf09a22b2a126c1ed04062a9a014c029049a0a9c847870f053a10a457b823700520a9c14e8429158644fc14a8ad2853b00a4515824d054e44fc847870f1c62070414e80fd011d0a7619885130676145c156829d0b4e172c27385fd14861aac56a429d95a62b0c14ac1e915fa2aba0e0c2a70052164428b8a1a80530a9c01481c1052a455c153913f15d216ac51c4295838200a414a8205157d0a56153908f038206cc2c8910d0b720a520e0c2a7211e07041518029148a293c8a786ad1491070601482a70b2206cc0e08a45229e0a720e0c029054e07048ab8abf04022b3a0e0c5b9148100a6153913f211e164428b80290b5629041518a7480530a9c89f85910052070451f8f670c7229242d28a4c838300a40e086410c722af41538a0b227d0706014862d049a0a9c89f908f03822b14523844508de0a54561446f954a18b435b85a5158e11d45668fc50a761b82014c24d054e44fc0e0846f0b2a16c45628ac313f6169452c8ac7005240842b9816314d916c60e082a7227e11bc2ca85b1141716940f58aae8b6309340f58aaf15622acc4fd820114ae2a9c014857302c629a22cac33d066e28fc51e8a490b4a096c5268475048e280c2df8a0a88df454c2dc82a7052a423a14eca3f149244342d8424d88de0a741268a49147e16542d8c1ed1479165614e846f049a2924153870f0bb60cf4198823f227e16d45288a41226e4552126c29d054e44fc515824d0b6216545748abf03da2aaa2cac24d054e1c3c2ed833d066208fc2ca913f0b620a74530847714b92986153913f049a16b42d8870f0bb60cf4198823f1456165419b833d04b20cc4289833b0a2e1eec2738a6105be25544998983039e1a3c55b4a618efe0622126c2a70e1e176c19e8331047e0a742428a730cc209342ca8a67130d1656153908f009a0eb419d851703661652126ca2b049a2baa515c2a7083a341a126c29d054e164428b824d083a2ba455f8203159e286e1d08a748b2b019c04b8d95010e3a8c0918d4901c50936683824c853b0a9c38785db067a0cc411f846f227e165402681c10a260cdc19d85b9229e16942d385ab1552096c51584291f4602bc045829d14e201a479f81a105be286c5308a6788ee11d45334a1b944e286c7fa89ee9457291451f8a4d147a173c23a82471ede3a6a237c5db08de1214153913f1456453c2d7866094570a9c89f81c1145616942d585bf12de2af423a8a39957e07ac5554a2b854e1c3c19e807d090a10d47ea8e3088df01f42ed8485054e44fc53b9157155228ac21a846e9457144c28b85a50b4e16ac2738abd145607ac55f8acb08ea134451c4a2b8a26145c2738aab08ea28ac51c4abd958e07ac5594aa98c7e18c456185a5158d29de03e85db090a16e453b846f854e164428c85171c6211bc520913714e929de2dc807d090a0a9c8478591036610d4886829494eb135c264429580fa0cf419b8a41040a0a52539c63b0c622be2538cfe50441298e074818894c30934575426380d23d6a126c03f0c22070419e8337168e34c45558a6304c609344974a5f934e021a52eca6514be07b452e4a478d761adc85d4a4395ee3de40044a2b89a22ada4fed095151d236635c854d8b6a3cea26bc0490a990fa646c8615119d0a9e28b82a709890afe30d861714550a9e153903c83830fbc7b081c1057e38c48a342bf87d207047b083ef13fa172c15f86f109ad27f60e08f61228d279e32f86e287af16941eb44d789ae29142098ae689af10041fc8a46857f146415f870f08da196c23842bf867a0cc415f43e987d207047b0914914910fa67b081c109ae0fbc1f48e3089af2b7c52283f514850fa66ff83310312040c3ed42b5a1ca23d44b381a3121907067b0803f0382426c84782b522862ba215ac1c1211e00fc84d915900d60fcc5708aa903da) (ReplayFast.packedGroup 6 0x79451f429581c20a7c14a82b6857f0afc5038a02852b145c28984e700520cf419883370b96194c32c865f04b608ec14a82c5155a2adc55983f908ea134451342958a2e144c273829515822b1c1fc8475144d0b16162802903c209940018aa109a20fe450242c58052078454e8aa109a2091c4f942b780522a5455581e1157d0a7e289851713f9038639a8aff053e03840148aa30a2e2b340f08ab90b56132a14fc007058a2bbc39a8aff1562160c3c98b0b0b3e0384537802915461aec35c85130a2e139c2688a1d0eea22c43bd856f1e5e16ac55c81e500ca294c020808d14f60adc14f4a1d858a2bbc0148aa315762ae40f08acc93fb407477c86b90b4e1a523baceeb07b22ae40318e7d14f51cd65678ab111b22ae40f68acc89973cd426542c58eea2c2c28983370676145c4fe8ae5058a29ec27584d507d62ae416f82b7143a102c2068aff0e6a294a162c77516161a9c1628afe93fb1dd44fe85a915792b3e3538b0a957b2af458549fd8eea2c2c4fe8abd8d4e2bfa4fec6bb0d72160c7778e8e8eeb144c19b877513fa2af457f85b31a0a1aec35c806d1dde294c2c1840d15c92af62d98abd0a9e294a55ec02903fe2a8a558cadd00522ac45514abb800e06d435d86b907fe0fcc57f8ae50b56160c2b740e180522a8c0708add156307d456640e1959a00a455181f703c2294c3be8ab881bb03743ec80e090830be44204aa989621312113c18d098e1324023858d08be0f3a08ac04d0e1e04541134aa7954e30ac59b814d18252a9e70d8b2102962c9a544c0070b163cf2542c00f1e612a0e64c8a83167e07ac6444a83840a07b45994a77978a383c7434a75868631e2412c2fb104911ee660847b196129ce1a18a728037384c7058df900363392539c2f9071d29c62e6831c94db14dc2a447fd81761ff2534c0b70f31299e2938c2694c30dd489c4a2b980643146cf483586f639623fecc8b205107ee0fd8cf71a1208045aa41fb83f62e040fb8d6c83f707ec0fa8b748fdb0ddc7c241fd8fda07f40fa81f903c235420feca2b03c607f201cc17309d9001e01c800688f711ec5eb40078ffa001c27f883494bf17845fa40338aee00ca45ec33d117929761fd8415170d295e1bc8e1e94a3000c87f9112949f392c3654a4783ee07840fc8b629487336467681eb169528ae6a081e71ad5286e1878e2c933b33fc69b81ed19d522fe5c888bf1731234605d8be2919f43646f848c786d244a245fc3f5174922f6014823a916b00a419e8331047521ae1a38dd69083444470a8f328a13147c1a385089077100c5c4482b8f0a1eba412c455071d2076244853e8bf317e4688481986c2344480485fb1f6d1dfe17d8677068e22e460e87e9064a3f5a3a1c20f017e1d0a2b3c48b1a1d15861368c288ab317ec63b43b39c223cca1d6c36b07590ec61b0818c875f07ac64f43ad868630e485442ad99f6339c0f58b5880730ecc1d68eca80430d1c632401b820e1a1c2764013860a43f2003c007103a0eb41d98ecb1485001e2b080070ab21712003c81d0072004c1d783ad085a001c41d84a310322094420882b068e375c3ee8e0b2101001e01c883b1056185401c8567075a0ebc21685610c461adc242843300260ab400d83b107660084435851b14ae148c29a85371bd637640668597181220641d78dd91d5234443bf85db18ce2674003486b94ae334201cc81d075e0eb4254842c8027004c04886dd002600e4435839b066e295a435c33114ad00e615683af075a10b445e80391dee0882009c3af0036004c1d6881d086621ac04348af84f6427a40ec2ad1039227e6c18cf104562ef243ec37b1db921ae0ba886a855b0ab41f7801b0026022a435c3ad0766131a2b5c3831db50ab61d683af055a0eec1f785610ab2170c1d683af055a286c1dd865f22690eee2008417081a36da156ca1b055a0eec32f83af075a15ac2f2c3f307fe2e2a156c5590ac20fbc1d785e507e60ab22f2c5590ac20fbc1d683af170e0ffc2e18b8a8ad72e1c1f4c40b17290eee1d783ad22690ab620585c317290a9e35e86e080730a9c01c83bb0ace15842a28ef70c4614d42b582ad07d2333c23a88d10c72327a156c5670ac2188c1d78cb70bca11e41568bd48bcb0ebc468863919290fa61f484d1119d0fa623b8475055a2f621ddc5670ac20ebc65885450c4614d4660856b198613441f442ad8036400201cc2a70a9621f415382ad075e0ec41d683b30dbe00e4435851b0a6a22d42b58689195a330c45f8cb880730a9c43e80390ab20ebc00983ad085e072400d801314bd00e636f862d055a14ec1d783ad0bca21ac21686590ca633046558cc918f600e41dd486b855a0ebc1d883b3113e3bdc1b5851b10d6148c29a8df1116a15ac3fa86891c1a429465c45e5855a0ebc1d68a2b1962329463988af08f217947f58cb30d4e3bdc084886a8bcb15f43168659192a32d411284472086173c2f248af8c5a14ec4579053118d28ae1d883ad0766291c51584750a3614d42b588cf0d1232b2523c2ad07620ecc45f8003148e22bc77b847b0a3621ac29a810909a222d2523c57d075e006c1d6842d0cb2325c65f8033175e20ac23d8f0b17ad22fe1d883ad08ea22bc46385db088e11ac45f48c7875e0ec41d683b30a3614d4216856b119e1964344800890fb0a9c2898544854f0ab440e85670ac2))) (q (q (ReplayFast.packedGroup 6 0x21367ab906b1be1211e42288750f1e217a194c5270da90aae568888b112e0be4426401f8ada007c1bc85630d2e0aac194837b06fa00640118865062204f443389fd036a06cc3458873108e043462381e1189521ce0da8265039e21140868c4a90cf1a2c0da8d4d189e073c431810d108d21960d9801f06560ca40dc886485570ca400f8379055621d2432c10305511d3e0da81b319fe44cc6ba42ab86f20dec44182650656158c2b681b903661a5c433886505561d3c1cb86a31b45219e1bc856d0ac61a5c0d98cfd19fe0e5c3558cec90cb0de42b685630d2e0dec441826506fa06d400c8023036621940f381e310ce40e46ba8da31b2e0c443448f35027a226421184ec90cf0de42b1855b036a06cc1cb81fd158e171432f86df1ad214f444d48658ada0de42b18697036a353c6a683970d5635023a7c32b037206cc15583971b410ca600f837b06f20df4194885f10ca219c43181b5036609940e781bd19ad0ca600f83791022007c0c0887306c62034402868b05d209ec194874f182121ce00f837b1011183630d80bf1b35181e0d28ec6858b18445158249048e2fea00fc011003e2b3435b83310a3221cc303839f0dc2038430682c5140e02e2306c5cd159a1adc2ad856d0d0a0cc41cf86070dc2038428c85170c1a19744618ec8940f12947ef48c38c1a11a42624607959a0cc41cf88730b9a156c56686b70a3215a436f80e10c0e0fbc50388c30c323f7a503c55b0ada1adc3428adf160521ce0d985cd0ab615b456686b70d0a21cc54f8ac9036a078455a4793836a06cc2658a071585132e0da81b309961e4c54c48df8daa18c429f48c98ac6156c2e248c39186237c2f088c89187178c2ef88c2855b0ab456d8d4b03ca2dda4cec1b503662672573cd091ada088c5df4ae594862b865b581e51a8123760db81b906a20cfa448c8910cee237256fc83d0cee203256ec37d06aa391256dc1f703c22d9a56cc15f02d205ac5904ad782be05a40aa8b1a95ab2f147008ed695a715a42ad8dff06ba181482542d7836a06e416b4ad195a20b9c171884e95a3212c176888c9597128c2a5487f8d6e2b42439c8730cee21fa563cac715952b461b08e44959f0de4566c3531c892b2e0da81b318de32140f08c90958f06d40d990ef19052b1613d90b695130dfc109825f06ba0cfc1418285151202ac05880249583122c2404495892a38e44ba4495892a12344c34abf8d16256255ed13b123a24942ee8926957717945c348bd80520cf445e82390c9e287255cc37d1c3d1bee08982e90d1a0dbc37d4ab79e9a064a559c4f70c31180e3018fd495630e0c786405184360142557c0d903112ab62f18a9295570e0c5434aa59f8e1d6a551c343223d2a861338ed6952b0d4c0c58a9503112a7605890c103092a6e0cf902f14792a560df8a7d1c492a4e1a38c4307212a363018fd29513084c12c8e43151208e2543c5371e1a001c0ce4497a2363a1a042c085010600921fdc3fb092e3b8c7a540a9845202a253ec0970086001a53dc19f0656062a53cc53706c206240c58f151e1a067404b800694df084c7ca8e5894cb01cc1f345d18ba216bc2b74841834621021e2c3c5016611b252dc5351a49171e2bf85c68e63197c2e54007800e1cc252cc0071ffd29560038b5a94a7001c7cd435b800e0d6a524c00721bd03be00380ee826b001c09a4123800e048a51fc0072015032600380c88237001c08d4a3d800e3ed250ec007180d27ce0038c408bd7001c2f5461f800e187a09bc007026d03ee00380fa8bcf001c2f348d9800e3b3a2fac0070be919ee003867a8fa3001c73d4775800e3bd2376c0071dcd1a760038ec28adf001c2b74025800e009214ac3a70dd907c6747855d088503860f880e1052a1a7435c85130a2e1f4456d469d9e8207c6070829503e10fae35c86b70a2e1a142c684c681c30fac07082950d391cd617690708d3b0cdc198839b0a261adc371869d0cbe1512162c029058a2a4c52c822b15891c262d5901087d70a540148a9915a607d45614295852a1dd41f588d915d21cd45248513066e1c24033808f21aa2a1c11083f30e222b82384ca6515d21cd45248513066e145c4f9817321aa29e42748709150d27ce39a808f149123661f5829500522a645618f410f251cd6561802903ee2a621f5c9f3099627cc3ba83eb0e6a105c00388d9066e144c84a80751f0206d41988fb491b3236450e43eb91b2144c19b8a3d147e0fac8a19095143b1a9c54649f3943a27cc5524a3f82e6023a51ec06b0e2128760f38a0580522a4a3baca3d0eea281450e4a3d852a1dd45614a1d8052281e54981e7154928163ba8295158627ce35388d9159522c6874875c8eeb1dd445880411efe0a543ba88b113e61e4e0fc87929407010404549fd90c6099442f43eb8a26145c3dc84eb07d527ce020802900062a6420880290a260cdc046909514f922c614a89f3116207e44f9c0291532081451d42c5805227cc1628a9a93e708941118a5a916307dc524479383c22aba3bec06d01111dd614a877500522a640fb8a4903c22abc3be903c8eeb1dd401481f903da2a443dc86a715411dd61028735805207e451d44cb805207b40fc8a90858b08a452a4295800e0a542d586b90d7606d42b785831e6a452a14ac2950b52145c7ba8f3509890ade0f081f714790a7e0148aa51526) (ReplayFast.packedGroup 6 0x1c0c4ff8f9119a600d400481f7006631fc5d88045056500d62c080310b56126a018ccc3000a045c0028b431cfa30bc02a8001195a10240158093182a00dc040870313fe3e446698031176244dc0d5403180021cb4656402b800a2d0c0498c1502c205346518e7d185d00160008cad0126305401b85ab00c231fc0158bb1000a2f6c01a8c9f17b62ec46618001195a11241118f390e161db42028030806b10ac2e3800904560004656844b006e3ce4386872f1e6a00d4669400580562ec40008cad00c231fc2be806b0b56024c60a81df193e333c0028cc30856171c004844b0e3a1ef43b883be800b088c0008cad0c7200141eb402b800232b40308c7f0afa01ac0ed85ab20220dfc1588093182a00ec02d802b03be094450e86a91efe021c65c83ef023e30bc03183d480b710ac7c4402b97b601ac661802b00b60f5e4d68cb880b730bc02d8001195a018463f857d0b5640441588093182a0f441f883d58b2a1f4a015c06118fe39f401540a98152197c66a40a9800232b488c8f5319a5024e0548093168601ac01e8175010d024e0548573012631fa124c447208618c461140a98152045e5a18117194506ae16e8c7e8153018463f802b994607d464f400181522d0c0158cc700023df46464001993e00040158cc703c231fc2b981e91945045e1008c9e815300040158cc7012631fc2b98ca309861ac4669409383ee327a02fc83118fd00ae00084c3005500be2c884d68003000464f402b8d5a334a000c001198e00ac63f804d0d5a1acc66982a3194500ae00081f9198d000664f800119723ddc5a1841f1099000664f883d17b630540008cc30de210945d8802f00563e8c7188b4303ee31fa015c6f11762024c2128583088a118c00480a90e0e1efc1eb861d199d000641e8bdb00be327c2c18c1508ee00042d285c907a20fbc2148b43005607ac0b18c8d01021c0476983d50b2a01d473e86eb194607d463f4001993e20f45ed8c15199e09241f7842903562d0c0008163022d092641e8bdb08ee09242c1857084932f6c64f8ccf04920974499483d907a019c0388b43075f0ebc646483d993e20f463f884116861bac426c1eb1919210602684291a6120f664f883d03ee280c5a1483d993e10a40fb8b429063078464f4827808201b420e808a9043178c839481186c21b32151c2a304ad003e007800b0285202611e908f08e520061a18840877f00dc1df45e5880217923fec40714990ede20283b685cf0b9c85646eb80521baa159c0290565098e01e82628ff321fc53c46c38b023c4a01ac28b0069065e299819682370cd408d40618052018235fc5f11fb119ce0148a908ca300a451d464d85d2424a303d02f1fed0e8e35b83a28ad30dfc86b44cb9fc6404a1c4c35914a90dbe13a90c2850b0dd4710424786de379208dc33d023508e6142867283a312d426340cb8426403a008c805002207443034011819608e4402824706ba00440118389099620221c4c8091cfe0624072864d102a156c2b686852096176c41e880d15be0e242b4837f10211936326904b036a00440db8023037220543fc81a310020e0c29b8e2f04b622f432885488c9b21cc40a438987121afc3f18749051d15a600880231c8a22f458444cb946a0dec45e88dc848f2b4c40240cb819620120e8c35f139d032e065826b1029032e1a8904b058a17ec2fe8243036a132c41e8821102214842b481d10196091c326899c8ad31b7c4188ccb0fde1f7c2e688b91019132e5678379073e196426542c58c0e2b4a11cc805104e21341a8904b047217ec3034247858a30241228d6284730d4482581b7036608e405b85cd10121b0c1bc85690ab6091c30246c38ad2156c30285db036a1ff44448881110a220c1a585210d861f747098e0b10be323c0e88863214e41e242fc6df1996221a3fec1b5048e0df4065885f0c9e1ff44fe485f991e09145ee484d904e20de41b8814908f1adc85e483784d62022123ce45036a29fc54782470c9e2132413c8050ad2158c0da81b7003206cc413883511ba0d4443e88b50472188c6ca864f03a1209e40a8805036a06dc0d98277106e156441e834706d6211c400838304b6209c308852f0daa1fdc37e8899071d211e13b81b50366211c154832b06fe0b8417581e903ea412c0fe889d0cb233aa154c2a91e65211e0da81b711a1211600f887710be06d40db88450346211c1bf88d184b6096430888d095173d5c1248df084971a2c12548c38ffa230a4fecbd9048e2f424cec1b5133a27f46a781e71b2d27f60f081f91abd22660fa81e918d518960da81b3148607840fb8b5c8c0f20dc35b85690ac615b443f89fd159e0dec40888090c4a185c30388310dba1a5c58346079132200443f853306f6202435b8acf1022299c3fa8e0d072a181c3fc49fd902a20dc4fe880110fe0d8454583930ff12a2e0d183070f1e20441bf8809145709bc3138dec93fb205443f88370ad2158c2b6838307022024408862504de185c34b868b1b390a3e171827b051d273e2fd904a8ab30d7c2ac48dd86f62372461cbd117b2091c5e9489b86fe0b7a44cc6b715b919163228df08f27412c0ee8792912f336c3ad484d836e06e4545833e85531d6c7098e0b109903f607e82a89117147c0d383b3868e0bec1d988b890eb273c2a248738ff206a441848678a3e4032432d0db0eb5)) (q (ReplayFast.packedGroup 6 0x1b7422285330ae1189636c862509f6235c30ec533074e0ea430e462589f623322b8c3a7075220a440b88390ae2187e2fa90808c3b122c4fa85f58c2a1e2a2b6c6d90a9511361ca88508327060441f8193090a128c2548533104615b422641938a96064c41f45738dc6156e2548f2a832714cc0c942618206385a0c9c55b03261b7c1c385f509f6060446688d713ea1fbc2b982610a4223022fac5351e563a04242844d1045064e0c9855a8b2b068c0c083ab07521d543ad85d08327205c1a38181032609842908595021e208c2f3882e8b2b0da40d185948bd7040c449419386d2068c392875d032605642b745e789463caa2e8c3070add16561838ab68afb02b4059806d003115be1a38f328adb0eac1d4856c8ac7384c706875b0fea3ccc3558ce48ab720fc2ad856f0952152c36f885101f214cc0c085450ac6143c64090670fde228429082608adf20fc2ad856f0ae737fc7408511094617341e08fdf1bf621d22b7c5330ade15c64148823091620e22b7c44d114237bc42a444d83020e941d583a90a421d543c0844d089e17740528799114d156e41f855b0a9612a4565818107560ea4299856d907215b4411455b8a66156a2b6c5210bba31c22adc387107e1b8c254856d0a423cac2a2850f0ade156c2ed8ed50fba382c640857310b1156e28884a90ab615c22b9c117118115c67ef88548adf19d4793905f10a915b60c083ab07521d5437a87dd0fde40343518a0c8ac737bc79588a48ab7208c07c8e810a1e419a266c347201a1a9479944b58a72306224dd0770d063fca013c27d004e0aba225c277063d11262248dc307ee3752224c40f080636ea223ce131c162a2a130c3a907561bd208bc3c101f23b2c1308fa7096a12cc08b80ad010a16fc21b442586c2363220fc6491c9a37c217ac2ef05ea0ba44de41358a6e04d40ce43d7868a449a1eac51f1786332a1dfc36b068e147c1c786ab0d622c1488240dd81ba146a1d7c36121ed02365bc81ef1a9d003e007808c874713542688c5287430064055818a872f1d8c3c3875b1c160dac293851f11be00fa1c4c7cb0f9a382c3ef904086b7314c2688c5685ef161c2e9801e8023004453e40858022021216ec0110ba10b5e0088aaa858b004454342b380222a22156c01115350aae0088a94800f0044003424980222962115c011214507f6008838883c7004452941df80220d6a0dcc011149103be00880ee826b004409a41238022048a0dbc011147d032600880c8836b00441d141b3802228f20d5c0110bd50536008861e826f004409b40fb802203ea09ec0110bcd046600888d8822f00442fa40fd802219ea062c0110fa100de00889f2804b00443d8402380221a7200fc0110add00660128011802203f41158a708023007c0da81b303fa03f406285630ab6006401185c50b92004432c865305ae418c537837b0706046409e8845006e06ac138842309da053200fc1b5036607f406285630ab615b42e286530022418c1bf8696802306d40d981fd018a158c2ad85c50cb203f40db801103560c1417f83091096045c4274011802220dc10f801e835700dc0da81b303fa158c2ad85c9084610a41f780c50b8a194c32f865919da35b46b48d6f1aca06ac23a8248822f381c00f40fd934e03f40ef81e3036a06cc08b81fd0ada203484682f715be35c207ec361036606dc0da811703fa03142b1855b0b8a196411d80fd03be078c4068805060a433207ec1b3022e06e407e41df902a06d40d9811703fa031400f8351058a19648254117934e08ac08b8011043e077a115c0c50ac6007c1a887930555045e062855b0ada0e54342822b0ac606dc0d988a9111a0ab40ee811719f606f43b38876855b08ac1ca88a90ab615b43428117036a06cc67d8d4b03ce364a155c0c5072e2b32115c0f904550986503851520cd09460de8fc0845706cc0da822b018a30a4464865f14a2156c2b682511d521a141568f270a1e14f42a2889084a306d40d98c6d1906079459a422b84560e1c06283150dc605cc0ba8387018a158c0da80190ada06e4372818703120cac16f86951e5612a47c4422b82ea3aa2101c61b0e85078e138801083bf007c40a82711009076e7b581eb03ee2f7a062c1db003e087c00880c483b703140088271102906ae0da81b319e235140f18d66818b06d40d990390e9e26746a78cff0ac6156c00c80230b923dec1f784231afa361c16e80650b461da476980c507b23d2462884cf1b4605cc7b8416186ea388a0a6c84f09f6228a08cc5cd0555045e33b888c815309840548d5b03ca2e7a054c1ff03ce2d92049c1bd0525018e522875a80c33b1c70a8df480bf083c127405b869a1b2c2f18bec80a72c14640403f8a3e2a4a01bc1b50366290c3128ae0806b1c3c02484cc80671d2c88440318b5200ae03b8e72800300046638c9f040a07e41018b4318fe328c1d08cd300021ab466340058506397a000c005191a017c0158b430af232e401f8031000a32340008cad006615cc1d08c1519a63e443b48ed31dd61bbc2ca40339946001464681e9193d00c60158b43000232b41f783f30e6632e2015c3af000b00ac0028b43000232b40498c15006e327c0198bdb00a600c43b98705081a0202018c031000a02a45a14033806200ac0028b43000232b40498c15006e01c40ef8119199e32e41fb80590102) (ReplayFast.packedGroup 6 0x147c4a381bb87aa22e44ab87df1c321d5447941918a3e0dec2998213019635844bd87ab103a260a079c53306ee0d640c8898b134e23cc079898f0d6e1e3c4ab837f04fa094c7aa833f1242083410c824312ca3e5c18383450eb61d7484c8e41156e382c39e80bb0c22041c36986871c9207540e981df01fa03bc2ed82af037641fa121c6dd073903ce4d388f30a660ddc061896509720d1c39a875b0eba255c7098e0b0fbe0dfc13e90790da61b5408386870c220b7c0e98e3b01e60eac4bd86cb1242084c7d98a1c832306444c780c3048614ec81b42438322263c35b835906ee02544b28243063e4144177892104a6255a121c3590eb6382c665895704fa38ec081849a812b1b6c04a419183222634061896503630e5c25c41918322147c121853306ee20b4316818112ca14245499045097215d43ad8e131c163d5c36986d50cce166c23c855083030dec7158fb882170d3c36f8095812a3ef2061cef1012b0c44185809511e501865f8898d0d6e09dc03040958f1e255a030ca2b126a084c29983690302087c84c8061063e255c3ad825306fe384c7058947067e41e436a9081068609e40858613052e02540618715036102de7058e1306ba02dc4c18e87210224d44c685fd1c8509466ff892105f637840728187014a09c41284755928e1fbc392875d1eae42c427f80bb12ca262c1a9874f86f237c4308839f0dbe26346f68211126a3c0c49047438b52106c1f2473386163bc2397c5d31c511c1e01190608c931a8c36043a786fa14e43838f8e832306441d388328a1b060c080872d002206cc03984b4851f38d414744a582561292041c083094b39941d5c0ad016600621d4c5810afe20421d3c4a50a4e1ccc1d384fd09fe22ec42e80f92006232c28e8def11560ae45f284b107560ea42e68e7f112a3c444fb82fb1e5221c40c081a70a1a3cca1d3c39509fe13f4252873310a60e9c42185f58e5e3aa2226c7ef0f0634743d243a789fa13fc429852707560ea40c08377074e215428e87550f56215c32485f5103a212442d81a7210611321d3c11910b6215c4fa861509221fcc37c83a68e671ccc27f84f5072a216239dc82b0a7d1cce27a88da894b1ccc27a882e822f129408b47338e66149c28f83ab07520e4c15c832b068219d476d86c10fba1d540c088028e6713fc3fd472f8a7212c407881010e5a3c6409b801907be12d2396c5390962066c0cf8a7b026e0cdc3e1471d9f523b6a386c0a50f3118963458247848e1d44312470b8a723e3c1be8e651d521c1e008819c8d0712c4341810309911bd63dd8798874f0e9c1d4852508f9064e29c81928dd70e0c0648198889f20ac227456d818a061a0c9c35306fa0ab20c8c56d0322064c37588b31bde1c2a375c1930e0e06446f784f7044221a46f188528c4b1fc4506461f8a6a1b7c7d0456d8ada064a2f5c4a70a8915b629a85470a8a1b7c2b68445032212aa2d0c687079915b60c8856d0b4222b22b6c5350ada15122d0cdef0a0221520c9c193102d165636e85468adb0644247c0e10a6a1e6422d8ea08327064c2b6848f1051064e30f856d0b2a1af40c9819109ee18942f584a711820ae45f28d0d0b1a16822f5c3870dc617aa312cf2b105d187e2b681930c3e215442d84a71e5613dc42c461f8b2a1af430f81930c4a3cac25388228c4b13ec417461f870e1b8c27d85eb933e235a2cac595107215b425385eb0db21c722f5c4a70ada152429a85f90e1916562b68193118a232c27b88c10a6a1bba2b6c191032622b42b682210a6e0a722b6c191032622b414e81910a6a22cc27d83ad0de90a7614e8544879b14d479f40fb81f600641e684c6891f123c2b6457181c2146a2b6c52f074e0ea430f448787ca0f9c2a9800b079d11461e78aa8874b01dc74741938dd606441d28193116e13dc79588d683270e942b68192874b064c1d285370dde15c21d2c6eb074a21bc22886eb03261e9c4498395133e216c40088d688a315041d286eb10de0dac0c983951d52216c2f581a314e6219431243a5890a064c1d286d91a22176c228836b0f02382c674899f105d064e3838487107e064c29088030b2a1fea243c7071a1a39fc0528487107d1c76795870d89ee236a243c191074a1c3443488611042121c436470d8a4206441d283ab07520604299873b0f3e1f9c3c286cb089e21e4243887a832714cc0c9470b89ee140442c47078a6e064440d850109ee1fec41781279dc2049c79f84b109d21c0e2d98eba8c930eac1d486488e030d746fe80ab031202c416b46f590a6269c44746ef8db2151a228cd1d08a11bae3168571888a15c22fac3a70752122c29785f51ca11aa6245847c857b1d6c858424585760af4190824507191876352819c8323064425484a30c3a15c61c388290a5e15c2352c35d1bfa00440c4469d87921c620c8c1911dee200a33dc48b175119265e2852f146d18760c888030556205a0c9c52f10d906460c9861d0dba205c41486490a660e9c1d4867b0c2a27d43f887f30dee1be4241869d03223cac1d583a7105e1a2426c469d875219ec30a83a70a6627d43f986f9090602fc3fb86fd0c92064c35b88c71e56202c403882f21623fd44078253102519ee0c9861d0db220e2324c1930c3a1b6436e8533094615c230ec61d0a96128c411461d8c92152c25488290c3a20e2324c1930db2))))) (q (q (q (ReplayFast.packedGroup 6 0xe8237ac53906fa1bd21b6c71d06da06a4472871b06ce37fc47780bb072e23c2352c50d03110db638d80bb125a3bb44a7836d1bfe1a9238dcfb30e591c5613589288d4b24b44b0839712c51a8650e8e550e5517e636c85f88ccf075444d46138946180e1e0842e8bdf0e043fc459b83a639222bac3830ff1156605880188aa317fc2f7801e8a131b8473540a38706084c1ae80f514c61bac06481230146067a15ece13057912e680b87f089371504251857088ab392c4fa439d86561eea07ac35d01e90d3e1d587988617147c29f87950d950abe2548544853714bc72042978d723aaa145c0490391094605d81071f39092e1ae8196845b0c6c80d41b7885a16cc691412f819241ba086c0b30ad900de1768fe6804304bc1ca810d12ca17344a38343025e008401b88f303460be448587f906c60e041c18957126a09ec0c0898d04de0e34125875a830314dc377412f8302263c73f812e830324844c7812f134e251c33b810d12ca0bec1b5834703021c6c1c685e30eba25ec39e874704a10606490810d030104be0868965006e23cc1a3836b060e17344a38677025e255c13d868b0c9a275c282815f183904be010810d12ca23cc01b81a3121617344a3836b0a6e0e04786819d0d4a2484097897b0bc609c438d412f806e04344b288f30346242c01083811e1a14dc0ce812f060e40bc3528921036e24d406383ab0ad906de0868965068e099c14b4197831606240218135870204d404b8f0c821b37bc0108197131e1b7470f837912ae0aac48588f30282043434c8c68832f37bc01082ab121614cc1bb88f30b9a251c1a58197124219dc0db895713ae1a2c32641b786a600841bc839f0dbe08444c641978b9a251c1a580210fae0394155890b06a600dc6ff897b0a420c0433b86c1183a1f7413d8e131c16255c3a780bb02aa065a010c98b006e08b449a82af12ca069c0d4890b11e60e0c010898f0d6e3aa478a8361036e3ac407480c90dd6048c10c8ef3067e0a6c39587291022193c72a402186d6147c18589210b9a251c17d867704e20082116c98b0a4e00dc1ba82af12ca069c0d4890b11e60d3c4c7851f068e0c2c490820f04ce269c4a3839d12ae09ec1718ed70042343407c875d014a1cf4535828b04590e7609280bb1da2260a185c03703520c2a1cbc61b09122f1a14bced7052e1d6a1a7c03703520e5447942af855e262a152c2a501210c467258cca852f382c5e2898283fb149c244803f88763a1c05f861b0e4d00de01b852f130500de01b890b007e262c0fe8ab912ca1fe41c0838312ae24d414b898d062209bc61383430fee251c37e8eb11bea23ca14bc037121600fc4c581fd0ff20e0c49a8ab912ca2fc414b892086230dac1378e03184d0a5e085898283fb263c01b890b007e262c1558965068e0a5c47981fd12420d746fe8189016202ac16b82c5126a0e044ab82ed1c82186c4c141fd852e23cc01b890b007e262c15589650a6e260c085893507062ac43d080c703f90a5e01b890b007e262c15589650622263a0fec037121600fc4c581fd128e0aac4b2836b131e29cc3ae87df0ada1b2c4bd80b3026a0a5a188c629052f06ac4ab42098c36390201fc03f06c20a5a0ddc31d05b5042e1b58345178a099c701403f931e147c4c1803f12420abc4b28209131a042c49a80cb12f606ec40e410b841a042a01fc51f069a0abc4b2836b00c225ec1889033220600fc33a8485091a176c7e6897080c3147c030431183020abe1a9829787263ee2106c4890c364092104c4910c2a40920ddc455077d06462488e70821737fc4bd40958eb61f741c786b110cd01863658795103900de01b893514ee260a01bc0370216018449081bb00c22484841818080c302540c8898d00c20dec14b8e1f131506461b080c38bf6156440890871c8502560618921041a030c4908361012a0602061c0c312ca43e4104410b806e263c0c88921021606ee139898c821724840858181128e09e44c5851f037500d60e188d30069042e085820d931a09d406189648217042c0c0c27112c9042e0858181131506464c78037041a251c1a58191131a0184109837b1ac21f746eb8a6912f506464c78037041a251c1a5819112ca0abc4ab8735061739fc47942af84260ddc1bf8d610eb642820c8c19104f2262a106c35d0a66030c4b281ab12ae03cc104c277131906ae1a389d71c0215ea079c21306fe094c7d78281016f22d40ea81aa80c309dc4b240378a660ddc0798947041a25941a183910eb61d743b08e131c161cf43a3873920f23d5c36986d5020e02ec3438611016e263c1b082af13160bec34589571c92074c0e682091242018401b88f2855f03cc1068965016e263c2998377128e0d0c1c8875b1c161b543088e131eae02ec83c81070da61d8439c875d0e8e1cf41b086b70d0e0bec66589571c9207340e9820905662482104c1bd04121a846f08d2b1f8102de1bb894712ca0d0c1c8875d0fbe1d6c15780b712410abe4a3896506ee0d0c1c8875d0fbe1d1c39e86cb12f619dc12840b7816e41344bd420d81e6083435786db131a0abc36e829713150abe4a3892106a606f43ed8c6c852f0dec29982130c0635844bd87ab1f8508361a980f3128e263c1a5820d131609e44c682970422248214bc37b04263ebc7168a810eae0b0c4ab42798dbe1aba106c0f3131e) (q (ReplayFast.packedGroup 6 0x445c77840f5842602d611d804521a24162057c085004a02bc29d80f4815f1734042802504260d4405b853b015e3bb437086b71c5a4224256866d192e15a416190d303da321a057c085004a0c647164025810a37bc04280b7004a075c3f0880f0f0229dc4aa878f11e100960f480d1016e00940429035071643ec1cc878106ee1ef408485630d0e12143d885fd1fbe02d40578d2e8717147c1c5439983d202140129035016e203c0fe878b14ee093627f88f083fb244447c878f12b907a60c9808483af1bd40424025810a37bc012408d811a35d46aa81eb17090236046820103d1009601280b71bfe1dfa012c08506a214ec40186e1004a3c541cc4025900614ec04286e101a602dc279849503ae0de477681fd049a38f435f82c90049125629d85cb092a12bc2ec4803900630f4409851d1bfe1532401c0b71bfe14ec40141fd8cda153428e81fc900712b433688029027021405b8f8f1025203e47e892b0f1e23920fec815101e29844c381fd12fd20564878a6111f9204e06988c3101f24e447e8c7d1265170e1d485c2890314942404171a22a05c2406cccb138d202e5f08c0103ce2fda0b8cd4703ce3622027c17302e2013c34b41c98392193c11d42c19e0621f4160880a856721f40e982b290170dec109884710121884370480986f6084c1a88f55067e188c32788b4900f18544da402589da16d47c68024873301ac7f08399010d07b60f081ed000632f42c28805a22e0722401cb3d192e07ac643439b86fa3f24776831907351fee2ab8e568ab33c142ac408989621a4411c80888ff33c8c26186cc8d23010401e84c6847301a40368c18826712dc11c40058266001211cc691047119c61dd85e5162d08fe84e823e89d70cfc33890cb09d51f4e1098351183e1bfa0a2c145163a059459b46379b1618f46ed86371bbd18f6319863d1bb91f4658781ed16191f365b88b6103da2e6a0f4c1e916d119c628b8671067d1f2e20b840b17111f0e52287aa8f7f10b40208434815f04ec09980ae8f7b13fc3a947b189fe05ea3bfc53b095a19b4662472f8962139c03b8f3e836b1cbc0da477589fa25ba391c4fd120919f627e895e816b02d440440af8eea02bc00c466d8cda1244244897e8cdb261c24989788bf70da488e45638a521c8a272c09f0885113627282f585ea1132272c2f509c9154609d813300311396183844f85f626ea226c9c50602283a18fc30504d60c7a042cdff010a113c29d80db0cf219fc3418fb30a4e02dc156844d0a3a250c4bc89070a9a42c41a182fb17ca03e4060875b1c820ec400d86110c2a1c4c20d83dd12fe1544330444d9bfe0214227853b01b60ab433c86831f660dac29380b70bf62f9407c80c1076a0ec405586970ac6113488286d50d0e184469784ed07ba008c2a88fd0889b1fdc22686fd09c9158e293894312f2241c858834305f61d8c2b18e410f0e3d5c23c853e8bf737fc042844f055a1a0c7d9852706ba02dc87d8f0507420f7c2a685fb0eb61d8c00d8787103a24222fdc4ff2162239a2a6c4ff11dd13968588944889f02146ff89610a3a149c05b84ff11d62f9407c8963076a0ec440e84890876029422744b586d61eac27287b4871724440d9c93b14ee26220bdc38b11dd03de2ac8dfc810b37fc0428fb3096a03063d88be4810b06cc1ae8fb3096a2f9407c82b90b1a06340558697010a3c443368ffb1cbe1562042cfb306ba03e40c680ab0d2e0ae406080f70cfa02141ef8ffb00f615340bd44b59bfe3fe41ae80b70b9a062407284ff11ce23ac3bf88f881ef0d7407b80c10bf506ce25a807306ba06ca3ddc7191e22385a3d8cc33057112d61ae85cd096a2f9407c8fb30572063478880ab0d2e13b225ac53b0dca0d7405b8dfd096a01bc0d944b5817613b425a86871b2a30c40338b4502ae0424470460184fa0b7a2f8c6010be2007a012c02508651dd63ba80188f4f338c3fe883b1b691dc605587708f4b31640ab8b8484af423c12b84c48f3f07c428d4449889222fa3bac7751ed91dc605881368e2f3d0438b8e588e7b00f41d8473b8e761e9238dc7b50dfa447234bc12b0ee117ee0c6855981561562278c343104a14fa1eac06d1e010ab677685391bfe0d742588f051f661c6c1568f1903120e84003833700e6146c27882a7888615942ae869681b71ca440885fb0dcd032629c8383033e067409880c8819f124448440b7819e0d746ff873d042639fc872837b183638b43b6879f0a52069405b8793054e23e435b8ea91cca3c5442380db1eca0e8450e8db10c2221f46f880bb0fe623c437c8ac0816f1e7c0d280cf1cfe37fc3b6851d0e7a4394716837b04260d7481a85cd11f21d9c1ea88b911d21f7414b8e0b1be2184441a80b705851e7e0678e7f0f011e562e688fe8d43382c72888f0854f14ec15340f58dc2286c69f837b01ea084c7548e65108e03a4350478b91fe0f5448047718242006239ec0cf0e7a1dc43c54793921e069447b4771819e1dc23c5c8fd034a23923b8cdff0eda1dc43c0c4ff11c11dc60d287568edb23bc0d289068ecf239c0d288fe8eaf1d54478473d9bde1cf23aac373017e0e5a3a7c12101d205e239ec35d019e1ce61c990e48e4f0f7c274436d8912258a067c53906ba033c1c18213033e06740638a9d026d033e1b6853906fa06740988f8f06fa40bc1ae80cf001a) (ReplayFast.packedGroup 6 0x80e5f888f8804f23d404c8203004e23ba057c32f015d009e47588e3004e09c41b590510eba1f7c36588f8804f238c2ba88e10db20d1418282711aea0aa4013831a84fb0db41f2420391ea026424088e511d6080c13e88e28407080c0c0c18111f1080e471826711c2080c4784481939a26a44d9810b13a5112e285875a877f3c0c83e90d30fa509f6290827c86034014672409991ea02641df88f708961b74180444b8dba2f9a212c27511c50efe47b88eb06d60b0c350875a872f13a427684b71c9e40fa1bacdbd081a2e6a1b6ca6505f90c06069832719a10bfe1dd8aba85fb16bc7a0825c852710dc2d4842e849b0bfc30741c191ca09bc47540998382026437041c1813227544f189e10bba093435789b70c2e070204cc8ef049a0a4c04c844b0fba384c70582ab134241e46408a0d020e16844ef409991f20a4c2ee879906a60aac38f80a501320bf4471834d0d961f9439f8d1f11c90bf647188e10d961f741bd8d60852723bc18082ab13420bf414989b885fb0aac17e89a086030c0415588e0838333340e08cd086030c0447c853311ca43741a583518b9a239a193c617100d0c0617e870111c10bf61bd8faf0f321f5c055837b1cba17346d880c4852729dc4ed427d84ce0d9c556424d91f223ac47b88ef068e375c3ee8e0b210223c2122c455215d08ce880907b027d08762e6894281df03bc0c641c98c361b5a07ec111021e2402075c21901f9009e013831c812b0d1c1b583bf012a1d7470587df0c92441202fc8970af5016e2a6805f0a72016c776802509fe0e0c0cf83af01d505ee1a283431229024e18083490125017e27f88e102f6072427f802511c623dc73285e1014a017c478417b82f6439402d837b092a07260bd84ff00b6009447190e506f6420c72e88f905c209342f1834d0d961f843f187e50ece1d2439f823282f705ec27f839709fe05ec012851d0a5214fc3d587af0f9e382c47b89f51356178466e417b89fe091410e802500b605ec1bb85290a3a14fc63a8eb90c2209f447181c9068a12d4474427d86fe109210ec0250a3a05ec1bb85290a7e3ae410e87ad0f6a1f7c37e84cd11f1091627f805b2106009429488e302f60c2c47c41df86d644a207ec37f1dd102be10c871e804f1adc1b0837f04fa0cfc10c8f5503aa074c0ef80fd015e03bc2f980268463074c062420d85fa183a042c0bb06a1016e02d820d010a064c3b6405b80b6091202fc9f50eb21a0202dc05b010a0a4c1188f8f0176009447b8a670fe61d0402f88e2852702140c98527041a069402d80250f2623ec2498a5e80b7016c122c20d010a23940d2819311f908ce0de8677051a0a4c19380e5046602947b1405b810a016c733823186da08340d2878080b702140c9805a81d7093447c405b81d60094042805b048a08c44d142458462265c122899884631d54118436d8eae238202dc4810eaa277424087550fc2129402d89c081d702140c98489041a00940d2836d034a0dd429380eb0d961f747058bc50da61a2c4f54489841a0694012808509033bb41b687e11dda12045e28a4f01d5120625289e900b7083c13281bd00b50936474824511c508c64d589dd149e2032106c54d0462083424484ff136908c604284af041a09340c984890902122411884ff13b908c6107834d0d96178c3ee87e5088e1cfc3868230895f08342448025123d129627f89aa86db13fc4d1420d849a00941b6820d12750db60428193094a14943e1836c894b147424083730f7a158a24ac53b0a11120627f899a87370e6c221444b935e1b2c4f2424d8f620214385824d0a3a149c29f87ab1c2623f43de8f56849b1474293853f0f56382c5e2824c8737175c19f43998a4a0db21cbc49311ed0e2e02587f8801f05cc007436d8a3a2072113c515044d076e0ed8f6886a3122424043198c7e18f20a2cad9028909a61ae855880bf09a402f41918a4a0642090c12109490c461a28e0485870c1422542c1804a0082143c067204d0a061b48ab68037149c00d40858f620212122c3110d95085e37e85d0842b085410b8442841b244c1068930843b27344e8830b13490836293830a83af09ac7cb408583960214106893103ae25e4085891c841b083449981d70396083428e8525103a1ed437e836b11ca08741a28fce843b0214489420d8a3a02140e581d7041a149c29f87b50dfa247c1b3826720a1083628e820c83fb0bbc6658e0103d107b61a38ad483d30d1455041d7a1ca072c0d48eed0a72239447488f111de0bbc1b3868b072e2f1405d87f10fee066c3a886fd020e09120e5c4ff11d5072634589c48213261c30b893281eb0db44b040b78882087205ac0710ef902be07783b08093072c0248045076101c601d873c804b02140128c1b010a01c470c8085015e00940388fc91a7e0dec1098351016a3b7c86988bd067e0a1c2ab855f042607247f740b5810a009405780711a7e0dec10983511e0618843278809016a1bfa038c0af004a032c0428025016e14ec03880f51dda1ccc1bd90d30f023ebc0e98d950fa503d61608e2c80e30214057802506f6084c1a880f502123bc42fb8281222e053474e823b106a196432e80710e96409c21a90fa821302dc0428025015e03d436d80bb02123fe40fe878b06ee1ec42b1410986a20e6a07ac37b04260d4478186210c9e202437f823b01ea))) (q (q (ReplayFast.packedGroup 6 0x4bc0908369034e1c6a097c01b023904861cc891e823b173448a40618036048c47d401b8b9a033c08e8529034e006c03081950eba1d8c3ef87870d960e644c4401b823a14a40d380cf0a3a014425285cd02420d1409781950ec61e1c3ad83991df6390400d86110eea0f7407c82b907621a7433c8023027a02e20cac369034e4472097c369034e14a42464121834e04843b1878707322512090c369064101864a680611289047606781230b9a23fc17d83951222439c2f186770fc61d2487881bd045d03ee14683250641033e02881230b9a0e5448389811116250a041c28f00bf0d94891405180a2017c08b867c80bf048c02880cf0a76240c09786e71a2203e40dc84b90762008423384691fea13dc4a7895f01ae020c1494051832a048c47d85290b9a24540bd80f9019e047449386b706c20ec405683ad00be42c417d8021122e1d6c72090030962048400d80d71c26184448f822701f601cc26d80511d0e244a08ec0cf032a048c47d82510a5217340bd851f0a7e06c44928117023906c628f81b084a30da42e6817b0f561ed425a86fd122e28e41c882e1088e0b644894195819e125422a80cf01f2129480181950eb6173485884fd1281065607c90030962006c7e38f4109c2138c0ca8395131106561a2805f06d2382c19486110a52384c0ca80bb04a213f44978e4912a106e61b08d110bda06e222ac4550246045c3914455819e048c22a44b981f22f9423483b088ab0d144878e051211033e09180cf1232069c47d40cf8246033c08b84fd0441033e06784b912d2258c1ca896b08aa16c225cc0cf023f048c48140cf8246069c48783951222033c74f890881af047c06b448d8cda13c20c8c7dd0c22416a097c919032225aa091c4f50e3a008208ec91b091a247a084cc6109a63732074c1090c36185449c40e3a17e038c08e812f0245038e1c186eb033a03a4531850f01c50c861a28320892312e42c7441f91e2124430a841e874f0dc422741b1874e06c20c8c9690322258a2acc529120515360238c328a4b1d2c75385ab0869145603790648a1743d42e4450986fe074c30043e99bee188a167cedf059d0eee2ee856685ff0bfc1dd85e507d113ce1008205194104162588104899b02fc4c444b7812e0062257cabd1935033e067890e874f18e431f88ce86e7173449442858abe42420fec2850b9a07f46f7893e850b17340fe893f06a63ee43eb83a7031507f60fe892903fa0a1475884ff11c90a160fe893b0a3e02540d489a711c907f60fe85cd072a13fc47341fd8b9a12bc1b989450e3a00840fe8e7f122907f62e6820f04ce07f4344893d21920a12257c5cd092a2532252c4f50041125628f8094890312040f443738352239a1a4c373184108be1a48d2d045d124e3e881eb040a2ee20f9c1f317bd08be78e822e89130cb47d540e3865a038a1bac4890f960dd2244c4050822104c5c5447f9816055c58e444b97360ffc5c943a980960f3a10ac2150a350e062ff867f10210aa61bb82a886db1b6c69043238ca60972076c2fd1d1d035e14180ed01ad0ab61a4844b03d100fe299803e83bb169c0ee424587523b6210dc64d0da506061398180806f0d940d1803683ab086c72d405180a239240ea87071e8102061f7808080930d846938048827b04f405b4181837a33e2013c02711ea060415582ad1a6623bc156899f0b9a1b7447b88e111e223e412288e6855b23bc15580210b9a0ab42908322855b0aac156827911f21d4c36f8279055603441a9879917e237a4364907b1dfe152c254865b203e08841f38670855b23bc15688f90a42173415580210647238447382df8cee0d2c02942ad8dba2ae4010854b05be306c70f80d306f20ab216fc0210d9237a42c38ab90dba0d545f78a3514ae0ab615682de8407186c10142df9342276c4dc860d13950ab634c83271be61a2416f4181830223aa0e0ca4f19d106060e088f5004e23bc0c083230b9a0d1c1b583810fba1fa470586fd19d200847768449055a0db2224c4b10a6e1e8455880c701920314803856c8703148445c88e683030604191436d91c623a447282ef15410c8e2e688f108760dac297832311f2148447388b90fba382c3c48ce9178a339436a802111ca1a1c3088f2b14b6121425483d11e8241a423f43238db22fc41b08e651a221ca44cf907b1dfe152c254901f0cb608841f38448864309c4182838c85bf1a2c4e44251841e099c0b0c53302c1070647788eb11ea0b7c47b836d06420aec1c183810382034c4da8489136237f430a80bb1f3a1dc4128802086430db41378367049e0aec1c088e8857714dc30e8f0c84a3133c34686991b39093e17787b70fee1bf43f987410fe21d443458f8306460c841278251057512264da836b089f10ec30a867a86db23ac47088f711e242043fb86fd06d2173453a88e685d716ec32142df91de23dc475842511c6178468188f0827704ec16f42a98c2e10ec245820282c3186c05f8160840702fc5d440998a42337a013c02711ea026413c82ab11c203cc47288f111d21a2c82740f38dbe207a013c8f50132009c1b680f311d506ae175844e81e7080c154853301e606ac47440f384260dfc6b0875b0ade1ea41ab80f286db23ac47a809906da009a240c75b1c162f14478436d84060aa44728a7711e10aa6470835d032e23a40d5852f11e1) (ReplayFast.packedGroup 6 0xbee00d899085e3006c4be42e98036140a16cc01b09410b0600d849e8573006c50f429380362882146c01b145909b600d890c84cf006c50a42518036248a127c01b130908fe00d88f48413006c4ec41fd803628c20e5c01b145107160098020834b2a942fd4195803613ec0134179934e00e20a3c11b04bd04ae3fa8e0d0fe61be429880bf0c360d240ca8482825314dc7868f190589046618182f1129d0436136826b12d1039e19580e681f32b9c1128229176503060398fba8147004c0108ee1034a3b6a01cc0390026008429a80f9014604342f584b10d220302086c013004200e41ca8e9681470e5401c8013004214d405140619ca21fdc37e83d68073004c010806101f20e5415c8be50d8610a47bb8039023103e6009802101f205fc0bb812d062901860098021072a0434030812902e605d415c84b1072634345f28691065a163478883cf1cbe15f4276412980c2004c01080f9057234345f2854d217e05dc0c380ad0d2d018608683951cfe004c01080f9057234345f283c70f7601841e483eb014a0ed405c809b097a04a420e8038825305dc2718435090a006c4918993104225f208cc0f90962343434880c10e9e05e409583aa821b006c0098021021a04a41ca80f90f763d7408c4129872a1b9208ccabf1b65045e00d8972821b006c4a482fb12cd03ee00d897d126e24344c282a91321035e32c823e814715cc2a340838a5e0822029c3430105004e2e68def0146014c009811701ad014e051839500a61b8c565801301af13dc4a040a3802639fc051839506d625344a181c11229028e009893e810b18540c040139bde035c00980530146021407d810d075a34043f784f70fbe22e429081190a6e038c157896c8233088408b8906821b14ac3448ce50fe21d44029839507262574488832b0f4614dc73740fb81ae0bec0518085031e0e5408c83ad115e0b7c27b85210442045c4a940d78146021406b834b0cee03ec009894f120604a4071852112c103ee64082df0fe214843a886fb1432045c27b8a1681af014c07d8085810a014c05183950c52043473f80d7028e43c4551414786d2320416f87f70a421bf4190891c821b0e5473f892704e22a8a042c0530c52240c04280a3072a014c16f852112c2035e07c85eb01ae143c85a40a38d12014c26780a30d32000408686bd0dc603e473f8d0d1f7e3c6c2a3850f09ee131c1108465084e440483d8146821b04340518053072a1b8c08c8fbf1221046617d88af12b90436051805301f7004c4a7896b05d215d445789028147014c009837f0c520e5407c83931a1a1b8c19785470a1e131c793858d0d0a395483e4053803625246f7811900a6006c08b84f712e5014e00d8025021a0d2c4be86770a421b043f187e90e921bf4029892305f606f407d40538036004c051805312190466012810d002619dc08c801b1322038c486836906de37fc491411980361af4374899112fa17744c284ad09161ffa009c119134e24a46f78012835309bc12740138352269c08c893f068e004a0d4c9a702320e544a64129a0561b02092c01b12910466092811901f204a20d3cf9d033a06961958fec825314dc0c3839d031104660948118827b29dc4b74125824a0e1c73f90e1154504a600d89371546099c73f8922824b37bc4818e7f0249035e686839301f2035c1d5812902ee01ac2444125923224b4107896321c2058208ccdef0049043600d83951325025600d8992810b0e544b5405b8e56443a012c96700370a4c02d801b0352069c470810d00420a3429c802511ca032404a8084804b016c00d81a90526043401085cd11ce069c4708eed11d20b8c012848111c50436149830a80370a4c00d811909fe173447382d90fae03946ff82511cc219dc3f187491bc102163d0810c8037069400d81c512d6006e0429035224a006c1468fb8810b021416081cb0146006a042c08500420a3409e81ca810b0b040fe8085129e0b9c14988ea810b24b4160896309fe186c5e288eb0fe604f409286f9010a2582160c05b06c21ce20e2cdef09fe23e20d2c119065213d40108def0f02016c3c985bd004a06941288273083d046614981ca812b031c837405b89fe016c149835111f213d42938e610a3e025401087dd0fce23ac0c98e131c161e1c4708f571be214fc23c88f080b7016c149835080b704646f788f109ea0b0401088e300b6064c89288e111ee27d43f7874721f6400c83080e50cea378208cc325038a0b0401088eb11e2238c02d8311023223da192c2930649001600283aa8233046487d432989ea064c0104325875a23aa185c4cf1f710b6614684a4855b25744358952852739fc00d428f884a23da146c05b004a006a128c01b11c508be10983be838b0b0400d41b9899a24ea0dac069027d06661f387c500e606620d8c4c9071613120cac3d121e504f66ff801a825f1a3c248412795ae11fa091c37f1a51048617d82ac823f14c424b40f58a2206d2067c539024d017e1a1805e80c33f7483384b30d09006e6f7801a80a33adc0e28d3d1e4241d200dc01b1232014400d80cf023e048407c812309ea00845f283b501ea01844b540f58a3a14a41d880a501ea1cec4b1411f8036047a090c05100362582067c01b00a225841ca896b0a7a03e40c380a510420ed45f284a480c303d42ac830a8037033c03081a70036)) (q (ReplayFast.packedGroup 6 0x6b401b891b021624bc1c181170a6e0674345868912a204e4010413d800225da041c19706262cda01bc00106d606b408b8977068e00dc73f88ed14e61d6c70580f5120a1c0404140f586d629cc3ad8e0b05f214cc4008a0d03620a02041c92f178a25ba01bc941134e25040008977068e087c0d688ed01062414299803712a207f409e892e81070d5c0008977068e06b408b81970e02254449782ed010625ba000c253022e00041a280cf17e2246a000c22700020e1c4b680f51209089e08b85f904a625d2000c36b035a045c2ba8e651e2a04d44a881cd0af61a2c3ad80011c161b4411385f9057d089e2ba82271e2a399429b86b7075e02e47ce809b1d79094e1b581ad04a60b0a177c6890041094e3ad8e0b1ca225ba0d6c117035a088429b8ef7053a1bbc25541ad8442094c4a88eed070e173401080390359094e2e6825285730d0c34582ef06d619dc32689d70a0a057c61d4253870e00e44a088ed06861a2c1b289770cee1934504896e844f2fc415f41cb8b9a25020c7cde3004103d608b8445031e088407a89510d163fd450680210fea14d42588e0d20f2041c1e684e90ff616cc3b583ea81eb045c07a818f044207043ad831f12bd03d649780f5039607f6158891b04a625020e5c18f0442045c0e0875b2162257a0e0c53306ee384c70590790da632040d8c107044d03d608b818f044206c43929079020e1d743f784450a660ddc0e081cb03fa03d41ca874500361fb4010853521b507f610f81fc8383070436982278b4200820d8c117031e08843ef86cb12ee06c436e899f14ae07320d8c1b11c261d6c3ef86cb12ee17341ca895f031e08841a289bf1e6507f60fe818f0442173450990b114460d4c3cc8def0e3e006c04d84fb145e14d40efc4b10ae106c60d887df0d9625da0d8c1df0e8e111408b80f586c21adc0c7822120f2041c2e6839500361fb4736802112a214d425883cd0d26146c0d8822701ea19d407286d91bc2252a0efc117031e08843ef86cb03961fdc37e81df088a18b40c7822112ee0e5400d8de31cda25444af82f70041072e0c7822120f2041c1bb89f5141a33a434381cb051b0f34513425392a203841294127824e006a019c5110a8d003e019800f1cfa0b2403a8f2b0a4a1f241d1811682e744f41e74033801e0b2403a8173051a00cc29c8e830b310a36258800f976e003a0e6c699181a0002007ce7d088e10d400782c9039a041c170844b05720a32225c2c90d32003c73e8447086a303477b822100010ae609782b8888f0b240b9908b1415003e73e82c907de003c1d14427810e023c036842c884b4204127436d978a093a123c09503ff091c06781ff047e0db415541ff848e07fc11f4247848e0254149826c86d300941928301054b14bc127429389f6140401085f5022d0286050833e84cf3c543964247848e099c04a82a50555091e1238267864205241b4878e848f033c36d82930d16091c2e68266883f3a2474741d584b2075412e43fd8ce628140f5865087f7363c3188d9081f303e45dd43eb88a20fa6554804b1c2d0efe1df8c3702ae2d2a1dfc15902da2c9206fca5b01be30621dec34511620e3a0ffceb1007107ce0f98b1917f207945f541f383e62c4c0f38b1083e707fc0f943ad8006441c8638b6087470e8c209841107f22e521d1c44b082e10046e442e59402289405f89ec837718040dd41ab83560b944de439d874636a215ec4d109a6318a0b1c2bd0f4e1ff452e412795ae049c0b1814f16450bee2c686cc857b1e9c15e840907e22e5215ecb8b07fa36da0d2c38702f1033e15e8995019e0d7c0d2890f05f60e542e68e651d52065c47b894b0a1a256c1738020819f0bec0d2890f057a26542f780ce86030dac18040cf924a0bec0d2890f057a265455c896912b6033c47b82ed075a00844c3852f0d1633943fb86fd03d20e7449c43ad92b60bec0d2890f057a265455c8969019e23dc1768925068a1d942ba8e78819f0eb417d81a5121e14dc7df8ef71d02033c5598020875b0bec0d2890f057a26541b083951e2a39947f68f9d0e5a132a1cec1a5121e112417d42bd857a0bec0d28fbf121d0af615e86bd0dc50af60d28193121d06960d288f71bde069447b839d051200e20d2c3b1073a0694312895a834b0bec0d289690a6a0af40a483ad0fae1e6402184b10a8a03c41de8687079a296c397855107aa09a41a7809b157a182c28d816914950ef61ce82bd132a0bec50685010fde0a743ef904d12fd0eb615e8995034a25a41d6879909620bec29a854505f614d41ce8fc70fba22e4290897f08b6126a1d6c99f05f5069617d853503490af617d82bd004214d41d68969034b068c1ce84b103490af61d6896903460e7415e9110875b0eb41d8c4fb00410eb617d85350b290bde36e8d0b0d9219e425885351c6e1adc28d845905ee1a4c52d83dd09550e762e6894a873310842a74393808e1f1a0d4c36703510a9e26f82a70a350e462a9905c82cb0e440b6816516350e465938163181d0e2e74583e886df1b7c51a4369804a068c11f42ab855637bc11f42ab824a0c840c9826d064a091a0c9c1930042004c15584fb047d0d2646a90ae86330c6431b86390c82379a196cce103d62d4a013c40b077a191c174401b8036009a194c01b07f50c9600d8abe8643006c4ac4311803624da185c01b0931) (ReplayFast.packedGroup 6 0x55c61542ed950630a40b48155148e2c92175c42702150ba64fd846c85cb004c4cf802085b3001429a8021002613ec47542c18a96001215fc6570a8d0af66bd821b1b0105d61178d76821b0434496403982ea0c3c1868038856b355c6bd81e11a2905d60ba89a7062905d60ba87d685670fbc18542ab87de0ba2152c3ef05b10a761f782c085370fbc5a8429987de0ee2149c3ef07b10a361f783d280031034000426d881e0002132c40b0001094e204800084a3101c000424f88260002123c4f90001091627b80008487100c000423f88020002117c3ff0001089e1fc800084470fdc000422187ea000210dc3f3000108561f88000841f105c000420d882a00020ffc4110001059615e816481933a240644129867a0852080c101025102be10980ae81bf14d406f41fd8a420eea0e6c1490419072e2158730837b3e4c890810a8363160c1d441ad880a00020cfcdff0035064626984d1189d0606251800482ff313426a8d8482cb317426a8dd282c70e6c28d41138292008427d80f382c623c430a87990036044c2338de90946000424280f306e237fc47188f9069a177c1c482ea822703cc158801b1bfe064c0b185450a96148c29a86dd004205042c786990d1e1fc43fa88e10dee3834089852d18c2238c47c88f1069a177c30a8477119e141c26c416381e6006c0c988e1019e09e430f88e511e2183401040f3803637fc47180f302c609cc2de80f311e218540c988e111d219141bc85df048623e20b1c8e701e623c430a801b1bfe18b41a98273037a1f6c6e2823519f103ce06780f311d105163308145019d058600280791e8210642db8f2b1ce5051618c8637028a0fea09ec13d0009051631b86350c76366209ec5b700f214d4739413b82fe051400d4127954e05640b2412582ee049a08fc5bb0001045e33c8fda82170dd421b800081f73c8c17d83ce81b700a471884571d4103265db87c104b1030e29b80048023067c0ce860700224542053c1930635025644f8095176a08945e04095844608a468d4093800a01fc29b85490c5a024c03f8ef68127091c35e81930dc901fe253800480c70c2418282f31389018652d866907d1014603f8000809310d41d18000806f10c40b18000804b0bfc00040058b9a001401b80950216001401b80950092049433b8fb300a2009480687dd1c160db41b58ce906220324010404980a2009401c812504da0ad46ff83b30a420bc201bc051004a049401c823f05f20d0c02480cf006e09b415a8f330eb6382c2124037800a01440128039047e04941a180610642036c19282a50cea00da030c051007208fc77683b08093014401c823f049e0a4c002835d0126030c188400580a200e411f83b100a200941b5806304a2049401c823f05f20d0c05386bd01f6001415285390602093c343806103fe04e479f400580a200940928039047e0be41a1836b00c6029c07d838f0eb6382c709804906c21adc128826d1be21cd47ab90790c220c8405d8107000a02bc0de878d18dd03ee15a8f150191029e04a8051004a0dac0928039047e0be41a180a7020e03ec1c7875b1c2641e4136813906d103ee0288025007208fc09282b51dda0ae419040a780c6014401c80a70e420ad2053c09500a200941b58251024a00e411f82f906860e3c1de875b05e2382c127852f19ca1a1c053800580a200940928039047e0be41a1836b071e1d6c705824f0a5e3394343829b0c22384c031826d0e6a3d5c19080bb0b3641bc2b680c50009018e1288311049e01440128125007208fc17c806303d1024e028802506ce049401c823f05f20d0c13682b51ea10146049831100a20944127820f032609b4132816080a301440678125206a025407d88b9021714846ff82f081f7024c18887dd1c160db2049c051019e0aac1bc819304da049435786db012a0d2c33b809304a2032c1788521045e0644360409380a2033c15583791cba049435786db012a19dc70c823f032609b41a987990fae010c07284fb012600843a287491c161f8c5068df10d8a1a1c3088f0505e228741a783391b6204ea028c62d032609b41558125049e0144178848b01f60ddc30a89f5089e1fbc3f980bb0fbe1f3c85780950d6e0acc12885e101eb16f43214051849e0aac6ff8d390c2a0944316812500a237140c08211048a0252077c35901dd038e2808000806f0dc410d40018002038c1a9811701ea00dc00987b300421864795403791da042c0718117032608840008037031d042e0718193120903d600080e3022e064c11081cd006f14d414e4001800200dc110819312bd00de0718193120a03d41a98117006e1b7c1cf837912a20dbc0c980d10dbe042c1728bdc82171b7c4b7843b0c1a186c08f8d19004103d608b803706a60dbc497403792ea045c07a80370b9a04f408590af128104f63f287850fba00dc0718799014a064c07a813d0a42159c4f78e0b1c26038c0c98221190241e450681070d0e0a3209ece0b01c6064c4f689f5144900de01b89768217173414c8a10806f000401b86dd12bd03d601b80f50dba038a07ac9770bba25b2071c00112bd00de3168bf2800304f4000803713f20dac0d681b1123625bc297810b0da60c0449787ef0fbe1b2c4b680f5120a038c2e689be836306c448280f5839600dc00089f9035a045c1c38289007203d447641b192de)))) (q (q (q (ReplayFast.packedGroup 6 0x39fc00d81190e0202340108111025e073c129892c811b0d740cb81931bfe39fc00d81191bfa14dc0c4819b015602c438081371f3a38240538277011a033c0a8831b04fe1a2c2d38b82814f0464086892d02a208b2046c35d032e064c6ff8e7f0036046438080a703b237f405580b103120b1419a83330a6e066c135892b02a2094418d827f011a142c06b425385ce173438a42518326156c18d869905de2e0a0a8c15100a207ac2ad812f0041029e1ae819703b2064c73f8063014e09260868277019d029e73f8dfd0a6e0d740c4819b0162065c053827f15ca405484d419b850e098c0cd42438caa12aa120c0e30ea508d619380ce8447027c04b84708437086c11f80011b75086e5cc821b172108866b2821b1acd08461088b89047e36d2108c00104362e4a106c3cd0009082626d8bce83df0c745d641dd88f211d45ea41538aa6054c00a8e8e83a31a9c6d741cb83a2072c129825116fd07466d28b7d04da36aa0e5cb7b041a369a0d7cc3f16560794624417582ea08bc1078b9682eb2e7c11f8dce82bf057c5c68265173d057e000820f1b810286050851a82ab05545cb821b17190556000823f1b71054e2aa83cb0885053e0798004820b0ff415b829e80c3179c7128ab90a6e3cac750843f08ae09248978105050a3aec030414988ae3c5a04ac23f0129050e15e826502e904261958f8681ab12a4002409b851e23aa032c37f042640ea02cc10909aa134462d405780ae13542688bc880af30142698bcc805b026c016405580aa2ce459f82211675015602a8ca9044632ca02ac24304da3292016c45b088500ae015824f035a2db2015cb71000235e2013c02716e208fc6bf4027844e093c5b7400f801e2d24013820f049e08fc0008cf5000633c467785a904223c92013c027001e2d2411a802a804f003c5a4805500ae016461a8cd719e200b46768e7d19ea1a9c013402d801e2d2402b8cd700b233c42db8055186a1ac43558cfb1d6a33f2015c02d00560bfa016c01b00ca33d40078b49035e00b4678402b801e00ac5a4402d883633bc015c02d00560aac0f7879c80cb003c2dc86b30d4e33b467e82fb0d5a33ec67f802b052a33c2018ce7d0275009e1f68cfc801f003c0aa8031004e10a467a86ad098633ea007c031004e10a467a82f901aa30d40188027083a33c42148cf50286000c01c800f0036335c222806502a61ab467d86a719fa0b3478340d58062009c20e8cf1085233d42cb802b0286000c14d80d4804f00c40a4842319ea1ab467d86a719fa1acc676802b19de090461a8027182e00e403684ee804f053c013414999de00ac0a18003006233c4216815f029233e423a828d0eee27fc0e58cfb0d460edc67e8cff03ba33da0e5ccf10062050c216815f0056000c0a48cf908ea0a343bc87910b02072c31686311d6633fc67b855d0d8e181422282b28397050c001829d006105266788031028610b40af8cef0056000c69d8cf7029233ec35886a3076e33b467e87690f723b4c66b8065052505260a18031029210b20afc59f0b3a168c67e8cf919ae1ee467686b119f605261488cfe828700c42158cf505f200c401c80050946006c0a48c1704c6050a0a4c0310072001425181490035055660b814982be31b20a1cc3502aa31b2018c03119e2089c001822f19ea072c67f40818a6a3a82018c54f0b5216cc67a86a719f900ae267802b19ea1a9c67e86b319da0c1427d824505a6006c1e08031186a134c67885b30842348a018c069059a050c75281d0805713ec12284cf0056108c2148cf109a2134c67e8c350b4e004c0a48ced0d6233ec7d8820880570c1427d8245099e00ac00d83c10062169c0408c35029233b43588f7919f5020601584fb0036111412283c119de2d2401682990ee61c1402a808082933abc166869b098900c62678cfd1f5a134461a803119e100ae1828b49099e06bc67885a902923eb40158c3482930c145a484cf02910c162678cf50d4e1ab43598cfd19f633b45f48c2885ff0f0467742fb8fd630a2169ccf5099e1ab43598cfb19da2fa401c8c288413134c61a84cf041233d435686b319f63abc6764209803633e4214842b000611d41048acb1f4a0774235423582d231b20a4c1af19e205243a18cee82930b4c61a8055029200040168f7919f608d47a942d3835e0fb467841af835e08fa11ac77303df1c1404041af846a06bc26784d3186a0b4c66b81ef152e33b217cc6b319d906be67f81af19de01640a483c705561e5c76982930b2e16742d18cf519f2335c3298f44852b0aac3cb8ed30526165c2ce8cf5052233e211ac14905f106be0a482f907a201f41da842f035e12a40a483d100fa0ed421985a71f1a171467d8f530ede1e6c14a41af87a201f41da8433029208d43b4876f1da61e6c7608cfd0b4e06bc2e28eb319f60a5615586b1099e134c6768fe9059a30d20d7c3d100fa0ed42198ed31d8233f42d3842f00b2195432d8cf919ee16742bb85cf0526133c2698c3505a6335c0d781ef052a33b43328eac85f333f42688ec105371dec3cd82aa846b0f4403e83b5086610bc0168235095a111414c42358cb633dc2bb829a82a7054c67c84750651087e24580ce8423197c67f4085819e0844067821f051200d46e28235010a28ca17bc38702f2006c0d1890685e707043ad42f186b6134c1ce4157966e) (ReplayFast.packedGroup 6 0x1473f8055062e1134546801b0e02008405ec1410d3203ea03ec00500fa39fc0038055062e11345468701017a039207ed12d0009039601081410d320bc205ec0050a6a1adc73f8a5b225a0a9c00a8e2680fb001473f800700aa0c5c5f8807d017a423c103407d800a039473f800700aa0c5c2268a8d00361c0403e85530b660f740108141024e0a2c1df8689170607946a940fb8d1203f462b407d800a039473f800700aa0c5c2268a8d00361c0403e80f387be001429a86b7070212c408b87190a36007c22080c480fb39fc0a0807c81cb001473f800700aa0c5c2268a8d17e2039407d85c301e503ee00280e51cfe0c5c2268bf10b5203ce25581ca81cb0d747d980fa800f0d740038188804b10cc01240c184b6030412c40079f66001a04cc6130009001e73f8055063a001a03ec15700fa44c2003c00506ba062c055821306fe0a5c12d8259000e0b6c16a8283074201cc06f8d1280ab00141ae82130fae0dec13c8e2d1bfe387c02a80992166394c4e184d70475026602a8799015608c43eb4055800a38b4170837b1c3e1f5c0728dff1cfe03cc3808043013201544ae86251299015600287010fae03941bd8e1f1c5a0b846ff8043013209e40678799014a046449e8c450fde01544a24119800a37fc02185210fae039471682e104f2033c3cc80a5215e1f943c281fd19be255204cc9111202026447f4113841e3602086c16f2109027e0398e9080fb05a403e816d02ad025e04f80971cd1040610781ff16e103765b9824f1b11031e0098273019d02ce12781ad169a07845af40b185ca0012053c24f044e06b45c3406f800a02cc0bc4043843a01bc021896105ee010c4b0806f120e02160538004808701bc4838def0036010c3128952808700146f7801b0fae0a243cc8043016212c429a835306f2387c1cf86df010a2474055826904ae1544274807900da0bb41ef85ca816337bc1d8801a80df01bc0c9896080df01bc0108195038a01be2e689431dda254c17180c70162006c73f806e818f3bb44a985cd128600140638575126101be2b590e300dd031e00281a90242033c5f8891c816300141738021096202c419586a5031502c615d8f0d020243b40c340a1847a004e03080a100c2246405880130042031c0d188fb1dda245c00285cd0892245448982b90352249c36c80ce818f018448c8307000a031c47d80dd124e0bcc2b740dd818e23ec0308919060e004c010800503821d6c06e8f32818f018448c80b1000a031c49386d9019e0d842ba8197122606a448b40dd8d0605ea063c0610162001400980210a6a1af437182af01c502c600980ad81460082053c2f321610186009802100c2249c05383551c3a0012030c0050026008429a80ad11f63bb47c78917133e02ec36f8371019e0184740891d089e247a030c99f0dbe3bdc77680e100c212aa056c005133e00141bb85350dbe033c05889170166238c0718e81123a247c74680ac81673cac29a812d061e44b479f817d0b660e62058c53313ae1fbc3ef80051e5602b448e85e7091d02b6857811c814f001429a833706c60dec1be8379122623ec48b85330d161b4c258851b087204ac48f40a3933e0012050c17911c5004e27d801311c5024e00284a70126006c36f899f0225024e00286df05c9020e1bb8082811b084c38b8258810710ec10140678142058a02ac78303f900de0c8817e802300140c981790b9a01546ff819300220624723818b015a0b5c87080a7032e019c29b83131dee3afc251846708ca037428d83ab0962130401086cd0a8e00dc7ce80770442091c0d5403780e6279c012401180aa019c29b832b065e0cc4787902f033a020c05983ab002204d485c813101ba117c06480370126180c2e540838a6e0cac1b08f0f066201546ff8193030e046477b84a3094e020c063809f0446438475083910b8e04ba041c537065640bc2b6405580aa39fc05140558b9a0152037c979130207b4498405580aa023400d8193063a056c648405580de023402a8005014a064c0fb8201010602c40f74083840207dc09a831309e6426c6374055811a006c0c9800500ce01541ae824b01060c0c17a4055800a019c29b806f011a064c790907b21c20544598857515620e0c05790ab021a2ce420f80551676085459e824304b639f40fa8b3680df064c0028dfd0a6e054453d806f026e4384063856c826f00146fe80671cca023459a84af026e121477b4137830e062c19581191926325c06a8000814f0cdc19882c503110236046800500ce14dc00d8193014e43842ba810d026e05761238020826f064c053808d000a1124870410d806a0c74157860b157a07ea053c08d000a029c09b8fed0306019c00d8193063a0432053c00500ce006c0c98f0f032e0c4c053415b832607320a8c537034d004629b80b30756116c09a80d902621f640084137822204dc0a1cfbf000904de002818703160cac08c8e65011a00d40c989e7000a062c195818700ce0404258812f08662edc614412f8332050a08cc4bf0201029e0b580a682233bdc002406780ce01a41319027030d019e29b8f9d033a019c195902c821b04340b3815d163d04365b5815b18490236002835d032e064c6ff8e7f003604640468dfd031214dc0cd831b014f05a45b5408d86ba065c0c98701011a253c135892a811b0d740cb81931bfe)) (q (ReplayFast.packedGroup 6 0x35c26280bf2242086a05fc02507ca040c40c8284813b012c04180d5013a02b409080d707ce086a056c0d50ae1027606a84b107ce05d40124031807e020c02580ad017e02c403f85150062033476f9049013a0dfc12d82c9027500c6056803f0106012c05f851500fe035412e80ed0062009205fc0d50caa18841d28024815b020c03f8124812739dc12f8ef3065e41b2048ce171e22055a025c083007e01fc06a80b1009617341e780070aaa024425f8093024206740568ebf031502b6198832b00fe02bc0be851b09ca097a049c02101aa02c403f8247003502460258173030e08cc092408381620354047403f816201fc00d8485008600fc0488093034624b40418962812323f403f8043121202c400d809112062f143f787f70fbe1bf418381e911f604c4488904d0f29024648480b10122006a01fc07f0162006c01f88fd121202fc48180918232398c1a98091073e23fc1708379120209ec0e480ac817f00fc48488fd00fe02c400d8bc50fee1bf40eb403f80fe010c049803f017e14cc058801b00260c1c6f1834506020a040108687020e083205fc0bf02623d5c709875b00fe02c400d85d1036502fe098809300fe010c058801b037200fc29081b901f20ecc05f8372807f1214496803f12c505d632f821a8143028410781ae82df093c0e081ff09aa2caa0afc1190cc5056e7a380f282ab029c1c98048816302c408c817882a71a642d686950cde0b5207cc9631312068c1a383071e6605bc3ad40db8292054c48480db003612140ad814902a6242406d801b01f212140d18183022e0b020a9c4850221052610f804281f312140a48043043e03e40a989f1090a05540adc12f031d054e07c81550086087c2428989121214840ad818302a604bc010415b90d6085c3f440f9890a064c07c415582aa064c24280f902ab010c10f848501b6006c4c489090a4204bc01081530346258a0a9ce6305be25120a4c0a9003503e6371815a81b71214054c12f0389028659482651655025e0858181004a2aa425881210ae210f421f845b012e0f8c0118799021601fc37180a2812f031438c4019887a10fc00f83e30031022e25881210d2208e4045409581f2004a025c04700950006000823f012d000604b8001012a093c6e54097800202545cb8227173902560008175000205542e5807f0002025c3788e31012a028204bc00102aa05d43788a4b030e025c06b8baa812f05240d84001801a0ed40af800d012e06b40008b9c812f1cc40519120801b003404b8f410152356c0f58d8e8153054c06d800d015244840408457025d054e0068dc101b606fc0e5809681b70034054809701b637040a981cb849e36fa0a9c4ab0cbe371a06dc153090d02a657b8ae30b0608aa04bc00d171a3dd45cf400d8b72083c5c68a4b03fe2e743568ba7001a073c7a080090396048406d80a8801b16341e7800d0016121c0f88096839f115c10441cb80421f1426a8b2c838307fc1278ba2837f01fc2e541ab96de2e5c1128b4e83530dfc0ea41a7863a180418d418983121f1c02441338266007a089c1a7047e044a0d3cb6f045e2dca025c04b030d067609081de815702ac6bd800116e5065e0cb80488337006c123819b0041062624380e102a712c4090851b02a60f3c1d4800b0311066e0538089824202220ccc47308da196428880d8814f029c1084197825e121c0de419184de23f2086c191024204bc25882390d22131c086808a8323048409782390e2102ce1528f4f04a900ae01580b314a102de2ea80b6831311bc006879e8307010c067848b12c505fe6e8823f1741025e09084bc800b025c002417d857e0012040c081000905ee2f3800482df070400240338066001206fc0df000905b655c800482d73e9400241698ab600120b3c5eb0009058e13c800482b729b400241599d0200120abca5b000905460df8004828344ac00241379c4a001209acfa1000904c65f88004825f3cac002412d9e3e0012095ce690009048629a8004823b1b6400241198dbe001208bc6dd000903ee2a3800481e7151400240d98a86001206bc541000902ae107826516d901d63e08bb704b901c62d2838a80ab001428b85130a32151c24d857101aa01c47f6807501a61adc305805480eb0cdc28c85170a2615c406a86bb067a1ae412c825f1ca61bb2038c0050a26146428b85470ae2035424d8029067a1adc1ed823a80ab03a455e8b00807b238c13888ea800f0d740c4807101ae0d74109800706fe3a4c07b4007800a39fc02a831d0e0201d406b8f09000e3a9c22685b51cfe37fc01e801a80e3035c1ae833b066e01c405580c481af001473f8055000e074c226831300f201d438080e480eb0d740c48005000e035c03c80752259035e07880f680e3084c19f80291d3900f607d8020800f39fc0cf80051cfe001c02a8317007a1c0403880d9133e0502038ce7f000e015418b803d06ba084c03880d704fd01c602a80710dc503663d2816d02b22cba03ec27d004900f6002835d007a001c02a8e7f0e020c4c816806d00f902d60368fba80b3016432080ce80fb1134072403d800a001c03e8e7f0a6a1bcc01e84b109d20f54795407d800a39fc1ae8701155e408a038c005000e39fc380807d00e2408c06c8ea880e3001408b853500e239fc07980b51e6e0e5a079c005225a10741ee80f2822f) (ReplayFast.packedGroup 6 0x6c7c28e130eb606cc2b782d8805f00c4160811900fa034401d8653003200bc020404580620b0403e80d10076194c00c80410cb202c402381671e8e00e47ba847b03ba08045a0401980620b0408c80b101e604840108019008a1734126401980620b0408c80b121d6438400c819e808b0344058804514e22ff2023c0b10612006a00cc031058204640d18018807702c401d801b0062012a01dc031058204640b580d10162059c0908021007617f4870804517fe30040ff83c507820baa022c0b10089010664b8bd308f2327201dc0310cc218ac0004035816238ec18e8035039a025201bc5cd000d00a602384b6804f12ac0cb402588761aa200fc37f1ce639d406483390ccd005e00085570b9100366f7814e800b03fc1ac86b90a1203ac07781e308c219aa000c01f0002172c00280170092009422b80e10102000e12280208003007c00280170062012400680030052009c03f86590b4a029c03e8dff0e1e0002014c03100923dcc0534003803e000c01481210b96046409a4029801a05740a74003802e0014012804908c611940c0803100061bfc06780290225000e00b800500920604018800d0006033c11a811f01a605fa001c017000a01240c080e28003000401e8051002608940d5800308ea2d5a00fc017000a026200bc011001a023c1e08017001a00ec047801f000a10b2017cdff21c1007e01d8039003d005e006808f000a00ec00b83c10859005e00680390076005c020802f001a00dc00282871f16422c01081b500ae011627d87528083003401c803b0afe056a00fc5bf0b82007a01bc121001a00ec079402f808a0104002800d005e00ec047849d010e411c1e1825d00d205340978021009a013c01b404d84ba0084026804f83521a7a026c05902c901160228005001a00ec017842c808b0034047402f807600e4017403b8302023a01cc429011d00be01c802f0076097438485ab06fe051a01dc28708e611b4288815901b219642e540398afe3d1c2398287204e01ac12e80391d9a036201cc5c100e100be0a68070801b00340c080a880330b64079400d801a00644d3908e8033001405885cb013a009200bc16b08d90036054800d016206042e5400d800a003404e804908ca0092006c005013a00940248463030202c4089823d018d001600683c1001a0014095818102d50016002800d0302111400b80190c5a02c4017841d050e05640bd805d027a05c405982b503ce07e46a1402f802e00340c0802b8782042a00cc00d0302005c002802b003203e2015c181083a00ec04e82ea805309cc0094017801a106c2d48181002e007e00f8df70bd2171200cc13d02b1005e20d81810afe3d1c0ac4005802e003400c80050e1e00bc7e54017801a00640028181002e154c014810b0e6e08dc84b4029825a01144024017801a060400b801f0b16056a00cc1810b52106c2c2801f002f10f41748df6800b005c0068181003201b420e90cf016204340888bb7016a00e4124825d000a033200cc00d0302042c0b0827e802f00346f78159027a09fc03690ce801b3d0400c80171a0e09fc01580171a0e00a400c800d009a002c679806f00c2013a037c03102bd01860058cf307ce3d048699057106a0184055404f99e637bc7a0813701da2c543a980cf00a2047c0748ba0809b37fc00b802b03860a843eb402b802e341c00c800d005609f4026402b802e00640068d07012d005e006801900563d04045810b009e00c408280ab002e0dec046806100de3aec03980cd04323a22037cf4105fa097412c8e5302350186045810b006204847a08151026e05b426e8ebb0722146c000845b092608a403040179bde3d040458121002e05441be8ffd09ba15c200bc0d1002d013e0068019005604847a082070216038402680a100de01dc26e8e3f0a36116c02780ef06390286085803101c23d042d9870309b610f422c801f0b261dac16381d480df01bc18a89a7063501be037837f034d01360858031049202aa015cf411f262f3c3e28021014202b426a8265041e2e3a00cc5a90b92161400c80310b95006600685791e8200aa006cf750019005e12081f2801b209c7a08105001a118c22e85890202005c02681c70be202042d980d501ae1f14010816f01b9005e7a08827185202fc52380cf0162057c105803d01ae01445a9400d802e051400c88271e8209fc389800d009a071c151802f022a039c2648e170a1e29943e28021162a068412381770ea5003600c871308ae00c441383b5001a3d040828c29047a124c1148107010209f2083c0cf0ac2244a00ccf41104e154c2c88e8f1d7630a40ed807704ba051401882491bde05441204017879633cc00580171d8a04847a08827020a006475041018b120b7207cc0bf019d03766ac81eb0f99035e06a81ff040a1f3206ac10101b902fe1d68c29148e190419640a7885e029a01cc10b007204340db8d72815b06bc26a8ba31aba079469a409f9bde05e204ec10d0389020e37180fa80ff00c4160407d80fa13ec05888f080fb008402ac031025d012e09783b0807f06c40c24031802200c2019c33100a900c601f80d5006200cc7a0804b013e0972025c07f01aa33cc00a8e98806700c40258083004a197c01940318062012c041803f01aa027425884c10282197c03e409d813a02b400a80310096020c06a850f0242))) (q (q (ReplayFast.packedGroup 5 0x33c2f080130bb60d7c3668675000e003c01081a50006006c07185f500021a2c00181a50036002c1b28307019e23fc0068191158a052c02940198d16000406787510ebe1fc41b2801f0032007402f401f8002000c0d2801b019e1d443a687d50fe20d9418386750d6a18bc36840198002000c0d2801b019e1d443af87f1008617742ed800f00420d941838019071a007631986d080330d0436682611299003e00181a50329003600080cf11fa064431387b6800700140ac800302f60014000800d0106001409780e106c212c428d845b03150036006800f00410036006817b01c5005e1bb836b1205002e0d1878e800b002c002800f89f60032005c1210041001609081c50002002c0908021001e378c00780050016033c50688eb0fee1bf4161400f80160484010800f033e026c16c8aa306a1003e0d182d88017048401080c309f62382002c12105dd000600c81630032000401b800e8003000400280b1011e006c018836106b2002c0cb8e950336091c0d880910041002e00080050162023c0058018801f0004885800e8017002c01881970312029c0de8f4100e6048419180d8801f02c4002808f000200c40cb8e950336055401f4005800a05a401540058032001400b800f02d22edc73a8fbb0245005e0078005003202c403b83e100f20f7c03a802b06fe054c0dd400f800a000400c80b106360dfc007807907be02bc060400f81620c6c18e835900320014000801102d20dfc00f82cf150a04fc78482c904b200740c682130171001603f81690162000400d8011003200c400b800f014e01241bf86590ca600bc1e4800503a601ec85990ab0069001600c8011000205a4007837f0062005c0248653005e196405380b1003600e404981271dbe00a400240398162000400d8019018a040c0788219000e287401a402f81620b3c54285151e12024a015c0210162000400d80110636018c05e4017802202c482a81690032003c1bf80170ca6097c7cc832f2059005e0088169001e02c482a8001003200c43df849d010e005408480650e3d003e058802e800b38ec18e400180aa006401880b100fe00042af8005002e194c03a8099211600e47cc83ab033100160188019000a00ac13e8048800b0044058908b036a41540108019019601f401880010aae157c39b805d001e43c401e81f503f20784087801318aa312462f8bcb04e2089418d831d05962edc23b82d9000a373a007c01101624154047807d0062348c7f8841d093a003c0b8880b08ee35140f38d80805f0c6c03180e48033004401880f3008a00c4160811900fa034401d8653003201048758377023a02c40908021005e) (ReplayFast.packedGroup 4 0x3e0008005000e173449f89630a5e033c30a800d0042000c02185dd0a4242bc1a587dd21ba233c705892d12061b3c5208139129d0036001809f0329002600080cf0c2a03d2003c003034a006c1d880050002001c0d280030962003400a84e70d26169c0078009120217d4009400f800a00342588003034a00542738693001d005600083dd0b52004e0448026801f000400380cf00060ab43ee8e0b21022552006c0a300020e1c37180010006069400680890b96009a006c005070e028c00686b70962000c1b0851b001e1b3401180b71e2a3c1438f80f70aa21c9a007c0010962174c7968f430265003600385f51202002600181a50036068c00380850d0624f2003c00f004200340038003034a006c2fa80e2800f0e1c0078021001a002415881a50d06001c1c2835f09621adc00180130aca19e425d80050a3604a4221806709d60054742401389621a0c005c005000e0d7c35b80030252016c7544009800a000400980cf000609d41b281a500360c1c1eb87610f9e0e1c00780210962003435b800b05621a0c28d831701b6192c2dc80090ba63cb4304400986c2074436680091b5a1dac2ae802d1cc9002e2ed800b20ee00360008005070e020a005c0010006069400d800b0086033c2ee8387001a1b8c0a18910801b000400180190086)) (q (ReplayFast.packedGroup 3 0x10c00580cf0bba05244fa87f30f9e0022006c0010022001c00180cf0016010c3cc8e63014a23fc484834903f9002e0008003000e37bc00d84fb0042002c08b8043019e26240068911026e3bb405d83a712b900360008005000e002c08b89890a5e033c30a8003008610ec0798033090a12c44fa82a90fe624ec37c837b08fa0f441a98e6301be019a005c00501f5001e0008005001a008400180070086033c4b186150a5e1734007896b0d6e004c3f986f9004a2b041e880bb1cca3c541b082670962037c097815701fa146c033802d1d7e0b442b2800a80270004002800d0042001c0678e510d9e0d8c00b8ee5129d) (ReplayFast.packedGroup 1 0x1000a002400180430016148400380cf0bba37bc00d84fb0042036c07984b10f32398c019851b014a251421c834908a50026000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25818 : (runProg 6 (evenMask 217) (s25818,get4 s25818 0) p25818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3982 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1006 20),Z5542,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1827 44),(R Z7112 u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2779⟩,⟨⟨(R Z163 u8 8),Z4370,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z6304 u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,(R (R Z7410 u64 64) u80 80),Z2001,Z2001⟩,Z2990⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4772 u8 8) u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u60 Z1429 60),Z6676,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7512,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3351⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4874 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6834,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z7654 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5700,Z1098,Z1098⟩,⟨Z1851,Z7212,Z1851,Z1851⟩,Z2820⟩,⟨⟨(R u65 Z239 65),Z4519,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,Z6396,Z1347,Z1347⟩,⟨(R Z2056 u8 8),(R Z7438 u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u60 Z3054 60)⟩,⟨⟨Z542,(R (R Z4807 u8 8) u72 72),Z542,Z542⟩,⟨(R u29 Z1469 29),Z6753,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z7537,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3427⟩,⟨⟨(R Z776 u77 77),Z4933,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6870,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),Z5988,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z7315,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2859⟩,⟨⟨(R Z321 u8 8),Z4599,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1388,(R Z6464 u88 88),Z1388,Z1388⟩,⟨(R u106 Z2172 106),(R Z7464 u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z561,(R (R Z4828 u8 8) u72 72),Z561,Z561⟩,⟨Z1500,(R Z6789 u80 80),Z1500,Z1500⟩,⟨Z2469,(R Z7567 u88 88),Z2469,Z2469⟩,Z3540⟩,⟨⟨Z927,(R Z4983 u103 103),Z927,Z927⟩,⟨(R u106 Z1749 106),Z7004,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2666,Z7754,Z2666,Z2666⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4195,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z6128,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,Z7375,Z1960,Z1960⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6548,Z1413,Z1413⟩,⟨Z2232,Z7495,Z2232,Z2232⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z579,(R (R Z4850 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6810,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2513 113),Z7625,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩,⟨⟨(R u20 Z990 20),Z5047,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1801,(R Z7083 u88 88),Z1801,Z1801⟩,⟨Z2750,Z7810,Z2750,Z2750⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3994 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1011 20),(R Z5560 u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1831,(R Z7169 u64 64),Z1831,Z1831⟩,Z2783⟩,⟨⟨(R Z189 u72 72),Z4414,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1307,(R Z6332 u80 80),Z1307,Z1307⟩,⟨Z2032,(R Z7417 u80 80),Z2032,Z2032⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z513,(R (R (R Z4776 u8 8) u72 72) u103 103),Z513,Z513⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6708 u64 64),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2299 45),Z7517,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1620,Z6840,Z1620,Z1620⟩,⟨(R u113 Z2554 113),(R Z7661 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z5763 u103 103),Z1111,Z1111⟩,⟨Z1860,(R Z7293 u80 80),Z1860,Z1860⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R Z270 u8 8),Z4546,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,Z6412,Z1354,Z1354⟩,⟨Z2073,(R Z7447 u80 80),Z2073,Z2073⟩,(R u60 Z3061 60)⟩,⟨⟨Z546,(R (R Z4813 u8 8) u72 72),Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),Z6769,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z7543,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨Z796,Z4957,Z796,Z796⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6876,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z7703,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z6008,Z1158,Z1158⟩,⟨Z1937,Z7326,Z1937,Z1937⟩,(R Z2865 u64 64)⟩,⟨⟨Z343,Z4614,Z343,Z343⟩,⟨Z1394,(R Z6484 u88 88),Z1394,Z1394⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z7479 u80 80),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨Z565,(R (R Z4833 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1505 29),(R Z6794 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7572 u88 88),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3566⟩,⟨⟨(R Z933 u84 84),Z4996,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1753 106),Z7059,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7770,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4215,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,Z6184,Z1205,Z1205⟩,⟨Z1969,(R Z7397 u64 64),Z1969,Z1969⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z486 78),(R (R Z4739 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1417 60),Z6580,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2237 u108 108),Z7499,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u44 Z583 44),(R (R Z4855 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1556 29),(R Z6817 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z7635 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨(R u20 Z994 20),(R Z5239 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1814 u103 103),Z7087,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2763,Z7835,Z2763,Z2763⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4002 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,Z5608,Z1065,Z1065⟩,⟨(R u44 Z1835 44),(R Z7188 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2787⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4450,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1331,Z6352,Z1331,Z1331⟩,⟨Z2038,(R (R Z7423 u80 80) u88 88),Z2038,Z2038⟩,Z3041⟩,⟨⟨Z522,(R (R Z4782 u8 8) u72 72),Z522,Z522⟩,⟨Z1451,Z6734,Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z7522,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨Z729,(R (R Z4894 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1630 u64 64),(R Z6847 u64 64),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2558 113),(R Z7674 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5781,Z1119,Z1119⟩,⟨Z1867,(R (R Z7306 u64 64) u80 80),Z1867,Z1867⟩,Z2843⟩,⟨⟨(R u78 Z290 78),Z4566,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1360,Z6432,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7453 u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z551,(R (R Z4817 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1488 93),(R Z6779 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z7553,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4967,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6944 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z7725,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨Z1186,Z6024,Z1186,Z1186⟩,⟨Z1947,(R (R Z7342 u64 64) u88 88),Z1947,Z1947⟩,Z2869⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4636 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1405,Z6504,Z1405,Z1405⟩,⟨(R u44 Z2197 44),(R (R Z7485 u64 64) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z570,(R (R Z4839 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1528 93),Z6798,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z7582,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨Z962,Z5010,Z962,Z962⟩,⟨Z1765,(R Z7069 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z7783,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1212 20),Z6244,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1975 u110 110),(R Z7401 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u20 Z1421 20),Z6608,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2241,(R Z7503 u88 88),Z2241,Z2241⟩,Z3320⟩,⟨⟨Z594,(R (R Z4862 u8 8) u72 72),Z594,Z594⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6821 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,(R Z7640 u88 88),Z2522,Z2522⟩,Z3639⟩,⟨⟨(R u20 Z998 20),(R Z5288 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1819,Z7092,Z1819,Z1819⟩,⟨Z2770,(R Z7848 u64 64),Z2770,Z2770⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z5654,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z7206,Z1845,Z1845⟩,Z2797⟩,⟨⟨(R u65 Z226 65),Z4490,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z6380,Z1337,Z1337⟩,⟨(R Z2052 u8 8),(R (R Z7428 u80 80) u88 88),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z536,(R (R Z4802 u8 8) u72 72),Z536,Z536⟩,⟨(R (R Z1463 u84 84) u124 124),Z6742,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z7533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4925,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1645,(R Z6855 u64 64),Z1645,Z1645⟩,⟨(R u49 Z2579 49),(R Z7678 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4035 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5824 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z7310,Z1871,Z1871⟩,Z2850⟩,⟨⟨(R Z296 u72 72),Z4582,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1382,(R Z6448 u64 64),Z1382,Z1382⟩,⟨(R u109 Z2122 109),(R Z7459 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z557,(R (R Z4822 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1493 93),(R Z6783 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z7559,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4975,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1734 u42 42),Z6965,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2628,Z7736,Z2628,Z2628⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R Z6056 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1953,(R Z7352 u64 64),Z1953,Z1953⟩,Z2877⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6524,Z1409,Z1409⟩,⟨Z2215,Z7490,Z2215,Z2215⟩,Z3304⟩,⟨⟨(R u44 Z575 44),(R (R Z4844 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6803,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2509 113),Z7606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨(R Z984 u84 84),(R Z5031 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,(R Z7078 u80 80),Z1789,Z1789⟩,⟨Z2731,(R Z7793 u64 64),Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4331,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z6272,Z1254,Z1254⟩,⟨Z1987,(R Z7406 u80 80),Z1987,Z1987⟩,(R u106 Z2978 106)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R (R Z4749 u8 8) u72 72),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1425,Z6660,Z1425,Z1425⟩,⟨(R u44 Z2251 44),(R Z7508 u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3335⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z6828 u64 64) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R Z7644 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3645⟩,⟨⟨(R u20 Z1002 20),Z5471,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1823 44),Z7101,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2774,(R (R Z3974 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3983 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1007 20),(R Z5543 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1828,(R (R Z7117 u64 64) u88 88),Z1828,Z1828⟩,Z2780⟩,⟨⟨Z176,Z4374,Z176,Z176⟩,⟨(R u93 Z1292 93),(R Z6312 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,(R (R Z7411 u80 80) u88 88),Z2003,Z2003⟩,(R u106 Z2991 106)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R Z4773 u8 8) u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u20 Z1430 20),Z6680,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z7513,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,Z3352⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1593 93),Z6837,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z7655 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4015 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5715,Z1107,Z1107⟩,⟨Z1854,Z7213,Z1854,Z1854⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R Z244 u77 77),Z4530,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,(R Z6400 u64 64),Z1348,Z1348⟩,⟨Z2067,(R Z7442 u80 80),Z2067,Z2067⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z543,(R (R Z4808 u8 8) u72 72),Z543,Z543⟩,⟨(R u29 Z1470 29),(R Z6764 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z7540,Z2382,Z2382⟩,Z3460⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨(R (R Z1658 u80 80) u88 88),Z6872,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5992,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z7316,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z323 u8 8),Z4606,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R Z6472 u88 88),Z1391,Z1391⟩,⟨(R u106 Z2182 106),(R Z7466 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z562,(R (R Z4829 u8 8) u72 72),Z562,Z562⟩,⟨(R u29 Z1501 29),(R Z6791 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2482 u108 108) u110 110),(R Z7568 u88 88),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3542⟩,⟨⟨(R Z930 u84 84),Z4985,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1750,Z7029,Z1750,Z1750⟩,⟨(R Z2675 u124 124),(R Z7758 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z6136,Z1200,Z1200⟩,⟨Z1962,Z7386,Z1962,Z1962⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z455 u77 77),(R (R Z4736 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,Z6552,Z1414,Z1414⟩,⟨Z2233,Z7496,Z2233,Z2233⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1553,Z6812,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z7629 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩,⟨⟨(R u20 Z991 20),Z5049,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1811,Z7084,Z1811,Z1811⟩,⟨Z2754,(R Z7811 u64 64),Z2754,Z2754⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3995 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1013 20),(R Z5562 u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u44 Z1832 44),(R Z7173 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2784⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4422,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1327,(R Z6336 u80 80),Z1327,Z1327⟩,⟨Z2033,(R Z7419 u80 80),Z2033,Z2033⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z517,(R (R Z4778 u8 8) u72 72),Z517,Z517⟩,⟨Z1440,(R Z6712 u64 64),Z1440,Z1440⟩,⟨(R u45 Z2305 45),Z7518,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3375⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z4889 u8 8) u72 72),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1623,Z6842,Z1623,Z1623⟩,⟨(R u113 Z2555 113),(R Z7662 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5764 u103 103),Z1114,Z1114⟩,⟨Z1863,(R Z7296 u80 80),Z1863,Z1863⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u78 Z281 78),Z4547,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1355,Z6416,Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z7449 u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z547,(R (R Z4814 u8 8) u72 72),Z547,Z547⟩,⟨(R u93 Z1484 93),Z6773,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7544,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3471⟩,⟨⟨(R Z802 u8 8),(R Z4958 u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6877 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z7706,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,Z6012,Z1161,Z1161⟩,⟨Z1943,Z7330,Z1943,Z1943⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z347 u72 72),Z4615,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,(R Z6488 u88 88),Z1395,Z1395⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7481 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3208 u110 110)⟩,⟨⟨Z566,(R (R Z4834 u8 8) u72 72),Z566,Z566⟩,⟨(R u29 Z1507 29),Z6795,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),(R Z7575 u88 88),(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,Z3568⟩,⟨⟨Z934,Z4998,Z934,Z934⟩,⟨(R u106 Z1755 106),Z7062,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7771,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1206 20),(R Z6185 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1971 u110 110),(R Z7398 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u113 Z2927 113)⟩,⟨⟨Z488,(R (R Z4740 u8 8) u72 72),Z488,Z488⟩,⟨(R u20 Z1418 20),Z6588,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2238 u108 108),(R Z7500 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3317⟩,⟨⟨(R u44 Z584 44),(R (R Z4857 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6818 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),(R Z7637 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨(R u20 Z995 20),(R Z5250 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1815,Z7089,Z1815,Z1815⟩,⟨Z2764,(R Z7839 u64 64),Z2764,Z2764⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4003 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z5615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),(R Z7191 u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u63 Z2789 63)⟩,⟨⟨(R u1 Z195 1),Z4455,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,(R Z6356 u88 88),Z1333,Z1333⟩,⟨Z2044,(R (R Z7424 u80 80) u88 88),Z2044,Z2044⟩,Z3045⟩,⟨⟨Z531,(R (R Z4799 u8 8) u72 72),Z531,Z531⟩,⟨(R Z1460 u84 84),Z6735,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2320 109),Z7523,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3386⟩,⟨⟨Z747,(R (R Z4896 u8 8) u72 72),Z747,Z747⟩,⟨(R Z1631 u64 64),Z6848,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2574,(R Z7675 u88 88),Z2574,Z2574⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4031 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1120,(R Z5794 u103 103),Z1120,Z1120⟩,⟨(R Z1868 u108 108),Z7307,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2844⟩,⟨⟨(R u78 Z291 78),Z4567,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1363,Z6436,Z1363,Z1363⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7455 u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z554,(R (R (R Z4818 u8 8) u72 72) u103 103),Z554,Z554⟩,⟨(R u93 Z1489 93),(R Z6780 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7554,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4970,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6948,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z7732 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R Z6028 u64 64),Z1187,Z1187⟩,⟨Z1948,Z7344,Z1948,Z1948⟩,Z2871⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4674,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,Z6512,Z1406,Z1406⟩,⟨(R u44 Z2198 44),(R Z7486 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z571,(R (R Z4840 u8 8) u72 72),Z571,Z571⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6800,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2506 113),Z7586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨Z979,(R Z5021 u103 103),Z979,Z979⟩,⟨Z1786,(R (R Z7070 u80 80) u88 88),Z1786,Z1786⟩,⟨(R u113 Z2713 113),Z7785,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1214 20),(R Z6248 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1976 u110 110),(R Z7402 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2942⟩,⟨⟨(R u106 Z495 106),(R (R Z4745 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6620,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u44 Z2247 44),(R Z7504 u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3321⟩,⟨⟨Z599,(R (R Z4863 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1567 29),(R Z6823 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z7641 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩,⟨⟨(R u20 Z999 20),Z5425,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1820 44),Z7093,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2771,(R Z7851 u64 64),Z2771,Z2771⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4011 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R Z5664 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z7207,Z1847,Z1847⟩,(R u63 Z2807 63)⟩,⟨⟨(R u65 Z227 65),Z4494,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z6384,Z1343,Z1343⟩,⟨(R Z2053 u8 8),(R (R Z7429 u80 80) u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R Z3049 u124 124)⟩,⟨⟨Z537,(R (R Z4803 u8 8) u72 72),Z537,Z537⟩,⟨(R (R Z1464 u84 84) u124 124),Z6748,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7534,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3417⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4929 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6857,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z7680 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),Z5976,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),Z7311,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2852⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨Z1383,(R Z6452 u88 88),Z1383,Z1383⟩,⟨(R u109 Z2128 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z558,(R (R Z4824 u8 8) u72 72),Z558,Z558⟩,⟨(R u93 Z1495 93),(R Z6784 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z7562,Z2435,Z2435⟩,Z3524⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨Z1735,(R Z6971 u88 88),Z1735,Z1735⟩,⟨(R u60 Z2645 60),(R Z7740 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z6084,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,Z7362,Z1954,Z1954⟩,Z2878⟩,⟨⟨(R u65 Z440 65),Z4687,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6528,Z1410,Z1410⟩,⟨Z2229,Z7491,Z2229,Z2229⟩,Z3305⟩,⟨⟨Z576,(R (R Z4845 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1533 93),(R Z6806 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z7618,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩,⟨⟨(R Z985 u84 84),(R Z5032 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1791,(R Z7080 u80 80),Z1791,Z1791⟩,⟨Z2734,Z7803,Z2734,Z2734⟩,Z3868⟩⟩,⟨⟨⟨Z139,(R Z4339 u103 103),Z139,Z139⟩,⟨(R u29 Z1255 29),(R Z6292 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,(R Z7407 u80 80),Z1996,Z1996⟩,Z2979⟩,⟨⟨(R u106 Z500 106),(R (R Z4769 u8 8) u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1426 60),Z6664,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7509 u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3337⟩,⟨⟨(R Z615 u108 108),(R (R Z4870 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1581 93),Z6829,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R Z7646 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3647⟩,⟨⟨(R u20 Z1003 20),(R Z5524 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1824,(R Z7106 u64 64),Z1824,Z1824⟩,Z2775,(R (R Z3975 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3990 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1008 20),Z5545,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1829 44),Z7143,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2781⟩,⟨⟨Z182,Z4386,Z182,Z182⟩,⟨(R u93 Z1293 93),(R Z6316 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z7412 u80 80),Z2030,Z2030⟩,(R Z2994 u124 124)⟩,⟨⟨(R u106 Z505 106),(R (R Z4774 u8 8) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6681,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2297 45),Z7514,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1604 u127 127),(R Z6838 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2552 113),(R Z7658 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4016 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5753 u103 103),Z1108,Z1108⟩,⟨Z1856,(R Z7227 u88 88),Z1856,Z1856⟩,(R Z2835 u127 127)⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨Z1349,(R Z6404 u88 88),Z1349,Z1349⟩,⟨Z2068,(R Z7444 u80 80),Z2068,Z2068⟩,(R u60 Z3056 60)⟩,⟨⟨Z544,(R (R Z4809 u8 8) u72 72),Z544,Z544⟩,⟨(R u29 Z1473 29),Z6765,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z7541,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3462⟩,⟨⟨Z784,Z4955,Z784,Z784⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z7689,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5996,Z1154,Z1154⟩,⟨Z1924,Z7317,Z1924,Z1924⟩,(R Z2862 u64 64)⟩,⟨⟨(R Z325 u8 8),Z4607,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1392,(R Z6476 u88 88),Z1392,Z1392⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R Z7467 u64 64) u80 80),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,(R Z3183 u61 61)⟩,⟨⟨Z563,(R (R (R Z4830 u8 8) u72 72) u103 103),Z563,Z563⟩,⟨(R u29 Z1502 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R Z7569 u88 88),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,Z3563⟩,⟨⟨(R Z931 u84 84),Z4991,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,Z7039,Z1751,Z1751⟩,⟨(R (R Z2676 u84 84) u124 124),Z7761,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4202,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1202 20),Z6148,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1963,Z7390,Z1963,Z1963⟩,Z2893⟩,⟨⟨Z459,(R (R Z4737 u8 8) u72 72),Z459,Z459⟩,⟨(R u20 Z1415 20),(R Z6568 u64 64),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,Z7497,Z2235,Z2235⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u44 Z581 44),(R (R Z4853 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1554 29),Z6813,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z7633 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R u20 Z992 20),Z5052,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1812 u103 103),Z7085,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2757,(R Z7816 u64 64),Z2757,Z2757⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3998 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5572,Z1042,Z1042⟩,⟨(R u44 Z1833 44),Z7174,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2785⟩,⟨⟨(R Z191 u84 84),Z4426,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1329,(R Z6344 u80 80),Z1329,Z1329⟩,⟨Z2035,(R Z7421 u80 80),Z2035,Z2035⟩,(R u60 Z3009 60)⟩,⟨⟨Z518,(R (R Z4779 u8 8) u72 72),Z518,Z518⟩,⟨Z1442,Z6718,Z1442,Z1442⟩,⟨(R (R u45 Z2312 45) u61 61),Z7519,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3378⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z4890 u8 8) u72 72),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R Z1628 u64 64),Z6843,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),(R Z7663 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4025 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5774,Z1116,Z1116⟩,⟨(R Z1865 u108 108),(R Z7298 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2840⟩,⟨⟨(R u78 Z282 78),Z4555,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1356,Z6420,Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7451 u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z548,(R (R Z4815 u8 8) u72 72),Z548,Z548⟩,⟨(R u93 Z1485 93),Z6774,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R Z7545 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3472⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6935 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z7707,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z6016,Z1167,Z1167⟩,⟨Z1945,(R Z7334 u88 88),Z1945,Z1945⟩,Z2867⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4627 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R (R Z6492 u64 64) u88 88),Z1396,Z1396⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z7482 u64 64) u80 80),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R Z3209 u110 110)⟩,⟨⟨Z567,(R (R Z4836 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1509 29),Z6796,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z7576 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩,⟨⟨Z936,Z5003,Z936,Z936⟩,⟨(R u106 Z1756 106),Z7066,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7774,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4223 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1208 20),(R Z6188 u88 88),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1972 u110 110),(R (R Z7399 u80 80) u88 88),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u106 Z489 106),(R (R Z4741 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1419,Z6596,Z1419,Z1419⟩,⟨(R Z2239 u108 108),(R Z7501 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3318⟩,⟨⟨(R u44 Z585 44),(R (R Z4859 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1564 29),(R Z6819 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z7638 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨(R u20 Z996 20),Z5268,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1817 u103 103),Z7090,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2768,Z7844,Z2768,Z2768⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4006 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z5645,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R Z7200 u80 80),Z1837,Z1837⟩,(R u63 Z2795 63)⟩,⟨⟨(R u1 Z206 1),Z4463,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1335,Z6368,Z1335,Z1335⟩,⟨Z2047,(R (R Z7425 u80 80) u88 88),Z2047,Z2047⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z533,(R (R Z4800 u8 8) u72 72),Z533,Z533⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6736 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7525,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3388⟩,⟨⟨Z748,(R (R Z4899 u8 8) u72 72),Z748,Z748⟩,⟨(R Z1632 u64 64),Z6850,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2575,(R Z7676 u88 88),Z2575,Z2575⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4032 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z5802,Z1131,Z1131⟩,⟨(R Z1869 u108 108),(R Z7308 u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2846⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨Z1370,Z6440,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7456 u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z555,(R (R Z4820 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1490 93),(R (R Z6781 u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z7555,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z6950,Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z7733,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,Z6048,Z1192,Z1192⟩,⟨Z1950,Z7347,Z1950,Z1950⟩,Z2872⟩,⟨⟨(R u1 Z408 1),Z4676,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z6516,Z1407,Z1407⟩,⟨(R u44 Z2199 44),(R (R Z7488 u64 64) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u44 Z572 44),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1530 93),Z6801,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z7587 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨Z980,Z5024,Z980,Z980⟩,⟨Z1787,(R Z7073 u80 80),Z1787,Z1787⟩,⟨(R u113 Z2719 113),(R Z7786 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,Z6252,Z1216,Z1216⟩,⟨Z1983,(R Z7403 u80 80),Z1983,Z1983⟩,Z2946⟩,⟨⟨(R u78 Z496 78),(R (R Z4746 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1423 60),Z6624,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7506 u88 88),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3323⟩,⟨⟨Z605,(R (R Z4864 u8 8) u72 72),Z605,Z605⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6824 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2527 49),(R (R Z7642 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3642⟩,⟨⟨(R u20 Z1000 20),Z5433,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1821,(R Z7094 u64 64),Z1821,Z1821⟩,Z2772,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z5666,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z7209,Z1848,Z1848⟩,Z2810⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z6388,Z1344,Z1344⟩,⟨(R Z2054 u8 8),(R (R Z7430 u80 80) u88 88),(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z539,(R (R Z4804 u8 8) u72 72),Z539,Z539⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6749 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z7535,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3422⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4931,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1655 u80 80),Z6858,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R Z7683 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),Z5980,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z7312,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2853⟩,⟨⟨Z315,Z4584,Z315,Z315⟩,⟨Z1384,(R Z6456 u88 88),Z1384,Z1384⟩,⟨(R u106 Z2170 106),(R Z7462 u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3158⟩,⟨⟨Z559,(R (R Z4826 u8 8) u72 72),Z559,Z559⟩,⟨(R u93 Z1497 93),(R Z6785 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2453 44),Z7564,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3528⟩,⟨⟨(R u20 Z894 20),Z4980,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1736 u42 42),(R Z6973 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7742,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z6120,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,Z7364,Z1956,Z1956⟩,Z2880⟩,⟨⟨(R u65 Z441 65),Z4702,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z6532 u64 64),Z1411,Z1411⟩,⟨Z2230,Z7492,Z2230,Z2230⟩,Z3306⟩,⟨⟨Z577,(R (R Z4847 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6807,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2511 113),Z7621,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩,⟨⟨(R Z986 u84 84),(R Z5034 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,(R (R Z7081 u64 64) u80 80),Z1799,Z1799⟩,⟨Z2748,Z7804,Z2748,Z2748⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4356,Z141,Z141⟩,⟨(R u93 Z1281 93),(R Z6296 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,(R Z7408 u80 80),Z1998,Z1998⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z501 106),(R (R Z4770 u8 8) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u20 Z1427 20),Z6668,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7510 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3339⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4871 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z6831,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩,⟨⟨(R u20 Z1004 20),Z5526,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1825,(R Z7107 u88 88),Z1825,Z1825⟩,Z2776,(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3991 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z5547,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1830,Z7165,Z1830,Z1830⟩,Z2782⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4402,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1304,(R Z6328 u80 80),Z1304,Z1304⟩,⟨Z2031,(R Z7415 u80 80),Z2031,Z2031⟩,Z2999⟩,⟨⟨Z512,(R (R Z4775 u8 8) u72 72),Z512,Z512⟩,⟨(R u60 Z1432 60),Z6684,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),Z7516,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1606,Z6839,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩⟩,⟨⟨⟨Z35,(R (R (R Z4018 u8 8) u72 72) u103 103),Z35,Z35⟩,⟨Z1109,(R Z5762 u103 103),Z1109,Z1109⟩,⟨Z1857,Z7285,Z1857,Z1857⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4539,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1353,Z6408,Z1353,Z1353⟩,⟨Z2070,(R Z7445 u80 80),Z2070,Z2070⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z545,(R (R Z4811 u8 8) u72 72),Z545,Z545⟩,⟨(R u29 Z1477 29),Z6768,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7542,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3464⟩,⟨⟨Z787,Z4956,Z787,Z787⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6875,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z7691,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z6000,Z1155,Z1155⟩,⟨Z1936,Z7318,Z1936,Z1936⟩,(R Z2864 u64 64)⟩,⟨⟨Z340,Z4608,Z340,Z340⟩,⟨Z1393,(R Z6480 u88 88),Z1393,Z1393⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z7477 u80 80),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,Z3195⟩,⟨⟨Z564,(R (R Z4832 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1504 29),Z6793,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z7570 u88 88),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,Z3564⟩,⟨⟨(R Z932 u84 84),(R Z4994 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1752 106),Z7054,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2677 u84 84),(R Z7762 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,Z6156,Z1203,Z1203⟩,⟨Z1966,(R Z7394 u64 64),Z1966,Z1966⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R (R Z4738 u8 8) u72 72),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1416,Z6572,Z1416,Z1416⟩,⟨(R Z2236 u108 108),Z7498,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z582,(R (R Z4854 u8 8) u72 72),Z582,Z582⟩,⟨(R u29 Z1555 29),Z6815,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R Z7634 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u20 Z993 20),(R Z5227 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1813 u103 103),Z7086,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2762,Z7833,Z2762,Z2762⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3999 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z5587,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z7177,Z1834,Z1834⟩,Z2786⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4431,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1330,(R (R Z6348 u64 64) u80 80),Z1330,Z1330⟩,⟨Z2036,(R (R Z7422 u64 64) u80 80),Z2036,Z2036⟩,(R u63 Z3018 63)⟩,⟨⟨Z519,(R (R Z4780 u8 8) u72 72),Z519,Z519⟩,⟨Z1445,Z6725,Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z7520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩,⟨⟨Z724,(R (R Z4892 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1629 u64 64),Z6846,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2557 113),(R Z7673 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4027 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1117,Z5777,Z1117,Z1117⟩,⟨(R Z1866 u108 108),(R Z7305 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2841⟩,⟨⟨Z283,(R Z4560 u103 103),Z283,Z283⟩,⟨Z1358,Z6428,Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7452 u64 64) u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u60 Z3067 60)⟩,⟨⟨Z550,(R (R Z4816 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1486 93),(R Z6778 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7552,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4962,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6938 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z7718,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,⟨Z1172,Z6020,Z1172,Z1172⟩,⟨Z1946,(R Z7341 u88 88),Z1946,Z1946⟩,Z2868⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4628 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,Z6500,Z1402,Z1402⟩,⟨Z2189,(R Z7484 u80 80),Z2189,Z2189⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u44 Z569 44),(R (R Z4838 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1527 93),Z6797,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3574⟩,⟨⟨(R u20 Z941 20),Z5006,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1761,(R Z7068 u80 80),Z1761,Z1761⟩,⟨(R u49 Z2682 49),Z7782,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4239,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1210,(R Z6232 u64 64),Z1210,Z1210⟩,⟨(R Z1974 u110 110),(R Z7400 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z491 78),(R (R Z4742 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1420 60),(R Z6600 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),(R Z7502 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3319⟩,⟨⟨Z593,(R (R (R Z4860 u8 8) u72 72) u103 103),Z593,Z593⟩,⟨(R u29 Z1565 29),(R Z6820 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z7639 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩,⟨⟨(R u20 Z997 20),(R Z5269 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1818,Z7091,Z1818,Z1818⟩,⟨Z2769,Z7846,Z2769,Z2769⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4007 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z5653,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),(R Z7203 u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,Z6372,Z1336,Z1336⟩,⟨Z2051,(R (R Z7426 u80 80) u88 88),Z2051,Z2051⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z534,(R (R Z4801 u8 8) u72 72),Z534,Z534⟩,⟨(R Z1462 u124 124),Z6739,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z7531,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3390⟩,⟨⟨Z750,Z4922,Z750,Z750⟩,⟨Z1639,Z6851,Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4034 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R Z5823 u103 103),Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z7309,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2847⟩,⟨⟨(R u78 Z293 78),Z4575,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,Z6444,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R Z7457 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z556,(R (R Z4821 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z6782 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z7556 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1733 u42 42),Z6951,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2617 113),Z7735,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4091 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z6052,Z1193,Z1193⟩,⟨Z1951,Z7351,Z1951,Z1951⟩,Z2874⟩,⟨⟨(R u1 Z420 1),Z4679,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1408,Z6520,Z1408,Z1408⟩,⟨Z2209,(R Z7489 u88 88),Z2209,Z2209⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u44 Z574 44),(R (R Z4843 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1531 93),Z6802,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z7591,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨(R Z983 u84 84),(R Z5030 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,(R Z7074 u80 80),Z1788,Z1788⟩,⟨(R u113 Z2726 113),Z7789,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1219 20),Z6260,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1984,(R Z7405 u80 80),Z1984,Z1984⟩,(R u60 Z2959 60)⟩,⟨⟨(R u78 Z497 78),(R (R Z4747 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u20 Z1424 20),Z6656,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7507 u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3333⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4866 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6826 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),(R Z7643 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩,⟨⟨(R u20 Z1001 20),Z5441,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1822,(R Z7095 u88 88),Z1822,Z1822⟩,Z2773,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4013 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5667,Z1095,Z1095⟩,⟨Z1850,Z7211,Z1850,Z1850⟩,Z2817⟩,⟨⟨(R u65 Z233 65),Z4516,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,Z6392,Z1345,Z1345⟩,⟨(R Z2055 u8 8),(R (R Z7432 u80 80) u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R Z3051 u127 127)⟩,⟨⟨Z541,(R (R (R Z4805 u8 8) u72 72) u103 103),Z541,Z541⟩,⟨(R u29 Z1468 29),(R Z6752 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z7536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3424⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4932,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6869,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4043 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R Z5984 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z7314,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2856⟩,⟨⟨Z320,(R Z4592 u103 103),Z320,Z320⟩,⟨Z1385,(R Z6460 u88 88),Z1385,Z1385⟩,⟨(R u106 Z2171 106),(R Z7463 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z560,(R (R Z4827 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6787 u80 80),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2459 u64 64),(R Z7566 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3531⟩,⟨⟨Z908,Z4981,Z908,Z908⟩,⟨(R Z1737 u42 42),Z6987,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2660,Z7743,Z2660,Z2660⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4194,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),(R Z6124 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z7371,Z1957,Z1957⟩,Z2883⟩,⟨⟨(R u65 Z446 65),Z4714,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6536,Z1412,Z1412⟩,⟨Z2231,Z7493,Z2231,Z2231⟩,Z3310⟩,⟨⟨(R u44 Z578 44),(R (R Z4849 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1535 93),Z6808,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z7622 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩,⟨⟨Z988,Z5043,Z988,Z988⟩,⟨Z1800,Z7082,Z1800,Z1800⟩,⟨Z2749,Z7808,Z2749,Z2749⟩,Z3874⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4362,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1286 93),(R Z6300 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,(R Z7409 u80 80),Z1999,Z1999⟩,(R u106 Z2989 106)⟩,⟨⟨(R u78 Z502 78),(R (R Z4771 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6672 u64 64),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7511 u64 64) u88 88),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3341⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4872 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z6833,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z7652 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩,⟨⟨(R u20 Z1005 20),Z5532,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1826 44),(R Z7110 u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2778,(R (R Z3981 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25818 ok25818)
