import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 7969732112650693017622) (lf 57349)) (node (lf 31338833158153) (lf 98965710602280) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 810743596075876398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 1130533260654116912) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 3219847) (lf 972867685371740196) (lf 1122313)) (node (lf 131403519221927) (lf 1008916277358231624) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852041) (lf 7896071254737473241142) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 8707529810309797806088) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433743) (lf 89620667334684) (lf 9076861030542101807152) (lf 1433743)) (node (lf 93091568025198314593222676) (lf 7379517370382741323804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 1008916276016054344) (lf 16309182611) (lf 16309182611)) (node (lf 65427854778423) (lf 9076464693983683182604) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1286173) (lf 1008906378532118582) (lf 1108015258624950352) (lf 1286173)) (node (lf 532537) (lf 963870381587218472) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 1130533258238197772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 9076545759876487626766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1062931982679932950) (lf 1335435)) (node (lf 26941055082509) (lf 918828891647868972) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 864786794288775214) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 138001863278660) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 89620667826204) (lf 792724799251415078) (lf 13624270987)) (node (lf 35737416622125) (lf 1080981567977685078) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663115) (lf 1080963973643927606) (lf 1663115) (lf 1663115)) (node (lf 7584210993) (lf 6494001586253917896712) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 100066497314856) (lf 1062950674377605176) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 900805693018800156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 1080976069077368908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 958521) (lf 6789149493632830849036) (lf 958521) (lf 958521))) (node (node (lf 532509) (lf 918844280247222307) (lf 532509) (lf 532509)) (node (lf 1548467) (lf 1144024264971190312) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1130494775867523092) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 1153003977911222292) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 1153012775078117412) (lf 9463472261)) (node (lf 103915728511117) (lf 95667176308782) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026932878649893058) (lf 1144009971320455214) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943787) (lf 138004547862608) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 109960827043907) (lf 972868784883367974) (lf 112709673787525)) (node (lf 132504104607919) (lf 963856087935942684) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960629957) (lf 7896125303430559924288) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986896947) (lf 8707691939896383438856) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 878307491996762156) (lf 7969885260326791331908) (lf 1237015)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270018969750) (lf 1144037459111149664) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69826975227967) (lf 1153022669072302092) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88255274414894044026257412) (lf 123151745450051) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 17181712604) (lf 1130534358420930582) (lf 17181712604) (lf 17181712604)) (node (lf 3391789) (lf 1153018271562596372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 9002839860469435924516) (lf 1543626759)) (node (lf 61026184060943) (lf 963870385479794742) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964805) (lf 8265060178308352278580) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994218402152652) (lf 1108015258960576620) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 148435076464646) (lf 10939924604) (lf 8707746005082144538672) (lf 148435076464646)) (node (lf 16308936883) (lf 9371720694350722990108) (lf 16308936883) (lf 16308936883)) (node (lf 15973531790) (lf 9371954901322555981888) (lf 15973531790) (lf 15973531790)) (node (lf 16443654372) (lf 972852292208951304) (lf 16443654372) (lf 16443654372))) (node (node (lf 466967) (lf 95665833664558) (lf 972886377069412422) (lf 466967)) (node (lf 35737953558581) (lf 900815587817930792) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1130522262853320712) (lf 6510288969) (lf 6510288969)) (node (lf 141304291786976) (lf 1153052355886694412) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1035927981531652258) (lf 85771570970652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 9371810775139363586092) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 828753594659684379) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 972858889278717972) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 1153012774138593302) (lf 548875)) (node (lf 3288670217) (lf 112159850332200) (lf 3288670217) (lf 3288670217)) (node (lf 106115557171377) (lf 7084369475098456277038) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3441021) (lf 1107975676206120996) (lf 110510650499205)) (node (lf 131403384971431) (lf 112159850397772) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 9371810780636921724982) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 7305586267904576503816) (lf 16175194287) (lf 16175194287))) (node (node (lf 97316510998665) (lf 1008895937198424092) (lf 1153055656837546032) (lf 97316510998665)) (node (lf 99517816152213) (lf 8264961085922410414108) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 1144024264971616328) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 121506572181645) (lf 105558753960000) (lf 1153056759033544792) (lf 121506572181645)) (node (lf 105565532897460) (lf 918839882200645672) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 140754333827084) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 9002839848374808018958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1153051257046138902) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1080958478233501740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728707) (lf 900815591307804718) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 1130534361507938372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 94568939913260) (lf 1153018272770555942) (lf 42334217805837)) (node (lf 62126769446959) (lf 123154967003232) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551710789) (lf 1008906380411404342) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722499121) (lf 7969741112153366380552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 112161125400616) (lf 8707836081472738623544) (lf 1220629)) (node (lf 1499191) (lf 900805695703154716) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1080981565829988436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 7231916387398939181068) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 1080973869248479299) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 112158508154920) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130512368053829652) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 738671708118220820) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 792723699739787300) (lf 10000375941)) (node (lf 130304812884133) (lf 900818891184865332) (lf 130304812884133) (lf 130304812884133)) (node (lf 1026932878448541828) (lf 7379562419573154644020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792478797) (lf 17181925456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049477) (lf 112163273441356) (lf 9076770953051996094502) (lf 95118293049477)) (node (lf 132503030833297) (lf 1144000075715117084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 9371864829330008408128) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 963864884029186092) (lf 972885277557784644) (lf 14429642899)) (node (lf 135802505339063) (lf 8855446047466539712540) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 1130481580922486792) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544365527102) (lf 9076680866765797359628) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026919682631049378) (lf 139646433132611) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1130500274499485732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 8707691946493453205524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 882795692287361060) (lf 4764917767)) (node (lf 61026049777679) (lf 1144014370574942262) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416071) (lf 1008905279020630068) (lf 5436416071) (lf 5436416071)) (node (lf 1067481769849749676) (lf 1130538762373087342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 139647641436227) (lf 1153030368069730352) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 918844280784126024) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 140746615816200) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 172041) (lf 98966985932852) (lf 1107994367903793222) (lf 172041)) (node (lf 4362543159) (lf 819754091852234792) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 1130538755527983112) (lf 123159866687688) (lf 123159866687688)) (node (lf 1157564758318907584) (lf 1153003977508569102) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26940786663461) (lf 819740903752515612) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581247) (lf 900814491796176940) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 137999850012710) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 9002983966861419020308) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 9076626829067826954262) (lf 1204357)) (node (lf 3154485291) (lf 131951059927080) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 8264961095818015064110) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843815) (lf 1130522266074546232) (lf 843815) (lf 843815))) (node (node (lf 109960357789828) (lf 3359103) (lf 9002983975657512042532) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 112159850725452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514207752328) (lf 8855337975369133785142) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 6125057697579801018376) (lf 16040911023) (lf 16040911023))) (node (node (lf 96766755192972) (lf 89620667662364) (lf 9002893914660080746552) (lf 96766755192972)) (node (lf 134702859493557) (lf 7379562406379015110684) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 112158508220492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280234678) (lf 7305649320498383061004) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120958896808076) (lf 1008911876090257472) (lf 1153055660864077932) (lf 120958896808076)) (node (lf 516157) (lf 1080969471201902632) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130504671069667342) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 972855590743834638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 97318390292621) (lf 819750799357165614) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412128261) (lf 8855355985369596788782) (lf 46734412128261) (lf 46734412128261)) (node (lf 598057) (lf 138001997496390) (lf 598057) (lf 598057))) (node (node (lf 9887797121271134789636) (lf 107214061830190) (lf 9002839861568947552294) (lf 9887797121271134789636)) (node (lf 62126769446953) (lf 139647641436284) (lf 62126769446953) (lf 62126769446953)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107185) (lf 792708306576998408) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704687637) (lf 131952334995496) (lf 9003074058645175894072) (lf 5704687637)) (node (lf 65424633258023) (lf 8265060165114212745244) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 131949717749844) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 9002803818478277361676) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 963882476215304259) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 8322187304) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130534358286712852) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 747678907372978196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 9002803831672416895012) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1008905282241953844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 8855301945472603127860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6346382602072256233604) (lf 117657408552995) (lf 1153055656166457382) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 7084324429206577840156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1062970472097415308) (lf 105561438453824) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566579) (lf 9002893888271801679880) (lf 8389566579) (lf 8389566579))) (node (node (lf 14429905047) (lf 94568939749420) (lf 140750642348100) (lf 14429905047)) (node (lf 100617327796375) (lf 1144000075715805212) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1130500272620437512) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106302) (lf 1062926485121794060) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 7527091331768779194412) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 137999715794980) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 7305793440084505690132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3359091) (lf 9076680879959936892964) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 963875883037933632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899528713) (lf 8855401024664405458996) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324271) (lf 140754334695542) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187983) (lf 878296495806578716) (lf 1098975073886928944) (lf 1187983)) (node (lf 29140480991253) (lf 783712105391308828) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513271052884082760) (lf 9371864833728054919240) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7986896983) (lf 9076861008551869251592) (lf 7986896983) (lf 7986896983))) (node (node (lf 5972860937) (lf 1080962877555081268) (lf 1153056757825585222) (lf 5972860937)) (node (lf 466999) (lf 98961684070440) (lf 466999) (lf 466999)) (node (lf 778333) (lf 1130493675819008012) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 7231862345302922264590) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663433) (lf 85771571331100) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325175) (lf 8855355984270085161004) (lf 17114325175) (lf 17114325175)) (node (lf 827429) (lf 1130537658029604902) (lf 827429) (lf 827429)) (node (lf 3408193) (lf 1153055654958497812) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1153029266813255702) (lf 1204359)) (node (lf 15772016811) (lf 810742500590780460) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 864786791604420654) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798631) (lf 1130538758749208632) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3473791) (lf 1153051257985663012) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 131951059927124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7181279307) (lf 8265060179407863906358) (lf 7181279307) (lf 7181279307)) (node (lf 7584211053) (lf 738665111048454152) (lf 7584211053) (lf 7584211053))) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 8707755016679445807160) (lf 1543675923)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 9371909871923351961676) (lf 65426915254343) (lf 65426915254343)) (node (lf 974965) (lf 8781388846397831544844) (lf 974965) (lf 974965))) (node (node (lf 1228942) (lf 1144019866924613667) (lf 1228942) (lf 1228942)) (node (lf 516139) (lf 109956800512040) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1130522263255973902) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 9076861011850404134926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 130303739125901) (lf 95667175981102) (lf 130303739125901) (lf 130303739125901)) (node (lf 125907840344261) (lf 9371909855430677545006) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960491) (lf 1130537660177088582) (lf 7449960491) (lf 7449960491))) (node (node (lf 95118293049483) (lf 100065222352950) (lf 7969876236634862157862) (lf 95118293049483)) (node (lf 106114751783085) (lf 864776894657396764) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 8855337980866691924032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507124990128) (lf 7231952413996934955016) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85771907383428) (lf 783720904101576748) (lf 9076870042139403075640) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 1008892084881096732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9371954913417183887446) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 828739302619283468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88253503491431971867082756) (lf 112161125793868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 123153624596520) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1130493676490096662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 7305703368091958116372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 7305739405685070168100) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 864791193677463606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 8265042163909842763828) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 140754334449752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980775231620) (lf 123158389719136) (lf 8707691961886615994416) (lf 7527046286980775231620)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 963875881695756352) (lf 16040648847) (lf 16040648847)) (node (lf 8389566517) (lf 8707754990291166740488) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 9003074065242245660740) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 918828887084204072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 891787497707888648) (lf 6510288981) (lf 6510288981)) (node (lf 141304358904033) (lf 9002983962463372509196) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811120685952419553314) (lf 131952335093872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 864785692092792876) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 1153029266679037972) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 8781541981979301953572) (lf 13355835527)) (node (lf 97318524510351) (lf 1144019868133081152) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973286981) (lf 1080962874937835572) (lf 5973286981) (lf 5973286981)) (node (lf 13503584177088541540398) (lf 6789068426640514777096) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 9076770958549554233392) (lf 11745222795)) (node (lf 64325255864341) (lf 8264952078723155656732) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832359645192) (lf 864791194952532022) (lf 1108004263508508752) (lf 10330573028832359645192)) (node (lf 3825639465) (lf 1144013269854748712) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 1130511268005314572) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 8707601871202370748430) (lf 3293443) (lf 3293443))) (node (node (lf 2751782921) (lf 85771571658780) (lf 2751782921) (lf 2751782921)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130511270421233712) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 6789140491931134230550) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 9076536757075279380502) (lf 90117)) (node (lf 3825541157) (lf 100065222246440) (lf 3825541157) (lf 3825541157)) (node (lf 106115691389105) (lf 7896017207143898185774) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 1130534360165761072) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899282953) (lf 3375485) (lf 1062939679261327396) (lf 4899282953)) (node (lf 131404458762415) (lf 1080973871396290632) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436416009) (lf 8265006136212335362102) (lf 5436416009) (lf 5436416009)) (node (lf 132507192058031) (lf 1153002877594271752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724190736521) (lf 85767544659996) (lf 1153051258790969392) (lf 79724190736521)) (node (lf 101716973740197) (lf 7527091322972686172188) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 9371954905720602493000) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310421719) (lf 1153002877862707212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1946329101) (lf 100063880175670) (lf 140753326932048) (lf 1946329101)) (node (lf 466985) (lf 1008906378532012072) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 6789194530728616263694) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1107967979624726550) (lf 1597579)) (node (lf 59926672416805) (lf 94567664353324) (lf 59926672416805) (lf 59926672416805)) (node (lf 1614019) (lf 9371810776238875213870) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 972885277557686299) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 85771571191836) (lf 7969786164642314584102) (lf 13624500363)) (node (lf 62125695688749) (lf 117657408864342) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772246155) (lf 8265105215404137693238) (lf 15772246155) (lf 15772246155)) (node (lf 62129856716849) (lf 6789149491433807593480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 105564055535656) (lf 1098979471933440056) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7896107269240841109532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 729145) (lf 7969741114352389636108) (lf 729145) (lf 729145))) (node (node (lf 794653) (lf 918844286085726280) (lf 794653) (lf 794653)) (node (lf 1548459) (lf 112155823800360) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1130500273425743892) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 6125057704176870785044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 6789194542823244169252) (lf 10000343173)) (node (lf 130304812916909) (lf 1144009972528431150) (lf 130304812916909) (lf 130304812916909)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 138004682096720) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 109964250185800) (lf 1062940778772955174) (lf 95118293082253)) (node (lf 132503030849681) (lf 1008892084880736284) (lf 132503030849681) (lf 132503030849681)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395719213236274) (lf 9002839845076273135624) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838921751) (lf 918828892922937388) (lf 9002902928456405270596) (lf 5838921751)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1144046255204171888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529118) (lf 7305793435686459179020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517413499013) (lf 131948912214083) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 17181712600) (lf 1130537656955863062) (lf 17181712600) (lf 17181712600)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 9076626836764408348708) (lf 2617368583)) (node (lf 25841409253391) (lf 1008906381753581622) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899528773) (lf 918833288352202804) (lf 4899528773) (lf 4899528773)) (node (lf 1080994218402152620) (lf 1130538762238869612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1215997189164187654) (lf 9664692291) (lf 1153029268558086192) (lf 1215997189164187654)) (node (lf 12282388627) (lf 6715398554930970476572) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 1080969472007602240) (lf 130855441318030) (lf 130855441318030)) (node (lf 134706416615604) (lf 1062924286098538504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 729111) (lf 1144021519413788718) (lf 1062958370958999622) (lf 729111)) (node (lf 3825655861) (lf 918829986595848232) (lf 3825655861) (lf 3825655861)) (node (lf 794713) (lf 1130533257969762312) (lf 794713) (lf 794713)) (node (lf 141304291786944) (lf 6051198666989325418510) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1035923583015338118) (lf 774704907478728732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1130504672680280102) (lf 1990851) (lf 1990851)) (node (lf 3473719) (lf 1062930883168305172) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 792716003158392854) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 9664364584) (lf 3825541129) (lf 3825541129)) (node (lf 141300197728441) (lf 7379517380278345973806) (lf 141300197728441) (lf 141300197728441)) (node (lf 909415) (lf 1130511270958104632) (lf 909415) (lf 909415))) (node (node (lf 79174032212100) (lf 3473789) (lf 140748494864420) (lf 79174032212100)) (node (lf 131403384971407) (lf 963882480107700300) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 900819986669961270) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718443) (lf 675614716265152520) (lf 17114718443) (lf 17114718443))) (node (node (lf 792713258540826760) (lf 1008892084880957468) (lf 1153056756349190192) (lf 792713258540826760)) (node (lf 134702322573477) (lf 8855256896282189807644) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 963882476215369804) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 6493992581253686394892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103364630315148) (lf 963875879145463872) (lf 9076870070726705397868) (lf 103364630315148)) (node (lf 12416630964) (lf 105558753935400) (lf 12416630964) (lf 12416630964)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 9076626824669780443150) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1153052356557783062) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 94567664681004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1613893) (lf 918829987132964910) (lf 1613893) (lf 1613893)) (node (lf 827433) (lf 1130537660042870852) (lf 827433) (lf 827433))) (node (node (lf 9887652997285959254020) (lf 94567664214060) (lf 828753596270444582) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 1144037460319125600) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928820162629) (lf 9371954895824997842998) (lf 59928820162629) (lf 59928820162629)) (node (lf 7583965233) (lf 8781397851398063046664) (lf 7583965233) (lf 7583965233))) (node (node (lf 5704425491) (lf 112163272884264) (lf 9002983986652628320312) (lf 5704425491)) (node (lf 31339772698647) (lf 9371846795140289593372) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1080987063388209236) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 792710505600253964) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 109959484866627) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 1144026463994478632) (lf 2056383) (lf 2056383)) (node (lf 123160135041180) (lf 137998642053140) (lf 123160135041180) (lf 123160135041180)) (node (lf 3195173) (lf 7969732111551181389844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 130303739076749) (lf 918833289694380084) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 1062968266563715099) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479093893) (lf 10939924564) (lf 1153040263003439142) (lf 112710479093893)) (node (lf 132504104607889) (lf 6420241642551826022428) (lf 132504104607889) (lf 132504104607889)) (node (lf 990904631520952460) (lf 963875879145603136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 882780299124572168) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 1008900880973979692) (lf 1062957271447371844) (lf 118209782145171)) (node (lf 101717107859607) (lf 1008892086760243228) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 1130485978969063432) (lf 5973401685) (lf 5973401685)) (node (lf 115457101795695841518534718) (lf 1153029266142167052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 1008923970718318659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559221) (lf 8855247897879028072492) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 8781478922788425629716) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 7969876235535350530084) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 900825488254632000) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 1080962874132299828) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994217999302828) (lf 140754334629998) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731956871) (lf 139651064135806) (lf 972874282441506864) (lf 9731956871)) (node (lf 1482805) (lf 783712102706954268) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8265060189303468556360) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443539636) (lf 8707836055084459556872) (lf 16443539636) (lf 16443539636))) (node (node (lf 466965) (lf 98961684193332) (lf 140750776565830) (lf 466965)) (node (lf 4362543159) (lf 864790088797028392) (lf 4362543159) (lf 4362543159)) (node (lf 15034163414) (lf 140754333794312) (lf 15034163414) (lf 15034163414)) (node (lf 141303352131776) (lf 6125057700878335901710) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31338833174565) (lf 864776900026302492) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114341567) (lf 9371846803936382615596) (lf 17114341567) (lf 17114341567)) (node (lf 893029) (lf 1130522264866586662) (lf 893029) (lf 893029)) (node (lf 3522875) (lf 9003074038853966594068) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1153022669743390742) (lf 1335429)) (node (lf 11745468587) (lf 9664692264) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151800) (lf 8855256906177794457646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960827576454) (lf 3383707) (lf 9076770951952484466724) (lf 109960827576454)) (node (lf 8781505959783715651750) (lf 1144026465202847820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972888033719779464) (lf 900819989354315830) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718383) (lf 6493992579054663139336) (lf 17114718383) (lf 17114718383))) (node (node (lf 96766755192968) (lf 85770229014556) (lf 9076680890955053170744) (lf 96766755192968)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1144026463994544204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1112522164304265398) (lf 738667310071709708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651824268) (lf 1080969474624847936) (lf 1153056760375722092) (lf 990895282651824268)) (node (lf 499763) (lf 105561438289960) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1130511268139532302) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 140747018469390) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 130304007577771) (lf 864786795630952494) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115943860034904130) (lf 918829989817319470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282160192310947151912) (lf 972886377069330459) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 86321394720907) (lf 98966986424372) (lf 9076626837863919976486) (lf 86321394720907)) (node (lf 11216124826914795126824) (lf 783712100156768284) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100344827939109294114947140) (lf 900825484228100160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363505) (lf 7969786148149640167432) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 10939760680) (lf 9076861034940148318264) (lf 99516339626131)) (node (lf 65425170161703) (lf 8855355975473992138780) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441649815) (lf 1144046255204073556) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 9076590794773249785868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1466531) (lf 1008918473160097859) (lf 1466531) (lf 1466531)) (node (lf 1126004373065187498) (lf 1080981565829988392) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1130537656821645332) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7969741118750436147220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 9076590807967389319204) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1080962876280012852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 864790092823658548) (lf 14430052551) (lf 14430052551)) (node (lf 68726792233005) (lf 1130537661385048152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 117657408553027) (lf 7305739412282139934768) (lf 7526974222789667537028)) (node (lf 8855301943827497320592) (lf 7379472334386467536924) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040681671) (lf 1144019866924777536) (lf 16040681671) (lf 16040681671)) (node (lf 68727329415253) (lf 1153029265873731592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145159) (lf 94566322036780) (lf 8707836088069808390212) (lf 118209782145159)) (node (lf 105015642742935) (lf 783720896249823272) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 1130504670667014152) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619838) (lf 1071933684510752780) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 30239724216359) (lf 1080987063388209219) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1130522264732368932) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 882786896194338836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1153029267752779812) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 1008911879311720512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933703852101) (lf 8855446060660679245876) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 7969624018563054534664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 1107982273275887664) (lf 11745239183)) (node (lf 64324987412517) (lf 9371729701549977747484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513271053890756684) (lf 1008916274136907848) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986896951) (lf 1153051256106614792) (lf 7986896951) (lf 7986896951))) (node (node (lf 466953) (lf 1080962874132160564) (lf 1062968266563715152) (lf 466953)) (node (lf 35737953542185) (lf 963869282075574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 1130494775330652172) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 7305649321597894688782) (lf 3219847) (lf 3219847))) (node (node (lf 3288670247) (lf 963856091828633628) (lf 3288670247) (lf 3288670247)) (node (lf 1564847) (lf 9371864818334892130348) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1130538757541249062) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 1153056754470141972) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 891795194960723990) (lf 1335431)) (node (lf 8633859947400709554314) (lf 819749699845537836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 140754334187576) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3506559) (lf 1153052357497307172) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9664692308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5167996939) (lf 918834387863830582) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946257) (lf 7969732104954111623176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82814444134824463330082835) (lf 94568939094056) (lf 9002902921859335503928) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 974937) (lf 9002749775282748817420) (lf 974937) (lf 974937))) (node (node (lf 1556630) (lf 1144019869408149568) (lf 1556630) (lf 1556630)) (node (lf 417835) (lf 963880277192015912) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130533258372415502) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 1153051256509267982) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8781397866791225835556) (lf 2483200005)) (node (lf 103915728511141) (lf 963865987433283630) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713432342661) (lf 8855446057362144362542) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176133265261412394) (lf 1130538759688732742) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093899) (lf 105564056191040) (lf 1153029267886997542) (lf 112710479093899)) (node (lf 97318524526737) (lf 900805692213231644) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871749) (lf 900825486912454720) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541424) (lf 7305739390291907379208) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 98966516703378) (lf 810742501865848876) (lf 1153055657374416952) (lf 98966516703378)) (node (lf 93696104730989123407855638) (lf 1080949679992766492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 9372026971011221946454) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050138345532) (lf 8707691942095406694412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608610) (lf 112158508154947) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 1144037459110920232) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 1130494776001740822) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326247) (lf 792714903646765076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 828752496758816804) (lf 1543577607)) (node (lf 1433647) (lf 900819990696493110) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 900818889842688052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823949) (lf 1130534364192292972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980976582788) (lf 131952335257712) (lf 9002839867066505691184) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 15973564614) (lf 9371909865326282195008) (lf 15973564614) (lf 15973564614)) (node (lf 7852433461) (lf 9002902895471056437256) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825393685) (lf 878307492130979886) (lf 9076861041537218084932) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 1008900880973791272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1130512367248523272) (lf 5973385289) (lf 5973385289)) (node (lf 141304358904001) (lf 9003074034455920082956) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811084653856798556166) (lf 131949717749827) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 891794095449096212) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 131403519221931) (lf 918844284810657864) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933166948361) (lf 9372026952319524274228) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735787) (lf 7231790284410349322248) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222791) (lf 864776894858919964) (lf 1153040263674527792) (lf 11745222791)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8855401035659521736776) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 7231790286609372577804) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 237595) (lf 864791188510081078) (lf 140751984590928) (lf 237595)) (node (lf 466997) (lf 864791188308672552) (lf 466997) (lf 466997)) (node (lf 778315) (lf 1130512367516958732) (lf 778315) (lf 778315)) (node (lf 3318163) (lf 9002749776382260445198) (lf 3318163) (lf 3318163))) (node (node (lf 31339370061861) (lf 1144000076923781148) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 1008900882853265452) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 1130512369932877872) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 7231862349700968775702) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 1153011674626949142) (lf 286727)) (node (lf 2751766537) (lf 105562780467240) (lf 2751766537) (lf 2751766537)) (node (lf 141300197744825) (lf 8264952088618760306734) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1130537658700693552) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152082650513412) (lf 3391869) (lf 1071946878650286116) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 109960827469896) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973286921) (lf 8855301946572114755638) (lf 5973286921) (lf 5973286921)) (node (lf 17114734831) (lf 6124994647185017716744) (lf 17114734831) (lf 17114734831))) (node (node (lf 97316511015053) (lf 107212853379100) (lf 9076870037741356564528) (lf 97316511015053)) (node (lf 101716973740181) (lf 819740899725983772) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1080973870054113352) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310421687) (lf 675616915288408076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85837127663780156267462668) (lf 900825483422752832) (lf 140753863868496) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1144014369366392872) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130537656284774412) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 8707655914397899292686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3391829) (lf 140747555340310) (lf 1335443)) (node (lf 59926672416781) (lf 963864887921655852) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630403) (lf 8265042160611307880494) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1130522266879852612) (lf 16577781927) (lf 16577781927))) (node (node (lf 909820592747806859) (lf 107212853870620) (lf 8707655927592038826022) (lf 909820592747806859)) (node (lf 35737416622121) (lf 1144031962760986710) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 7305658325498614562824) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161207443) (lf 109964249595944) (lf 1107986671322398776) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265042150715703230492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 1144026463994871884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338862694456) (lf 1153012773467504652) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6510092317) (lf 918844280247222339) (lf 6510092317) (lf 6510092317)) (node (lf 2056381) (lf 1008918473160097832) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 7231916400593078714404) (lf 11074084997)) (node (lf 130304007577741) (lf 819754097892048948) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 138005084799056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479126669) (lf 112161125957708) (lf 140748629082150) (lf 112710479126669)) (node (lf 106114751766673) (lf 1080949679992406044) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 8855355995265201438784) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 9076626821371245559816) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 918841537910636588) (lf 9076689904751377694788) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 963856090486456348) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 137997836312584) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 882782498147827724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 10939760724) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 7084360466799689891884) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 140754333909014) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 828743700665794580) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 1153022670682914852) (lf 4764852231)) (node (lf 61026049810471) (lf 1080963975791640630) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 9371864822732938641460) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 140754334613612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 148437156880390) (lf 13087408252) (lf 891809488611885104) (lf 148437156880390)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 9372026958916594040896) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654324) (lf 1098953083654373384) (lf 16443654324) (lf 16443654324))) (node (node (lf 3825393673) (lf 864790088998453300) (lf 1071965570347958342) (lf 3825393673)) (node (lf 3825655861) (lf 1008901980485435432) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 1130534357481406472) (lf 729161) (lf 729161)) (node (lf 141304291655872) (lf 666610815545278478) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1035927981061849222) (lf 783712106733486108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575607) (lf 8265042159511796252716) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 1107966880113098772) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1153018271696814102) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 117657408553000) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197728433) (lf 7527091332868290822190) (lf 141300197728433) (lf 141300197728433)) (node (lf 974951) (lf 1130512370469748792) (lf 974951) (lf 974951))) (node (node (lf 900799099506311300) (lf 3506557) (lf 8707836070477622345764) (lf 900799099506311300)) (node (lf 131404458746023) (lf 1008918476381487180) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 7896107283534492270646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 8707538817509052563464) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724123619464) (lf 1080953531236483100) (lf 882806687403638840) (lf 79724123619464)) (node (lf 103916265447589) (lf 819740902410338332) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1008918473160163404) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365782) (lf 6789140486433576091660) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 120956816359564) (lf 1008911876090232867) (lf 1153052362329145452) (lf 120956816359564)) (node (lf 12886417590) (lf 963875879145439272) (lf 12886417590) (lf 12886417590)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 7969876223440722624526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1153056754604359702) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1144008873016803372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734412161093) (lf 7896125293534955274286) (lf 46734412161093) (lf 46734412161093)) (node (lf 925769) (lf 1130538759554515012) (lf 925769) (lf 925769))) (node (node (lf 9887797112474035109892) (lf 107213927612460) (lf 7969822193439333613606) (lf 9887797112474035109892)) (node (lf 62125695672361) (lf 131951060025456) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388872717) (lf 1080963974449463350) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 1153012773199069192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3557007381) (lf 10939433000) (lf 9076770962947600744504) (lf 3557007381)) (node (lf 65424767508519) (lf 918820091528314908) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 123153624596564) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089211) (lf 7969786150348663422988) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 112155823800355) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 123151745450024) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130522263658627092) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 9076536755975767752724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 8707655926492527198244) (lf 13221601413)) (node (lf 130304812884109) (lf 98965710864436) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504451858498) (lf 864790090139303988) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930637) (lf 1062968267570511960) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 9664364611) (lf 9076861025044543668262) (lf 112711552835717)) (node (lf 864788446912544912) (lf 6641602571436743295004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062962225558880396) (lf 1008911876090396736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 7969876220142187741192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 1098986069003206724) (lf 12282159239)) (node (lf 135802102669479) (lf 9371954881531346681884) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1130493675550572552) (lf 5973401685) (lf 5973401685)) (node (lf 141304358953199) (lf 1153030365653811212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1026919682161262724) (lf 1080981565829988419) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559213) (lf 810742499248603180) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1130511269615927332) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 9002839851673342902292) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 8781532974780047196196) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 918839886764146752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973286983) (lf 98964368687156) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 89620666974236) (lf 1062946276331094064) (lf 9731956871)) (node (lf 31339638579237) (lf 7895990175650529263644) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078755400) (lf 8855355999663247949896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023543) (lf 9002983960264349253640) (lf 2023543) (lf 2023543))) (node (node (lf 729109) (lf 963869282075697204) (lf 9003074066341757288518) (lf 729109)) (node (lf 3825655849) (lf 900818886352863272) (lf 3825655849) (lf 3825655849)) (node (lf 14564376776) (lf 1130481581190922252) (lf 14564376776) (lf 14564376776)) (node (lf 3162371) (lf 6493992582353198022670) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 900805697045331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292335) (lf 918828887621337132) (lf 12819292335) (lf 12819292335)) (node (lf 958565) (lf 1130533259983028262) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 9076861015148939018260) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 7305793441184017317910) (lf 1597573)) (node (lf 11611234443) (lf 139647641436200) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151792) (lf 9371765740242601426990) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 1130534360702631992) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960827576452) (lf 3408255) (lf 1153040262869221412) (lf 109960827576452)) (node (lf 8781442908838841073806) (lf 117657408553044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118760746303624) (lf 9371846809433940754486) (lf 118760746303624) (lf 118760746303624)) (node (lf 9372026984762366017710) (lf 6789140484234552836104) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96766755176584) (lf 107212853706780) (lf 1153029269094957112) (lf 96766755176584)) (node (lf 134702591025317) (lf 864776895999770652) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 8265105227498765598796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050110474928310) (lf 7969732107153134878732) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12819030159) (lf 105564056027200) (lf 12819030159) (lf 12819030159)) (node (lf 499739) (lf 1144019866924613672) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 1130512367651176462) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 1153040261392826382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 95119232770189) (lf 900815592649981998) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681079912863791333380) (lf 1008901980485746734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 1130533262130511942) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 98965710725172) (lf 1153022670817132582) (lf 95117487743115)) (node (lf 11216124835161333678120) (lf 810733698323644444) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100344237589254090412032012) (lf 7896107289032050409536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347121) (lf 9002803816279254106120) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339626117) (lf 13087244328) (lf 1153051259327840312) (lf 99516339626117)) (node (lf 65424633159703) (lf 9371864809538799108124) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 8855446079352376918102) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 1153018271025725452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 1080976071694614604) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 1144031961552699432) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 1130538756333289492) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 1153012774004375572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 1153018272636338212) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 98965711192116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503794375) (lf 9371810779537410097204) (lf 15503794375) (lf 15503794375)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046280383705464964) (lf 123156242235488) (lf 828759093828583472) (lf 7527046280383705464964)) (node (lf 1080969475564880016) (lf 7527046286976412385308) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 13624729743) (lf 8265105220901695832128) (lf 13624729743) (lf 13624729743)) (node (lf 68727329415221) (lf 891787498379329544) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 107213927448620) (lf 9002983993249698086980) (lf 963870385950048390)) (node (lf 135801968320663) (lf 864785690750451752) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 882780298318929928) (lf 729175) (lf 729175)) (node (lf 1153061709118554302) (lf 140746884251660) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 30239724199943) (lf 123153624596547) (lf 30239724199943) (lf 30239724199943)) (node (lf 12684992669) (lf 8855256905078282829868) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 7969876226739257507860) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 891802891542118436) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 1080969473349779520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436416069) (lf 1008905280899776564) (lf 5436416069) (lf 5436416069)) (node (lf 110621361578709332567834670) (lf 6051198663690790535176) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 140749300170800) (lf 11745222795)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756680) (lf 1080973869248577608) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8523800663) (lf 6051171644292049518604) (lf 8523800663) (lf 8523800663))) (node (node (lf 729097) (lf 98966986260532) (lf 1071975465952673872) (lf 729097)) (node (lf 4362543157) (lf 1008905279020367912) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 1130500272888872972) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 738668409583337486) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174537) (lf 1008892088102420508) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325167) (lf 1008900880974118956) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 140754334040102) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 6125057705276382412822) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1153030366324899862) (lf 1597575)) (node (lf 1417261) (lf 864785696119324716) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 891820483057057819) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3539327) (lf 1153055656032239652) (lf 13624254603)) (node (lf 1450033) (lf 139647641436244) (lf 1450033) (lf 1450033)) (node (lf 1679563) (lf 9371864823832450269238) (lf 1679563) (lf 1679563)) (node (lf 62129856946225) (lf 9076536749378697986056) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 95668450738216) (lf 1153030368606601272) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 864776898684125212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1008918475039309900) (lf 65426780905495) (lf 65426780905495)) (node (lf 974905) (lf 9076536751577721241612) (lf 974905) (lf 974905))) (node (node (lf 1556622) (lf 1144019866924638272) (lf 1556622) (lf 1556622)) (node (lf 94905178124558540946620442) (lf 1080973869248479272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 140754333843470) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 675621313334919188) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 97318390243469) (lf 1008901983707070510) (lf 97318390243469) (lf 97318390243469)) (node (lf 125907571875973) (lf 1008901982364893230) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 105562780491840) (lf 891803991053746214) (lf 86321394720901)) (node (lf 132503030849709) (lf 918820090991149084) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 9371846814931498893376) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663525040) (lf 828737103596027912) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 98966046916740) (lf 864785697394393132) (lf 1153056756886061112) (lf 98966046916740)) (node (lf 93696104703966975552176150) (lf 85770229153820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 1080987064193646688) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852565098911132447113276) (lf 9002839847275296391180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 112163273277516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 1144046255204073512) (lf 8389140541) (lf 8389140541)) (node (lf 15101296856) (lf 1130512368188047382) (lf 15101296856) (lf 15101296856)) (node (lf 3457321) (lf 7969786154746709934100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3359083) (lf 7969822192339821985828) (lf 2617319431)) (node (lf 26941189316623) (lf 918834389206007862) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 9371846808334429126708) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 1130537662727225452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 131951059927107) (lf 9076626843361478115376) (lf 1171471)) (node (lf 12282405043) (lf 8855211860285916020764) (lf 12282405043) (lf 12282405043)) (node (lf 13557612686) (lf 8855446067257749012544) (lf 13557612686) (lf 13557612686)) (node (lf 68727329300533) (lf 9076689871766028861448) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5972877333) (lf 95663149309998) (lf 1153051260133146692) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 1080958476085461032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 137997836746760) (lf 5973385289) (lf 5973385289)) (node (lf 141304358772929) (lf 9076861010750892507148) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811120682653817520134) (lf 131954482577520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 8855301941074556616748) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 140754334023716) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9076689878363098628116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 9076689887159191650340) (lf 13355901063)) (node (lf 105015240155303) (lf 109960827142216) (lf 105015240155303) (lf 105015240155303)) (node (lf 4899512329) (lf 7379562420672666271798) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 666607517010395144) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171591) (lf 900805692213452828) (lf 8781713125362212110384) (lf 1171591)) (node (lf 93091568025198314593337380) (lf 810733703155580956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 9371909869724328706120) (lf 16309215443) (lf 16309215443)) (node (lf 65428660084791) (lf 666609716033650700) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221203) (lf 100061195821110) (lf 1071986461069115472) (lf 221203)) (node (lf 4362543145) (lf 900819985864507432) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 137998105182220) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 9076536752677232869390) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 94567664025640) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575921) (lf 9371954890327439704108) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 138000521101360) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 7305649325995941199894) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548871) (lf 3227975) (lf 7305658333195195957270) (lf 548871)) (node (lf 3825606697) (lf 109960827043880) (lf 3825606697) (lf 3825606697)) (node (lf 141300197744817) (lf 8855247898978539700270) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820014244) (lf 1130538758212337712) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 110510650499207) (lf 3416479) (lf 1098968476817162276) (lf 110510650499207)) (node (lf 96218744414351) (lf 1144024266179592264) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125765) (lf 864791192335286326) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735727) (lf 7231799291609604079624) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015049) (lf 963859940924637212) (lf 1153052358302613552) (lf 97316511015049)) (node (lf 134702591025331) (lf 7896026204447548293148) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 9372026963314640552008) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 1153003977374351372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 103914386137229) (lf 918839882200670272) (lf 9076861052532334362712) (lf 103914386137229)) (node (lf 105565532897460) (lf 900825483422728232) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 8707691943194918322190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3424597) (lf 9076861016248450646038) (lf 1597587)) (node (lf 59926403915789) (lf 1008900884195442732) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 10939924520) (lf 9002803832771928522790) (lf 1155085)) (node (lf 62125695688745) (lf 1080987065535823968) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388921925) (lf 8855446061760190873654) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194609) (lf 747672310303211528) (lf 7584194609) (lf 7584194609))) (node (node (lf 945853788350218387) (lf 112155286634531) (lf 140749837041720) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 8855337961075482624028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 1008923970718318676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 6789194529629104635916) (lf 2056315) (lf 2056315))) (node (node (lf 794689) (lf 109956800512067) (lf 794689) (lf 794689)) (node (lf 1564851) (lf 1080976068271767592) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 6789140490831622602772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7305703376888051138596) (lf 13221568645)) (node (lf 103915460010125) (lf 864790094165835828) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026930679425286276) (lf 8855256909476329340980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722712141) (lf 138005219033168) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552868493) (lf 112159850332227) (lf 9002983976757023670310) (lf 112711552868493)) (node (lf 132504104607917) (lf 85770228793372) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629901) (lf 918839885421969472) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 1153022668803866632) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 94563637682220) (lf 1153030369411907652) (lf 12282159251)) (node (lf 105015777091735) (lf 9371909845535072895004) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 7969876222341210996748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810742502000967812) (lf 8322187331) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1130494776941264932) (lf 876645) (lf 876645)) (node (lf 3522861) (lf 7969822183543728963604) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 7305793448880598712356) (lf 2617434119)) (node (lf 34637770711055) (lf 100065222819894) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852103) (lf 963869282075836468) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080994218401956012) (lf 1130537662861443182) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731956875) (lf 139648916652158) (lf 8707755012281399296048) (lf 9731956875)) (node (lf 16308920467) (lf 7379481341585722294300) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 1144019866925105216) (lf 62127843418185) (lf 62127843418185)) (node (lf 134706416615604) (lf 1107960283043332104) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5972877321) (lf 918833285130903604) (lf 1098987168514834502) (lf 5972877321)) (node (lf 35737953558569) (lf 1080959575597105192) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509769) (lf 1130537656016338952) (lf 123709622509769) (lf 123709622509769)) (node (lf 1157564758318907584) (lf 6051207674188580175886) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8486322024707295297670) (lf 810733704497758236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 140747421122580) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 828744800177422358) (lf 1138821)) (node (lf 1400875) (lf 123154966773800) (lf 1400875) (lf 1400875)) (node (lf 141300197695665) (lf 7896026214343152943150) (lf 141300197695665) (lf 141300197695665)) (node (lf 843847) (lf 138001057972280) (lf 843847) (lf 843847))) (node (node (lf 900799099506311300) (lf 3539325) (lf 8781623046772594769956) (lf 900799099506311300)) (node (lf 131403384938639) (lf 1080976070419546188) (lf 131403384938639) (lf 131403384938639)) (node (lf 118760746303684) (lf 8265042165009354391606) (lf 118760746303684) (lf 118760746303684)) (node (lf 17114718439) (lf 1153003977105915912) (lf 17114718439) (lf 17114718439))) (node (node (lf 792713258540826760) (lf 1080949679992627228) (lf 8707746009480191049784) (lf 792713258540826760)) (node (lf 103916265447573) (lf 9371765730346996776988) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 1080976068271833164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280365750) (lf 7231862344203410636812) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 120958896808084) (lf 1008911880586788928) (lf 9076897092324469669996) (lf 120958896808084)) (node (lf 12886417588) (lf 1008911876090232872) (lf 12886417588) (lf 12886417588)) (node (lf 137453719142602) (lf 1130500273023090702) (lf 137453719142602) (lf 137453719142602)) (node (lf 3326217) (lf 1153030365788028942) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 6494001601647080685604) (lf 1409359877)) (node (lf 97318390292645) (lf 810743600102408238) (lf 97318390292645) (lf 97318390292645)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 925737) (lf 140754334285892) (lf 925737) (lf 925737))) (node (node (lf 9887797121270128132100) (lf 95668451541038) (lf 8707691956389057855526) (lf 9887797121270128132100)) (node (lf 62126769446957) (lf 1144046256412147824) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162573) (lf 9372026953419035902006) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363565) (lf 6789194527430081380360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704491029) (lf 123156241842216) (lf 1153040264211398712) (lf 5704491029)) (node (lf 30239992635415) (lf 7896125283639350624284) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1144037459110920276) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 8707655913298387664908) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 112155823800387) (lf 1368227) (lf 1368227)) (node (lf 2056371) (lf 131948912214056) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 6789149498030877360148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 8781442902787499622436) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 963869285968166964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736542807803314182) (lf 8265006135112823734324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552966797) (lf 13087408212) (lf 1153051258119880742) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 6715389547731715719196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062970472097464460) (lf 1080969471202066496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 1080971124496269356) (lf 1107993268392165444) (lf 14429642887)) (node (lf 135802102669463) (lf 1080949680798302236) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1130494775062216712) (lf 6510288983) (lf 6510288983)) (node (lf 141304358887615) (lf 972854491232206860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 117656066375747) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 7379517379178834346028) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 9076626827968315326484) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 9002893903664964468772) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 105562780631104) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933166964745) (lf 1144013269855010868) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 140754334679156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745239183) (lf 774708756574732316) (lf 1071953475720052784) (lf 11745239183)) (node (lf 64325255864371) (lf 8264925057125391384604) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513262256791060552) (lf 918844283468480584) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523800691) (lf 1153040260990173192) (lf 8523800691) (lf 8523800691))) (node (node (lf 3825377289) (lf 1008905279020490804) (lf 9076861042636729712710) (lf 3825377289)) (node (lf 3825655849) (lf 918833285130780712) (lf 3825655849) (lf 3825655849)) (node (lf 15034163400) (lf 1130484879725854732) (lf 15034163400) (lf 15034163400)) (node (lf 3187075) (lf 6789140487533087719438) (lf 3187075) (lf 3187075))) (node (node (lf 2751782949) (lf 918820095554846748) (lf 2751782949) (lf 2751782949)) (node (lf 1564855) (lf 8265060173910305767468) (lf 1564855) (lf 1564855)) (node (lf 827461) (lf 1130534359494672422) (lf 827461) (lf 827461)) (node (lf 3375425) (lf 1153051256911921172) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 882787995705966614) (lf 1138823)) (node (lf 15772000427) (lf 783720902826508332) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231119024) (lf 7527136368864564609070) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3441023) (lf 9076861023945032040484) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 123154966773844) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118760746287240) (lf 7896125297933001785398) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 7305649318299359805448) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1144003926019784732) (lf 891813886658396216) (lf 1204243)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 963882478765523020) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 8707601870102859120652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12751913102) (lf 105561438314560) (lf 12751913102) (lf 12751913102)) (node (lf 516147) (lf 918844280247222312) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 137998239399950) (lf 8389402717) (lf 8389402717)) (node (lf 3326221) (lf 9003074035555431710734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 747687703466000420) (lf 2483134469)) (node (lf 130303739125925) (lf 918829991159496750) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 1080959575597416494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1130534361642156102) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 100066498052150) (lf 882796791798988838) (lf 112709673787531)) (node (lf 11216124835161333661736) (lf 819740897712603164) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100344827939109294114947084) (lf 8265042170506912530496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663541484) (lf 1153018270757289992) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 810733704834072708) (lf 139648916504616) (lf 9003083065844430651448) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 963856087936303132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 1008923972597448790) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347516) (lf 7231952416195958210572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 1080987063388209192) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 140754333892628) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 6789194534027151147028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3228009) (lf 7231952429390097743908) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1144013271063314484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 900818887158333492) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873101) (lf 140751984590875) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980976582794) (lf 123154966773827) (lf 7969822198936891752496) (lf 7527046286980976582794)) (node (lf 1080969475564863632) (lf 774704903452196892) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040681615) (lf 8855401031261475225664) (lf 16040681615) (lf 16040681615)) (node (lf 8389566549) (lf 7969885227341442498568) (lf 8389566549) (lf 8389566549))) (node (node (lf 188437) (lf 1144021519279570988) (lf 1153040265016705092) (lf 188437)) (node (lf 7010591510958326464662) (lf 900814488306286632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 1130511267736879112) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443678910) (lf 8707836057283482812428) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 56628540203047) (lf 1144037459110920259) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130534359360454692) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 9076680871163843870740) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 7969885242734605287460) (lf 11208351879)) (node (lf 97318524510375) (lf 105562780958784) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120437257) (lf 9371954894725486215220) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666995246) (lf 6493920521460625080328) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171595) (lf 819744752848519196) (lf 9002983982254581809200) (lf 1171595)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 109959484964936) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 729145) (lf 98964368547892) (lf 1098997064119550032) (lf 729145)) (node (lf 4362543157) (lf 98964368425000) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 1130504670935449612) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 7969732108252646506510) (lf 3252619) (lf 3252619))) (node (node (lf 3825541159) (lf 1080949682140479516) (lf 3825541159) (lf 3825541159)) (node (lf 2089151) (lf 1080958476085788716) (lf 2089151) (lf 2089151)) (node (lf 7852564549) (lf 1130504673351368752) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 972859988790345750) (lf 1204363)) (node (lf 24741897609229) (lf 900814493138354220) (lf 24741897609229) (lf 24741897609229)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 13086556195) (lf 6789194543922755797030) (lf 11476787339)) (node (lf 26941189365801) (lf 1008923973939626070) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925323) (lf 1008906378532257846) (lf 1925323) (lf 1925323)) (node (lf 7584211025) (lf 1153011673687425032) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 98966985670696) (lf 972878680488017976) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9371810766343270563868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9371954907919625748556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958553) (lf 1153011673955860492) (lf 958553) (lf 958553))) (node (node (lf 12751913102) (lf 1144021520621748288) (lf 12751913102) (lf 12751913102)) (node (lf 1564861) (lf 109959484866600) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 3391763) (lf 8707538824106122330132) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 9076545771971115532324) (lf 4630814725)) (node (lf 130304007577765) (lf 1080959577745129518) (lf 130304007577765) (lf 130304007577765)) (node (lf 125907840311429) (lf 9371954891426951331886) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726059) (lf 138003205521488) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 107215269789760) (lf 1153030367398641702) (lf 95117487743109)) (node (lf 106114751783057) (lf 85767544438812) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 918839882737614912) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 98966516703364) (lf 864785690951942188) (lf 891820483728162884) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 1144000075715477532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068054) (lf 9372026976508780085344) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 9076626823570268815372) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 117653516222531) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 139646433460264) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652184) (lf 1130522263792844822) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375405) (lf 9076590799171296296980) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 8707691955289546227748) (lf 4764803079)) (node (lf 61026184060967) (lf 100065222492214) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 918833285667848244) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 1108015258624950299) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1215997189164187654) (lf 131954482741360) (lf 7969876242132420296752) (lf 1215997189164187654)) (node (lf 12148170899) (lf 774704906136551452) (lf 12148170899) (lf 12148170899)) (node (lf 15973564558) (lf 1008911877969543232) (lf 15973564558) (lf 15973564558)) (node (lf 68727329169461) (lf 1153030365385375752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188425) (lf 1008901980485607470) (lf 1153055658179723332) (lf 188425)) (node (lf 1515577) (lf 819750793317302312) (lf 1515577) (lf 1515577)) (node (lf 729173) (lf 972852292208517128) (lf 729173) (lf 729173)) (node (lf 141303419248833) (lf 1153051256375050252) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 819750800901554310) (lf 139646433460291) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309039) (lf 864785694777147436) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130500274633703462) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1153030366190682132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 1153030367264423972) (lf 13356032135)) (node (lf 97318524477583) (lf 963880281084444744) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973352521) (lf 7527136373262611120182) (lf 5973352521) (lf 5973352521)) (node (lf 132507192090799) (lf 7969660047360073564168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 9003074054247129382960) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 7084369465202851627036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 7969660049559096819724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 221195) (lf 963870381587324982) (lf 1099008059235991632) (lf 221195)) (node (lf 4362543145) (lf 918834384642424872) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 1130522263121756172) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 1153011674090078222) (lf 3449251) (lf 3449251))) (node (node (lf 3288670245) (lf 95667175669800) (lf 3288670245) (lf 3288670245)) (node (lf 4362543153) (lf 7084360467899201519662) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 1130522265537675312) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 738672807629848598) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3b78803089d1d3e30d844f883a113a220c42308810a0e141874f0d29496e20e806b08a1496616e83b2a4af014409c5255835e18842f352538e9e10143b15251913a1e1a927c1250a5e140a794c46b1e51492e310807103c54926048809300da044252ad24914aa1b5c52652498db21b6c54d524591021e223eac8730fa93ee631981db1f5b227442947d190fe1f42794c30b1e5202127a4cfbd10353d0e20e844f010a200c794c87f0f0d2246448889310453bfe7028efd8e32381a77cce45169f1c647234879890611a46ad482784260a4217ace1705ea36ca3ffc6d71b651f3e03684dc8f57143c3cac8890eff21ec41346c988461234260c047088d12fe2f3872f0d96163a185c41d03561ecc40181dd0df21142004c5fb0d5e198400484c109762b12004c5fb0d5e198c77f872d0e9e002412182330766083e36486e081630dc41c08c7c801317ec3578661097e3bfc3a7874d0162198c8cb821d0c860c2c0d8820f0746084c11b849d00111dee1ed84008eef22243b9c72504eb1dfc43c41c1877a131a0ddc5970e69002625286cf0cda132c2c885a50ed61bac37083f908220e1417583170bae07842b5856f0a2e117422984dd01ba3eb400481bb01e227820ddc62f169e2c2c39a81d307be223c3e78274801300240dd8fa91f4a3e8c35581f303462eda0ddc1831e263c2478586ab03e64922004c1a90be207040ff81bb0f521eac3d687af0ede1dcc3bb877b10061f4c3ca87ff0012060c01d8ef91df7106c21a4ef99e9249147a1400983fe17c477c8efb015e0adc00486ab086a3f4a77dcefd249a3bea77cc037007e3bea0e0c5f103523ca40e0803b006e3be2794c7a90f5e1dbc3bd88030ffe3ca47df8fb9248b1834795c41d08993ca60c1803b1e56493479452438f523ef643f88029f5b03c451e873783462792185c4bf1dfe1d3c39685fb0d5e1984331830b0e6d1df63be88009e5b06a40de430b8bf609241d986c906161b8a39bc24f079a48443b544c78e521cda25fc5fb0d5e198425f84c715891cd639487349e471ca41e187369dff02c435785fb0cc21abc3b085bb242217ec25f8ac58dc206e6397924281631abc2fd866101621d842d2924481631d3c39686af0bf6198c33080b1048a12fc2638239049a16f42c783b30ed61b1c20883070dc502c63a7874d0e5a17ec35786610cc6465c10e84a5248e175c2f286c9241e16943b586eb079a0bac8da83b3046608dc2088317070a07847d6924b01623f547de8eff1f663eac2f78039037102c605881831e8e3c8c78a8f2d0bde00f40dcd24d035607cc8f181ba816302c47918f2d03e61aac56240b1806a02c43ca87770f5a1ff492690df20d606a40ff81b8a49b106c2f784750869492e7f090c121d63d3c8a49081035607cc01c8183037202c48fb87ac9f5b1c6c92585b702da3efc7d686ab03fe2eda925c16d1fc949260978baea48f17ec37052458b7a1d82921c6c70b1d490617a85f1007606fa91fc11d0271036e1fb875481af035c00780daa47b1cac37a8742a4770f1c329873a90db167c326886c88331cb43ae813f87d61d5209dc13b002204fa20bc1ad008a180c18a81cc812b10641cf8416812702540068092a47301bc049523780a2110a91ad19b107d1e8e43d87a2a4670fd43ab52318be206f2917c1af06960792916c62324571b141a78712a4530b741ac522780a204f2912d225223e1c6c89252258e461c748bc5223823a05523abc72d0ead48862fe84c10891487e429886390fe218a90ed21710a9486e30280530889486641e87fea42f22043d552158d8a1c4a909c2eb07111ec63be87b084fb09f413b83b2a20b182c3069104a4231694907c49d099516662d1859917f5079e39681e70c4218943ab520d8c4a0792905c1af03cd48262d387a4a40f040414b52058bba1b8a901c10104260a5a900c101033947fe39686930ea947f60d7862703cd47ee1e78414a3f31ff48fbc8730f29217e439885ea3eb1b1437051f38b4a132a8f8c8810ff547be31381e4a3db217c43987fc9057224c41547c1910e1f028f5c82b1126220a418c847106147a63bf882ea3cf20c442387e4a3cb16a41e78190a3c71ffc41e87aea39f0f348e751978b52465a3a8c72d0ea147863fd888110a9477e36c83c30e7121ae31e86628d5b21ac35651dd8fb621ec44451db84260a4a8ecc5cb0e1d475e3c0888ca3ab1874387486b9122224c43551bb878a46ea8e6d19b11050f061e091cca3a7032c0c851d1836206cc1d951cf842609528d9d1b31505469639491a48f0b1e143ee833aa39b1ca42d186d90e71472e8d78400a3930ef41dc8be8a38f04940cd47d9910e1f628e2c4270852163a8e1c54b09f6144a8e0c4fb0a4546fe06681c304ad46f6327822ca377168c327873aa3730b748da51b7877a0eec59451b584260f441d951b3855e287a8d8c72906ee1b642008737235f22143f851ad89f2163a8d5c5030b1d27b60d089eca35306440c683d30279469e1ed83d9181546962d18738a3471804223489d90fe1eca3fac89d08021e0e3c187f48f9f1e0c3e748498ede21242e451a18e92467e44c87cd90de1f323e4c8930f91467608e802890db1ab439d886d110b221c442519b912622428ccc3cb0821465e06787a587aa06423c0c7810f493d4e7a88f2b0d3a3d4a8cac49f09b5) (ReplayFast.packedGroup 6 0x4dbc7ff807d26063a641a793688c8f106c2f784350b9218cc25286350d2e191c841938d8bf619829b8c41b086d4c660d581dca5fb06ac30893188c7f3a6483a805f2606183c20e93710a2e1144405883d0f721f5c82493410a6a422438c90872116103c9c590370356077419492fd071108ce31f8232a7170d2c1c65389881e0e3296fc1ab260e09a496f525d8c1e49729c3c74d0e194e1639f8710a7070a0498452d98e424b629c0c5fb23e94dfe406937d8c1e113a3ebce9902ea1f5a9bcc1af26f14dee38d908881f303e401452c98e46416a961c1ab258546ae2d2845b003212748d547d78fae420474c936721024b2422e856ca6db05647ff52c99d324b2497d51ef80ba4dec0d79036907306bc1aa91ee905f147c2c0882f10f620e2964c7d721023a6496493678a664bda964d08126da416c3eb8e990412057c7ff807d023a0554194834b069e40dc84481ab0c2201740ee87b50f7622043f687fb10b615b4104848726ce41a4252841b0bde4b229bdc05d00b640dc7ff9379869647ba9bbc61125c14dd62f7860b0d4218ca3ebd0811d3241d402f84710c1e107410487d7206e4db482d93710a2e11444058803107a21fc3dc878725d60ca41c5815f1ffe14d48448719210e0c5c7d4802f01094dc674c92fb26de3ffc9b6905b023a15b42488051027a0c5c843937126e71c648445371869e0e340aa83e926d701d40ce52ff8d8a180497f47d7a0ea3a6402f84710c1e107410481af26da416c9b5851708a2202c41e87d726de3ffc03d834b03ca0e340ef862107f2096c84286a105694bd631292f4a6d74db482d8e9926de4dac7ff536f82be3a629b6c1731d314dae1a5807b26d3055408e92faa6cf121c83485ef08ba183431987190d2e1a9c3509087210642149b2c5fb26c718f433052818f1e4a043195361a5021e3a349c69324654d7e3538632a6bb05c47d4535b884a01f429c845aa6b312742c75357808e02423ccc87f0f3121964398864a62308942f984b126211f463e882b2a63706ac98d5355808602423dbc7b726a721cc3ce80e4a6a3039c014534f8eb217029a6d05b02c23ffa9a5c25d01c94d260f180f301251f9e44987e707394d1e22e8090a68b0fac3ad8414a6871b2483452e1835607c49705341a5ee3a62991d323260d4c0e9818e98a67f1714227533d84b6039299dc3e9032d4ce6021808ca66f175433052dd80d64b749755335835e47ba999c04301154b6e03592daa5bb4b743dd533182c64202997c09100864cb60ab8fa8a6570fa40ce53298846111a993c04101214c960358109020e3c4c7ba809704d2113c991c0e326434a94403531f879e062a98ec10901154be63fd888100d64be298dc1db056a1f463e887b2a6330cac0ee53178b1214ea985c423009a4c2a187c30f071d4c56187830507654b6e96d92d324c14c4e24e84dea4c306ac93053118c6e1952987c5170e214c3626b92c6866b107419a92af25d64b4e969880aa617131422244c3898612f42c75309a10a4c1e309844e846709e4119809f04354c162078762a60705cc82d53019102212c2e452ff862e1b9a97ec31725f705a47d452f9900a1d3a97bc15f1ffd498630c9260a5eb0d340f252f3883600cc21b52f1a5821982977c53524454bb626c8112a48b49143fd52eb8356186c0ee52e9a10a4b9e3a6908aa5cb06bc0f252e382ce3ffa970c25d03b54b7e40592d303b54b763f6880d0e9d4b6e20e86170a321142193d2bd064d09061fb819a8463090411883b2a5b3485484352d7a3e2201295ed2bd0f754b5618b813ca5a720f43dc52d1886a4b3e3b787f8864f06ac0ee832703b60ca4844825b259b18743a6926d2597177434a52c9806610d2963c52f0b1d4b167de8852a587097c0ed52c18bba1b8295fc41b0bee141c21b52bd8fda203422744c1884a122426052bb8d8a18042f352b98a1210da95bc56f08a615aa95ac0e902214ace30086c8a347108c8d14327866a0c9a958c7230e3e416c18b9086a55f185c28e84508f1b20f43c652ad80de0242955c62300e6116a954c041020649ea920c1a924810c9e0d58326a54f055400880f10119037e0d5825d03b6037c3db92a590e61e721d0c5e50bae09fc03b81e2864f184403381dc86470c9c1d08322a547114c29d51ef80fe47ba8ffc3f523fd2f165e68c53078e2f125e6c3bd076e0ee45e652a18082022c00b80d4a53f06b402581c6a353127426e46eb823a04da372c6eb0b9e1b92335c01f017646a2333c66b0b9a199a94ec22d2537222c3e1c86f0f854a6636c86db19a11f1e3fb87c6a52f084413852958c0a073a949c09901a14a46362928f8c021b8a946c39f03394a2e07b8028a513051c091832507114a1e2e585cd0d294686138872b23414a160bb816d1f894a0e91f819aa5031fb442d50bd8c1e184485e41bd835200dc11381bca4ff49fc8bb8721223d49fe391871f224549f608e813ca4f7026406a47158e5a1d92388c7110bae1c52877d0ed0d3243ba8e3d1c70b1d49e62d285bca4ef16f493ac58509b549ce21185a5089149c62d385bc8fd70e743fb87eaa4df0cec44b87e190f61f82936c61d0e9a1c3a935c4230c021122934c25104b20854069520187e64802933c70f0e1a0d5429e52658132034a931c1b1042a00a27a1c05f1e85498619681dca4bf0f9c208525d8f0e)) (q (ReplayFast.packedGroup 6 0xc9c90a90808693059c2459081064f0c1c391871b0e3e416c8449087062314e49164307860e4d3212cc071035e09fc0f1425384a60e8c12c430b8b0a137a183c167061601c47ff831121020c9c1838116864f059c1889081061601c40d78fff00d2018483a8f750c4e122c9a4431182ce0c2c9c0937a86173ffc81b830b26610c3e083808a8617059c033811700e60c1e245932f02cd0a1e083809284f700f495c41e583e63ee20a2c48b00e6109430f845b0a56134c2c785bb256d04ae24584250a624aaa08bc16720ea045c095846d08c642049a090688257045c83a8167061e416c09590810e361c7c844908721164e041a786c510d240da095c30f20b6045c83a860f083a059c6e8926d10b63ea41439049268241a401e830721121c640f2908b210e40dc207838d071e0d1c1a18311076604ac0848107264a3c4c7ba90850306025c359827b0c820b3c004821d210602ac90687970efa10d2095c30f20b6045c1439049060e422438c908702ce422c207838f06220e341a1834703ca40dc0d5885b1f524d04834803d24da01bc83a841d1ba2022c8dc814500821acc7ba8f13210a4c1c04b8805110204aa183cdd10a6a0d3c388838d25ce103c09f4287822e0c3c82d885b1f5249b483a860f083a059c19390890e32421c9599069007a079481b81f31f720c2c842887f0ff2214c21a92fd0c661294841869726c9079608b830f20b6059c38c9087211601bc6e881af06960e341c581df03ca101420583070c420a1a193d26d061e416c08b90750c1e059c9c08535069e40dc38881f31f724ba2187c11720ea183c1c1837103ba40dc95e92ea83bb1c8c4019080822f3ffc08b932c828b41d4307841d1ba20ecc8e88233210648349684117a0ea059c021811720920774840814508ba118c83484232566421c221856f0e42169482d908b01264d5418781090032064409c41dd8e464ac482d92c92115051608b904902ce010c7ff90750c1e37440a2903703ba416c97790892116103c187838d071e0b741a483b3064e4c94842861d0d661d34320827b0d290c9e0b38dd1011646e403686b309c1051608b904902ce010c03892d9100e022c4398109020e1e749b6411782ce010c83a8dd1022e11742368463210241a421192b3210e4e0c22141179ffe41d408b903703e60cd484481450bd217b4936908721021b1495886e6828b41d40f9860f083a4dfc3f687bb25d6050c228880b107a2164193908a822f059c0218fff20ea1f5c82d938125ea422440487190a3a219c84387a125aa0c5c08b838b065205123ebd0750c1e1c8c84092d9258a49b4390871d2612421c3eb9088a5b341d496c92f520b51dc62c284dc886f17f4985412b807a1fec3b884370256002a8dcc2d5236a0b5a1f6c3ed23714d9e03881af24961884144828d26cd0c3e205830ea70b0bac09e52f582ce4e048448071035e41d4307841d08a24abc28b8fff069607940ef862125ea42129c1c56d0ade169438c90890a5a4d629c0c071088d0c9e30781f31f7218cc8428697064d4dce3f687baa6bf1d3438852fd83e64d7a977c719066a422c84381f3062e4124964c40f071d216e0b3804300de047496a90870e3242241a792ee83bb49b4307841d0e421c740fb90872112422c3629381210607747ff92fd0f761fb4406885b08a218cc28b869926a642120eed26d02ce183c037811d0a6a07749a9887f210a214c9645309840e4d7a96cc71d21121c8484386c52116183c20e84510a2e4d4c98448038e3a4224312853506aa4b623d9c1f725f907760d5841d0f66200c0ee84510652145c0aa536d9eea3c4c9b4c09701c14d9e0f2834107654d0e40388730f3a0382936c1670bd217bc9a14869a4da42144349389209121a60d5860f083a07cc350825f1f72076c2e387bb0fda203443484510cea145c9c2535d893a133a906c1671ba21294258920d1e254d4e30e93869f7306ac12f86a11f711afe7d686328c8f420c32385fb0d7e1b829a0c047091a4ab297bc63d23290a1e1d9828709c14bd612d816702aa004404580ef1eea4c1c9a98806a41b042411892a0a3df06bc1aa920c9d334b1431947d7a702420a0b3ce9902ce082c82d87d700be47bc83a47d79d32059c105905b03f240dc3eb937925ed1f5e74c907508e2059c0fc9037035e082c82d87d720924d041a5807b03be4e0c40388730f3a1f5c8248e9902ce07e481b807b035e082c82d834b03be09fc99e8f74a5c70d341c651ab893a136a412c1af03ca078c1a0827c8cd716a43354447835e4bd20b3ce9902ce11f48348423090a4204238907508ba37444128051246e111c2e785cb0c02421c8d5853126e546ae8d58568904b3a640b38485210211c483a845d104a4856299856c904b3a649b68fa88c7f221c4124167a42a059c31f90811d321c6c844853925c54b2634c8632a573106c2f792b8a42b4b240b385170c7e420474c9075083a183c02f8451100a22043fd871f210e05c47d4871b21124bfc83485ef0066157c21b4167a59218fc8408e990e361c7c844908721161b149b390370c2201740b38fff069e48549368623210a41d496f8f7500ea488c9ae53678c4a0d3490a52c98c7e4b2484052fb8372163c09285028c7f3a6497d93670c7d4c0e18886e4a5f74c0c74c936921121c6484392fb26df0c5c37253698c7e) (ReplayFast.packedGroup 6 0x4c947fd842b091e01cc22e80052462018c42d842b10421c8c38d834921023c749888f1ea64b066499287230e3640c481f931120814c96037885b2496117483492e702da3bda98ec72320613fee925819902824c7424487230e361c7c7fd9056a63b1c8c38d905920fa41fc988c34f27114be63a78f4909dd208603788209deb4be477a530b87e20eca957c40f0d660b52920c40f05ad3c461a48f10a47717f4224523190b616dc8198f0924764aba1a1c34302a90d2604b834921112086920808a8f2f13bc05687971041420608485b71e1a48c495746cb8d964d4a833c48d20cd0cd6030845d208e0cd443392dd2102413c194935f20a94c2682a904d00124142840c06320fa420482953079fea40e438d871f207e48b481e521b8c22486c825906b246747f43559232a4371844031871b0e3e3fec2f793070c66215442991f1113a09ec8fe93191f4a486c7fb53078d3e1aac827905320a24ba482a4ffb9ff641c4916906e9d33113c34f8e98a5f34be484452fd90a64bee7de874ea5eb169426452efa0ee40e49738f14a5d74d0c3a74faba5d63eac0bb8fa6a5d705ac0b6905ca11300e484452e98d8a4d4a2fbc5f726e14b9e032874f25c3025c9a1444589e218cc2528444a5bf09740ed400b8016038a96cc5cb0d914b5e0388090a5ab01cc04852d3879e063a222c5e908893ff67fa80631ffa3fdc0f99080a5a30b7c09352cf80e2023a171c1af0c424b9401482e3024d40de81b903103e6410a962c5a9031933a62868ce880174a9400552bd8072183c84492d708a14aee01c90890c1e4b3a95cc0711f514ac625692af8072422427792ab903e1ff2925d24b03314a9e2fe935ca3a7011c03991d2a34b1c8c8d2529587de067a944cdcf0b1d49b62568efaa4cf4cfc77d524f80de224a925c06f255a49060088892a107420c82c43498692038291ed03503e6411a91dcf09095a40ca91bd1e123dd48ce7d691eea463415c2568f0ca45f47bc2f7803d10aa47c49b852219ee640d482386112371486e1949222a41b46ec3a751fd80c6097430881daa3df17bc31951df8c3e116a8e9c45b0b964ca28dec60f0d56113c8ddcf4909e946e6031825d0f6f1edc0ed51a58e36418a845d2d310054226256924ca09341243a750878bfa1112842c58909b9420e10390469f4702cc0144f6382ce3e947b18fa321031d3c30d825d209141d63af8094a0d30474449505b8b4e0632824c80d26e6076a81bc1f7040e40ba7ffc30b0b793ee62708fa985023dd631081e29e531c748294f138d56411a6e8c3f70339224e0aa888787de0672440c62708b521fe3b885bc90f7047494446198c323ca2439d1c525f521c63129266889b01ec226486f80ea4a9a436c72910d9079630881e490d317ac98448678c264b7a004c63d0011079e0d781e690bb0f1c8de485b80824c72187c06d061d214602c93768d3b1a74988484f80ba4b82426c42325750cd603583349097107495742838d660a0a423c1a924612116394923a907b16c491e483b8b52474a39ec7290e7906fe0d481be830b05ec0c24433883610ca228c41d08a1076e0d581da83b306ac0ec47458e561d123a5c72b0e951d1e39587468e871cac3a148378e5246ea3fbc72923bd1ce639487388e771ca439d47498e561d2213dc47904f51e9e3fb87a68f3f211c3cf4817908e21123f6c847102d1e5e3f687968f1f1fb43c74779907a1de2405c83d1015205643788148f7b21bc3de47db90f61f6a3bac8870ee90e76443839c8237221c08d4811910e2042361c8930d8518ee449863a8b03224c2c047dd91261f7240fc873103d1e4e44087928edb21fc3b646c390e21b0a31dc85d0c75172642885c8906b213c2e447e9909a17222c0c8350b011e7e41d85808eeb20dc2c0439d8fd20e7208dc79f0235002e3ba800a8edb1db400547798ef2002a404c065260d200e03592ea8ff706b494a45f5835e492a0dec5f503791f5e214924e8e9f01ac3a747bb840649023d0c423246d04fe396813e8f3b108c910477d80f648ba366c72f0d99086e0d8821a8ea71cb43a947558e5a1d520f1c1af03c507860d781e0839f06b40e741cd835a07320e4c1ad0391072e0d681ca83bf06bc0ef44438846110a224c4230891116e212845a85d306cc17445038852140a0e3c1ad038d191e1e491a4888b108c222443580f647ba193c62326b508ce0d8823281b71cb406d430780fe47f20eec4232435059e032806b1ed5045e1d683a906b100160b3830700de0c9c83a811700ca01ac7ba9037035e00140ee81072092081c82d834b086907760ee832720ea045c035903702ce0c1c037800523de42240328f750116010c0208fa91e26191c147827f24664124103908b20b60d2c1c6840b0316060c4fd86f713d1191e0d7815103bd11360d7843581de077a002c32720ea045c0359037035e01947ba8167060e01bc0ee8005011603a407981e303be17640a58028800b1df422e832720ea107430781dd0a2e1134405883d10b2045c035903702ce0c1c03791ef21121c64843880511021fec4258001000a011c02090691e2617bc21a84b10c8d07761939075022e01947ba80f1064e41d408b806b206e059c183806f011600440aa834b03b91df61939075022e01947ba8167060e134e078923883bb077482d43498f321fe2193c3070692))) (q (q (ReplayFast.packedGroup 6 0x3fb47b98f5d006a3df408384790a1217bc13d830f245e200402286970f62464c7d590969f5b3dfc7f68f731eba00d47be810700da48e422e808b008e01148ad90970a1217bc13d922f10021a5c3d891931f573cb4207821d05ad3dfe083806d26653df6304861104b243327bdc723230d3de6390918e9eef00fc2f8863310aa47c490b8efb1e5a129410e92a89eeb01b40454f7380da3dc60818f6f8082022a7b5c10301151eee02280430082425c7f68f5d2112059c400869f0d561ec48c5919322021eec1428107255e44ca7b3c72322653d8e01f9385037d3ca630892329e3b425c89984170e3e463a78bc45d090e456c8c0869f23dd134630881f903b50bc63c48787242e22740df8f2d03b64c641df82f104220f7c1ce87df06751336266858509a13c5630d806b04be4122788c65f0d7111163078469089e201c7de881f10a611126c5c28f0c42482a432c11d26a120e61478f748cef0fbc0cd4335828e00a20b3d237211103960b380e5066a362c33b8f6f27023df438c8f151ef520869b384e08cef039419a906709c118d6278881d103647c47de92668beb1aac34f904e8b8f0b7418e42198c4a078a072c00502ce171c9c0821900e2492c22e80e51e3a19e431085f525ca096c1a58f6300ca3c5c8de40e5843201940b3924b08ba3c7431a904b0c1e113c40392a501ca096c13085f5211d18d678e800502ce0864032924b08ba16dc41045c79e3a492c0b38071043218d4246800500ca112c22e860f089e201c40f88390cee171c355820709e2418c82b906509561c6482f90610012138241cc0650c1e113c40392a50c4a4cf40f146779e52410a31ac45d107219dc31a4839853a19dc82e8f110e3a202484988070c4a10d495288388cef469421a872302c63fe22e3c0650c1e1aac22788071f7a219442991ef0c6641cc82b85c70bda1c7433b906f20e24ba4836463580ca001422581af08ba123c82e904b0e3a1c8430786ab2126424484a844f0c4a213497488070c6a423c4328676904346f44104f6380ca414c7fb8f132642212a33bc2610ced3c7610c844b02ce3c660388fb89e23412c7d4908e9073078c800825b1e2519e622584e08433059c925845d000a3c4441c8ffb0bde08646e78679270241f438c907b1e2b138498193668cf31aac14e908320b21c74390907d20f641fc31286c525d21c3433c90789e1f026c10d4219800a1aac2f7829d02ce01c4925845d0916189c787905d26f24e04800933503c6424c1a2825b0e323c4c84890950f32206c27884a50956423400485fb052e086410986689e1f081c38e87212126424484a86c525d21c3484786798e7e182c1308679243e18ca41cc16710723c3c38d938120f920e60028f110d56059c925845d0b6e13d440d879900e2189c0f1825b0e461c6c789883926f24e048014839a34a20e47fc4f1380c20392788c16700e20cd47dc904690431c8c38d90432702414a3cdd089095a3bda19ac16700e2189c90081e282cf0cd47b580052496059c4108f770f363dcc22e8f6d0d5612347b8861b03e64bf48f74ef587d21052410c0052496117419a8f6b02ce3db43cd8f730d5616dc906479b9eda117424584891eee3dc430881f30d5647bc42b881f0f350cd6410800502ce492c19a902f00ca117430786ab089e201c40f84f50b6616dc2b590388f3716dc27a4335a4961174410874f100e4a94032934b2496117441080050e9e201c40f816708961e6c825848d208a0cd47fe806f1de90cd6825845d066a18bc7884ef58e9e201c40f92a5100a47c403280e504d2413c77a8f119e2e13d277ac5ef0d2e1a94317904d25ba18f477a832924463d8a77ac03d1df64dc4252850d271a41423cdc1672496117441080050e9e201c40f844b0a8a16dc24792f909ea129434b86a50d3e413482785fd26c517162f980970072089405791f91df5038e12e8063012e00e425680e30f361e648f8879310363bec05784f10b8a0ab406f482182ce492c22e8005104240bc81a8f150b6e122c35584f510361e64788871b0e3e4c1c81f903d2082018497480e504c240ea410c167249611740028ef51ff6208491e90471e2618448f78fad23f9208624588209deb066477a81671e3248f49104f1980de059c925845d09123c640f9871b0e3e414c91690509e3305042a2921b00093bd60b3924b206e3c7404381990a8a41a47d54821a09618440f991b882cf20847b5924b08ba00148198f77091612343088f731ee2059c77a885b00de3d9c7bc874f1e3220347b793730f653c663a7880d1e324dcc7bf4f798212129425592a1048a3de27bfc62f26323dfc83bc3292711419e38e87211efa3dec9748f7ea06720840cc87231ede1c6c7be93111efd3c66403881f09da3c5e2d9856a9e234c7481c4f0f8e464162784c4ab2499208641081989def4aac27848219042492c22e800500de216c78880651e1e3bdc95d8f089def492c032800500de216c22e874f100a201c8f892a50bde0d2407080e5000609a492693711e3212ac78b90691dee143478f80091e353c3e7879039091a40ca787c065089601bc42d845d0e9e201c95292ef091a4da47874f119e223c5681a848b20713c467fd80631e2a122c7884f1580c60d2478a4ffb9ff6122c8334ffba0ee122483548219042066278eca0d0a96282a410d24b0a8a) (ReplayFast.packedGroup 6 0x8147784825a2b611dc8c0480982be409a055c0351de200b473181f90416082410290cd2266440484b8821003201fc03d807722de409c7cc8159012e20247f6880506261e4c0e38137043a06040554821847620942e581cd03960c0c117827d07660d140ef479180fe189c412823b84760c340e3476d8c4e078a0a2c0351de2051410290968a3700d40af8ef0828b00d4778851b226605140fc90cc8a3700d41058ef0828b398c12381452201091e123823d03964a7c2e585cd0606209413e801703c2086c1a283b2828b00d41048ef081c705647f640359cc600d4880851b028a44cc07180410eda1e4424581ff03e6425c86680710116040c4108247861a091a3c8c76d01c6010401a9101012201c40f990cc8edb146c071876d22de01cc0208ff88edb183c01a910120da1db4038806d219a3e648fe889d10a618d48c0476d81c60104048906d0a3600d4880845d091a46048ad863520e241f442946358d5611a431940e3a30200d428d80e3008e123492440e3806a44047ae9081204e456c20d8039095a18d48418f99012e01843b6807300e245bc866845f01c51db684090271eba00d4880935501223fb40228119212e06a4110876d0f2202ba841d081204e01b49aa81571fd918d628d803522021174245916f00d21aac31a50819eba146c01a91012682456c840845d230212b484486ab1ded42067ae851b2682456c01a9101255a011484b825303fe08848c084ad099a2d6283cc04120f105160a29180a0ff3bec8f0863281bf018c06f507da5f64332838c475006a440435581671eba01048f788531f7a01c422780651ed63e620a2c0352202081c28d8721231e4acc8ad814508ea1aac0b38f5d008247bc42b87d520e2425c30181cb043a0ffc15b507b80da41e6081808ca0e3051401a9101040e146c390918f2566456c23a86ab23de215490b906d007e0dec0df41458a36398c305860f2326462c0a2916ea0df00dc1108f2ca0db146c2f785ed22b64acc8c740df812e037a7b3c60303993c6602280908f2f031c266451b8a36425c8c3871f231e1c8c20b91328a37146c8c38035220206d47b38797020646047ae8253006e088478c916f08ce07fc2f886ab108e183c7dcd21710aa18ca7bdc1ff16ad3c6601a848909b244048c0918b0d461ae423f8be68f2f460401a91011f56409c0ff8f99230e16dc8c38f1900c60194866879722dd3c668c38035220211fc35591bd09ea45bc40d889d23fa3c627bad37922653d9e7b3902702c6461a7b3d15b0a36461c01a910103fe3dd47bd8f5d02063e647dc8f66a00720043d881be9f73456c8c3918108e601bc7dc90cd26f2123c0484fb9806a3ca48804f7b806a44040ff803f0bf2088479687af24323dec77d84ad23013dee7bd91869eeb461c021816d1fd93c7628493709e274bf4319451ba30e00d4880851b0056011c02280430082456c84b8fed1eba14241108093006a440422e81ff1e25146e82c851a9e3343343cbd3791ecd1506031825d0c224c6a123c247038d146e28d8fab204d146e28d8f5d00823dd228dd1870f2e3e6428d85409e2717e479691e326e1150603680a7006a44040478047008a456c84b825304423dec50f451b8f2e3e6403680a7006a440428d916f0912456c8c084cd0d5612b45478a090d7207cc41c90cc8a37461c813844b0a36150450680352202081c0ff8f1c8f774b940f181cd07da072a3d9c60503991e5e06e819884f70ea412a40359f7200d43dd90031e32433201ad003219a01c43d98fed0f763e64313933503c6096c01a8f5d0082042404784890916456c8c3827b0ff21e64391913306963c4c81340358f76460480190cd00e200d42db9187091622042998198806b1ecc7f681830f763e648c08035012e1e5c25284ad22b6011c2448442a0071ecc7f6900302da461a833c0470885418e11e81caa0b301bc0455057881e464a801cfb90f663fb4801848d0916456c8b79181007a1d3c40291f1242e493484484a51eba042481992a0a07b06fc84b5033843a08f484b81ef108d400e7dc87b31fda024c08491811eba055c81392ad268201148ad84cd212e12b40f78b96a00301140e34fb9a3021174234847522de456c03993568f67010c7dc91870f6645bc7fec0731ff3122c04847b38f763e6403287b3021246047ae84691ff2433495c92e11012462a7fcc7b3230211a43dd8f9902124b9c7ae47b380863fe486687b301253fe6038808a8f673ee48c3848d22b646043dd8f9900ca183c22e844f100a47c48448f5d101a4dcc021933300de409c3d991331ff207bc84b823d0626071a7fcc0650c1e113c406937303b6219c12d918b255e464a7dcc0431f72409c037808b0f763e640218fb9204e3fe48b7810923023d742db84671ffa433495c918b1012201c40f869f09e93ff604b846700ca4baa7fcc06f011604248c08f5d0b6e3fe40484ffba42e06fa7fcd18108ba1224958915a9f731eec7d5c14103311eee083806d01163eac86687bb008a07bc84b4fab9f5644cc036827f1f5b077c1a5834503353eae3dd8203212e3dfe03681071efb01140454f7b88e646023ddc10700da3dec3dd915b008e123404747bb9ef6041c187809308ba122c8b791810c1e1eea7bdd187020e01b47bd91331f5a409c7be915b008e023c244916f0a82146c5064f7d9efe)) (q (ReplayFast.packedGroup 6 0xe07190cd02de01442828171230e184401a8ef11f32016430292bb265245bc22e874f100e3d0c952800301c114160718349a19a00d40fc8ef082e300d40ba8ef0815b05bc02881712346463c2f680e3219a00d477881f91f32025c01680592652110c30284a5212e02b43c48f62815b00d4778802d0f26485c05681bf03020bac09d417181c6433401a8ef103f23e6422e92670f0e3ef40b89187090e398a0b8c45d0e4644cc07190cd006a3bc47cc80590c2207e49338787113a213c88081db04b61e3442c80a70c7618cc34b9193081e043416a416f806a3bc47f6817102dd0cbe302805303950bc620383b282e300d47788fed02e215147bc910101c6433430880351de207e41af802f03563e6402c80ab0cda398491980850f121e1c8f89217113a134498c826306524ac48b7918105e20cbc1a4915b090e141431dc5e90be217b484b8f67231d14168c9840f242600d4778802f037e48dc84b4349883617bc9b88efb0a1a1414253872510ea18ec361884885e33e647bc9101006a3bc4017805901c643340fc9233010a1e1c44e835f0c224c64958916f230202ac1948789242e47c472f8e61204e01f4299815523be0044243915b069217bc9b88f5d05e214348199097231e180c0e54f7981c6433401a8ef103f200bc7cc805923fa1ee43c68f639ef20212731c74f22dd1eee22e9080851b00340e642898c0a014c3dd423b83c60fb497240e3806a3bc4055862104763fb4071877d02dd038e01a8ef101c608ee91980351de208ec88082091f3202ac31080591cc641b403d811d03c64b94146828906a20ecc3759097006217c496180850f12485c7b181bf22b60bac91346eb809e0c640e383d50dd54b0e01a8ef1041201240288f5d22b6423c23e87af0f1a499a95fc04d08854aee2439328a56300bc7a1518b890e110a847c5f120dd3dd6302805308913c76307847100620d162f8924a848f086c1d9423b8156188401a8ef11cc60a0412381e303c2005c006820b040a44cc84b8345068208ec1d9822f1e2f190410d42479f3200d47788f171ef200d4778805924ce3d74123909700620212123c0ab0502188401a8ef11cc6012c0f1824700f644cc0b290269e2f00d47788f9900b200d477887871f7a02ac140862103c601fc8b7847126f902ae8c580ab24663c5c84b8f750be2182c78e86329eeb146c81392331eea3d748c5860b015600d477888590f1a499c7cc8075211e00d477880ab1eea3d7491988590f1a49b2940c5f10c161a847dc906ea4db00b40425267805a0164042416f82de44ca84ac11d062604f278bd18b1e2e3c7634f91809e2f3c748c392670f1a21649198f751eba462c30580ab006a3bc48f7863322b617a402990951e2e45ba78ecf1d24cf146c81392331eea3d748c5860b015600d4778926700ae423e02e805f219a45bc8c0869f02ce456c8478533090e2202933d233006a3bc47ba8f5d005a02ac0424f179e2e4ca27b3c05324cd3c7678e926d22b53c763c491f1246600d47788f751eba00b42f78f1d257e3fb48c7831b809e0c6c7b3526d8c0a014c391871f2266463c933c31503994946016860b0d3e492e9408084a46f18140299328a46700d47bc8ef0a10714ac2c74f75806a3bc47ba8f79890646027bacf79212e17c4841918b0c1602ac7ba92370f121e3490b8859037e18cc17586a106f644048c992c922653dd6919916f006a3bc402d805d204e43340b98f74a46f420c0558035010a3bc27bcd22d009606b4841923322de10948c5860b015600d47788f791f32026403c8029023a409c02d80850f1a216492591810d3e47bc319915b0bda48dc8c7524b806a3bc4025923322de10940d68f791f3201e404c8029023a409c02d9083015602143c5881f024248cc8b7918b1cc6487c8c081890d3e13c425292649ef3012c841924b1ef24402925c0351de201648c5860b01561a8413080850f161e343ea8859056647bc319821d22b617b43fd831b231d3de601a8ef100b2420c0558085006a3bc402c804b23161e1c44e8f79219a48f613484d0a10700d477880310066425c8ad8605247a492c11e9082a497462c8c0869f01561ae45085249846a0eca91ed181005600d47788031212e00cc8ad802f1fda48dc8c785ed246645bc8c5860b01561a7c3198857103e13c427a84a503ba121c2db9186a46f181418d8449018e073a919d233009248b27bcce63047a072c12386031ef244ca919d181006a3bc402f918b0c1602ac34f8e99089e17a42f7880722b6207c27884a508913a663058e98a46317e477d8f2d094a087493d522d9fda00d40b48ef0a44301448d1521f89aa163a90dc6152585483618981cca3f317e477d51b98bf249b28d2c613212b00b47a1509385ba0d6a847c175230d4236899803502e63bc2841c0351de200ac01881cb212d42063c68084a0fb185402e8269010a41c692881da828b184c7a140aba3160514055506d8a36409a071c0e3204d1e460b48fec82e305c48c34145801a00d477881f90416082410290cd2266440484b8053009e012c8ad8fed1eba11f40a2916f00be1e44813834b03be096c13f8f99012e4c8a3c8c03502b23bc20a2c0351de2082c89981f9219a4de40ac90268157462c01a8ef11cc605147ae80ab20da425c0fc820b041211c4866913322021e448b7506d806a) (q (ReplayFast.packedGroup 6 0x506e1de8f5ca83316a40c853d187ee067a19fc5fb27a10cf619f83970679134602e84d0a82f0144224541580de488a978c5fb25e1504e17586e4a82301ac74c5401a3e2500235fc6bf03b5503e2f7847903c9478e2fc91e2a00717e401f9002a81b031c330504980d641228f1c03f23c5219e0358866a007098c17d9002a817040c26e5409807e17e479651e39df6478c79650498c364122a03c131025e279aa01c5fd009a500aa02c05d03c9500e2628448a80317bc77d53ff8c7a1d343578694a7f3012c9fc53fd80a64fca920c6b524814fee2fe8440a7f317fc12581caa7ef01149f953f5820e137a9f9c23f27194fc650c80a914954fbe06e84dca7db07b404253eba5563bea9f4c5eb03f218ca9f3c5a307921cea3b6c07f0ed94f963e187f2a37b11a48de47d3a11e1f4c15953e184ba2d4a8d2c46b23491f4612f87d1243505be01f85f927c205ba9f1c61101bd4f868f18efa9def3bdc84453df884a136a9d6c13127594f761278666a7b74f6c9ee8a1d054629d29eec2a1055228a29edca17147e0abc51953d98152285a9ebc5dd0cd13c7602f8f1ca7ab01ac0f2508f83fe423a9e9c05f08a14f4631e9254a79f175433453cd865a2da2057c097015d4f2e77b8efaa497017c35385eb041211c4307924aa7933bec92280848b8b12c42e253c790c2486477d47d3a42e1f4a9e2c26105654f0e298835aa7831ea43b7c45d0edd3ee60f4891a8cb707fc7dc88468513189c03f828883930c540e446578cae196c2f353bf836206bc14853bd8876125a9ddc149029e00a29dcc423084e13229dbc3ef02a2066a9dac5ad0b5e336a373c5d70b961b9a9d9c3ef029a065a9d8c49d0992180491093290327032c0c953af88be11dc75d53ad8b3a1b7c39e879523854ea63f88400a40b083c18e505787720a849d444a78bf6481433142998afe129c288429585320ea414a48458b2a415c42253ab853e4ea6108822ca74b1d6434393a4a2670ddc89953a78dea4c729d2c3f50ea94e8e37b8c7c85fb1b641e3864f098e222444587db0f860bf29d0c0a70252416a9cfc0c503194e763af85c2a7371f2413553998c4a07829cbc0a7031533de36c8cf6a72b13fc093445988b246a29c9c07703bd4e4699a84e0a6234c444444301877e06dc1bc8300a71f1284052538d8bfe072a965c5d725954e262cf873aa70f08440b853858ca233c29c1c2a30d594dfe37a86478eee191a744c7251d121d1a9bdc75d0b814d4605393508f7f1f9c3df822aa6ef01ec0ef536d8bfe07229b4c1d304d54d962d385c0a3af4cbc8eb8184a6bf12dc2bd85b885fb0ab40db822b07360bf29adc3cf26a304a40c5534d8cde1d129a5c7c50f0206129a4c5930aae16e29a1c0c523c94cfe2af8724a67b155c289533184220a8c116532f8ca6167c39e532d8b3e2112992c49d09914c8e200839705fd4c8634480f309bd4c7627d854b0a454c6e372913aa6231dfc28952dd89424b72983c65d0cb2179a8c3c5b1230d4bf61ee8746a5f703cc14852f98db2468a977c84f0a454bae2d78e5ea5d30b1c9a2489189f6152c37a851311221d1a970c0bf25c14b9e3378748a5c302d401452dd81d20292964c2dd06414b0e2c0877f094e143a958c5fd26514a968e58738a4cf0b6c36f916e90a3167439288510e7148ce326922d880246bc39d4839907212ca8eec7590b85468e16d916f878645ba8cec62103c146061ea9180a327466c3a4518f8d120a4a8c3c6f50e8d46062d38792a2df0bfc3ed915b91121ce2742c3cd05723a12899c6db0e4944060e98338a19b030c0c550978dee323267bc6db19ed423603b80288d5b19bc35646c38b9e1b0a840c6d70db2315a3f1c7cd0fc541b62d39006a0af223440b85b8a07b397c36b8895110a06ea819c3710dee397c36b855f1de1409e2ce87f68d5b1ab43a450078ebe17027f6d29b0455362e1f98d8a9f33477417f4f79912a22143fb4f67864a0eb41284f6387d61d7420a4f5d8b3a1b5c39c4f438dae191a778c7251d1309d444b42bf857e3a161f384149cc7169c9694e618dfe1d1a72fc3e10dee1d1a6c5c0ef033921ce077829690a309d4444484f9062226a41cc7ed1119209630181c8901310ac2594793818606423c8c24f042e1982375c051210d1b0e2ee86608c770f941c291988bef013c0e3451b8ca63d7a282c1c9038e172c00681e28693169c0c8426784ce0d2403580691d090d261338ea500ce3a22133c05b00ba017c803416f8bf241ba08fc58310e5038e03a919c8157047c174403580ee362a001c003015613648b7816f212e02ac00180ad219a186c91980351de200c40718f4284c714342fb416f806a3bc413180351de205bc189879082df146c813922d02de06b4001804f023a1bac0e681c70ba200a4931809904aa415c1c7416f806a3bc400180751011038e00180ab069202b603b88388007141484680ad006a3bc47cc80590006456c01980850f0e227407190cd04ce4b7c98c9101065217bc0b79057071105be84680ad006a3bc47cc80590006456c01980850f12485c0b782eb062640f2133c0e30c224332131c173226502b601a8ef1104a000e07190cd006a3bc47cc80591cbe398405685050006425c0188f630be200c430880590f121e1c90b889d108e06fc42884d126320b6c1df826304ce05c63f387bf0459) (ReplayFast.packedGroup 6 0xa2e1458f168ee722241bd87728fd70f8437f926f1cc109de3f5888f098d09ce2ff8272822f09dc08b4273808a0732137c273073209baab0d1cd230d1f6616d8895112e1f643f0827505fe0cec0ae87248f67014c3d9555f8022006404555558b4645baa7ac04b00920c7269ccd3929ea32aa69cc6f70df234e2a61d55529860352aaec6f71de1556e1dc822caab3003409c5541a47e5502aabc321009e0c7aaaac017001a0352aa9c023002a0342aa8c041259d553e6e883f3082a0a1406d48338f4e20caaa6c047099954963709524aa975504022831caa9311748fc54fd8ca6346a2b9c5730a454e4608094fc852b4e4414a55478bba175438955458bf6198aaa1c1b1035e0a4a94dd29b098d3c9e86c9043044e3c9aaa0c31d2a4e072aa9fc5ff0cc51a4637f874a8d1b1a3434885e6aa7b053419a54518e5e5142a9dc04900960c8a972c62125c954e62c284a128ad3c5e04f8f169a4f157c69355378da221220c9c5a907a6064aa9ac49d0d0a137a8ecc6c523b21b82a99c55519a9147e427851eaa6313fc2c75497a38a525aa30c3d30b5220ec3359460aa5f17343705461a8c2508aa96c503243d54ae2d886ff1cc2153427d814325dd54a637b8850aa4f0c743018320aa4b0f4c09a83230096062aa91c07d02a950de16e9436aa430f1c7ae551f87062142a8ec55d085a546e287857f09650cc61f187c906610ce61ef919b0fba0ce43f3551387d6544a114c211045154660269292aa2f12ac8fc427187c619bc1384247848e34da8ccc3e923315456311870e848f50a465440a18b1a028424f82469d233a8c1018e90aa271d6c3aa55118af218fc2895509aa1207e4102902eaa1f08f418e550d87020e0c5c7550b8dee1c929a6c3df269953ce1e8830329e5542674981ef1d4152de1e881c3296d531e1e881c3298d541e00a8027027154161f48412aa07188434a5501802e077aa7fc0b9014953f63448294a9f74a2c0cc54f9886a50faa7bc587284551663be9459032d53d637a8ca29d6f118c76a4ead9d5a07cc75b54f3846e0eca9b5d36b033553c61e881350192062aa77c08b1ede010c0c554ed9106466c73054eba516065aa74d4e7040e354aa73cd51041637daa72c45309b5538e3708324a95b52b475654e18cda466c3a254df9c36080c6ee54dd8c4a01dc0f154db8a06163aa6cc3e3230d0c2618483b2a9af0b7c1d954d5a16a3ab41009040a9a70f440e18135063953460e9836d1d455296a52928aa99f193466154cd80de0552a65c61d25961c3aa64c7e10679531e020824ea98b0fac20954c380220552a60c3e9082152fe03892e4a97b30bc0e98c98a97716c497354b9857a084c90354118cba5042903c3f3240d52de064824ea95f4674a5754b5801a077aa59c0cf296316a49ae54af860e4e4c27054ad83de3a7aa55c6f70e8952a60a186ff0679529ea528154a8e30fdca3854a585be047418e5491a92232a2a51c3ad064952861de8738a93f1c2c3ab549d8d0a1d5aa4dc57d0e8d481e3449206a9330e9c16f9497a51606729a6c6f726990ce619c8744a92b187438b5493a8be14f23aac6850ea952465dc81d31879523e3448101262552360d9943ca91712c488642178e62085c1d94331866209b2a44c06d011d4a2e07e928a86730e6c1328338a36b0b7c8da40f981f603e2a43c5350ad5214636b855f10a1064e09a8192a90b070c93254838dc20c7aa40c2570d6a093aa3fc07b03c551f69cd87eea8f71b8419051eda3da1952a3cc133026a00a2a3bc6030dc151d6286922ea8e74eec0cd547183ce51be03b819ca8db074c1b3909ea8d70eb41d1831ea8d3066c8e38154a8cf0c7c190804f039551963278beea8c7167c2d18b308537084c080942f086a0a6aa1ec2df00514cfe36b933e8e131c24a1e5461826600a2a2fc58909b5515e0c79457032151760259292a8a70f6ca29545b80ee111aa2cc07725c9515e02480d4a8ab06440c7804924f5514e1ec8c10a8a30b841d9544f8b9e172c3895435a86a0c929efc42727bd51360458490a897007c0aa544980e2077aa23c39b04d9511604f821aa887070c129544186060ecaa1fc3f70ead50f638285e6a8770d3c0cd54398fe222147ae8c68a86f0fbc1d950638096418a9c4c64d271150d61d68256a86719f434085e6a8470f4c0c7541187a20af40e2821304a119fe33f86830bcd4e0e1f19382823f162408f5251890649429f4c46928214eb635a93048aeb18449f442998aea0a6299ec593267940f62d7903c9d3311a474c454183e6150231ac60f0c69059e23a81669e5311d479452bd88d24af2335c00f0cd54b9e1f192e6a54f127495352df87d2508a8e0c5ad23810de61e193ac85fb0de417e528183fe4a0278ec2051e3948f602e923ca37300dc8dc434382460d0a0bec06325bd046e0be811a9cc30f8473054318b4a4d728fcc03f23f14ffe30e93fe8393180c0e44263807a098a997c3c7265d1e4e1ea8792a577014495d51fd83e647f2425c069109546c61de91b0a82f1804a0b488180fe22023fdc0530ff539862d88e60a85f0fcc080819ea54f4a9c265542d8eb604faa15cd7f0b1d50a60a892948663466c3a487450afa0cc43f3542781e20432a12c2a90ef5508e1628414a84303c40ce51c18a8e4702a0fc3f70ea5507634280daa11b0a4c14b80992119))))) (q (q (q (ReplayFast.packedGroup 6 0x4ef2a1ec5af10894ade0d192b6893f50f4a6d838520621ae4321849eaa7343ac75990a3090607e4503548183462782a1ed4db079650f426d849d2a7150f6a6d8385080a083c81895e10ac64cd42d9856f0d72190c9fc95cb286b282c50a8a03207a284a91dcac508853c4681887649d470144191443d80a650d2107c20f087a3a8ca6d82c709221ae4788923a960f1bdc583520587a203f41f4926328793a8e21e820f09223a8c2fe91ab08913a8e2d99031041e49d421e8ea3252612443b283cb065e108c35c935d081e1124856860129320c7a751c3d3087a083c93a8191235649ea21ec20f206216cc751843d07a2070c2488495009a0144a4083ad063a15ac902840f2baf4edc1c652058b661ae432187650c76127e0d189fb13f227c481e89e8887b16cc1078491092a10ec21e805100a6536c1e5849f0cd21ae42079204893f127ca72856aa9b740c42d98764a94b0f2442852b7abbe27ea751d275026a508a107cea3041e16ccaeb840f058e0f2c20390ad256e5294a6d55df93f227c44f789e32bbe27a2a52c32f084a52940cd52b78796114c26a85b3256e579c24b55d79d465722a6dd2b7092d4ef608082cc9d470f4c10790310b661d9420782c7215a01e421285b3256e125c5628ea328c249ea751c3d3031604cc9454ac587a604d4026818a8f3b514437042e1a096428c0f68eb285bf08240f982071d45083e107845308aa135421285b32bd60f2c95b82e10d72125c2fe879d08920b7c78881cb2bae04e40908025243e1cbc32b42df85be536a170d5eb0b664adc1e5820f08a6115426a84250d720b8424b93bd0bfa014402985ab158a0c92af5c20f2b9157a636685e6a7af173c9eb42e18026004417094db0cae16aaaf3c011277a014402985ab063a536e1d782e129b5083e2d992b7041d57961e9948d06420c7c0d69478841f083c1e986b9092e1e742fe8449098a064274dd5e51d5207a474d55e583fa07c481c55e38b521322af0c3d300f210940c58191060a161c1d991d1013e51e2902d2050645083e09a801107a6114c03c90310b661d9431d818b02aa083c202819aabbf194c81e40c1818200a2aeec5d30bc219a29e7c5cb279d576eae58a072b9a5742aecc0f12625575e19281b929c5522ea459120abab0244ae9c041022140c6ad79030aba345842388ee09ecf0f447b35317a62e136aae7c2df0649534e1dd83b9077a2b7aa20c073008a023a186c30d28814c2e39682dd261540c6a69875b2b913a46ae7903103de081474855cf841607dc74850319d2a07e481855cd89ca2822ae5d5cb03de081475455cb9d3607e481c55c9834e068c4f555c78c021b82a1ac3d1009a0144a1a55c58c1618ca750d5c5213e082c75055c583f207dc75755b7ab32066aa51c54f0aae332a934d26904a6094402494a296ab56dc5aa55b58b2e1654663553b87a650f68e8943d076515862ab856114f92d5651995b52b8a2d52107d4f52a76083c2fd86b88baf175c2e586e0a15b06b40d990aca907197ca595419818a5062856c5e50ba6520a2eec3d30bba5114a28505da15a07bc0fc905d008a3afaae2c29f1409570e2cb85950b263442a71c1cb29c557061be8369140556fe19086c528f556deadb8a17055627faadec3b9077a28aaaddc3bd10a151eea93947aab730dc452c544b802e512aa69c1a729a556de15082a513f9534e3ad94d307ee066c342943f0dda56bc52c8371028256dc1c995b907220ceaadcc7dd10ea29dc99f8a6eab6f29dc4288a6eab6b0a7c50e55b3878e2142a92c3d302aa530c099818aa9a70fdc0cd8dd101ee4dac9008685287e0f4c39691d12b5e0b74382834f028e0ecc0d395250436534c45f928aaa4b177c2e6952506691fd61ee87f5230d56c61f79420ab5f03c46e8426d853e09b2ad6c5730fed569ead195a684db084413655ab87160252ad4d29f0999569e553862f141d569697391cd2711555636c9554ab470fa4a10439d85b60e72ad0d29f0bee062aabcc6030dc555deabb957918e955de36c9576a99f3374a678cdeab3f1a9487a559d869e0e22ab2c37b2ac9566ea0f83cf2a0a0fdc0cd834f07155666aaf94ccab2f136424751ffa3fe0b42acad20105a5511e0db8b8ea203074c1b794472201564e1688ef4ab231fd473051afa35e1dea3f1c7e304dd467e8cf826eab1f409c695558d83f242a2ab7c3e903351a461f086908e7b04b4ab74277895e1cf210fc3bf043e0bdc1768276ab0b193cac242ff876e0bfaac5c64f2361526e602836118210ce68cd872b29360ce2ac4c3bd0e7555a6026927a8afb466cab4857d1cbd12fe31184beab0f04c48e1439d84220efc1ce4ef5879e3bd2ac2c6d9098d003e007801f02790bce3e0839d05e608aaa7ec86b0c7a55aaa32d4651a3a2fec3288d3ca8cb53f43269464a9fb53f45fc5583a3a216a441d849d2b03471ca4b557f824a163aabec685287d55ee2ff8660aaf31b6c69655778dae31a2ab1d5772ac6313aabbc37706ca320a172c2e506b11b3628086cca77f0fcc08093beaaeb007c00880d2aae7007c06955718dbe1674098916e9d0b1d8474246918b621a42ab4c2db2ad155be0988b38aadb0f0c9c4556b8b961a523f5c1430fd555a639586f70671559e1ec83dd1955527e1f8949eaacb0e04627556386d63112373c6c50dce1c3a78bc28505a5) (ReplayFast.packedGroup 6 0x92ca9f5641ac06181421187310b1a161c0d696050bda38e472984bf0e3639b2b1fce2b0e3e3892b1ece390e3238eab02d63d090618cc3559604ac7b1cc42c685871c62391425f8b4eac7711f471056399bfa47f490d8e431c6213646cb55798e5e55e2374d60300ba37ecb1c86e91c0958e62f687191c0e18747018e991bf91ba6302872f062a1ba29b0c63326c24f1a987c7871f7a4c3c92d5579862a55e2b0ec6b12c3958de397872d0e1a1c3c28b83292c6b422c92d5633809608f4b18c10524f558be398858d0b0e38b470f962d884a12fab15c7230e42394ab14c02d005e35bab13c7211c89589639786e0ac471c740015621ac06181421187310b1a161c0d684bf0c3e1c7473486990005587e2588efaac3b1cc411f953eac37117491b47178a621c5ab0ccc0f0dea3052b0bc3a507561cb4b0ac4110ec5584eb098e2508ea38faaface1108da383270cd5f51c321c8473655f58e3a57d2b09c47908fe3882b08ce472c1f1c74707560d8e3a382aafbce1b0e3a39c2af9d5f72be5582eb05846908ea387ab05ce3108c63882af9d5f31c21582638e8e3a8e2b16f438a486f891614cc43756079c061a7c6fe56058d3e37ec30f8e02ac071cc439781ad084618142f35601ac02378c705861123de1aac7075601884a1cc42c6872f0b0e06b4b0084bf0bce187cb01871d1c59580e9ba871d1cd158062ff86032bfe18443908df0abff21a4afec7211cb957ee30786111bcd57e638e8df2abef1c8c38d8e18abeb1c6470b55f38e3a39529f5c5ef0bda38aa27bc4ab0be64fac27b55f183e601ac35f425d80c607cc12e86beabdf57bc5568653151d57be328864f152157b622f84ab0be6113c0008efa8d7f184435f55eb8b4a1702a6ac3cd058e105274fc06f26a907d6a6a81f503d63a7aaf4c0c50999579e194889d10054fb601893ecabcb08f419753c780ba07c4042525b8c36496a34ec4b100724f1c34e55df950613945474a7b89d629eaaedc07103c5556600c9558ab9b0f2c1828412a8e70fa4a3947eb85b61faaa50c777294112a62ab86d70b3e1ca427d85ad269220fc420863f110a143c39c8735072a12a42c05551855e10023a8c3f50ea121f6418887ca9bb4edc4f45311a04e1b7c98844d78dea149a146d4dd09ad07860f081df0b960a3214dc3f3053546f603291bc9e5307cc7944bdf87762f7aa82c1092aa1518e1e79504a5bf165ca3146cd879a4b7a173c2e70d9948c601f9230a11b550c84648918b622242432c07510c90cd603a83348c3301ac30c5581ab620e32a7bc31329ee0c32ab4c3d328f252341924e9b87c23022170ce9b05c14a562999294a96752cc06c54db87ba0f6c1ec8c1480ef01dca6d43a1884a06bc1d0552588ea3b32a71c31f24420c72a60c3c70e7152ce00f813897bf0f145ef548581e2044aa40d19b29b101dead18076920b241436b8914a8d74cb450e545f8b1a137a95bd41728d54a5603e845aa4d3189c2f3443d887a110a902c73b110a0f749d44f67a8ba3a86a2f8ecc8cfb172c22d4561a4020b3226bc435252a4e6224fc4a109b90c161d3839f063d038602c80e080ef01dc81885b3033a0fa43b24303803e004406a4077860a0f4403b86b30cfa1a04357903129b60c0ca604429824204e2181cea109b2135c2028385006a0e141e893bd0b6603f40cd8f67093e15bc21483030ac110a6013842902a9127e07b84950922127c2b5842308761cbc0a492049ecf066c07e85b3256e16ac93483b128d20c54963849529013a861e894c12966136420283851d4253c401a8f670b6649ac248856f2903158caed53bd835a5732934d2b724d216ac1d483b10362070cac04f67a9e20f44750825104a63d9c1d881b102660624a4b52b787a20944a428254a4d30f449344305860a01dc35993bc893f124421184390bcd0c1607e80f700ee0a2c35984d909ae1a2435790310b66536c1e58405070a066ca28803523aa0c1495b94e30ade127c2b0c5612901538e2488423087610e4941948d29c54ade2d495e327720cbc10788a72a1222a414f88ae860b16cc95b94572a4a160c2c3853b076615bc18284912ad2062aae5d509061a539e6a881f91bbd492692494e6aa73163426d525f8796497a5efc3c917bd4a062419280a9e7068c4524303838a0c0aa74c47d22910c0e1e880f7035a070c181831527764a2c10b87112bd150d646484e51185492610494e8885310a42f185d90e1e14ea750c3d106060c4ca11818b0b0e4922107d479031d01de03b94db058e18ec1e8820f02020fa420893930ac616cc2b790310d72190ca9c94352b9608246b094f285bf0b7c75055cd83620942a2fc4631dad5176238847d22814ec62ff8668893f48dcaf1945d09990e8631386568143517c2a140778142577c35a849f041e40c42d9876507960b0403b85632762573203bc3a100ed57362d9856f2b9a4a4c0259480ab9b133491b9481ab9652029d8c1930cd616a49d893b901fa5792050d5df093e083c81885b30eca0f2c16084070ac6573493a945509b6028416e92b6ab9b42b42d9856f0eda57340cd832724524adaae6c76d00f2109407b819b28f20c9c0c5927b0096572c91295cd140d57860ee84410f421804191407780ee078c9c985cb05ba1b84a3355df893e4ef681885b323321d92960c5fb258219a224fc49f081e)) (q (ReplayFast.packedGroup 6 0x4a7c08494f701ad363e225858d27dd2efe025823d2c6213725d4c6450d2e3c6477b4b9f9b1e07cc6c64b998b1a21225b7c7312af524d60818f7c9257112c493c58d09b91916322964e913f12bc27846498e6217fc11f86688c8b07343228df9040e08240f98e0b1aae379403684470df919160e6844b1efe355c0fc8de5015a54e20e6d6651e32073471086451b4e0c6c30793eb0c9235e49fc8e270d4a18cc42988571f7a1f5444f8df9124e483418985cb0bee0874159825b0e9e4df46f2805703c5249e6fc83a507565a04705492580ca4df244fc1cd0c9235e49fc8e272cca08f495095fe8c9307343228da7009e3884b32844b0c9237e49f98e27095e1a945d38e2f0d6654e2324c0a7039a19146d3831b009e0a74b3083132c9519160e6966508961cc43228e270bfe1984a9c86af1c5d19160e68e212cca3c64398872f0e5a06b4321860f0bd61a9431988530c8a24945cf8b97173a194c2578b571af208f435c889f2cea495471686491bc9227e78c8603038a59c47154645839a183c78c8e210896124432285cb0c06227c71689272c6e3792493ce2b02524e043909474913f07342f5860f1e323884352863310a65994225858d0e5a19243ff8de5109302b426e4645839a191437ed65d1c5919267de889d083a06ac401925b0dfa1bfc4248bbf0c922eaa322c1cd0bd63884398872f035a19142f386250c3a37949f48e288c8b07342f5860f1e323884352863310a6599420e872f126a227c495864910921b44125c6e11c55073612581cd007a599478c86450c06183c42d8e450a1a2ec45d1864d245d216e78491e12bd9191642d824b2cca191425586a5174d1916307824b0be6073401e9665083a3c64398872f0e5a06b45b79063173235f434c84b12c3e390c5d4892b124e2eac3fc86450bce212430e86ef1c8d2dbe307824b039a3c643978dfd0d4e2dba42dc24b0be6073401e8f190e5e1a5c3078633245e215428691f11e12216a5ccc5f30c1e18cc42a91f11e12587c6be424b839a599478c87310e5e092c72085ff0cc21a5c3078b6fa45e143442dc6e11c89092eb329477039a183c12584ad02ce2e8c355869f0a1a3814733961d1cb9092e0e694770c1e04a42258f19074a0ebc5b782630a1a1c643fc8b99176248bc7de84910db21a5c3558b710496282c3a783212ce6021c6b9885b1bbd5a1692a9538abdb183c35291ee96df39749fc8d84839b073418d844b1e322dbc72295ed09222e6436b8b9eabff59942258f19047a12445cf8b970ca62d5aaf6cb6f039a5994aff8dfd2bda35f4b41c23d2543042495055ed96de59940e695ed1c820c6c72284b117521b5c5d1566f874a161c189966f027604240c855ff809e0a74aff83130bee59fcb3055ffacca57b418d8f191c1e0a7472083a50756183caff86a710ae1f54b40c41107fe2e4c5c48653056d59fe09d813d0186557ab0fc0392c3d57b618d8e450bfe4834b294b6f839a57b45b7567d9e2a396aaf6c4ad09560c6caf6967d06364fe4afe567d9aee1c846c255ed8636112c78c920d062617fc2fb8e5d1b0259c4248966f018604ea5b7d665174659945d486d7039a599478c831b0e62183c5b78e5d27f217fc3308d850d2e059a5b7c5ef0c1e1a94319885510a647c47de95ec8fff112ca9c41cdacca36ac5b781cd17462ea4abc87fe96df12ac2568daf27f235ba0e6d6651b562dbc39786e108963c641d283af1b660c84b3881cd008a12425b7c3a5075e17fc30195271b5e36cc2558ba317521b7c5b7567b8e3e1c8c70b56798a3237cab3bc7211c2159d67de87310e5e24942f386250e9e3792b39c72f0e5a18941a6870ea877145ca1d87109b6f20148f88db6ace32e7c5cc86df16d959be02283132abe04f2b36c3ab03351bee37d9300acd71cc439682812a0536de7378e2f2c8636da906c04f2419589638c96251ca559a638c8e6eaccf54dc3fc561b91ca19344644f1988ba3c64b3381dd2c3659a423584651c4159a66ae845f1aad586e78c845d2cce0774b0d8d5b1c3e11dc718566788ba48dcb32c58d0b0e132c9fc84c8acc7572453981a113e921e643c8d5d08e238c278cc3ab1e3201b4037819eacab16342714f1988ba3c62b0dc45d2caa5944b0d566187620e940e381cd0bfe09525b3c25f16cd597e2c6858727fa57942675655acaa117424292370a631cbc3968e252cba14c4716565d8e3a1c6470595791c55596e91b8e288cab18dc34c8654ac375954b0d8d56acb31c646b34b5f9aca353c1d883ab052635440f98b5eacaf1a840f980630fa1595623a847d08ba59446ae56538e42383ab28c0731e312d7e12f8b5eac9f0eac0ce47178e5e1cb43118716a7874cd49e18880ac5758ac70b871f1c21582631296091c1951d67058e171b4a1a94a3a564d80663c22934c7310e5e109493455fdabfa384ab25ce0b0e4238aab24c6ab0d3e380aa3bc72f28ed425602790949b7736ec6f595791be2591c38c8df2ac8f1cbc39685309b771094398858d0b0e06b438d8df3097e180c6dd5645884606b430285870e62163425f8df32af21c646f84dbb8e3e37c2425cde92af237c42f6847100be580c0298e990c6a37bc42988590c3a3ef43c68df3109602146dd802f212a3682a8ac72f0e5a5452b21c46304c554fe6ae847f1ac114c631185310e19092e39880031b0e) (q (ReplayFast.packedGroup 6 0x3c6470f849104b238d49fc86491af637ec2568209172d09660e48e1f0bde1b4405780810922106cb328f190b1a12acb268cef13422e5c3fc820b03f238346f39579109238e471b86370c1654da057c6d103923c6412c8e1f1ab602bc71a84ab0d4a171477b8d7a8d3716343e745c58b8a5994b4145c58da2072470f80af1c6a011478c8dfb0b8a35ec34d8de71e52365434ec06d1ed51a6e5cc95388b8b1a942f7869d0b8a1a6c71b80ad1b2902be0e48e1f0da2599478c93f90c922dbc3228d7b1bf61a5c10e8039095a42243fe91f123ee21540578d950d3602b471b9375040e24ac706469b9bce57ec4d642598da259940d682590d36358c6ab93f90bfe19245b78ba91a8e49a46a886970c1626b46a74ba9884a1b44b3287310e5e06b49fc85ff0c922dbc93485e70d2e182430f8d831c0637bc4d6c1f302cd24d621287310e5e06b47138e290bfe187c2f3469b8d361094b32872f035a51dc49a871f0e3639747368b6f0c8a188c9834935884a1cc42c68587035a393c72985ff0e3212fc72a469b808a0eac24592ad0335096612c869b075624d44308e28926b01cc02289350eda3ff44d68b9f9f522e2613f945e935b06b449a92690c0626b473380ad2c9d26b649a86d109561a943219665135a1ae45d48e50935b011478c858d0b0e162c0568b9f0a1a141c6d68dff1b321714a1589ad062659fc94f49ad9bfe0e941d589ad1c2210441ff8b88973f1db43448d0e935b37fc1038e10926b1b4425586a5008a190c21296651e321cc439781ad126a26b430f85e70c062e7c6f88bbf0e3e37aa5dfcdf100e6122c9aa8ce91b412e7e0398b9f03e6381438f8ff91bfd2e7e30884ab0d4a17ac3198857103e13c24d6cdef1c061ae40f98ba6926b1b4425586a5008a3c6444f8ffd1ca224d472886d12cca161c2de85b7151924d60848d83007216dc27b489f8756218626c819c8d37096421287310e5e06b46b2861f0bce180c32acd670a131c6438f8d692c8e358212cc6d11e3209646ab85091aa219546a390890ffa207c34d889e8cab19b4b32963328bd142636882591aae12ac34d866d0c8659941d883ab053a24d435c8c31174e2184149924900f2111cabc96591ad10966368869b0cda190cb328f19008a01cc2f58259053a1ae428484ab0d3a33b424588611ed619546bf86030e3e3612430cba7053a19b41d883ab052e1db46188261173d142614e85eb00e61a6c33683b1075614247b582971b261db412e8de48a130a7432183b1074a09546bc84af044a2fc212cc6d10cda599478c88610c062efc284848b04b258fa284c58d27ea510212ccf190da259944308603177e19b432185870e5a122c12c86b70a1259ec20785bd0ec9142636884ab0836182c2f586372cca3c647298509086626b4b338d108a1314346d6966f2ced0966430860309161b442558f192cca2efc2e5869b0cda348468782590dae394a12cd6651a1e2e9c28385091b6659bc70b81f71be20964a2f4bbf8d3619b43218df90d7238142558ced09162ea46ff4861808a1b4434d866d0c861094b328f190e621cbc0d685e70396195411e8df90d7212ac22a8cec8cab07240d6874f008a072c10e8425035a161c398858d097e17ac03986d109561954430921921123c246c3803d0e3658946b7848b26a92ea62838d0e969f07e402e86be926b096c12f876d1a9d24ae9c084172c79217e0f8805d20e24f1a3ffce5d0e32591c001474facba58ba368c1c91c620c3c0e48e31084a1cc42c68587035a180c25f95792c21191639893b0861f39140e6c7190e3e391cb238e3e8393112cb3281cd0c8a0c3c0e48e450da235f43a7885f1bfa08240f987ff1ab9217e225858d177d1d3e707820b040e3574b418dfc8da359940e68645061e112c0e48e4510be1d3c720860f083a3c6436885f70626594a368c5ef2c3e48642588e451b5614345f689ad1a22192c368883490bf192442f474f843a191418785ef1e3239043a78e430c6e1a644958d7d096247b4b0f492b861e112cb3281cd0c8a07244958e448e9f0c3c2259665039a19140e48e450e9e35f4495c23d10bf37f4104820703e6357470787ff9bd24e045a7474f861e390410e86450bde07342258f19076216341d280a7007212c4b0f82550ffa21248fb8de903f235747bf80af1b2d07262f78f190b1a180c3ff8dfd0c92418c7208d7d0962587c3fe885f0392087432a8e43109237a40fc81f70e9d072630181cb03920114707820b1ab91ffe10482070e9f357420b8e0e861f1d3c3ff8645061e12b47be474f8ffe191418784ab095a1d3c0e6966508963c642c686490d6621246c08ded047a418cb1981f7253e180c6cd8e13062636dc492474facca112c2c68b6f1b022efc7be430f975259942258f190e9e24d46768491008a0c3c49549358ffe2ea43a7966b2cca2dbc0e6844b0b1a1a946f681f91ac63dfc26e474facca2ea45b787ff0c8a112c78c8927015a24d484487f90ffa3ef440f874f09e21a946f64ba98ffe59945d48da727f219246c789351ad9369e3ff8da70d662ea47bec44b0b1a137449ac1cd015a3df48f08ddf041224d46a751e1839a07e40f98d51126b01b449a4f7d9aea07cc6b94da797521ffc0e696650896163435e88491b1e369cb198d7303f23dfc6a34da787620eac6c68d6d03f207dc11e8d491b22) (ReplayFast.packedGroup 6 0x2bcb01861d0c4600bc78c8dfd1c6239146f48e430bda4f52029ce4f0e46384a017c02f015e181421187310e5e1304b4280af0c0a00bc2609539015e3dd4b2f8605005e1b2426080532c060cbc396858b0c3a14ec0e48e4f1bfe37ac72a865f0d5607cc5d986f5177907260578605005e1304364858b2c06187429d8f752cbe014c19781c9056a098c18d920d2cf507260578605005e1304364858b2c06187429d8f752cbe014c19784231e321cbc0d68259082e0d34a1981c8856b02bc302802f09821b242c5853b1eea597c029832f0e5e142c37082b4869b37ec6fb8ddf069a381a131cda91b4636bc6da82631b410ad671c8e5d1c0a39b46f882638cbe1aac28c81f31765096638f8e5d1c0a197c0e4c6ab175e34a40f996791bcd00be29880af0c0a0ad490687b3062a072402996030c120cbc10e84231e321cc439781ad04b238d471c8da927fa17b40178dfb04121aac32496051bce215c92a87d51c6e0acc9e2815904b636546de834b272509660578259035a02bc3029269056a591405796030c3e59243d98531035a181493482630846161c398858d097e0ad418a81c900a61824197821d08563c6402e85c5010a1e3442c96410c66121c2f6965b0fa23812298c0af0f660ad418a81c90caa356a15ac1c9015e580c30284230e6216341d58587075e06b429882b51ab6354c93484bf0c3e353c1ac8d69065a2d7a15ac1c9015e580c15a86272c110ad629881c900a602bcb0186091e32492430193f9056a35ec6fd8e0d1bce00b442f871d04be38ec30e8e36856b02bcb018609065e087430284231e321cc42c68587035a12fc30f9649056a18a46fb8e150ffe378a314d5f900ba1c7470387d11cd1180e057832f043a580c71a8e011c2637b430f962100ba1f4472d45318392014c057860508461cc42c68587035a4ff471a8e13097e588a0e4c1e508961cc405784230e5e1814b428f19039214c46a88d4f1aca07cc78a4531889602bcb01862900a61ecc78c872d00be098c2988645010a00b430193f92cfa3802322c7872bce4c3a301cd751e2a360a298c0531bda37bc9fc91a51ae5072605796030f6618740e482630a62377c6f9884b0e3a378a298c0af0f66098cb01861d0896014c2e285311c0e1c743748df68a63017c78c8531278d17160578605005e0ad49fc80031b5e1c749068e128a633c6492e42b5815e18140169629241a0ad20e4c0af2c0618743d98d690e3a354c18a965880a702bcb0186090c0a3c642c681ad0c8607240f280531aa21a942f585311ab6136c3108d4f03e63c4a298cd5107620eac934861f1a9e1ae46b2829303e62d9a029c0af065e190c1d883a503ca095429880af00a6163434e84dc8a6302bc19784892882031c0ee44f78b0e1c521a6c1f725b50ad66c3871d1aed079612c80ae839307240f28081015e580c22a849483cb02bc0f28259acbe3dd20f2c6a5015e580c3d981e50c42098c12c832f0c860ec41d282551422031c7ba426381020ec41d592490412572a12cc0af03ca1814211872f035a50ca0f2c0af0392121ca9c41c9a46e02be12c81e50eda01fc5cf81ad04b2079493486030eda096c99a81c9015e020436896651e32098c25582b51c0a13dc924834d1df913de5cb8719092e591c70342b5ac9a1ff43ea80330d4a082415a81a709ed098e0d6825903ca49a4301964b04b2079499a834d0df907960e48259015e1b4478c82630d4a17ac2988df91bca097402e8d9303ca136471445318da2072478c80af04b2098c352964d23e221542ba8ddf041236ecb004263839202bc36896651e321cc439686a50bd6098c6f281f90aea2d3c429825b113a14c42578d7920c658cc2e58d93247a38a434a86b31c5d14c612c80af0102599478c8b97092e151429842638da207243528259015e3c64b2691f110aa15d4131820b1b76378a131cf19015e072436886a52c9a47c442a8575095659945d391ef0c1637d43598dee8393096421280af0da23c64398872f035a1f3c0e48e27006612b42f78d810096191472d861f0bce180c72e85c51bda07e402e86491c0208f40e380850f1247c413187211b5e0c4c709464983f2184435593608b8b07240d6872f0e62096421286451cb6187c2f386031cba02bc71380330da23c643b6807f1f5202b412d85c51c02366c3558059010a1e2c3ea82b50e320fe400192e32bf919160e482590da20ec41d5866d0d3e19146f6876d0c92171435c829701e62842324c1c904b219146f6876d0cda2e22322c1c90da21f3c71384ad1b0217bc05780332cca3c640fc805d20fa07946cd96331c0107263e78259084a02bc36896651e321cbc0d693f90bfe19245b78645260e49a430f81c9095a360c6ba8d730bde50120e4c1ad0bfe07243a747cf84b259941d883ab035a1f3c71389350bfe192433692691bf217141498de504be2d8a3ffc25f10bd1f3e05780330102096436887cf092e599478c872d0bde49343fc91f1113a21544248bab0ffe2dbc5d486972b891ffe4248259015e1ffc6f6861100ba4c6419486f70e2e000a3ffc259035a49a430187fe9093096405796650b8a082c3248e132af21ffa3e7c259015e599478c858d172e171432481f91bda1db403f8fa904fe137a2e2c5c504b202bc0d68e0103f217fc9348dde8b8b08240574259815e020436896650392)))) (q (q (ReplayFast.packedGroup 6 0x486442a8efb0c6621a4252869725e23992472ce1b0e4239ba0e4c1c91cb1233e2e5870c9193386c01788cf29be57dc00a8e490e621cbc4728df5035e541495c86250bce36244648e6b0bfa182c34f81671c5d239647287231cb123960178ddd0be204ac71e93e91cd6237e30e9636919f3924234847f1c7a396409595f691933994724802f1bba0ec42c683a50b0e133c6c48257095e089c5f148c399ee420462d48bf8242471c1cf818e91634f4429c84e0915b0f2405491d687470eb41d1831c8fa707fc11087d2914b199c2fe84ca81831cb43b140b7802a02dc0604839802a02f47d1481386f60e045b545198a62146238ed4a32a650b9636282e48dfb1bf438e8f4f09563d1a38ec4af0962452237ed1731eae12b48a946e98efe204a366c6d70b3a2242311c5870b8117161f285c48c070e1491445e38b5e4b9a2efc3e70572476a2ecc0c3049d17463c392ea8b8b0e1484945ab87d22d7a283c2052959109681b81ff04061092237c3e705821042211c02f1ba637342838dd8819f00bc00282231bf9009e1d88b6e802b00549ef402388d2120c764401da39a4cb200ac01d1072033c2d391c50b82007441c80cf0b4e0e940c88603005e0ec4013801500461acc357825108de035206cc59d09f604c498840cf803a20e406785a5004e11bc35785c0819f033c06c8027003a20e43af85df0ba216ac366866881b32324013801d1072033c3af856f0846033c2ef85d1002a008c06c86690b5617442f186e111ca22b446780a90ca61b5c7ad45ab804e007441c875f05961af2211c5ab004e007441c80cf0ebe17442f184230dc224148c8915f095646122d5c027003a20e4067875f0bbe1744334856f87d25352067c0cf0c0622fa067c603019d10960f7909e819f0684452401d8c060074301866d0ade16bc01380cf0d1222c41f18749112a2214a1a8425002a108c2e288bf07d216ac0cd45c591ca506c46745aba0b212422b7c0270b8a180c4754481a0aa11860f99040803b007421280150846022c4a784911185109e2f7803f03fe41fa067c4270846033caf1860329e5033e30180270c86197c0d180cf0d5e1ac477a848111ca165c230873a8903108c21380270c86197c0d180cf0b52132c05386af0d623bd42e288831116466c3e1848112ae267c82b948f12c51206013866d0b5e1d241ee83e30d12256a230c3bd078e2502067c0270b8a19b448c891511e216bc2cb83c70d121cec47a888307c6464a013c5d90e5a1184013871d019e11bc1fb94210c46541c45288df2c36233c0978fee819f177c2e886610b4a1202013c5d91072009c39680cf128a15ba067c0cf0bb21ba43b580270dfa16acad18b628b571cb42d546fd907215bc41c84230f2e53ca067c8390dd21dac2ef85d10cc6198406795a329e51ba65d585d88adf56bc37e40278bb20fdc24080270ade2e64230801500462e7c38e94210b4a034ca8386e91ea23f8c0c188a4804f009c2ec8461090216ec3b5456f973215ba013d5a3004d15be2ef85d10cc5009e2ec856f1732554ca798839002a009c09c85df0ba2198c2f184810b4a1ba47a886e11fc645fc0c189048b5716ac8e246e98dd227744aa8651137915be2ec871d08c215bcad18ba8973317642308b990e3a1cb42e88baf07d625142ef866117662ea42b74bb387aa030c162818b04a648345af4baf8bb22e6438e876b175711845cfc3f70336521ca0f4b99973e2e642ec846117561cb42ef85d10c4612042d286612c36460a5d5c8a5034620e25d4c425003a0054211944c974f0f347b14b9fab5e17625ccc60311bd2dbe017825096cf00bc1d883a505720942067c427084616a406784ca88c311842ecc5df0bb2480434a4b638bbe1744211955314f7198c26646fd94f6237a230c6fd08c12d7e1e7841088c31184ad788c2956b03bc6e84a7b89d223224dbc3bd271126b6aef84e914f5253e211894f08c626862388eca929f10942118473227d1d568188754928b16a48e2493587e2066ca0f892b869e025246cc3850825171621284270b89212e0618110909310b487148398c062362190c3cb0641209e2d4939e8fff1b5c3e847fd86de074c85947d1877a4a923e7c3c32396409a190c2dd070a0c823c4c2dd070a0f941ab4787a46a16e23a7c75d0b851c762d384808e2b0ae48e746fd884a108c24746e98dd226dc329894e8dd3193432789448da30f9c41345bf8b4e16fa356c3cd25d1118600a801d268e118234ec48528b91186230842508463a8421284230d3a11ac23b91408d3b1094211914908ca4582322d55d1cbd11ee1f9819c88df16949dc446188de1094211846088e711f475b446188c2119e76484671d95118623984611da911be23d846e8c53168c41c93e68c4716ec8e24603884a109c07884dc8bab0f2c20a45c58d0a136a240c72d238911be2128423090211bc89f453b8b9617543324531826204b455f451996e204bc55a450b80e24d5225fc05909060212215c5f10c650d361e3864f0b2e1cea0b7c4ad02dd0c6e0ff820321a90c562f881ff0c690ad631e956b0cc10a2615386ac84c700fc9b842598c4621320f2c02f051107263918e1a815f1c84b3d8e52805f02bc0178e0f28ee589a057c02f015e580c3d983150392189477c41c9839200bc0578e470f660c5438c8e44839302bc3d9831503ca) (ReplayFast.packedGroup 6 0x23c23a85ef0d560a740178731076216341d2858700b6132c12786690cce17ec357814500660824128860b26ea059c42a8d71040308046c24251805e375c0b78d82828b05146b2405b802a0724125808f08ea1aac398858d0e5e1cb4128805b028a3594357833f2a06359c147850909b905160178d4d03fe00fc2f787310c164dd42138855094a47c490b8263281206fc10e86690bf61b6c6b3405b8392092c0478251035e11d42f786ab005e16342c3858b0066082415b82e30d5e375c9ba814510aa216494491f10f1a189c93492f3010a17ec211805b252a36e2171c4750756508454142b78392094423a86ab053a1cc439682e315060adca81828f02250ade2c682b685c71aac78e8209006611d42f787310d5e0b8c3059375084e215442c84a523e2485c3c68263281206fc042821d0262016c33485fb002a06bc2c684df013215046d98dc30092038a2a0d1f10db6098a171c015035e16341d58e3724d2137c2fd80991cce400c6d8804901c6066a128c4750d5600bc2c682511b8e07fc5ce8a070d5e0ade07884de84a311d42f786ab053a00bc1d883ab03e62e74357829316c2097c6eb8d65007e1922047c6ab005e37342f88251044235e415b8de5011e355c12ec48300621922047cde5005e37342f88041011e097483d8d92811f01046f2960b00e6023c0818d930a820fe406086af28bd0ade0178dcd04a208846bc82b70cb6355a15bc02f1b9a1aac1d58f1d1c3e22040ce93b702020c1a128c02f1b9a07fc35582511aae120c01888470f5a1f5440f82b7034e13d2128c3b1053a0e940178251049e37342f881ff0d5601041718e2906aa37949f48e1f00e6023c08196571b250d5600a8041075e162c0d7850b00e24b3c956812725c10b8e00a83b1053a0e94017824f0082162c357860706aa18843be850b00e24b3c05a82e28c0f0104398872d0d2a0ad430f91a9018e52221aacde5005e37342f8829d07620eac12d829109b2387cb0595f084a300bc6e681ff0d5609446ab8b572c160d543578b5c86ab01cc14e83b107560d5431381e310e6024a1aace29005e373414e83b107563794149825f2cae285c3e98d93020635e2128c02f1b9a120c0188be7108e1abc90b8e2910aa182c215424b853a00bc1d883a504a20d546e68e27044607fc5ab824b0b960eacb059613252a066a125c72f0c12181c1254609805e37340ff8e2704460ec414e83a504a22d5a303d60b2c26591c38c8e2c86ab161c2c684c9005e0d5432586070c1218340028e45094e0734b05460d802a1a9c14e802f0e621cbc255847519da129c4d186b91bb2179c30e87191bb5182600a85870b1a1324398872f0c12179c0d7860d0c221bc46f484ab1345192e1aa85870b1a132401783b1053a0e94128864b0c1a184437887b509562f8c1118ddb2ce6371a3dace472ce637a2378c4752c16584cb238e468c97161c2c684c9005e0ec414e83a504a2192c23a960b08fa00146ae81ff00e61bc425893271af91bc614e80cf16b1192e35385f3005e129c00284ab17c608946b8864b041207cc6a68dc70cb701c4993464b805e41fc01e936f1b3d129e35385f3007e088c32d4355805e39046ea86ab007e17e40ff847506aa129c8f78855242e504c0df44a78c1a184400196731bd90d5600a802f0e621cbc3038e5d06aa182430885e7035e37b21aac02f1baa17e401f91ef10aa08068f8921704c61b6c0df41fb844a35c20f4c1e903fa353a0e4c3551cb208040e4802f1bba07ec0f782051bea4e046b541fb839259cc6fa81fb1c7a129c735802f1bba17c49f48e48894f07ec71e83551cb21cbc396858b094e37d4438835504023962253c201005e37740f7846d11bd0d560fd8e3d06aa11a47244355894e35ac0e483552ce637d4464802f1bba17c40fd8e3d2c6e187473593d510ce38241438d9c894f07241aa96731bea23240fd8e3d0c1e00bc6ee83ab0e5a00c423896370b96187473584a728764f4a253c02f1bba1cc4402880b242e2164423842b043a1a5c34c86631cc90d5646481fb1c7a162c73883551ad611c42538dc50a8614745cd44a783f638f41aa8d6b08e200bc6ee80311ce2232430785f1083a06a439688691bea59a4253832911ca200cb1a8e650f6a4dcc37a86f1242e1724684864b108d129e0fd8e3d08e200bc6ee80310c1e17c439688eb11e21be425393d324863cb2478d6350dea3252253c21d2cd211c40178ddd0062183c2f8841d03521be437993d3100a202c90b930110b206fc325842b05d6399434b84a691d71cb468486f719252396397924690d307ec71e81c90e5a0d2c2388ba10dee2df21aace7106aa07ec2c6828709b90d560fd8e3d1192183c70488e510d238bc1aa8e4891cb07ec71e846310d238ba464c02f1bba0eac0ff82051c1235ac143819c90d34accb3447afa84202320fdc3ab033607ec90a8e5886ab00bc6ee83ab0d5605bc6c48f77033907ee0fd82018e3639c20fdc3272cd907260e48e1b0e5a1c84afb91d91cdd072670d81c91ad61ebc0fd83552bed07ee1948e1b005e37740e48d6b040200c41d583af1bea0d641ab83271c7a200c3da921703f617c40df47af82ca37120e4ce1b039207ee0178ddd05d60bdc3728e6e83930724afb812b1c7a183c0178ddd0be2386c4648e0903f623949598e2f007e118c0df87af242e)) (q (ReplayFast.packedGroup 6 0x371a0ecc3a5075e0c745b686e5011d0756003802f074a0ebc0ea966d1d3e0c7437241d5800e58aa0e6c20303de378a0dece1105ee394a0d5cd69005e35346a983ab075e353c1ac81eb279905c62558b96828b010c93e408f805e023c6e58dd905f2367a047c2f505ee0bec6d240678132067202dd1b9248a49b201bd2b9011d00ae9008c00801300bc0ff81f31b8d001e0e4802f0e5a00ac00385f10bd637249d68dd4800f00dc0e4802b028a002402d81ab00ce001c194802f02e206f442a885310b2485c7de878d039a07640ea8dda83b300bc39695150e22145c92d8dcf03ab00c490981be839b0174017840f27da37220dec6110e5a18cc34b8763081e581a0b8c14500b600dc0d580670e5a0732003c329035600bc3968dc71bd237bc6ef81a90be200c434f81710c16103c215800700be215442b8de7242e207ca8a88471be6087437993010c6e37b435a86670ece12942d984ec835700bc0fc82051b8d019e01b805b039200ac0a28009005e1cb40338e031bae37bc207861100ba4c6444e876310a61a5c2154067806e016c01581c9005e1cb430581ab00ba4c64033889d1b920014429840f0d3e15d43b186b51ba906ae305803700b6051401581c9005e1cc42c685871b8e37a46ef80310d3e10ac42a8859242e1e3442384bf043a06ac6b981bd04a237b20d5c1451b1a00ac6ef805b020a281a0b8c02f1b8e00c4305869f0689019e3059319113a214c396842b0d2e1a7c9828dfc806f00540fd805b039200ac0a2800906be00bc3938d511aba353c6b28d4d1a8a103c0d586110d3e17c40f7842b27d221544298d5b23e2485c44e88630402352403c8037014e0264082825d000e000403381bf108e352c1df821d064e35a40b881d904ca075412d82d302a21ad422d8d630bb6545c19a804d1aad0756393872d192a31f43a0867108024c043f786c10fcd05c61df80070356075419982db02e21bec33a41718c7218dc0b8425d805e35340f786110856214c44e9077263100de0178d4d0e6216342c38d47006e06f44238d63043a094635a88a50cc507ee0e4802b028a00242c681fb09bd080613480630d7d07ee1d584d30335016e0a2802b0392016c0fd8dfd08fe37fa0fdc40f09ed016e004805b040207ec060824b8496120c23a8d56849758ec6ae41fb90f21954241830e80b737f402d84752c8e37e470380c103f508062c6828709bd030639795c6801303046fe800900b6120c23f84751aa237fc6fc964725663bfa0fdc7191c090026060802f1b92377c0f786111bfa1cbc44f8dfb03f6200cb1a889d0a2e214c9a9842b1c0e1a9438c8e01001238120fdc0c1005e37246ef81ef0e5e1cb419491d51c0e073637b8ba08183103c35980c082df54fc24184851c7d05160a283ab033a0eac01a834b03350516a9c83ab26f2066a047cb890ed9016e6fe84691bf500ae02d802b011e011c1d587ae811f05bc015c29d00b6023c0e4802f028a07340fd8201000a1aac6ea8d4d1b9e082402f924b00561112100c8791ef507ee14e808f0e6217f433186af2a71073614e808f005e1cc40e685fd086e198c34b86af03f600146a68dcf1ae2375c10491a483f708846a38f1d1af5073614e802f019e092c0e68dd51c6a1aac78e41cd849607ec026802f04461aa46e7820900be11120a2c05b039205140e68201049700bc6a682231ac5080614e81c900b605140e680cf0d56120c1009485150508061d588610d71033e0678e40839b112c14e802f040200146ae81ff006207344234201805e0a740478145040235340ff86ab0496136435c8b5c849700bc14e808f028a08046a681ff0496352414e83b107560a449f08d4e84970054a2f87310e5e4954300865484031aac14e848317ce287c97686b883f700bc10081fb1ba9080611182211b0107363d4889d039a37a40d792690c0208020e6c05d2c71051614e808f005e1cc439785fd086e198c33486970d5e0e840a280051afa390c6f4825f0fa5051614e83b107560a4c0e681f3028907360178d4f1b8e37bc9408d72828b00bc3088145039a35346eb8d710906097c016885e839b17c4110825d1a8d05165ab8b530906097c6b2408f805e0ec41d2824f086e009a02dc24b053a0724017873100b60014710803f0bf207fc0478e430c161a840a281cd26ea109c42a84a5242e19a40df85fb19ee39120e6d60b0e5e07349238e44828b1a84017800503fe388401f829d07620e9410e824f108e1eb490b87d510aa4dd423e8d5d06aa37a412f82b2811f388401780050e621cb4357808f1aba11f4128821d0cce53f4aa284a504b639148fc87f9113a13440a2425188fa1abc0178005007e1cc439691e3108e12943d482b50cc2227412d85fb09a2080672281458e321ed2047c201005e0ec42c683a50b0e094202dc24b053a072401783b10b1a0e942c3808f00b60514357820104a3132c9ee420182de0ec41d5858b0082080483c8927052222049c093791ffa14fa100c72d0c0e53f20b7c0730d35051623a802f028a375c0ff816f04a1051614e802f076216341d283ab0b0e051410081f31b8e05bc265824f03364f3c1a594588403182c355802f02ce35c40b7c041075641ec0ce41458c1611d4355873103fe05bc213842b094a215490b9409043a19a42fd81451eee517a0a2c5ef007e080202dc1c90496) (q (ReplayFast.packedGroup 6 0x174c2f286e30bf23972306c5d30bca1b8c0d6864f0cb637641118e048c0f06b410085d30bca04dc371860d1bb238140d78fb91be1080609b840b0c760e94856835f0401102e0d781ad001237240f78dde801306bc00442938d1e25444a6864d128508063968933125a24dc48d8921078e54a209bc5d30bca0a4c100865723a20f2c1e7840b0dc604dc2fc86430d7a3fc4303812d0c6e243232bc1b10366195c1e583b28caf08040d881b30cae0eca09bc013004a04da32bc40b0ba606bc2f281ad0dc6183488490d11f724272100c657035e06b41004657882206bc0d684250cad1a3e34789d90ca226e2347c6530c9e26d232bc293079e24cc327893120ea195a346c68d044e0894828468d9e36088c7984657925e068c4764293a3a20f2c149840b2b46195a345c1f3207112060d781ad0901195e45488b30ba617940d686e3114e06dc32b909c8cff417c86c82211e750a4e33f8293035e1a1e0d68424852702542f085d3035e06c42f2891f12661b8c36c90b121b644c433186af052644dc12f891c8cff06bc0d6842506f6247a33ac75f2bd519a60d881b3079a0eca32dc9710db2276232bc8e10db222ca32ac655034e068c47c4655921206844c7464b8c9605b40ba81771cf1192e3258ebf02d639fa325c17302d23f1a1ccc88b111e1f0c3c1955b0732100231cc5e10ba6465c1ea8661277918de488864f11dd181e4ba864f12e117e630385f912e9181e36c86068c1b24ec36c89508c17247c36c89328c130f6c8d846078db627122fcc6d712d117a61f283cf23a1179e34387568aeb2aac37b8a628a8301d403e87708a7f57bc5108a290c9a28aa284c2972a8603e2100c4251235009e01783b1004e093c3578200802f005c00680d289ef114c8d444f18e5216743ba44bf897e0ebe65383af034e3212269c0f1033113461fb8dd104a212748e344cb87e60d12264c59b2a3912fe53283af190a46045ea8cad19420e041dc941b111e362c3c18c13094f0a843bd44458252508a215c6db1121108e1e785a706920d640c743afab4629921d0c6db0a250d6e3838703011d0d66ab782fb26550d5e1f4958286ab1d741f58752868b067400a819a867f1b641bb94a0866b1a3c345808e80b711dc02d433386965122124c23704920eca196c1f124350cae23484ed1e924df2187c03308ee01749e442fb8132012400a42f9833a0e7c0c842f78c7a187c04742f5899a1fec00242e38e5a0fdc8e340e389f616b42904015802a038a15bc01528e5083e00a820e856b0054ab442b3802a5232148c0152a750a3e00a9478850f0054a9e4281802a53ea132c0150d19098e00a946084bb0054a754259802a5262128c015251503e600a80f8849700543844201802a42320fdc0150cfd076600a93ba83ab005432b41cd802a4b820dec01510c906ae00a833481830054931408f802a179a014c015005100de1229630806311a48dd8924800f001c0188037037a0734017858d074a0eac39683af03aa076419392950a660d642e5861f09be21bc12592bb063a03040478b6903562de45b984830dfe391a0ecc1d507560ebc1ab871703b203040fd8e4708ea38b20fdc1fb08ea583a0fdc0c12c1907660ea83ab075e0d5c38b8e1883ab0ebc43c960b25661cbc1d5872d26820d5c70c92d90e1d07264f68a6a837b001c01b81cd075650845034165862a215490b908e806f00dc0038031005e0e941d583af02ca0c7c2eb946f241605be9db856c82cb001c01b86e507564dac10c8e18806f001c018803702de21e4003803102ca05bc01b8007005e49240e496170d2e0e941d58411170e0e046e58e0d1e3a354a0b8d561283505be6c5809282cb00dc140827f2ca902be2ce9310806f189c1d783ab252a4f0a018c0070e6200c40d780372be658ac12c816e80a708641ad81de806f014c01881af000e02bc7088e2502de49a40b8881d2be60c9c6df81651ac200dc6ff8e3f0d5613c4b1584ab0bf6393a0b8c02f1ba600fc70882030be247c490b81bf037a17ec7278f091c7d02be0188007015e05be397872d0b1621c4af940af800e00bc05787231b9502be0188053000e072405781af24d200dc39185e91c16354c01f820502de05c435a86b31c26383c70a84ab0c1641fa0b8c03f02de17a4682966b1c2a182c38f91ef20fe385c42a85fb242e384c329940882df1a5cb358e150d321c7c70985fb1c2d02be0188053000e1c8c6fb81ff1bee16343b68e0f0d562e749908a0680a7001c01880530d9e58aa029c1af00a63844afa8e1708f249a43008e0a80a71c8c7299613002a06bc398872f0c02179c31295f2806307540b780af000e00bc0ea872d03920e941d583af2be658ac02980312c29014e910831d252100c634b802f00a61c8c6b08dff1ba637ac2f880310c9238fa029d5f3005e38446e58df71aa6378c70585f1169e184402e940f094e096c70a93ff00a502be003802f03aa07340e481d904021a5c35a86b300a617ac0578e111b96354c6f18e0f1c2a59ec0fd805d0aea49449108d9110aa35dc70591f1242e04140249230815f014c2c68587015e1c8c9108e3f1c4a13240b8420183921cb43b085870b790766003802f039a07620fdc6110856214c7de889d0be2018c10093191c2a0cb419589251cd237041938e36839b00bc0fd81cd1b9507ee017820303ee) (ReplayFast.packedGroup 6 0x6c40d680f1240256bca108695073e198403182930186095a031d0cf1f364634031861504d21eda012c40703d6137c04b85e10bb656bca1083f30d2a00940d24407ab46025a141c0c52961089e04b95a305050096078802483d7137c04b85e10ba606bc1138665021213dc34d82c5081a101c33186f126ba0a4c0f591d08d37089c141c4df050513de11384df09ed199626f8227035e06b474884f7881e0a0e04b920128420a0c1674227812e06bc0d682270212141a113c097044e0aec26f85e10bb61a6c08395af2b621a5438341f583ea42d483281ed1d8d089e26f80970d36041c08484f70fce17842e98665044d1f9e2e991a90fce130426647e78bc2174c33144f78bc2174c00981ad01ca1f9c27b932914f51f9e0d680050bc2174c33290990fce1a944da4805a402568c167422783de06bc1134703a16a07bc83246558ca64a7499644df89be201404b85db035e06b42698655004a1acc2e085c30a0e1dc42459294804b134c00d802509c21aa429988928cab025c4028dd105961d9404b84d3100a0b2c00d80250caa224c41081090e061dc417c482189be1a6e0d781ad0a0d137e04b82cb05920b0c14e891d1236248c1ed83b909be1fbc20095b10d35137e04b82c3123a0b2448d82110596248c1dc8805053a2084a0e8937108e2484198866d09be1ed442bc1a7125d211ead880969043025c165892305862474164891b100a1acc989892912664cb4329888b0f86415cad880a70e0d20160788096844f433c8628f25044e12bc4a147eb878e4cb43298fec8fcf001478f84af2131141e28394ad03f24102378c58723a1181e1bf87fe8bd30f4498544098cda5392201c889111e1f6c3c1932286a30ddc1de91b11e460e5c7cc41eb8de237b40f58e12812f229c04b862f11b5025e04b88a7035e004c00d81ad01163a4204bc097058e22a445382c1115e06bc2018409081e0d440db88b3070a22dc0e98df523a10d462f491d0812f0a741a888af114e22ec30388bb11c24e9447383dd012e1674465435386ee1f421a8c0d311760f6c12d88e1053a229c1669197118a167c04bc8e106fe1f4436b88ca80c30d4c1a883b28017018404b800a8c0b181490647d98b2e1b643bb87f68fab004400681548683011496b412786960d04093431b863600122a3c66d2625135e2d884d681c7151c0714249805e09223dac5850b811ebe2d088ac88e711d4239474186c61faa196c05d0659179e021905887eb0fd42f3460387ca180a393c46912491c3e25f8b0a8de700bc6e346f1805e3752368c02f1a9918e60178dc88bd300bc6ee42f3877e0bca10fc227043d177e1b287d88bb34daca34443d87be4402198c72b06610f9ea2594c2861b4fec21e420f87a6083a15fc3bf2b090986157958a84bf00bc4104259805e0c320d9c1b304b1033e1ad8752804f066c0de8dd08013002406781af03620a741308027073e0f341ea918f04bd034e32b88ba804f0a740d881ad049e009c06188af053a06c49034027a77a197c0d881ad049e004c01080d3004e088412f4027836206b4127801300424ef432f80d3004a176415f83e7004e1c9a2ecc6f31239098600480cf053a18e413087410bb222bc31c85de8bb34efc12f4261853a18e41e6825f053a4efa12fc65712b1002606785e9001222ec15288a68013002409bc39f2841002614e81ad036217642f485db035e17949de81370c8600241eb83ef0cae23e44cd899512f21c3c9f386f71106466c3a2825f04c203c47c041a5924606944764009a3a2002432b8922834b069449745e9836206b414e83cd277a093c378865f2b460a7432186d10026008406985e911c2239c45b8ef50ebe235481e88ca8bd317a400488a68de30f3414e874111b60a9c45346d1836206cc39683eb0765177e12d81af002606c40d685df0e4e0f343688b67000e093c932845d094a131426c86f1035e06b43d790491b8e478c6f247af9b9e478c70f47ad87ea0eca2ecc3d50bb1033e14e80cf127a246c15288a9044224e23a0c5e10ba606c40d6824f281a4ef2398c221123912060d7848103fe07bc85446698cd2033a19cc6f706711c9e1f386688e13159c2de469b86d62482141c5e10bb60a0c203839f036206b415d870904ae04240d781ad07de0fdc34d89591246264c4bc899b03a619bc81d82051d551a6e2ed81af0bca06b4387838d1d2224c448e893712420dac37b869a8e2f07bc752470987de091407885e10bb60a0c383c1990036009408684e102aa1c0e009801b08a6024237dc37f0fe91bce0d881b3079a1bc445783e9058a102c1d946f185720f9c20586688d831d64a0f46bf8592044232bc1a10cad1aa60788ffe8d3719bc89c465792220ef41c08657122e1a6c48387f51142362c47982a511d91a6e32b891712220e041de890110a21bdc9db88f68caf0fdc32b468f8eb2507232dc0f11125195ea1088a08c6f167436b854b294118362b385c28c0f069c46a45f985b655c2213c5550df21c92110c1af03620fcc97d42018e5608443378330826f1cb41fb91d0819f0fa42e985e5026e1cb41d282010dc6181c06784150ec21a5c2fc800708ba06bc0d68dd91be2381411082231b0a3974aee84a5098a38ac3088426819f04dc1d284150c0e08042e985e5026e1b8c2f0875f0cc618dc30689d9019e1aa42fc8e048c6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a6ad788d68a53018c2ed89908673074c19e406380c614a42b683388bc356bc45e45818842107c39585b10b01174e2b685c28ab7568c46944818e56108420e841f0b621bd4417406380c6568c24044b38dae1eba240c339119a1204097818100c6106c20e956f276e14cc29a814911720d5447486f7228a495c7ee448180c6568c031826911450ed64898277883610842e9406380c622f403183391312265c2ce85450842106c36b850f0efe222441487a709020ed44c3932f127e460447d812f079209dc0c243b580c60ce44c489970b3a1514210841b0dae143c3bf8889076a18a447d43b5a8320ed47ae448180c60ce49db897b090214cc29a84b3133a1cb4a0f8dd1287e16ec98644b3883a1bdc8b4448180c6134c45e4339a4e21204259939d121e276c29485c30ebe270c19c86288967018c29488fb130a265c4c4855b0c51120693c80630a5212042598985130e139c2f089968967568c294862d1181120603182839146568c47d4063850649e403185450caa1dd2222c421083a1202141c7ab00c712cc03182830f8e26ea141c2830d2e11141fc87632bd50a0e14184b30f6e018c4d781ad11990a0e3f389db26ca19ac40782830d6a238ca0c80c5073e04540218286901f209c47142838506238a3f3c0631375111603184451376111403184b30f8f26bc3dbc55b0bb51eae03187aa888b11142a29278888b56bc22244b38a52018c4d292790a8a12ca3d5c1a111fd1b8e0d5819880c71b8c03185a70eeb0684481406380c616f2398c3d5241202e40c780c9051d1c1e20d8421204e1bc636f87aa8dc71b8c32a806324e11b8e2af85290aca269a19cc55b1351018e19c80630a8a27242ed89de80c71b8ca0e854500c61d6437846e38a8a018c378451f8db20ddc2cf87d0896726ac2ed89a6888b111446643398a8a0f7428f83390702068448188cd1b1646044e3895d128e0ef43834339867211162ed88e2867319542d3859b07ba106c21085db09664edc6c583810772260c4b082a108021fbc3f883390c7e0b6c288844512ed19562ed86548a3f151428f86e30bb6273a371c5450dc51c1e15091cb265919f62218441001a19f2378c9c30bb6276a259c6550966254a371c51f137d1a6e0238073011912ce8c088e280c7018c0d089130d3612cc2cd89c68d37018c0d089130b4e203c40c919b0f8e1a6c4a9865107721b8c17c80f111c51b8e4a980a7266248044b0469b8b4e0f5490480b9031e0324147828712c20fdc1f789df269a260a259c5291356139c20d841f096612d432880a72412254a031c1a10a52106c20f864d0b3e0ef49c4888b102a12cc25c84e7014e23f446085a700c5178620d841f0bc119962b386638ec6170a32ac1a1122514a629495af0cc914a632a86630cca03c429486958ace114c43f45298caa0f7433284d3028214a4ad889cf137e25fc2ed941b0dee151444194e10d5114a62d89187109e14a2331c9df0cc62722345c5a707aa482417d818e8a3f0f7428f46658cca238a28fc421083a1bd48c385b10a3d199646686550cc7157c2ed46558cc6238c33286551199198ead186628903120441685208d0f26c499789488cd34cb4329888b102a12e2332c66304d20fa4a1088a28cc7106c21088bd1312198c47d92712302151449f89970b3a0f1c36b87ab1eb9198e4cb89890abe18a44c44657905a18fc28846558abe18a62d1841b08423d0c36b87aa8c2b1d7ca6a45298842107437a85288c1753943a692a28bcb19349f345e18c9a18a22edc41b08421b5c2ce87ab2835174e36b859d0a1d13de1e5925889a307fc34544cb81f2067a240c41f08421dd209cc0492ae604e2211c2210335102e1dc955086b7165c7bc92ea86b312742d481bd06b20eac1d2819b002a063a1acc8bf0b1d0d5e1e7835683fb07c40fe903e868b1f5495640cf83fe06fa004c009019d009e004802685f7002417d42f780120bda19ac00906690ade004835a856b0024268428f8012132a143c00906890a06004835884d300242114265801220e205bc009016d0056004801484c7002415b420f8012083a12ec00905690946004828e84970024b16422180120a1a0fdc00905010766004826483ab002413141cd801209720e5c009292d06f6004825081f3002407c41b18012092a0d7c00903f506ae00481d881a700240ea408f80120732045c009037900a600481aa804b002442640218012023a00dc0090051004e12481ca8013008400d81b1002606bc012826908160884240800909ee022ca73838f07de0a4420584f70442034a27bd5b10901002620582210011120620582210719102e01281af0d0e09a2110c269004a102c2408025080a19a2004c269004a0024155829f044222ea240c269004a1202206c3e32341101e3b59102844308844ac4293a0625072134c2931246195c203840d004a174c2f2826907a6247c371860b06ee137e1c790da881b246c491802505421cc4453426984d20a4c49186570692029c499840712360ee401288a70442506448e892904221952203c293124609a432b9181114d09a613480f1114d0a4ead188a684d3215c9958922844f074c9cd41eb87a650620d2c35127420e6204bc21104e1009611380252bd6101c0f58097034a06b606285a900c703c417c4025812e07ac26f8227004a17842ed85d3035e) (ReplayFast.packedGroup 6 0x12403342718b4e0f4ca118349152a04d4428844500cf0fbc0338422839f05e41388f630796293c3ae8095174e289432b89f3154610641aa861d07d604b436c932b2ade4dac3d7922b069e2a2ca2787d5244619d443581cf25261a347f5427182f209a44f98aa304e228941568a4f025a0f0436c88890fb60c0450642ad944a27cc1f4817926d655bc55283cb0c76105453087d52896488c506875f01a22a8438882ad0dee3efc0c18f3284e305e44f9932b01ba0fa45528615079a2a84208835f0b92293c09683c12aaa220c1cd87c9141a480451d82a704e117264f983e9079a10441af8aa5079218ec264ca610dee214454a4179953e0cb40bc83eb154617244f983cf16be4d14550835f079e0fac3968a9f1ba209049b58a950ad60d0c1d984c9144a0a2c1e3943f0dda2142264c6d70b2e465c545864d09d21cd4444888b111a1dfc13a8815102e4cfc26493490dda29fc2bd943f1012565a2e4c1a3153d05e62878a9f02f20cb60d38a7082f32a940318a9f034627cc1f185af11a21ba45129197151616545518705149e1b643fb835b11062224530919b0f460f943a4874716be158c33986710dde0d7c506862b0b92066c54a86e50ad64dcc0a0834b0262431c87b832d02f11c162d7863b14c22a542ab86d70c8a0dbc50646e98dd2293c55185970db21fdc44487db141a0c040988a948dd32a8c1e3863b14c22a54343cf5d0cd347349754657879e3d8a32ac12d06010e8609883a08c530fcc901455b8bc6143e9008a3a896b57ac54544458dee2982071c3f10e1615a2031c0e30346038c031844503422642222c0630ca9107e075819c85070fc4382875681c70a0c03180e30abe27020cfc1ab033d107674882df05920cba1acc0bb0196006a013c3f7004d0a0e2b180e284ef16a48f282fb25a5098e07b835881c7038c14182770c52098c287441b87aa43321dac0eb0332107c17c42638ab611142d795a307d24cac0cd88cd02920ed445a8263026a06f2131c3e926d623341da88b503aa231c99585970836107498f84b5013213a4272826311ba2304026804108a601dc8a344458ab6195c1da81a712ca22f41e984cb2832261c22281910316161409a8668888b165c05380c3088a24fa2adc55b034e262a2edc6cf0641143e28785db0c5309dc14180e300c6272c031862913221956ad188d68c53018c4ea862911ae362c4af865512960f5406187931382062c2c283b512de04cca78866981d612040ce81ab0752029232ac3bd07ba018c15084010fe2221499681ad136518a60318369276e260213bc28301c6018c13b89d501c60a0c13b850f0bb7069c4cb44b9814e4d6a20fc0b3035509de031841f139627442cb84b913160fac9b589bf04ee1b5c383877f12da22240ea81bb0d0e26c432686ad139912e62ed89be883f107c47495a3133a176c4e4441f897256bc2cb841b083e09046e88629014e02640d580cb0192231c33488aa8c5337441208149276e06f42cb8629263e062c1e986550caf069c4c446558bb61c1c4b24629883610740948051026a1b9431486d722aa14cc8a1462992fa25ac2f0c37b25f1164e1f5875b0ca91606a7881bc8ad31d4c3ab86850ed512e603189d70ad212e21fac3f50ed515a603185692a26274a2b4c0630ad216744e0456980c6270403182770dae1dfc44494c10e6a252c3269197136514a6164884a8a434cb415091ae899713fc0a4813325a10a0e1418063034e242a25ac41b083e16e44228841115620441ea9397096912e629489c0890303ac0cc44458836107c33440eb81d6039c00d442187e6132a1dac59d0e0d0de607593b281c7038c1bc81a71312568c466437981c6018c4e040e380c60ed4071890b088a235c0318481136627542ce83790b0e1084383896e88433dd420d842107a62b1491d926b0972208c2888129064a062c1d383ad01664dac14844b98b62108420e882b0b0214840af85e086f31674031841b0842107c3c9894b0ca60de44b783d32846064409480a70a221ba425c448180c6275446b941907a603644b7444580c6038c1da8517090215a42c985b10e56106c2108581088a208c3d3456980c6106c20e8e231c3a355424585688903018c07183b50902164e2ce89d4890316c420d8421083a057c0b486570a41038e1da851700c6106c20e84810b26388c70e85690916038c6aa4593876a120428b8063083a164c2b48e3323a6038c6af4593876a120420e85e101c7164c20d8421083a057c0b4865701c517862f08e33091a35622f0c4870912357a240c5930901143ead188e2876b018c1da850f13ae069c3d5450f80c6143c2f0890b034e23ea2f0c24102821074210941f0dda149441688850c7e018c20d85e1283a26444ea89d30b3a0ef446b8511271226cc09488268bc3069c2f0450f8482050420e8421283e1bb4292882d0c7e145c031841b0f6e164c288850f025205a436787750ad618a23bad5af114518a66e8824100ea566c98f81d50ee90ed603183b513ae018c31447b780c609dc4ea43b5834e0ed43d5c8e92b4626723d3c1570a210ed62c981a70b5a145c20d8421083a09046e8814101c620b48f4863f1086144428785b9025205a409886cf076a1784031841b0eb64c7c969856b0b521dd44b984e912cd1dd604c807506421f5412e8f751ee23b3232ac2cb23f5)) (q (ReplayFast.packedGroup 6 0x22be02181aa915b1bdc51848a787c2229a0cfd393033d22ae1f288d8913f227c002419fa85254040cf48a994a61fdc55648a787c628c2452caaf09d22a4a451cee9204a05647f3428d8d4e460a050c28d0eda0282450c0c1049d227e0ff889e864b17ec192489f83de428243ccf75256d21ce1f493b7071610420cfd429296a067a430c20704163ac212ac25510c21982438c4530ee121be0cd814903791346268904b03de428a435d0a903de4152381c04724d507de38181f704064102434c5cb266d219e87786a70d4245f23c8c79104a52196a87818a90c714cc3b8486184aa17fc127458d8b1a539400342f1805e0f3411782f090bf121423c8eca85d30524174485787a246fa19ac2a5148507160e283348c03296c2728a5c861b1104300830c909b06ac9ca484b8a6a0902423d3b715fd1eb6a0389f1025a2932109c72d04261eb241cc3812b7120d6a1f86b3283d19761ea818e8cb342142a143a18c7e0e820a9c3810cb1052e0a9814b00350d76056835c8cb30dc41bd8c42856f4a6462986d7189900261fb86590cba0adc00486af287d20be1b88b7a89e3156454e435d85ba0d721cac39509e120a636b85129047085c3304309805e0c2240cc473134244fa407c3dd07c63a6a3dbc0b90f6d124e913804309251ede06481aa8ef3161405245e181721de22c0c3f3033a066c0a480f8887b1bdc21e45579eba27c21e0c1d3066d0af61ad89e88377155c27485950dae19340dd8889111622343bf8815102e16e42bd8579096e4d4499e40f58dae0dc432240aba76e1edc1ea919707820fcc109819d033603d40d580c929e2062c3d2804f0b0e093c12b83b3057a1b0c05543c18f6e0f0499593b7101e17845338ab106e21604a388a4114ce1b9452a838b2162074c50945e1901e0fa40cd8149232e570c99593b70b02465c0de80c9263e04a440c86ad0bc2208c41045e194be17845264823904613a432686d70e6a2224446877f102e4cf42bc9348904729942fc8a5290332a7453485f914ad203e39f93b70b66203c40c838a904329742fc8a4a90331604995480f87d2518c5af82c70ec10f063db81a7276e29641e08a7714de17e42c08a4687834edc52c819d03320ea453783c1035653c453b8a470bf30d8c2fc41fb899653c40fd81bd029e06ac06083c08b03132c2c047b7a4021eda404c6f724de4baa3dbd5c9276e4cac1f480dd033605043db86ad0fd3068c3f3c9e10c5e27da3dbc3cd0f6e0b1c208835f034627943e3c9e113d227ec37b92eb03a61ba23dbc1a313ca27844f489fb13ee074c153866f233e178a09ec019001a04f23d5c5631a4d1e9ea8c93248f47006422d47798192006a3bad20118350e862af83a08ea7158c2b590fa85ff1b6c09882fe8e63336c37b8c808e0f34ec37b8ca48e0b2e0437b8bb48ddf1d7c2b746e9a992225a346c1d31719195e1b59424835f0f740d7462b86b2479215ac5a90e5a0ad230ac3f70a131bb42b444c9899214222e4cb07168d15de61c86f72c31156e0498e908363169c39840638362507a005c0630015143e03187e88a13018c41a44c980c61de225ac3d50559111684b8cfc87db50c4958921085e74afc3d0905a852f0f4c156420fa44e48420e0c8850e5256240e0857705e506be1ed8c3881f70af410983d507e65044a2894b7035e0a5c28480fb01ea083c8da43c1894253fa107c587041d0d5e8da83ed02a90d4e0988fe8865b158c180c37b0fb109c69b581d4834b53bc03b4179834a09c45388301153e05e455282411ba21a2c0d089f282f309c453883dd15460ef40bc829d141a0dfc20087f1110a506c54a4301865a09c60d28179141a0b1c3178aa0834b2a8c0bc81a52b2a29c4512832d153e0c043ac8aa507ba0f1c0bc829d03420e044f9827107810c060d0936513e509de36c8352834b28945518301154209dc995826901ba27cc41b88830f920d5c552875d03490d5e0bc829d012e143a0d2ca25154209a44f988371106466c0d28a4f0db204b43d784b4834b2a841f481790796104c16883852a9e29840d28aa484ef2a8c5128a9f06022a841a688832336156c5528dd10482158c0d189f30ad609dc5518a2506022a84327834d152a1b5c0bc8357081e22243bf8a8b0cce13a4894884502d615e499e4357954628941808aa1069a220c8cd855b154a47fc0bc4301954628941e38179053a0b0451d8211060209a433a89f31516194c054822d0f86222c9f3430186022a8c0bc8445081e1ad454f8a0d144a158c0d1838313e615ac70891290ca60d5c545444595462a7c5068a25078e068c1c189f3079e518c2228a4f2b421b640db86e5213911161c284c883c342d40f0906488334e4c0ef807b26750c06a898aa4839f169c9bd41a5a69a143a0bccaa3039e29c40bc81a113e6169c18083f7048237449b5868b144a0694530868f28960f641b48aa1041e0abc1e0ca4f0f9e2a520d2c179039e29c40d089f306023744120868b144a169c1de82ad269e0f4c5508381149e0abc32782bf0db20692180c1cf14e206844f983bd02f22a941ee838104e2293c36c830114c20b6c37b85df1cbe15c48b7816d067d0c060bc81cf14e20ef40d089f3154a0e041388a4f07de06740cd936b0d16051c512850f0db2073c53883dd02f20a843e891b10b3e190c545835928610ab62d38349031e) (q (ReplayFast.packedGroup 6 0x1322334c77509d216bc2ca85b30bc6226c40b871d0b71192625f8cd71cc21bfc0a1889723d24c74667452987d2030c98f936b09e3488c0cd4307860e568c0d18b1e860f0c1c2a885ad03ae1654ad181a3163613a42dc883f2336398427844c9a4023022183c0e32b46068c58b41d7ab46075c18380f12b624804a108c8918460e7c673852917c208449968653078e220c44587c90f86132414e822d172a029c13681910cda0c2a264c111014e4eac5ca430781c6568c0eb8307099118060cc941502150c1e2a893b50b6603c4ad892012842134c388880f073e050418386f50e8e225c8f485d10a4e1acc33c45d18ad64622183c5b302265054037818f060e1d943b8856b0ea6432c3248f9522f63ca48ab44e58dea0c02264d20119b6306cad884d319021324398814106e2225c3f0868d0679075e07195a3276a068c58f80e303462c5c34b81d709af480457241d78aa21654a6c889711361f848f48275102e16e427295b109a62bfc0a08371084e52a426b85ed03a6075c789458b8df256ca264d2eb0991156616583e901864c7c995819b01ce0054021811489e356c457f44c9ab4632021ddc3b907762b5225cc1a313dd124e3288ce281c74804071440da8d629da14ac6830d7503ce16180f3052910261c1881285130e142c5422789d22112071c0e3044e0a2445f873f034628dc4f7951309910a2611380e3117e10341e795130512290451f81bb14710a260718227117e103405595130cce4edc1f5936b03ce0f3c29f84f108122ab453382a30512284a204c0e3044e22fc055840d079e544c27885630a7e0fac0cd814926560f1c25c84e910da102431681bb0cda029c53e8757263e114c4378535026a124a25cd32d11162054444877f26564edc54c84bf0bf212e44378a53135a22e4562845300821242278ca2b145206ec511440d8346544c3f3440989d218043e293308513074c1b690af219e103c852426d87be09b2113c289044e068c59a8a930ef24edc6928c65193a17e46894289844e22fc9db85af14ba2a44544855901e909b60e9826c844f17440718227081a0a2499593b707d2568c0558ab110b613c4452853f153a29a444686010bf2029c52b88b910dd0a261f185af26560f3cad180ab0a7e51542c2840909d20a249c189fc881302ac2d78aad116a2a6451488830ab2466c4228749081226b2300c595102e1fb49af440d844e038c0d1932b01ba568c05589f713c627ec3378211054616bc2064227844e174645f80ab1486285c52093b70ca628c481e8a38863328ac50d8a190bf2288a16cc1a30f8d089e071932b01ba0fa40cd8141276e0c6446081a32b4619a41e78ef528aa0a742b185850b0e0b645348a2d10b628541ef8211044e220a18cc0e3118a0f3c46093b707d24cac0cd81410f0e158ca2a85850b0e0b6454e8ab114d217e452b807710de4aa445c42d98b2a0f8c3008a6706e2174418c88bb05b2114c41083b28c0316bc463932d108a220c8cd87490cda53949758600918f288c07a8a1a8f0f0f3c165878689731b5c3298595108a15ec2bc84b709724cf2462c8c101c6068c9db95a30cd327ec4f489e30cd227e23c3c77910e51d0e2d787870e85230605588bfab46038a45dc4e5150921761b68338873b0f8c395839c90430a2c8ca9444899313245478a9304220a8c1f58a9109920d3444587c310ba029c9958a89276e21bc98f8135104122d6556932d1451216e558932d14592026310947e8d374f644f2468593f602a4516431987c2202217fc38105fd004e2ff801285ef4b2c17b430986320c2204bc2a3012d033e2f880ce89ef0f9427b40d98a9a0362324c48923a51916244869a8b170ae492f411f8b16047a10fc729043d0e661dc839885130f8c144442786e2109a2dbc4830c9116d622f885a81c7069c07144eb87b60f7452144c981562882071c8b501c613245368cb109d633143428cc9198e03c4a148c7f06b6068c62587791625132645a80e309ca13a465d8cb914d61a140788cbd285231f41ad84c90ef23122071c8b501c6068c2da8b13076a29b22dad3b70b6e16d432283b5015629dc50e8a7914b219a6334932c876b03c4269887105f2052405e83b48c8b068c9db8b1d163e2bfc1b886450d031b5c58a40e38b66038cad788bb01560b4c34086670a7e4f6c88148bb8b66038c3428681283913260d18b10886322ecae4442f886210bc26448bd8292053c13248b186d21482342c3f701e21a14458949c916f04bc62648b5834e22d2253c3b9094d14861de852090db0f1c151886c8d7f023c35f477989961de405e80b301d61b8a3bcc4cb117212040d580eb0ef122d69db88b5116e068c45d88bd1912339c078942109a60e7c0a4814f04ca062c3bc825119a617e462a48bdab5e22d245dd5af163d22e61e98135031522de45a95b50e7e16cc3b281a3116e03c4a1084d3073e0ea40a4814f04ca4e3c0c5825102a60adc1c4931a916f2bfc2b185d0916b1a040558a5914da158c2ca85d114f2036ca0e8dd11e2e22d22e8c5af0ba122ce0d38a6d14ee29e4a1e8a1c8ef306741d4877905f11a0634085b304821d92340c8b70b663c442d988b3116e22e43b24307860e482c34084e091730e240a980ab0d0a0fdc3ab853516aa158c86b48b78b661daa17bd28705ed22d633393db0a7e43b2459c0ab0599) (ReplayFast.packedGroup 6 0x109e07180571a320364689433d87d6109c19e442b912e47a498e44278b5e015c0718563084e10ac6638a6d197e03d4ad88c7e88570fac07185b30ad6015c2b185af085618ec388842f14ba2a2407a8a90885f18ec08d8d8b085e39840a186ff112e1f848f4931d185621745d1442f96fe2f4460686f5053e43e2215c2c7059628845488a0915120f1c37a951e884f05e46608d171a160b2c07a863b192d0cf602b8427067a312c6318a4b07d20b2c2ac86f516be2f1c1af83c710a2317a19ec55100ae1d04217833d09ca326a19ec057067a10c46198d1107c604c421544318aa21392217c55109ca2a42213c0e302f2568c66043eb834e015c0d184b92b462c4a1e0c049296508a614f822886af050c37f931c867b03bc443430181e20c2a08dc3d501860b2408d88b9031604cc075860085cf56c4643421386d20cf20ebc3d501860f0202bc1a700ad07161e8943683770e142e34057838a0b9c02b83f701c6075c2d68551042606ec53b949d0eaa1bb41808a4685cf015c2ca80e30b6609742d685512a26199c2b595a30a7e3934725917309d222d45568a990dae220c44484fb25850b66145830684bb038c0f3d5a302f1075ead78178838b015c2ca80e303ae0b640f394f129460d5c0bc8a6f0b5a0fdc6e8824126d6050453b829314ea13a432685b9107e2104415888523821cd437686cf037a03dca1f82e7038a09721abc05703ce53c41e880c3004e062a16cc1d701c6084c0bc8a4714ee03645374213ab5e015a0f3c1a30e7e10c20ebc0570e5a038c2d983eb0d5a10bc0eb821329e2158c2b5852902f209049b5944b06ae0a440f3825105664c7c11882352b320b845088a1305b2282a109c6ad2b461fa20ebc6ad0b2a084c29481790b5a154424c85b9108609d40eb8a55084d084e35683cd07d6068c2ca95a302f2279c4f489f70b5a15440a182db09d209049b585b902aa20fc09187dd04261cdc15c89e0885f015c356842f0c760b143f494f10bd20854113442f80ae1ab42ca80e32b4605e42d68551093216e4420829b110a12a4454840d8c5e282a1e0c2411ba21f54045818a85730f7c15c4307aa8e50fa16cc4e909510a6e55682998c5e284a113c2210481069636d95868237030c1ea94f10f4a062c1bc858702660304a1b4057834e015c08d81a514f106ee50e8a75044e29da0d2c11b00ae29bc07185b30ad6038c02b811b02f21bd427d81a5143a1cac2a893b50b2a16cc3b28a77081a22cc72b83c710a22224446879f02d61dfc14c41a5834a16540718057023605e42a893b50b661bd40dd876914ea13a43a1866d0cde28cc14d85d083771bd40dd8a4701f628cc53794d9112e47a498e81410286066c1f78a5883771bd42a8830114ed069602b95c90237015c08d81a5037628b445280e302f216b42a88845156106960dd80e3031205e416c885b15622a7444486d704ea109c0d28a6885b3038c0bc8a5705b22ac20ddc189079e0c1c5578a9d03762ac2183c0e3031205e42a885b3058e2ac416c8a5701f618ec2b58a4314d21c4450a86f903a652bc86442d981b22a7215cc36d078106260d189fa8237015c08d80e302f215441f482d9031214fc21782b909d212fc55688b514524804008800d1172222c1e3819b147e055405387c3042218ec14e822c857316bc2ca85b9107e21048cd8885116a178c9008a17108a29020c4c18924020fa407181790aa216bc15c8895112e22148f481a5060e066c54d81410dea4702183d32d118d0ae60d288a7230d06961f4936b079e0e140d29462831348040c441d7948a299c06c8a5e8313038c0bc83cf0aa20ae41f485b303ae0d7c0b9946316be1ad4995936b0ad65154a77864b1dd606242578e72857316bc2ca82b90b710b6607181790aa216bc2ca85b305b2126ca7884bf0b723a1418344bf87d216bc2748a9909f64cac0cd80f70282088425f8e6109931bfc9774307879e20fc420919b0c7e3984183863b070a0b74a31886505e204a418f86cf238628e42f18a988937038c0bc82d9085f15442d78595093216e4900842e893313a41ca8aac885f20fc8cd842f1482178c556442f9082221441f919b085e28fcab68a2e885f178c1caca5301b22a62183c4bf0bc628c216cc3e901c605e42d782c716be0d7c16c80fb0c76229c8c388970fc247a413a86f5060e4cfc98e814314cd0c1e52f8a391416074ca5442d981c605e41f482c716be0d7c90081d78aa20c1c0eb889704ea0b62183c5510dea0c0416c8a2f290221d216cc6f514aa1c9215cc841110a20fc8cd81d7265a536450b411b80ae0ae408d81a313c627e499688832402466ca6c873685730b6415c84e9034627da15cc2d9023615442d785950b7220fc8cd81a313ee178c39b82b90b5e15442ca85b9107e466c41e866d0c510b6616383cd023615441f481a3082227e41af94b903361cdc37a81410602279c31d82d883af5364520411b81c605e202bc0e303ae0c1c26495a3276a336c672855109d2015c5f0884519cd015e9da8cdb09a60504a10839f2b623224078859509d216e442088850c7e20fc415899901860e54673818b19a615fc24c849b0c9a4e2439a812920d2470428883930da6015c380811b085d0e564428ce719a64e2427d839489930c1c0eb859501c616bcad195b10c9213a433485510b7220fc8cd85e31cc2)))) (q (q (ReplayFast.packedGroup 6 0x8fc3c883870eca4192070c2c305920a740708b5b17f62f0c1b981b481c3028407081ad02ff06845a540e183c20b0c0708b652b620f6c14e956303ed03861648bcd0586028434b84a5053a0dcc0db87550fde1fc43f987c90f8222143de902704de0f6c10882290456029c32182f51a5e13cc40d879901c2327c136879e81c308440db81d3073a09ac106817f01c10bbe1f7842284df0a7416182c9179a0dcc3aa87f1110a409c61a426d87de57a4413866b00a20a1a11fc211077e1a5c14e86430d621ad49b6822b21361f0c3388673111608fa0f1c7290f7e0bbc0f1423f8c864db426380050daa1b74279881f0a1d07860f08c4f058630141ed82c9178a2f2463a94390c5108761088c4f07b62dd4ab18c45094e074ca3e41e183c20b0c5b2829d171e0f6c5dc837703ef1f3c5d641e183c202820f1d29b0455078616482410fd620d406d84350f22567474841b587b605663e78bf48143568c0ac8b752b5e02840ac829d036a0aeca328b5b17722e3c5d28bbb2aca0efc13641b58142056414e81f682b3568c05095af053a55940ac8c7518c2313c63b83bd0b3e20249024159814255940ac95af053a06d415d946517f62fbc5fe8bdb078609b20dac0a12aca56bc3b3829d059e078c0da823f04de533cad8838703c20874a5e426faaca1d9c1c7913483c70284ab295af053a078ca6783b70eaa1fbcad89567043a30bc68d8c9904de347a10ed567076e1d543f888850fde08746a08d3d187a09bc65441e3aaca1d9c1c79135071e21a40f1421d8c9a563a0acc0a12b5e0a74ad3821d28ca199c3b39565226a0e1c0ac9099036e31d46308c4f18ee2f14136c59f240905662fb90011fde3bcc0ac81f920520d2c86740a185920b2c16180a1104256c4ab140a185860b2c164829d01422f2428f8bda81430b0c16582c9014255943ec40a1ab620a7416482cb05861fa4ad78373077e1d543f8888510520f6c3f787dd0f9220fc4208c991a3e074c16d871d073a09b419b8d151bc219b40a080a0908306dc1df87e906e61d543f8888510520f6c3f987bd0fde1f749968ca929220b6c19b815f0419147e5e183db0a3d20fead88386905330f49968c2e8a3f2fec28f8bee8fd32f6c0db8bdb0fd2330a3f6c8130fd920865dc8b5b171e2e942908b64902f3b040b48fc88fd7041c6e840db8d621ad406d41f78fd607da409c47f10bd202663a864d18e51feeae8846d1da91fb6a928ee08fd72ee45d2864d176d1fa660e8cdf04221faa3eccc75179231846028521189d18260448087003507de5dc8b8f16ea2e945b283db077a0dd437d41e38c861dac304956520ca07dc10281e300e23b1a304cbb9171e2dd43048b648f97047492b469186ae213c34847c7a82a134a3e2cea902d23eca3d5c0bf28851b0691f84d28043187401042a7854e1b0461d82a5176d0a9e60e8cdd054e2e3a25fd3fb097d1e960d08aee8f3f068459c443da69a0a9c21e43578b620d5a3c8c7fb2b5114a61df8529094d0aae15582a116c91da60d08af8832f0fbc1bc81970ed204423c2c2a3270d1dd62aa87468ed3051c05b439387261e123abc5550f550bde078931305ee46a232bc2010cad1d56200877b07ba30fa3a4c0b726b916e61dc85b88e8f1bd477894d88e870ef41b081c12751195e3f786568e5703b400d426f8fba1f2433781d3066209bc1cd80dd1f560cda38ec3dd2b211c06047810a8df7167c91646298c522dd21f8c3f12452424c40487568da70ddca1246c185620aa45b246bf842a4b7235dcbdb01522c6234ed56f0d1b0d543ae85350b851a0eab781410cf316c437a931d23d63d7221ec66f0879114e22992750e1119a627d8828803b00748c3417187ba05c22a0c4d301e2150418591df0ee116b616484d301e2521403785ac8c930a9437d463f8d82212c8ee40b3a6ca169ca1084d301e256c41cf82f9031e02f4059811d0356548ca6684e10d665212314c2ab06fe1002305d4ed265917a61e485b12b49160e38485670b06161430585c28ba34e841cc45b9a6624f9425345ad82921afa21ec8990f9a225c3f0843c8b2b03c4438458ba33a1aea2acc3d3284604cc13281908a5315f43f7411b8ef2046a288c6f50b6210aca6c44e9814e13260788110897f3dd412b44679ece1a7423343ada22a3d042569126864b1e441d6832487d71f2c3f0885c844f038c1f581790b5a089c12e8057048229745488a8902821be41b8931d10fa4cfa16cc2d9043512e607183eb02f21544113805714ba292c548842f86e21be43ec43ebab5e0972113c25d0e5a015c1f581a71ba212e41e982dd286e126c04f8a6d044e0e1421744b980ae038cad881790953292c54880d91511126e12083791ba2051c1328499917203aa217d4f511710cf63178abc84bb015c0f3825d034e332212ec05703ce568c54941e78b5e015c07181a703ce330453695b118fe39840a186ff112e47a498e8cbe83cf015c2d780e304ba079cad18a5d1cc2050c37f889723d24c74544425d80ae0974ad18a9084bb0cf402b842f04ba568c90083e90b5e28dc9738895110a0d34510932b03362a2407b802901b253c4525433d80ae0cf4ad18a8e885f568c25c433dab860cf2213ce610286132219ec1a707d6015c071833d1a32332469283cf084e31945498d1307d20b2c08d863b08222fcc64e835f0b15) (ReplayFast.packedGroup 6 0x1daca0f959d227502ae90095a305a6165c02b83f5044e544c0d18dd101ba06cc1ce832d05b2220c37681790f9250fc05593b70cda0ae216cc0d913e10b4e11381a3036627e210ec2d30b91063694f85f7031908367fb81f31fe9065e07788b682f71bd437c8c8881df04b40988b148143089c19b8227014250641cf817b0b2603bc2d9850906590286113817b01de03640d1819701420b6458241978346069c16c832d15fe1bb4106417b89e603bcad181a3034e15442728b1e81df087411381a30a2a0b0c0bd934316a21d040778197161905ee113817b0586068c0d38227163e03bc3a0819715fd1456ad181a705d63084673837b056e1dd20bdc2c301de05ea287c6b32bb113ce0d68226843b087411344c783a60aca25fc80f18460f7c64444b987e21caa249c3bd24650d362ce834c85671bfc15941938aaa064a135c73f04d5119e95f84be88c30ddc29444598b3a19a2213c5b1084d10be2ce926686a31b641a840e987be03a2211c5b1274d028616580a088070edc36940ed81da11621fdc05718090fd6175805687e302d435f43bf876e100a1cec7f713cd0dce08982fb02290d86329849286bb1bc4996434d8dbe409c3ca8514866f523c02b42fda402279217ac68515250bb61ed83dd15e50b662a7842e85a71bd437c8b0e857b4edc0bc42b993ee278c4f289e905460f7c94b42b5857a27e2159c6e91cc10a4e175828ba402015a141c6d70eee5302140c3f5283d09f655b836b157109de85381f91d6903ce34480f284e31bd45c2426f90d611840ff886a84db3d9c23c8466847f3dd4751422b9d5a0824ac6422985ba0f2c13e8788843309440c541cd879622aa069c0d326b903a6108829f26d101de07484dc80a7014c3c44057834e01dc0e680572b462ffa02bc2192b46015a10cd5a3043107360e68077044e06cc39b405780ae305a10cc1eb03462b920f3c7112311073603b81a7146501de03b95af039901de0e695a300ee069c12e81cd035a068c57a41cd80ee038c0e68077034e291c25c83cf10760ad20e6c07701c601dc0d38a4714ae079c0d9c3cf0455038e0d189e680ef01dcad780e282ff0e6c15c40e380ee038c0bf8dd101ee0fdc9b5824101560f2c2d98563034606cc4f08383039a0e1401483f10ad6086482e41cd93c209046e894710faa56644f4801503a615ac3e241b387ee1cb4ac182268327050c37c852282ff01dc071817f0326068c4fc419382fe374412080f7039a068c6e880dd0526278c4fb81b313d20f1c151888307be0dc43e492970cda50fc3768192839b0f2c39682dd070a13dc014955705165114141952e82ff374407b83f726d60f2c39682292b06094411f838502fd06ce4f1834d13ed064e42889f081c701dc2d980e3015657246e880f707ee4dac12083d10e5a53c41288569036606f414880290316513cadf823523ea21ea071c29305a64f6c07185b30ed61d4a071d5c907ee1cb42d980e30996064c24e85a9039a163c29b856884d71bd439840f58df229a203bc1a7034601dcad180f483ef1b5c55f40f584ba07ac58f85b3163a1d9407a8b1b0bc62254442834d15a2031c07882f72bb246a40868797250e130207ac1eb163e07dc56883c701ea2c5ca6c8895110a3d7458a40f5962a158c2d780f5108d01de0d181a700ed091e1b8950a80ef01dc12395c90b5e09ac53b8563276e29bc07a8a5884d7089c2d483e302f229dca118a6f02521b32123c07714f108fe1f48b5f07964cac0cd936b01ee094498f96330b8e529a114c22b01c501de1f48227047e08a4123827100ee02ac135407782f209b416383e90c7656dc03b426d93f2278c1e394d9112a22142ab4247844e0f2c1158229047e15bc123817904d727e44f183c713e21a1ca6e424787960fa437a94d9112e1f84209819b13c20e140a0885d13d108a611385b30ec208a43f3423f844e0fa413889fa845716a49698281032108a68cb9592843f04bc54e41e18cda576206dc36b03c103160628827004e010c028811501b657a210ec0f12a6905fe1fb936b04821f541598dd107a617740bf947a841b0fdc9b58241028e02dc6e880e70442507ca1f88350d5e553408a41f78592197c35e41e387ee50a4a4f870b02a20d720f0c6f90c6d070615283670e3906d624e85d882ff1cb41a182d9076505ee062811081c31b64392887510ee20ac44295ac81431d6c49a4097ab4603c404b80a102f62e3c15d80e11ba21d9c8d482f70f2e4c4c3b687b3250e1304283417b812e313c5ed8b8f01c2337417e8cde812f025c05081ad0ed1025e1bb81b50142025c8cb817e812f480405081ad076e0a740da8c3d0ef61fbc3e4919b0fe22fec0708d3d169605ecad78d41012e0e74a5d80dd048d06d605081b5232e0e040da82bb03820f6c3d241c1853a1f3c3cf41b5a4020384050829d03820d840f081e3035a06d20f1d5b117a506d61fd8361076e078c0da817b2b622c220f1d5b129350786ad88ca6838306b40e08bc315b60f6c2cc827683830edc0f087a507b61dec0e087f083c330ec1ed87cf1a5506d6108864f0e5206d20e0c64f042207020dac1e305da087c3c240e1ab620b240708bc9058630141088bc503c231dc62780a1053a558c622821d0eaa03743f7854706610386ad882c301c230745c7956301420b245ed81b7094a26340f08ce119be)) (q (ReplayFast.packedGroup 6 0x1d7c56e86670dee193400192012996114a1e7c60d0d7d0f16ad789e285c3213c2114269878a4d2c116423184f2535c07c41b38b4a1e9ca18414d8b4a4c9202dc62d209100561348015276e06cc0a682312a260a0c421861504ba1d2c2cf886b0aea0dc402d428384621e1c00a423187d25084134819190b618bc314414d84d2568c314814d0c5e216a0a6c3cf07d200540cd87b70322161c0c5936b26560b1c2d5814d10e507b642f88410bf20fea0a6c251013e4c5202dc55f05050056ad1805b2ade512c00a84f1079e06cc1f388b70315005602d83e903da568c0bc920100b609a40a684192ade512cacc814110d62194314836d29a2074c159857d02d2374400a8fae829b0fa40cd83cf07d2016c0a680b92b4605e4900826926560bec03a92d30bc20d0c2c388b504ba08c411a854d083253bc314856b05c113c602d83e903db1f540cd414da6d613c202dc3e90336051c0a68893028e0534315826900b64c7c2f092a903d9205e40b817302d63a020f6c56b0eae192c1c2889b0dca3bb40b48fe880b70534ad1814704d20f3c17d81910b0e016c45c88b304a1016e1c2834b212a15ac3ab922711361b94863933321223bb48aa8f5922ee01740f6805a91731d5c2b5927d11361b940218eed02e644aa278c4f1031522de1f4932b002a066a45ac3e9079e4cac0cd8123002a0ecc2c392d29167027ca1b48ab8b92074c40d48a98d56219a452c0072a611d561de922c8e7b1674339426598f2229463887550e7a2bec1348c51077a31ac2ce80db0dae3d740b88c47111231ec1f7877f04824dac8e181470252416c1328a52914b31ac45288a915f604ec09786e50dae3fc2454d3b7114a1d5413486e502a60e2436b913a914b1d54452875d18a20ef41c08c6b1eba223c3c181a115f6374426b8bcb094e294c6c58c06914b1d5439e8afb04d21d8a39eca530342568c628405780ae1cf2153c057054d0aae02b82aa812f015c04b46bb80ae1aea195c057065515d602b85748063015c018489b80ae55da43ec05728c921ee02b950c90e3015ca29486f80ae46f2436c057194521ae02b8a6290cb015c51e486380ae2f0a42fc057187913be02b84ee90b7015c553484b80ae34f2423c0571a39211602b8b4a9087015c54644f580ae13d2420c057182120fe02b8b089053015c622482780ae3262410c057191d206e02b8c829027015c654480f80ae32aa404c05719e51fce02b8d0c8fdb015c64f47e980ae30d23f3c0571a591f6602b8cf88f93015c5a047c580ae34523dfc05719a91ef602b8d348f4b015c69b479f80ae337a3ccc05719851e5602b8cb68f23015c66e478580ae31823bbc05714a11da602b8c4e8eab015c639475380ae31d23a5c057144d1d0602b8bd28e6f015c5fd473180ae2fba395c05717b51ca602b8bf88e3b015c5fa46f180ae2dd2374c05716c91b7602b8b5a8dab015c5c146d380ae2e3a363c05717711afe02b8ada8d63015c58c468980ae2d32343c05716491a1602b8b308cff015c57c467380ae2ce2338c05713e919ae02b8bac8cd3015c561463780ae2e92314c057141d13b602b84ec8c2b015c55445f780ae30ba2f1c05715dd177602b8c3a8b93015c60e45b780ae346a2d9c057169116be02b8d2a8b33015c680459780ae33822cac0571a7d164e02b8d1e8b1b015c6a0457d80ae2aaa2b7c057187d15a602b8cfe8ac7015c681455780ae33aa2a8c0571501153e02b8c588a8f015c612453780ae2f92294c0570e5a1d9c5548a9714a21b7c737407d80fa01bc248452394aa04ec3d68ff085cf0b9c65d86311725147e26980f110c61702279c54109e5145637a874a8a131a5c3b144fd8ace49e2173c05719be0b9c2ca870889e71704ad7876285cf3364ad78ce709e6338c6c58c2119a219bc34882e689e7015c66f84f319a2165466c95b10d1e0c046438ce70cda1a42279c05719be1c249a785bd19b2339c2a28cd109f6109c17344e5a2224ebc89144d78d16090213dd5c106da2962112c39f04f5088e14e867f0446089478644d589aa420a218c0330bde16da1fac5a728450e661bb82af057e193c1a8818307310efe0639430873b4e145f5415980ae2f240ac8bfa86cb1fb4409848329d10d6e02b8bdb288e313a1acc0572ac90cde02b8a73144e0a8451e432d865a2ec436c8b70865b1b5c36d8b7685b3015c5288aa914c610bc54b42938a960a4ca9042d38c9e0e649d083be85730a8438e42b58a960a4e3ca8458851753b439c425d80ae2a5a113c0571999069e02b8c68834706640cd839f28a906261b2857c81eb1bd407a40ff80ae34e2071c64f0c9a2f5a065c4fb0a9602ba055c6c70a0502865398057834e068c07f805701424804ad180ab07ea0624071825d276e10c40bc40a180ae135c07f80572b920a4c57a80ab163e032c0508b17276e0d6c57f40cb81fe015c1498af501562c7c2d7859716363de49734057a402089c279805701fe0a2c0bc93b701950a2e145843101fd0a2e0558a7884bb279c05582b513f5089e055822681ff03fc4fc95a3163903fe055822709e629da069c689262603fc8d585a9093a1634a9884570b1e0d6427e80d2844f06cc12e40ab81560a2a065ca6f0bf22962062c0cb04c502ae06280ab0b66185419640c58346069c11382eb015616cc58e8a7704820dec06286e5056e) (q (ReplayFast.packedGroup 6 0x62c8c083810ca202fc0d58711034208743b1913c8d231c441c0838d247e0c7428c86071f9d194616282c92b5e56c41288381071a134c0788107021a4d043b183ac8c0f068410e418b858a56c412884d3028203c4ad782c905760a7404b817f0186062c0864251a8420e7c1d395b109a656bc1f882c504a2030c08480bf047a48fc0d5831d070e16de388817b02a63b140b48fce863b0e3418e425184a216da2f0c0f109a60434270848b2559094620583f109a60aecad880f12b5e0b24162809710f61d9c0fd82510219102ead782c9058a102a2dbc0f12b5e134cad8810705920aec16287d5021a4ab49a0848b09c2532c0bd838d0bc250540b585b68bc3449479f84ad222516de07895af09a656c408692ad2682122c27094cb02f63f9478084ad1fad095665f8c7f19921a44660410784aa041c16482c50fd6198a211cb35165e2cb43488b02820f0954083810907e20b2415d82c5053a025c0c595b10fd6134c43d8767028209440bfc87b09e6128c0d083bd0b66178c344883f0ef619bc3f787dd02fe0cc2128c14128921ac42e486d31036165c0e98f250566060c3df88af1f69062e1e883f10f26062c12880730ee10956ad782550845128e36981a10cd1108e162887b05921dacac0912f02ea3b1a1cac59d0c0d09562e182c9058a1d8a121c243104508562c285bc80c301849bb40a5842a02d405284a304a904fe58d813f16850dde2af850886130c24662833bab46027a184c09f061256bc6914309861216dc39f83f906750c260d08b3285c30b848c342b987ba461c44b91e90846152c2d886f51122056c744413f8342038604f95b1013e04fc070870f16760da404f95af1b16460461b8d3317ee0ee415c413f8b5e0386ad880e10e1e036cad78d4281c3153437a842b06a6050433b870e813f2ab409f82650db2027c53a837701c22a64372859d283644ec444877f0712561c15e413f81c22a6404f8a752836222413a86d7077a216c1c081a10abe21444fb86ed052e507c532950b155d03860708a65027e09942fc8a98827f027c53a80e114ca1d8c54c80db0bc205e2070d3b702f2216c07089f7052e0e52070c09f034229d204fc85b2ade00540a089f70b46027c132812d06f61b6409f875d23462abc53280e1057904fe04f82650db20dec00a89f7025a168c09f91a314c904fe04f82650db20dec00a89f7025a0fa442d956f276e05e42aa937f155e0d541a78413079a28a43d78650813f2a6409f8aaf2ade050404f855f0a12299204fc13f155e0f2c1f4932b2ade0b741c293b702f21a7436792c92aae0c7c110809f06111a7637a8555002a27dc323838314211946af58a8e8c570dec070413f90b60d54376875d027e19b41e5956f2656553c0a08f63039a037451f829d14ca28440e987e310b9178642d85e10d3a29d22f0c85b034227dc2bbc3d306920fd46e882fb04810a8e151872b0552218a027c04f004d155e3cf82a910bd153e0d0872a89e71e7c0d08844873b0aa41cdc1a10bc50a8e15182af0b9109aeacf910282f709ac0bd8cda850756bc14195a30d2e1d8c1cd84f2835f153c14181af23020e720d7c54f035e0e760d08b2a835f0e7414181af17d60844ad88c950a9e0f6c15481eb1a1231743278742873b2facad18697073a155c595876326ca0a0a2abccf12b6232542a78283035e02a41b585b88a9f56c414195a309a6362c34b84f30292053c2a785a505ee1d222a7c2832b461a5c65e81af067631f49a68895110a15da2a3c36903422c02141c2832402151a29bc64f078e0f64157862a85071664ad8882107be178434382830f2a0aa432885370422193c3a1854f03d622c42ab46518b32178434382830f2a0ef415495b110420f7c3c991970b22155c326862b86d248b22f0d5a303421e522bbccbb1962179458844b38baa56aa0d7d5a3035d0f1609784b2835f56bc0d78d8b183206bc6c586970676068457541af878a1784ad781af0d2e102e3b1839b8a3e170a19dc76326c906be6c581af03422bb42d3918117820abc1dc862b08161fbc3f895b101e2134c0d687dd0f82303c17c8141185a029c328822d073615dc19d462b86d20dd4607829718051786ad783c50c56362cad885e101b630522f0c5e1078918ae1e28d8b188217862a684fb084e145c6c595b109a658640a0842a8b5715b42de43c5ab62134c6c58c0902820b9c1e295af1846170c2a2850986e217821e2d5af0a110d4e27d842681c316c437a855501c1032e0658adf079e1b641758ad702761b942af835281972b5c2d583cf078a2b8435f813101962b743af8ad115be0dd42178171159e4edc56c40cb8d7e032c2b3862d15a516ae1e782eb078a2b8456b80cb276e2b3c09d86f70db604c47f986e71fe1032e56b83cf02622b641e780cb15bd13c636b859d29410f3e1e78ad1078a2b8456f94d315ae05c456c93b7159e0daca94442b8b6210ac97e43cf8d7e2b341e783c515c22b642d8956f02821bd43158acf039a1d7c56e85ab078a2b8497384f08c572b341e783c515c22b6437a85b12ade050473085ab912e47a498e8ad6879f2b5c1e78ad3276e2b3cab7814107960fa41e28ae10aba16ac209835f15be178637b83e10dae091c1c9c851072621d22d5c6bf0ebe18b456e44f1a4022b2a1e7c6bf276e2b3c1e28ae10ace2b7c93c8ad5079e) (ReplayFast.packedGroup 6 0x50417b41a78a8a05043b1801507960f3433382a3034e04ec3d6853f1fc5069e153809e833f43540b58fba8203066c0a88141034e02bc8d584e109b6465407880f70202089410a9445049e114c2a28093033e0b141178023246e156c5098a0b1406142450a422f861a08bc2ad8a06861b10440e442c587160c3416242a789ce0a9a17bc2e9034229dc53c8a6f0a122962174c9f913f627c428489e885b720e45488a6d09e22a220d3d539015e46aca10819b08a6050411281a724ee119c2a282c5a76e024c01182a2834f49d40579421033608940a093b7034e46ac93b8545054d069e05791ab284206740cd80f7049e069c16282db081e401c33380d7044a050422993b72402027c29f92770a8a0a8c2738f5322fa0bd4337869a85b7170405742c5815e5084900841308221d7c16842a795222974549850915110a8e5428a5b14fa1424543424f8b4e1a2ca2b41a7815e066c2299421076646acaeb81a7049e07220d3c4412bc2173c0d3424f8126008a112c0af287e14d493b42218dca148a100d3a3197907b651981a113c907860d089e8834f0544174417f8ed21e7c11385f91035053e0a785c907c6165a0a7c3dd07b615ba0a4c1ed0fd1042e2af86db06f60f8437b82471d1221dc2b883a0817f04bc0d340af817e02bcad18097021603cc279410b817e02bc04b80f3015e568c08580f1285202fc0a481a1107e17e43394149834219fa079c0f109a622f408840d3875e17e42d740af817e1ddc30a80f30142034c04f80af108626dc44787832402100c43240af81a602fc3bb80f3014218540d08671093a16a412e86e50262157c05785292359034e05f877701e6028430a81a10ce20dd40a4884301a6520c432825d066e0f6c3e74149817e1ddc07980a10c2a0dd41e1859f0fee223c3c19201025b21940a7877a81e7185400a8671017e1ddc09693b710d60b6c1b1955481d3480443240bf817e03a4079957d2a261bb40a4887b0c2a0ef40e140f3832203a6ad780bf81d202fc07495a302161de405a80f3034216ca079c17f01d203c4a1495a302161de4079839a82ff03a407894292b46042c3bc81a1107e19a442282a506ce534c34480cb0422129c29087ef0d0a078419840e982fe0fa49959201276e066c06e88650282185443580150ce215f41f4820104421d2c314857507d603a2110c2c70c5210f404f420187920f2c208835f0aea070e428825c82ff05fc2af825c82ff4edc12e8575014221ec2788614829f028443282a50c51042e05080f12852206c173814f0ef2042a0a7c0a110f60b9c35883c90292165c078942910361bdc4288226829356bc050410b8ed217e411340c7814202d6ad180b502161cac06382c502921ac40f587792b6256bc3cc87bf1036182c2cb41498216568c16280b50e560f1c90085c9054620dc44195af2b62165c100881a821706841628697016a568c90082a3018e05241ed95b1029e042c41f95af0a0e1a22085c0c7058a07ac085859d0b3e1fca085c0c7058a1a5c05a95a324020a8c0a483db2b62053c327810b077a1cec29b888310da466ca5d95af101d053e1de82eb079e1d040f5887d0e620da437d4149858a031c05a920110c606842f181eb0bee167c29b95b11081042e162810b018e1de40d093b7107e1cf429b410b818e0bac05a877903420f3a063c0c72b5e025cad19201016a0a8c16286970ece06b417b91030c9e153c06540c7816a568c34b9201054621f43338097080d02d605a80c7058a0ed496f95a3020e48042b487990ed21ac42f283c3025a22343c081852842029c078839f0752042c1278273044902d605a80bf87e203c4083942109a60ea40a4814f0356531c38040b5ab460b1490080c72b5e0ed40e1817f016a02fc269822110e20e740d085570b19070e2e487990b2e1efc2f486b082ff0ed4ad186972b5e031c90084d307a21d9c08381410bc2070c2db8147054e3cd47e0818302fe1ac20e1c3d1020e1eac0e18325049d17861e8811d0b6e003432d45b7820e03ac052810b00de006a1dac5b70186106c08380f109a60ed474f810a8b6f030c20d81072b6203c4300458da5be0ef4916864d03421a122b4c1a10ad1013e027841a8ad30ef496f85e30d0a19fc15483db0c9a0dd491640c7818e041c264455786d220fa162d20108e6568c34b84c70aae1cfc3b3885f0cde441c94392cb01e2221c2b484f3035a0ed43f38441108e2124162456990261cfc3d294950dfe442a283c3b90cad131e0838697100911cead7858c884708140fc90348817001410281ef1d4d0c7623f82c98ff61214ae842c5850615a215dc381105d09c673c8fc31f963e9c34c8f1c84ab1c24994425187b60e52011c81908e6008a10ece7b08ea39f20fac7050df209c20c5c60702f504368879121095a3cea083c2c505760b24083818b043a460412884d32b621f540868255047a0424a10839f074e4ddcad7923f071a0c742db86910ec607d212ad5af2b621784336842303420952128c40b043b062ca1083a9073e0e9c15d95b109a64ddcad783f105920b1404b8767043a053c0a481ab011e070c12b831d05ee010c2838636843b56bc16295b110f6062c2698141020e0aec086821d0c6d043607880c723524c4c08680730916477a10ec5930bee1f14263882683170944ad884d32b5e0fc416482c5071a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2403d81792ade050433c8a7c80f702bc1f4819b02824edc058807b0a8a14d41aa82a30506026c67a8d050a12341a04dc3e9033605049db807b0a8a14d41aa82a30ebe0b2c259407ba73a4edc058821d046201ec1418d8b19ea3414613874f025e1b5c2af83df064a341a03dc3e9033605049db807b0e9e0a8a025c02f009608f4068809b09ed0a4615f86d90ee50876027821d0522005465c80b314d50a4602780150f29087600a804f0439075e26b8dd081c30b540d882d6809f013c0eb82910d1e0382148c1d707f20a440e4804f0aee292436c8a8481c30a441fc833102f2075c6e8804f0392135c8d98577070206040708a49150a287c16982be86630a440eb8dd1009e0fe40e484d7236615dc1c093b707121b9446182d721b50a46ad781d783ae068411841d7809e0fe40eb936501661d8a0ebc291150d013e2a895b101620cc4ad785628013041c06181d70012013c1294291866202c49db82910b321f640b8880886630cc437b836b150a56ec53e433186660cc46c581a10462460419d8c2908c22fa219dc3b70dee0dac1ee86d90bbe397c2b8833f02da468a199c6f706d616641de885110110cc637b836b034208c42d383310ef216aa198d1812392316c4288c56864b0dc437b82471d1221dc2b89510861b3fc438c8ff28543169493c84d3093a4b1c2b641af8ac60a8411881a1197a2a1c0d78d070ebe174a150c5630523169c2d5421d850629aa05fc21d08fa120c7e9405780ae02fc33f423196520a841488b110d0e08c459582798eba174a118c2a116460a44588830d15ee15541e5932b07d255bc003832504f208c45738b210dae1d1a13cc29116220fa4343830d15ee0f2c20a875f157618bc5934231846209e4a1b87d4864b0e0c55d430d85422c8c06c8b20860f1bb41aa430386e21b5c1c9872485431a1c1488b112ade0a843468b2a85434edc0588b2105222c44ab7814106ed0a461fc81c9052256c40584291ab5e2cac1948547236e1bdc4288b208163296c6c58c0b052231f46498303192a0c1c1418c91234e461c64685ad19162f3c058859d05421ffa183c29118fa324c44a88852836322a181d5af14b50a46ad18a5a8387157c53740358efa00d431386250c424c5a0c8c55f151101ee2af8a7c803f007c1e981d50606086201ad379069607440a0835f03860a4424a807b060e01ec0c8834b061a4cac01a9276861b1a5c3314191832201ee1a5807b25ca53e2153c07b25ca10d43a8937683230a4424a81c3069607440a0835f03220a9c183c7d910420acc2b142a78b860a4424a81c306be49c49c5875f19f62c9c67a82a71a090a461a594cd0666362caaf41c3869611741a2824e8323111437a86f9192903a600a806280a70b741f2805280c7598c0318777032219c430a85a30fee1b64441888923361f6c0e1874b0d5a15f419d80e8838719543144063832219c41488307285a1d6c33d941f0c521bb4031886b05ee0dbc1e481c280c70f2c16e83852a4e018a183c191060e0b0431d867105ee15f4186886b1cbe22544428f4304b90c1e2be88650676225c3f0830706be0e14435862903a652a417943078afa219419d8895110a0a443388615064a168c1e485db0e710a46183829102520cc40c8433ba9b20bca198c6150afa0f2c237886507c60c949db81790d9a0972192c62910ca21ac2ba84190ffa02bc3884307852215f4186838510d60bdc819825c8523544c0c841bb879606ea10ac21504c9079e35d879881ff0cc43bc811b0eae15ac148876501fe079a148c3d30ef21cb412083f7064a2ad43ea944b052208647878641060d0cde1de83c70e550cc6050886b07b20da41de84010fe22214a0d825c864b090403a8dd08593074c164431d84123a72186c5b105e5028e05183b285ef0b1430a42c986ae479ca5441df84b60a940ef946c858b0b1423988130f3e02bc3d281430dfe10ac3f342c5ab461852069c84b05920b1406942f3815e05e2164c2c5075e099404f884b06761e441b481a10b6607ac3bc830905922ad40eb85dd0a421ca2164c26506761e440d085b3013e1de43de85af0a9a0b141d783530b290b16ad8809e854f1b5c2a58646849f0b2418e848308d23b5a117c6db167908960af8e808447173c46742158db21b6c69841f186f60e0c37841c78de618e40f886d0837b071c94f80450229069e1118f268313434c0188f8282a716949ac41018d5e199a07bc039095a11dc9e5408d89c204041f783e9073e065404680f709b616242a19275031e151407886ed1072054c53b89eb294a29ba0a9c1a113e213c44fc410b82d2057c7d040fd9d06055c74740f782020654a49408d815e04041cf808d00920d24028804308a603c40d3408d82020e9c07e808d01ed03f627184a10dc5023608083ef07ee0fa41f983d7015e46ac07880fd032a06f422984ff011a14f42a185450f421bb410a84cb0dce0e240a9810b14aa1392085c10b149229f45438a3514b60edc899818910e9042e6598cbd18fa312408586db0af23a2210ac101015e03f422991ab0f4203c404681a787d2008c0e4419794de06844f840f781ee21340de40ef832e03bc57a4101820202bc8d593b72842066c2298225028249d42e092770a8a069c3af821507a60bcc1c48153045e1b941518a552236117c888422f8dca295489142158a8a) (ReplayFast.packedGroup 6 0x121c823805f0c1e15ac28b83b7101a4dcc163810f1d2602b481795090cd6200c194838b0d8e1b5c828831702d23e92087c0051eda026c018810f0d4a500c82642c7825612347498487208e017c3078517076e201c40f80050bea0f7a095c12b1d260cfc002412b800a0dd41b19045208e4acc09590510e32414a160c3af101a1e3c04242b59e920faa134c81f07bd06460c886f705b509468c3801f112a04a44428e6308323d720f5c12f0569079e14e82cb05820b1c04d875f2a2641b4134833903ce19b4995956f200e03740a0860d0b2205e411981eb145628b451184190cf107ae108825113f62a4c17a8ab1153a04bc0f5425182f216c41f192970f9a226428a423384a229020f3c2cb01361d7c35b82cb01361d7c11981e70b8508ce165809b24ea401a0f3c2cb013609a42b383390ebe41b4a8982c708aa4cacab782330c464f5c960870d03ce0dfc09d87ad06190dfe1f483cb286e573498a95cf2a45079e9b681e727190ce61658675013509a6165809b0ebe57ac16382cb013641b406b875f060627f44f08a09015209a428d8a1284d30b2c504809b20da27842d082c713fa02a416089ff04220a743218269066f04bc50542c38c5628ba128ca3913ca28dc1e28a16845b0cbc97a93f923e507ae329826883cf13dc3ea41db95820e5459b409783d608b41fc81e7012e076c27941eb885a08b41fc887b03420b0c128822d03ce07ac04b81db067214842f14251845a0dfc083829d0e6e02d406982c30dba0944431422d885a025c0f381eb020e0b2c161832b0f321cac36983370ca64cb444587c303b610aa0f3c1eb012e041c14e843305ee0cdc21e87990e56194c9969201016a222c2e480d30f86084411680ff03cd10f61c082f7053a0dfc2ce80b501a60b0c43887fe8777194c3aa41eb8776025c21981eb09e510ce165842d816a034a1ddc37f016a034c16583bb015e56bcad887bf0b2e54ac40d43bb812e02d406982cb058610b41dd82cb07b60dfc14e8395094510b62e481a103d6178a15ac2b51eb910763b6944900450eee0f5809686ff041c38e87e70cd6025c90080b50fd2034c165822706fe14843f981eb034219ca19cc2c30596041c14e86370f320eec2fb837f0ef61fbc3ee882b0672164c3fa80af0f890ce616587990c6e0dfc16185f70fd6090441a81410dda10d419c882702a20d3c3e2841d0aaa06bc2258022885717240f393aa88330f241e380ca83c704bc13441db87de066c0ce8147020a1262012c48f03c618bc0ed90c10c424ae487586a722e618f420c9381004a49fa20cce3f22f2489438c9367260645da0edd1610c1e01ac0ed916100d6123c34b842b000a17c420c87a922f610b487586a720de45cc7a785fd098a4d8a215d17b22c2078c21690eb0d4e45cc9ff91790866105c2154433a2f201ac307911f08664982216c697087a01ac307842d259a0ca4220d08b075d10f6035860f03b7096c0ed84338f72202c1d7442da44a45ec20782ce88571c648bb44199f7a186c1d740218d8a008220ac61d0049104e36b832a8823042c04f44078b3e124a201c9e1054a27921f9c4d10676227a047c107011d021622e808487e3117431943eb88ba13ba1efc45d09e90f4622e8432879f11749b843c388ba3bea1dbc45d08a10ebe22e844e87431174795439d88ba13b2027c47d009d0e6e23c804e87271594027438988ee013a1bac475009d0dbe2a9804e86db1524027436b88e2013a1b4c46d009d0d96235804e86c711a4027435d88ca013a1a9c463009d0d2e22f804e868b1214027433f8906013a19dc47f009d0c0e318804e821718b4027401f8a960c0a000c4690001006600c801e80a70e1402940fd821603f2199c4750f3508661e9821885c30f741704331a9b612fa195c2e714ed0c962cd835c85570aac43182a50db90b5686a86a521b10b3e167810705a90c2e2ae804e85930db416443038d9a116436b859d07221dfc8ad42f38d72027c16cc8a905b10956939825485b3219c34f86a521f90b4e26a845a857b4fc44f342bb870229b2151c01100320242047c08f11410a2e313802285070d9424b804e8157487c26a80aa8503139c0274279895e522a136d55926a902fe05f804e84bb56c43e39484849f19642a184ff097108c62fe86c8800313b4195881d000250020f8cfcd02d23b0a07ac0f502f1015e1c5813b0dca226c0f880571f9908761c182ba84030cbca7140838106013a0f1c495049e013a0e4c10d1e6e12ac79c40238922008c027412d84da013a06dc42d009d026e07480a101b6026c2be825d0c2a05c415e409b81b6026c0f1875704ba03a443d80a10c2a0ef4a0d84f1111e1bb43c182810259036e06d825c835f149c2bc852481b703a4050861510d6036c17940d18abe0c0a04dc77701d2028412e813106ea185416c80d9057901ee2d886f50aaa3a22027c21d00f6013c3ca809b197a03443ac8cb905060722068c04f00f61e542e1807b009e026c65e941f048214d43ca85c10a8229aa058c3e10649026e03d809b043a072204dc07b009e32cc10e823100f6013c65d85a30792026c65a95b101621b5c145409bab6202c41f0873f009e01ec3ca821d046232ec1008cb31e86220c8cd87450cda134c078830b0b7a14cc046407b80f6568c2a8407bab4601ec04d8279035d026e10e8231150a)) (q (ReplayFast.packedGroup 6 0x548cb827b02f6482405c80c90b4e063c14383f707560ea408481b1071a020c11e80610f4202ca030c2ad002a0e340e4827b0b4e1c240ae80f502be40440308e9081073abc041870903a71c4407a90dc83934e6474841c7a32e46041ea82ad1406482405c80c90b4e063c14383f7142a282409481c702f207ec3848a012302282c06d830b069a284a0bdd209017203241ea85a7031e0a1c1fb8015055a46040bd8a03140a28541fe83ff14261bdc4288a0a838f54ac505417b87aa0ab400a9209017203242d3818f050e0fdc0d89181038e05ec52c82a51461071e19a8a7882f746041ea82ad002a09ec0d881c702f2050c15981d302f5071e8c083d5055a005414e92090b4e063c08480b9019206c40d5819927260e3416f417baa5628e20aec5a7002a1c241c6871101ea3b12086c015071904267b985e70331041e9958dd10ec50416810815f1dc503be0818f8881c7457425791508167038c1ba80b281c744340278ebc81670cfc75c40a38b4e156202bc05722ce3b941ae914c812f0dd40278ee280f708bc57e405f8146163a02bc05722860d9476840578712015a00ec07b0342007407193b7016601ecad182e700be332465f8c7f025e1b5c058405fab46057400e93b7043a0e34059807b0302041c02f80ef020a025c08686b50759025e197809681df03bc09d82b71f99025e11f8323060a4a0a02fd5a3012e00749db821d071a02cc08386e525820424082810d2bc2505c02f4105803a4edcad1838d00f60604083810503324a340ce83a729ea5502084c0b3003a041c96095a3276e08741c681090e060432071c07b0342025c00e863f098e568c08380e2803b56c400e40e381c62f7200ec0b300f64804ad181072b5e2f7c19881c705ce05ec10e81c9003a2144665401d83b22f6400e8cd283b304bc36686d70f5e2f820e4ccc9198232fca958c7e838f068403d41c1825e0d5c419818481c701ec26380b3061202a42d092012b460a7460f8ccf01c608440f1403380661c1a059c0972bd6568c900850f059d01ee04b810700f6032c059815c80f701ec04b81c1000e0a820e0c15d012e02ccad895af2402071c176829d03922b8c5788ae915660d9c2cf81c08393071cad181c9158e2af413e8520839301ec18141c780f6568c1818ab883832bc41dd8ae880f7057404b80b3012e56bc90095a3053a07042b381c703922b9458f8b1d0d022c5c1f1838300f507261dc82ed06fa07245a887f5168907260ed84010fe22214a0d87f5167d071e55c8ac7157e2b2456081f70b3a0ae20e0c15d012e170c35986a8821b043413c81c882bb568c90082ce81c7568c08382e701c605745ee416782ce05a40ab8e8c82cf08947cf415d8c9e0d84184414b867e45ea095d2bf20ce0452080c789064e180a057d5b10135018e080883f00c603a43588845077a4804ad780af0bc61a243e481c10cd10406ad8806281f71b643ba40e9ab4603a2058c55f016103e609d8fe881871694089811500ea02dc24e957e814b071c0f494e6811f03ec210858107cd021630986a3021d01f60cd81410c55017e2b3864a80bb03e40a991ab0a02076202ccf4507363d3a02bcedb06963b92019c6f90dea32ba016c02d2096015c02c8033005a412c38f871b20a24bfc8294059805a412c0bb9042806700b482580330e3e414438d90530e46410c1888ff702ba4dbc7d24033806600b4247405782da3e92019c005005a0cec825402d806618bc0478e930256001401986a5209a015c01194031e1600b4823805f0c1e0b0202bc005011e3a4c02b80330bea04ac2b3848709b205a40af8fa51fee01f48344033811e3a4c052812b000a01747b680590062411c24390450bde00cc0618e93025640bca8486110201017602e8085208d0176047805d2a1202b4052945b220a3a4c095800500be043e1d78269100d0216047805d2a123a4c06180a480bb023c74980a500ba40bc042904701874de40af8ff6810b030c785805d205e023c74980050896017c0119403209a17ac74c808481870174817808f1d2600140958333208a121c82391a5010b02b4827405d811e3a4c002812b0c2201740618f0b005a059c04290450f161e34243881f10b2411c1ce83f1234a12bc2f68619209e413482890530c7a1052061c08f1d260174308812b0186411c24390450bde00cc080c3f10f762162061c08f1d260174308812b0896008ca01904d0bd60fc43b78852811f04ac24590470c1e015c2b380e5091a41140028f731e1612b484487f91f7a030c056808e814b04ac02b8567000a0294246848b01ca41148238101084a3dcc0568f0b0bea12b400041018256029424590470c1e123482280570ace039482180051ee63c2c01c81670b6a17d43909308814b410c0b98e9280af015c823812b09163a4c0af8ff70a6615aa02bc10f208a0014225802300ae03940528f731e15029625680a5015a030e2fa8000814b42243fc8fbd0c1e04ac047d02f00d60eba02bc10f0896008c8228005058e3db404d80570bea00c202bc10f0896008c28b9045000a0b1c7b68065257a3c2c0208727100e207c095808700620fac34b86a5094a415482681010ec24bc412680a50186023c3a6824f0296015c91f95ce858f04ac28b860f1ee63c2c84487f91f7a0e82087c12b091a3a4c08781732085043e095848d1d26) (q (ReplayFast.packedGroup 6 0x326a188026818b009c02482fb023a493c38485a7247d03062e08026817b4d9401340b5a02e0d4c80d40af8362009a054c0a900e1026e904802680c700740894045a8920a54a5f402781d20024251800900c60684057838d10f60024031809b016a034c900801d1156009c3b2858b0179009e900801d28e2374416f8425008a040c0138f2103063eba05ec765216901be00e804700dd02ee00e91988173058475e40b7856a0eba055c5a5093a03b438488a5016d02a6140809e811f02ac054809f011e0f2405c862f142902e61e6809b06aa005c376835f10a21032054c09f00e2179444687810c9a023c1e485a10302026c03080d70cce02a47af81850eba087a055c18100e2026c3af81e707d21bbc2ea80610f5a29543d7408f80fa027c0f3809b0ebe06041f485d5044101f61e480712712220c8cd807d011e4edc03885a107924e24444877f1106466c05595a50af24d3452f86d70abe04bc28940ab813a0f84a55409da40228c2047c83d02f101f603e866f2ade48040a08a31114e22b40688a3880fb19bc9db8179000655bc9008141058501c603e8a5d276e05e403884a880fb01c404e8a4a80e3026c0388a6d152200544f783c9000629741b8807d15260d543768851151101f60388a6d00062974548956f02820ddc5444071952202e40bc80ab149601c4549808f14ba0fbc03e40b98156292c9db809d14b902ae0388a9307f2026c0d089ef052e064452e409d9522023e2fc8a8880e3068404d89ef0d1e09042bb809f1ba21a2c52580711441020e0f3892b2add01c603883f901360f6c51b93a50576027c157809b2bde2a441cc82bf06a217444f7407184c22a42037c04d0229018602f8a1d00ae05e40308a2d0342032c04d8577276e0c62030c05f143a0e0402b8179276e286c37b8a230abe13c4515405f9456015c0bc8a23013600549db956f0832286c0a0837106ee21441838a2c80af015c50e8a2300be28b404d8a2b04a20e44341405f8136073c0658a2b083207aa02bc05f00ae286451595bd013615dc06581eb1445017e5158a2d02e2288a02bca2b01b2288a029ca9113f202a4515404b80d6110200dc1ff0419006606d951a802f1d74a62400f83ce41d2001d3b700060c841c283cb0136005431d81cd001e079c16e83e5002e175ca3d95bf25e20b942e2881728fe1c5429f4017870a0f2c2e382dd05e2552a001c2dd070a0f2c0018019002e15b409693391d3e01c43c4401983ba538a00bc8810201000e04d80150c760734007875d03ce0b741f283850796000c00b85bb076621e40f38283091e01cc00c82d10bce08a200cc2890bce014a00bc3cb002a18ec1c283e505ba079c04d81cd0eba003c0018017051216f4aac80532666047491f90690f9612440559556802f0f2c00a863b070a0f9416e81e7013607343ae800f00060ecc00c94670446005a00cc2dd07960f941d981cd0eba0e1431d80190b9a088c2e28117023e017c10d401985ba0f2c1f283b30c76079c1c291f5002f045c168400382f21cbc1d8802f063e005c333853f1b020bd437a800304461b8200bc2570bf6090a007c75d05ba0f941c283cb002e035caba94f50096006c060828903760c7c04e84f700a6085ca0b8587000e179c248876d0c0614e4111824a8013018400481ad232e16a400a806f001e20ec1a482ad031e02ec1438057051e0e9c04181d5003216f41c6808f0402130c25e832f0ace140c0dc8304811f2d54166808f033201e4011408f87ee06ac10e81d2810700242d4800f031e20ec93e82630331003e004928d018a0e7c0cd83d300124b1408e820e8013018400783f501c202e4047806f001e0fd409a829707a60d242d380150012020c064945501aa0f9c05e819d013a0eac96340b9801e0a5c086408f801e0f4c1a483f50266005409a82970172023c00482cc81c300743bc825c81730054070408396aa49ec23d400f8172003a02bc5a707560e94143818e801f002400a800f24022d52007c00900c2032403785a7002a003c03a945500ae061c1c7800900c2169c0c6801501060b34372840904fe07c4748832c801f002403085a7251a063c00794568193169c0d140c7a4e2018205ec0bd21ae05d475740bd82e605dc759405780c2416c08e8349074a169c17c80b900de002400a85bd244e1b9402b921100464edc26c856105e64f5ca96405782aa1c242998a5500ad01be05e806f0bce3dbc82d40bd8332066c036839f29dd02e603085a7026e0d240c780a11ee605140cc40a1803a5212041c08302e605ac73b40839d5e05a47db4061813604dc03080090136480415580b501a6005404180a1093603fc17b40a1803a0d6444d86e509bd020e04d800900c2506400a801d2402020c15580a12b620bda050c0b501a600540504083829e0aacad08359005a020c0ac81b70f0a0fec2908752810718dc36e86c70a421ba2030c0090106005439580c701a61b4c00e92010656172414f8061014303fc1bc888701ce086405e82ee80c31b4c39585c9053e1da41ad802d104a400428282770dbe089a004c0610012026a041c0150141002600a841b0f2602d4094859101a6046c1ac95b1058a002437886d5085e19aa004c0b501a6046c900841b003a00541628009027a0d64198838702fe052415281df0fa220a436f87ec80c346041ea82ad038e) (ReplayFast.packedGroup 6 0x762073d2390021037e003815281570774027833f202d0036006916b06d63ba2006c363001901ee75e83631d7501de00e8113022201cc993403181ce15b2015c0310056007437280770d4a1a9c8784077865a0e0cad1832d003a0e3c15b82b105a900ae050848d091600c408f801d00ee1af407f811b022e1b941c784090156037c15b832d00f631b46378c670e661924015407b8dae01ea06fc01d21b64444891911b066621bc0778f3c815710241c786e5015604c436d8fcd2222448c09d84ab03920ed40c6906081571b9405582b70db201ee0d0800900f502ae88891230be612ac1ce92ab07a101de132837b023e028403b82150dca1234044803101560e2c0a3956e815700748889123015612ac83083090f2e06f203bc00900ed036e09f8ebc81b305a40b98fc4815712ac0e440318142123406c803109161b94055832d003a081c06d82150d7a045c1c79121223221bc7c340db803a036a018c48b003a43b48738f850062036e34b810701d10366372810301b60364196801d21c243b4797862f0665036e37280d9065a007410381f301b6085416c86ab015a430a06dc01d0d721af40568117071e42ba06cc01d22fe43fc8ac8f5b017f1aac19940ab803a45fc87f916d10de3e5a04bc06b021d024e04980971db20d8c7714097867e0dac8b14093812e024c76780ab1dd60cec77140ab815614cc06d80ab0a56358c0a940ab9ac602ac33e4093867e024c06c80df017e19f206fc33f0a66041206dc7a102cd036619f834522e5032e2958152817f3904055c0c902a6013499485cf0b961e8c2814093867e452a023c047231502361b183751fa1018e1c784091f8a0d8c7e1405980b2076c1ba83632289016602c80db20cd016606c8edd067e45a201fd2370045003619f8ede8017002c00e80e10255002e1c980ab0506002c046801d007e43ac7c8810309b204240709175001a1a84031403f8506002c0468093007e040c08480e100b100fe1ba8f8c801700fc0054059801a1aac031403f80b25944055400b8016074400e83f300b202ac039803f01ba4c9c05f40638dfa0c2202cc0dd00c500fe06e801d022600fc19d816d00b100fe02192d50155002e06e800b007e0cec1cd90b6807f00fc031405987363f4a01fc01d2ba64b5a005c0dd003a02ac06590c1022645241a08005007e06a4313807f1102037c28593791fc20244aed901f0082096c08c800b00b1037e0e78161203e14e491240cb86ea02ac06e801d2172044c313807f003a437c355834120d60244aed804104b61f4c7a340bf803a07540e6809306ea037a049c01d06ea437a046c10102120a0c0558073003a03b400686b909b2575203cc52f024a493a037c081067e228a02ac06f0885003603c808d001a421c0c78869252a4ab4011400d811a01e40c78869252a003491c80230bfa4bdc330400dab46023403c818f012600344349295019500360498079031e00343758011a42a008a006c093011a01e40c780ff000e004400693fb016605ac05f40118cba199a006c011038a015400680111eea008c94a85332a4614ec1a183ef049101569fd8054838b10dc06b8239004614cca9181c5071d04fe0b58e7c812704fc00e8092827f02340ef407780ee068409f41df80821324208408d8d5e078c04681de81d703ac92741e9a82a010c0a3c3ef028e107a0f1c18f242a01e207dc9e713f603ec4fc41df8ada063a0eece8b06ea3a1a03cd3fb09a601e4049802283b745a41a9914e80f3063c03c84570ad901e60c780ff000e066403c82d2831f076cad1818f03b74fec0498282831f063c35783010201063ead7818e83b33f6c1a98fd283af54240fe81ff1d39037e85c83750c22037c7c641d580b243ac7c893e32181074e8758f9123fa43020e6c3751e8d02ae055833b0399073e886839b223d07360558369073644fa0e4c39d25565522055c0ab22920d8c8a040ab86ea0d4c8b040278156009a0e3c1d7004d05360a68026802f005c013400f801e009a051c0a3004d070634a8026837708b4013405d80ba009a061c0c3004d06e625a8026836f13f4013415382a6009a0d9c1b3004d06c614b80268357095401341a38f6a009a0c8c3bf004d063e3318026830f0fd401341858a3e009a0c0c583004d05fe0e7802682f71bbc01341758cea009a0b8c665004d0576347802682b31c24013415586aa009a0a7d5eb004d05262df8026828b398c013413da00e009a09bd05b004d04d643f802682674844013412da3e6009a08fc567004d046e3ac8026822f1d7c013410d8eba009a084c5c3004d04062de802681ff16ec01340f38b4e009a076c5a5004d03a613586ab0519039e013849d0156009c2d2870923e6133c03792b081c349e401340db804e169406d93132352187c322807308b6130405592a681b7009c023948902060fb206cc36306d63b9a069d1a9050a46aa03bd5af00ed032e037802280ef333c672801d290a134c264804101b2034c07981ab1636128403b85330195034e6728ccf01b2034c67140d9804e56c464280f12402307c34a8b910592335a069cccf0b3a034c58d83c9163656c46678cd719ca007464284e90381034e0138cd7199e0db427d801d230206b45ee830901b60c94132825d07e9032e0138ccf025e0604185801d24f20c2406d9485099204ac02086c11fa9)))) (q (q (ReplayFast.packedGroup 6 0x8c019803700c500ce005800101fe001c2b68033006f135403b403382ae002c151800f0046023402184808063002c007956f0046002c00780ab01de02ca011c0550062002a009c5f101b50006084801d0082022408f848d0066000400990f522a2183c0118f930206022c0758f55026e3f9c0b58183224e00e486281f300d62afc2869185082e0132011c0010082007406e8111018a0104246801322a23f9c01e80dd0bde007487a8033023e05ac89380230f521fe4b2183cf230a04c420b80cf01c9008e032860f0edd004e020848b012601040008033091a047c04481a301d604b4011801d0222022c09b8123034604b43078013006e438c7ec86ab02d6445401c8097217500e60928127089900de00e80bf095a0ccc7e081830679004e00e8111011604dc7a58f351e0617bc01e80371e3e06540094037862a07fc42a85311ff500060198041091a00740008069008e040c0d1812d0072008c307804f1e963cd42f7808502ae05847b080451e8202b40258f2504de18d4429889d1f7a00dc98c404f834604b4011801d009e438c0ab8161008a4454025816520e5013e3078069095a02da011c01d0d7a03a418480231e9612ac7af40459fb202fc781403980d2007487a91511eaa01142f7815700723f9c02783c310021ec484780050626012c015404f8c1e12c48c1804b009b00149e0908e809717fc90640478082122c087404582c2449a019c0410916123400e916b21d2451c05f8f4d02060664020848b003a43a4246914722d602fc7a681031f1e3ca485f86ab023e0224062807901d610d47ef917102d6447409382a7008a00ca020c1850ad900de0a183b68047133418480e3066612c48c1400d801a00dc03980230002055c9aa8fd906ea3f9a01bc00d000202f401b815704da3f7a01bc023001a00040ab810f00da01041a58fe7008600da020d3551fb100de05e8fe72ab20242011c00d029e419a006c023001a010477483751da600dc3d080fc8083001c027833f22a20104065856c80831e8403740378ada003400380ca8047008c1a2833b1dd1008e0a58eee800340940a781090002008c19f8e8e804700040118047016a4062011c3632039000608f80512032008c245901d0096000425584ad20523c1c0208037201a21bc7b98f68806f00741228037093e0352025d01d0c1e1a5c35286ab0d3e40a4806902b27ee007495c9005201207bc025817906521be4816861d0d861c4a011c0512032008c02686970d4a1aac814900d003a01c42568f07048a199a026c5ef1d1e03dc783804d01f9008e0118051891a121c80e90251d1e03f4028814f1eea112480285fd1e3a1a94814404d82123a3c812833f1b8a121c0269009051601fc0a780c101e604ec11d83c0809b409419f84872032012402690250862403400e85ef061e129405e8138809b081410581f9041240148099009201a01fc12f403f93d2023c53340218c7a0082017c6f50cf2007c0ad8850805b04a40c3402981920012013c34707d20e3200dc027003603b40148487020100a60038027093a03b408090830ad9006e01380ed241e006c03980410122122c080401b805a041c014801d035a0294a8480c302a607fc00d810502ae057c73a4029805a041c748814d01da483c0a7802f2a1200a404f81170cbe4e445aa402f848a4902013c11b235646a40a7802d01c204840139403284e00bc06993fd255e3a42017d1a901c204840a780272806509c8d586af005a127416f809f00521ecc0dd823724a60962014c40b0d565422013c14f235603848d48121005a127407684a526ba00a400e80270322029407380c30376054c133840b01b2542436580b703fe185c18e4029a352038409091ab029e00b4014802f014a3a4406992ae805303b49ae91a901c204840168029023257947484029a356053c0a980e101da4d74026803f03561b2c0bc91a900ba0264090802d093a4abc01487b3037608d412c840500ce0e32014c40b01b254240eb86ab0a3a027c00d811700520e3201fd1a901c204840168439007e102c1b180d8824303b47b9823126b9046e8d480ed241e3dcc0114119805a03b49ae8f7305bd00b608d802d0c4e1db43be942e805b0464090802d01da046c03f812b241e01047fc80e0825712249ab411982360794083402d8232081c101802c8243046c3b6807f1f5209fc989411982323a54104802c823746a405691aa823308140ff8eae821f068c26e40218bf60082083c14d27f204ca00dc29d00350416090842924ae012409940e78ada002a06fc59f0b362a6a06cc42301b1036e0df921d07e1036638b8e96819307fc1028eb08167058405940b586ea4092031c0b506ea018c80a40938346502a03dc3ef028e066a031c3630169004606c80da801f003c0a8856c801f00449a081050a66003406f8011019203fc0828533000e037c0738011268248dc00492c7020e024c007838d265604f42078253036614fa007c00900a201ec031800f0821041e25d93fa80c71eb4031407b80a248dcaf08323074610fc25d8857021e024c10e807b00c2069c083816904e1043e1f483cb0f39041e35982d705a20a14995410581be00443ea80c988864ac406440df81be0042073c0112682509c06fc04d2652173c3eb80df257d004600880e7003a4ab402084c881df05bc1c6408d811a) (ReplayFast.packedGroup 6 0x4006818102f200745374011801600040038071001a0cac2cf809f0c9a03cc0088a6f08261cd4444888b0efe205400c815902f2561c8e1802d148d00660058001000e01c42cf809f0c9a02a400c40118a8a0402006c00b0002001c038809f004a0084008800d136e009c444839707ba1f6c54e8a6903420bfc4fd81b114ad00460058001013e0ac41578061005e00ac0d08021004a0044014402f8016000404f82a9004a0272010c00b0002027c01082af00c20aa415881a1005e071c4f2402f800202bc4f0402b8002282a010c00b0002001c1c0809f07f201c400683bd136e009c44483d707b61dfc085800100360004003807101be0004003802110a20694376869303da28bc0ce80f307a6071ca2a402180020082014c00114d206e44fd4025801600041fc802502f2027c003807101be003429b80610342042c08f83d9004e0aa417e800b038e1d8c0a44025801600041ec809f004a0aa400680278002002c0038381013e101c03840258002002c00383d90702027c0388025080e0032012c0010016001c04f8071004a15ec2bf802703250096012800100161a9c04f40258002002c04f8007055e01840a186f90aaa01c4012821303421f7c3f28811110a20c44db86ab005212dc2b8857280530004053809b13f10096000800b013e0ac4000800b000e050c37c8555013e01c401281af004f20b444289b700190096000800b00b6027a010d2011471006e0c08178801b0004004800c802300041f7819b276e05041708178801b06844fc400781c2000400883f90012065c005849d00220fe4076801b000e15b496382410ec6003200dc0010012047c0bc8011003605040a1867703c1006e0008009023e05e424e801101da006c0d082e113f61cb41fb82e30395006e00092010012004421d8133029a029c066864300ae002c000809f070206842dc89e480230004008802100362812010c029001600040128179013e00843178027232e2784509801d1415009e00080610002284c50583c7005d00869db8001156200040bc8a9d003a27ec0a2919702520a4c0304011800200440138029002a2ac44fd802102f2007454e4021804255ba014c10d029d009e0008025002229e41fb872d01da06d2007c371001d00960db8023801600042084021836e001c076849d258e0382008c011000255bc0a0932b00ea00541f4873f01da006c24e80e10a8a008400381590e2203d491182e9066e36d2010d2c70bb100460008a590042001c076801102f212740708153210614b437b805880230084003836f0022109a010c00101da05640bc952b14dd00761e481ea8027002c0b8401189f2054a007c0d107222142005d20100020024005817b03ce05d408b809507d24dac7d6835f096617540ae8083276e04ec3728179001e08ac02f823300e229543d680fb0f5e284a007d001061a09bc28c400b80020574004800f000200240ae84eb0342002c4f0400f93d629e419583c914de04bc01786d7016205e49db8a588017100c4fc839513e100160008a79146614445374001ab4600042c280090016028426995b101e250840e095af09ba07a401387110062122c002818b02da44b2000c0092402002c00e810102b2030405084d32b6203c4ad194212b5e122c2469449004e1c4401880010ec61a5c0c4818b1f16444c79490b2800b1c440c58fce800300440b1800b0002123c007801100d20074875816102ae183c88f8fe1075e1814405800510b207fc2f883f1004a1a848ba401180220084000901f02da3e7400580131d160074805800f091e181400281ff0be2008c8378f05020604d2011c60f0f523ef42aa83a080430004007800b003a00d401090c10c3601ac1d7880d26e603c40e9402182da004c00e80210226045417d8e7c8043002c00e8021023a031495a86088043000401a801d1f763ec40f9800b001e000401a8fb100d6186c1d7880d26e600747dd817d01e23d92008c001002600840198ebd223e00449424021a01e05dc80f401180160224063923e8003004c00880011d16008c010801d022a055c73e804900f5008e1af80b880433af4745800b023e007401081571cfa0e2c18980288043090438881f51dcd0006008802300020084120800b023e1c440fa91252ade0e32010c011004600040058087023e0084120801d0e2200e489290f32046055c0ff80371fc90086005801d00560e2c0104039814655bc0c5403786260012000c00b0002047c10e810d0e2200dc1c181f4806f058481140238016022403d402184e60c6a008c00b023e00840118011011207a40198fc500f6002c08f85450012146405d8037034204bc5c5403795822adc5638abf15721be4278403380160084008808900f6568c10e4031a6560872008c01d06e60042011c0210016047c009801d0046022424681e9033e081c0f990ab240201ec20e4023803a218475e4021804e5082009c0810141003e0078ed5003a044c08a815f02d2406c17d8fda801f003c88b800b0112568c03d838c801f002c007811f02d605847ed81e92035003e8b0800f0e3645a2007c00b091e4584043801d21ca003c8b3802305d600c422392ff082e42f444f8fdb000a00ec00986a10d4e4594010916280631c8c88b4023801e459c362800b251e123a007c71f22c1002e0058031000203fc003800f0ada)) (q (ReplayFast.packedGroup 3 0x4006800f0e7e29bca958a590cee48040a08004801f00040078ab10002003c003801713f6023c0084017802a0042007c01102aa003c00d83cd2ade0d3c00b401b80160004003801102aa003c38581790aaa1bb40bf810d013e017c29f866701ae006c1488f5f00060af200dc0010016001c06b86670a7e014c7af400f8016000404f810b00160004003801102fe00fc04f818102f2050c14c800102aa1bb40bf8007007e023c00789f0802300040068a7900020034008801d14de152c00d401d800200341858a6e8023002c000800d0656027c0038071002227ac2f2888b102a22243bf801d14de00342098018803b) (q (ReplayFast.packedGroup 2 0x1c404f80df0022193403e800913e21b5c39a888904ea091c01f80030dca1eb4009801f023e05e2009c00114aa03e2008c00b00020a6a006c01513e100160058001001a29bc008800502f2001c007873f00e2027c0e1832b0c9a1b5c39a888911161dfc40a801300310046000800d000e01c42cd8a6e800b) (ReplayFast.packedGroup 1 0xb0002003c0028007013e004403e80030abe0032001c00b000200140118007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33775 : (runProg 6 (evenMask 217) (s33775,get4 s33775 0) p33775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h52 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7313,(R u1 Z3 1)⟩,⟨Z1003,(R (R Z4786 u8 8) u84 84),Z1003,Z1003⟩,⟨(R Z1628 u64 64),(R Z5514 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,Z3868,(R Z7539 u104 104),Z141⟩,⟨Z1181,(R Z4863 u8 8),Z1181,Z1181⟩,⟨Z1836,Z5657,Z1836,Z1836⟩,⟨(R u103 Z2819 103),Z6759,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4162 u106 106),Z7680,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1333,Z5128,Z1333,Z1333⟩,⟨(R u109 Z2128 109),(R Z5781 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3019,Z6915,Z3019,Z3019⟩⟩,⟨⟨Z671,Z4495,(R Z7810 u104 104),Z671⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5357 u84 84),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,Z7105,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7372 u104 104),(R u65 Z29 65)⟩,⟨Z1107,(R Z4804 u8 8),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5540 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6540 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3978 u8 8),(R Z7570 u104 104),(R u65 Z233 65)⟩,⟨Z1203,(R Z4890 u8 8),Z1203,Z1203⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5689 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u52 Z2847 52),Z6806,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4266 u84 84),(R Z7707 u104 104),(R u65 Z441 65)⟩,⟨Z1356,(R Z5150 u106 106),Z1356,Z1356⟩,⟨Z2211,(R Z5812 u126 126),Z2211,Z2211⟩,⟨(R u60 (R u52 Z3067 52) 60),Z6960,(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4553,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1485 93),(R Z5381 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6184,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R Z7187 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨Z1135,(R (R Z4824 u8 8) u126 126),Z1135,Z1135⟩,⟨(R Z1759 u106 106),(R Z5586 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2720 113),(R Z6612 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,(R Z4011 u8 8),(R Z7605 u104 104),Z286⟩,⟨Z1236,(R Z5082 u84 84),Z1236,Z1236⟩,⟨Z1967,Z5719,Z1967,Z1967⟩,⟨(R u49 Z2908 49),Z6834,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,Z4328,Z7734,Z512⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R Z2240 u111 111),(R Z5868 u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3229,(R Z6991 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z908,(R Z4655 u106 106),Z908,Z908⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6280,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3528,(R Z7237 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,Z7519,(R u1 Z99 1)⟩,⟨Z1158,(R Z4843 u8 8),Z1158,Z1158⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨(R Z2781 u126 126),Z6683,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4042 u8 8) u126 126),Z7647,(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1287 93),Z5101,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5746,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6856 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4415 u126 126),(R Z7769 u104 104),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1414,(R Z5330 u84 84),Z1414,Z1414⟩,⟨(R u60 Z2259 60),Z6004,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7033 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4752 u8 8) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),Z5463,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6405,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7265 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7331 u64 64),(R u1 Z14 1)⟩,⟨(R u52 Z1008 52),(R (R Z4790 u8 8) u84 84),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1643,Z5521,Z1643,Z1643⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z180,Z3876,(R Z7544 u104 104),Z180⟩,⟨Z1187,(R (R Z4869 u8 8) u106 106),Z1187,Z1187⟩,⟨Z1848,Z5662,Z1848,Z1848⟩,⟨(R u103 Z2823 103),Z6770,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z391,Z4170,(R Z7686 u64 64),Z391⟩,⟨Z1341,Z5133,Z1341,Z1341⟩,⟨Z2151,(R Z5788 u126 126),Z2151,Z2151⟩,⟨Z3043,Z6946,Z3043,Z3043⟩⟩,⟨⟨Z715,(R Z4527 u106 106),(R Z7832 u64 64),Z715⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5364 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6100 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z7125,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7391 u64 64),(R u65 Z34 65)⟩,⟨Z1116,(R Z4809 u8 8),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5549 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2626 u116 116),Z6556,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z267,(R Z3990 u8 8),(R Z7577 u64 64),Z267⟩,⟨Z1210,(R (R Z4896 u8 8) u126 126),Z1210,Z1210⟩,⟨Z1930,(R Z5700 u126 126),Z1930,Z1930⟩,⟨Z2856,Z6811,Z2856,Z2856⟩⟩,⟨⟨Z459,(R Z4278 u84 84),Z7713,Z459⟩,⟨Z1360,(R Z5155 u126 126),Z1360,Z1360⟩,⟨Z2215,(R Z5839 u106 106),Z2215,Z2215⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6972,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5388 u84 84) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6200,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,(R Z7207 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7504 u104 104),(R u65 Z66 65)⟩,⟨Z1139,(R Z4828 u8 8),Z1139,Z1139⟩,⟨(R Z1763 u106 106),Z5598,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2742,(R (R Z6628 u64 64) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z290,(R Z4016 u8 8),Z7616,Z290⟩,⟨Z1243,(R Z5087 u84 84),Z1243,Z1243⟩,⟨(R Z1971 u104 104),Z5724,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4347,(R Z7741 u104 104),(R u79 Z551 79)⟩,⟨Z1393,Z5183,Z1393,Z1393⟩,⟨Z2244,Z5960,Z2244,Z2244⟩,⟨(R Z3235 u64 64),Z6999,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4671 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,Z7243,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R Z7523 u104 104),(R u1 Z103 1)⟩,⟨Z1167,(R Z4848 u8 8),Z1167,Z1167⟩,⟨(R u52 Z1824 52),(R Z5633 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2785 u126 126),Z6696,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4047 u8 8),(R Z7659 u64 64),(R u103 Z330 103)⟩,⟨Z1304,Z5106,Z1304,Z1304⟩,⟨Z2044,(R Z5754 u106 106),Z2044,Z2044⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6862 u64 64) u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4442 u106 106),(R Z7774 u104 104),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u12 Z1419 12),(R Z5340 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6024,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3315 u124 124),(R Z7067 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z990,(R Z4756 u8 8),Z990,Z990⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5471 u126 126),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2522,(R Z6420 u104 104),Z2522,Z2522⟩,⟨Z3591,Z7275,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7351,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z4795 u8 8) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),Z5527,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6508,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3880,Z7549,(R (R Z191 u76 76) u84 84)⟩,⟨Z1195,(R (R Z4874 u8 8) u126 126),Z1195,Z1195⟩,⟨(R (R Z1867 u104 104) u116 116),Z5668,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u103 Z2832 103),Z6793,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4182 u126 126),Z7694,(R (R Z403 u80 80) u104 104)⟩,⟨Z1346,Z5138,Z1346,Z1346⟩,⟨Z2158,(R (R Z5800 u106 106) u126 126),Z2158,Z2158⟩,⟨(R Z3048 u124 124),Z6950,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4535,(R Z7847 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),(R Z5369 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6128,Z2329,Z2329⟩,⟨Z3372,(R Z7145 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7490,(R u1 Z38 1)⟩,⟨Z1124,(R Z4814 u8 8),Z1124,Z1124⟩,⟨Z1730,Z5555,Z1730,Z1730⟩,⟨(R u60 (R u52 Z2648 52) 60),(R Z6572 u104 104),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R Z273 u8 8),(R Z3996 u8 8),Z7585,(R Z273 u8 8)⟩,⟨Z1219,(R (R Z4903 u8 8) u126 126),Z1219,Z1219⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨Z2870,(R Z6821 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z475 12),(R Z4298 u84 84),Z7724,(R u12 Z475 12)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2223,(R (R Z5848 u106 106) u126 126),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6979,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4599,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),(R (R (R Z5401 u84 84) u106 106) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6220,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,(R Z7219 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7509,(R u65 Z70 65)⟩,⟨Z1143,(R Z4833 u8 8),Z1143,Z1143⟩,⟨Z1789,Z5604,Z1789,Z1789⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨Z294,(R Z4025 u8 8),(R Z7631 u64 64),Z294⟩,⟨(R Z1250 u84 84),Z5091,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z1976 u104 104),(R (R Z5736 u106 106) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2947 60),Z6845,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4362 u126 126),(R (R Z7747 u64 64) u104 104),(R u79 Z557 79)⟩,⟨Z1400,(R Z5192 u126 126),Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z5984,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3259,(R Z7011 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z936,Z4691,Z936,Z936⟩,⟨(R u93 Z1531 93),Z5445,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z6372 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,Z7248,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,Z7529,(R u65 Z117 65)⟩,⟨Z1172,(R Z4853 u8 8),Z1172,Z1172⟩,⟨(R u52 Z1828 52),Z5639,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2802,(R Z6712 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4132,(R Z7664 u104 104),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1315,(R Z5113 u126 126),Z1315,Z1315⟩,⟨(R (R Z2053 u8 8) u39 39),Z5760,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u60 Z3002 60),Z6876,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4454,(R Z7796 u64 64),(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5345 u84 84) u106 106),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2297 45),Z6048,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩,⟨⟨Z995,(R (R Z4761 u8 8) u106 106),Z995,Z995⟩,⟨(R u93 Z1592 93),Z5477,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6440,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3615,(R Z7291 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R Z7361 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z4800 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),(R Z5535 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2590 49),Z6528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R Z7560 u64 64),(R u65 Z221 65)⟩,⟨Z1199,(R (R Z4885 u8 8) u106 106),Z1199,Z1199⟩,⟨(R u45 Z1879 45),Z5675,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u52 Z2841 52),(R Z6798 u104 104),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨(R u1 Z408 1),Z4188,Z7700,(R u1 Z408 1)⟩,⟨Z1350,Z5143,Z1350,Z1350⟩,⟨Z2197,Z5806,Z2197,Z2197⟩,⟨(R u60 (R u52 Z3054 52) 60),Z6955,(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4549,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1474 29),(R (R Z5375 u84 84) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6144,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7494,(R u1 Z42 1)⟩,⟨Z1131,(R (R Z4819 u8 8) u106 106),Z1131,Z1131⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨(R u49 Z2694 49),Z6592,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z281,(R Z4003 u8 8),Z7590,Z281⟩,⟨Z1229,(R Z5077 u84 84),Z1229,Z1229⟩,⟨Z1949,Z5713,Z1949,Z1949⟩,⟨(R (R Z2889 u104 104) u116 116),Z6829,(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4314,Z7728,(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,(R Z5173 u106 106),Z1382,Z1382⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R Z6984 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z904,(R Z4614 u126 126),Z904,Z904⟩,⟨(R u29 Z1502 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6240,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,Z7229,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7513,(R u1 Z89 1)⟩,⟨Z1147,(R Z4838 u8 8),Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5612,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2764,(R Z6652 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z298,(R Z4032 u8 8),Z7638,Z298⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R Z5741 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2959 60),Z6851,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4378,Z7760,(R u12 Z567 12)⟩,⟨Z1408,(R Z5318 u84 84),Z1408,Z1408⟩,⟨(R u12 Z2255 12),Z5993,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3298,Z7019,Z3298,Z3298⟩⟩,⟨⟨Z958,(R Z4714 u126 126),Z958,Z958⟩,⟨(R u29 Z1554 29),(R Z5457 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R Z7256 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7535,(R u65 Z127 65)⟩,⟨Z1177,(R Z4858 u8 8),Z1177,Z1177⟩,⟨(R u52 Z1832 52),(R Z5648 u126 126),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2812 u39 39),Z6753,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4146,Z7671,(R u103 Z342 103)⟩,⟨Z1323,Z5122,Z1323,Z1323⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u60 Z3009 60),Z6905,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z589 12),Z4470,(R Z7801 u104 104),(R u12 Z589 12)⟩,⟨(R u60 Z1428 60),(R Z5351 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),Z6064,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7090,Z3325,Z3325⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z4766 u8 8) u126 126),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6456,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,Z7309,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7318,(R u1 Z4 1)⟩,⟨(R u52 Z1004 52),(R (R Z4787 u8 8) u84 84),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨(R u113 Z2557 113),Z6480,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3873,(R Z7541 u104 104),(R u12 Z161 12)⟩,⟨Z1183,(R Z4864 u8 8),Z1183,Z1183⟩,⟨(R u52 Z1837 52),Z5658,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2820,(R Z6763 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z380,(R Z4163 u106 106),(R Z7681 u64 64),Z380⟩,⟨Z1335,Z5129,Z1335,Z1335⟩,⟨(R Z2133 u106 106),Z5782,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3037,(R Z6916 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z682 16),(R Z4507 u126 126),(R (R Z7811 u64 64) u104 104),(R u16 Z682 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5358 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7375 u104 104),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z4806 u8 8) u106 106),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z6541,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3979 u8 8),Z7571,(R u65 Z239 65)⟩,⟨Z1205,(R (R Z4892 u8 8) u126 126),Z1205,Z1205⟩,⟨(R u109 Z1917 109),Z5693,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2850,Z6807,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R Z4270 u84 84),(R Z7709 u104 104),(R u65 Z446 65)⟩,⟨Z1357,Z5151,Z1357,Z1357⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6964,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4554,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1486 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6188,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,Z7202,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7501,(R u65 Z63 65)⟩,⟨Z1136,(R Z4825 u8 8),Z1136,Z1136⟩,⟨(R Z1760 u106 106),Z5587,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2734,(R Z6616 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z287,(R Z4012 u8 8),(R Z7607 u104 104),Z287⟩,⟨Z1237,(R Z5083 u84 84),Z1237,Z1237⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨Z2916,Z6836,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z522 12),Z4334,Z7738,(R u12 Z522 12)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨(R Z2241 u111 111),(R Z5871 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3232 u64 64),Z6992,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z926,(R Z4659 u106 106),Z926,Z926⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6284,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3531,Z7239,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7520,(R u1 Z100 1)⟩,⟨Z1160,(R Z4844 u8 8),Z1160,Z1160⟩,⟨(R u52 Z1821 52),(R Z5623 u126 126),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2782 u126 126),Z6684,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4043 u8 8) u126 126),(R Z7651 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z5103,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5748 u126 126),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6858 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4420,(R Z7771 u104 104),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u12 Z1416 12),(R Z5331 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6012,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7039,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4753 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1568 29),Z5464,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3577,(R Z7267 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7335 u104 104),(R u1 Z18 1)⟩,⟨(R u52 Z1009 52),(R (R (R Z4792 u8 8) u84 84) u106 106),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1645,Z5522,Z1645,Z1645⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6496,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3877,(R (R Z7545 u64 64) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1190,(R Z4870 u8 8),Z1190,Z1190⟩,⟨Z1853,(R Z5665 u106 106),Z1853,Z1853⟩,⟨(R u103 Z2827 103),(R Z6771 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z400 u80 80),Z4171,(R Z7687 u64 64),(R Z400 u80 80)⟩,⟨Z1342,Z5134,Z1342,Z1342⟩,⟨Z2152,(R Z5796 u106 106),Z2152,Z2152⟩,⟨Z3044,Z6947,Z3044,Z3044⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4531,Z7844,(R (R Z718 u77 77) u80 80)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5366 u84 84) u106 106),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7394 u64 64),Z35⟩,⟨Z1117,(R (R Z4811 u8 8) u126 126),Z1117,Z1117⟩,⟨Z1712,(R Z5552 u106 106),Z1712,Z1712⟩,⟨(R u60 (R u52 Z2643 52) 60),Z6560,(R u60 (R u52 Z2643 52) 60),(R u60 (R u52 Z2643 52) 60)⟩⟩,⟨⟨(R Z268 u8 8),(R Z3991 u8 8),(R Z7580 u104 104),(R Z268 u8 8)⟩,⟨Z1212,(R Z4897 u8 8),Z1212,Z1212⟩,⟨Z1936,Z5701,Z1936,Z1936⟩,⟨(R u52 Z2859 52),Z6814,(R u52 Z2859 52),(R u52 Z2859 52)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4280 u84 84),Z7715,(R u12 Z463 12)⟩,⟨Z1368,Z5156,Z1368,Z1368⟩,⟨Z2217,(R Z5843 u106 106),Z2217,Z2217⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6974 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4583 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5389 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6204 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3489,Z7208,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7505,(R u65 Z67 65)⟩,⟨Z1140,(R Z4829 u8 8),Z1140,Z1140⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨Z2743,Z6633,Z2743,Z2743⟩⟩,⟨⟨Z291,(R (R Z4022 u8 8) u106 106),(R Z7617 u64 64),Z291⟩,⟨Z1247,Z5088,Z1247,Z1247⟩,⟨(R Z1972 u104 104),(R Z5732 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),(R Z6840 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4351,(R Z7743 u104 104),Z554⟩,⟨Z1394,(R Z5185 u126 126),Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z5968,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3237,(R Z7000 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z932 u84 84),Z4675,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1527 93),Z5439,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3539,Z7244,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,Z7524,(R u1 Z104 1)⟩,⟨Z1169,(R Z4849 u8 8),Z1169,Z1169⟩,⟨Z1825,(R Z5634 u106 106),Z1825,Z1825⟩,⟨(R Z2786 u126 126),(R Z6700 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4048 u8 8),(R Z7660 u104 104),(R u79 Z331 79)⟩,⟨Z1307,(R Z5108 u106 106),Z1307,Z1307⟩,⟨Z2047,Z5756,Z2047,Z2047⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6864,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4443 u106 106),(R (R Z7775 u64 64) u104 104),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u60 Z1420 60),(R Z5341 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6028 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7082,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z991,(R Z4757 u8 8),Z991,Z991⟩,⟨(R u93 Z1583 93),Z5472,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6424,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3596,Z7284,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R Z7352 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4797 u8 8) u84 84) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1655 u80 80),Z5528,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3881,Z7550,(R (R Z192 u76 76) u84 84)⟩,⟨Z1196,(R Z4875 u8 8),Z1196,Z1196⟩,⟨(R Z1868 u116 116),(R Z5670 u126 126),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u103 Z2833 103),Z6794,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4183 u126 126),Z7695,(R (R Z404 u80 80) u104 104)⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨Z2159,(R Z5801 u106 106),Z2159,Z2159⟩,⟨(R Z3049 u124 124),(R Z6951 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4538,(R Z7848 u64 64),(R Z722 u77 77)⟩,⟨(R u29 Z1469 29),(R (R Z5371 u84 84) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R (R Z7151 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,Z7491,(R u1 Z39 1)⟩,⟨Z1125,(R Z4815 u8 8),Z1125,Z1125⟩,⟨Z1733,(R Z5557 u126 126),Z1733,Z1733⟩,⟨(R u52 Z2651 52),Z6573,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z275,(R Z3998 u8 8),Z7586,Z275⟩,⟨(R Z1224 u8 8),(R Z5074 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1945,(R Z5710 u106 106),Z1945,Z1945⟩,⟨Z2875,Z6822,Z2875,Z2875⟩⟩,⟨⟨Z491,(R (R Z4306 u84 84) u126 126),Z7725,Z491⟩,⟨Z1378,Z5161,Z1378,Z1378⟩,⟨Z2224,(R Z5849 u106 106),Z2224,Z2224⟩,⟨Z3176,Z6980,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5404 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6224,Z2435,Z2435⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7510,(R u65 Z71 65)⟩,⟨Z1144,(R Z4834 u8 8),Z1144,Z1144⟩,⟨(R u103 Z1796 103),(R Z5606 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2754,Z6644,Z2754,Z2754⟩⟩,⟨⟨Z295,(R Z4027 u8 8),Z7634,Z295⟩,⟨Z1251,Z5092,Z1251,Z1251⟩,⟨(R u103 Z2015 103),(R Z5737 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2952,(R Z6847 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z558,(R Z4363 u126 126),Z7749,Z558⟩,⟨Z1403,(R Z5313 u84 84),Z1403,Z1403⟩,⟨(R u60 Z2250 60),Z5988,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3260 u111 111),(R Z7012 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z941,Z4695,Z941,Z941⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6376,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R Z7249 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7530 u64 64),(R u65 Z118 65)⟩,⟨Z1173,(R Z4854 u8 8),Z1173,Z1173⟩,⟨Z1829,Z5643,Z1829,Z1829⟩,⟨Z2805,Z6724,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z336 103),Z4134,(R Z7665 u104 104),(R u103 Z336 103)⟩,⟨Z1316,Z5114,Z1316,Z1316⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5769 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u60 Z3003 60),(R Z6877 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4455,(R Z7798 u104 104),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1424,(R Z5346 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2298 45),Z6052,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,Z7086,Z3320,Z3320⟩⟩,⟨⟨(R u52 Z996 52),(R Z4762 u8 8),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5480,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2528 49),Z6444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3617,(R Z7292 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7362 u104 104),(R u65 Z26 65)⟩,⟨Z1091,(R Z4801 u8 8),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6532 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7563 u64 64),(R u65 Z226 65)⟩,⟨Z1200,(R (R (R Z4887 u8 8) u106 106) u126 126),Z1200,Z1200⟩,⟨(R u45 Z1880 45),(R Z5678 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨Z429,(R Z4254 u84 84),Z7702,Z429⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨Z2198,Z5807,Z2198,Z2198⟩,⟨(R u60 (R u52 Z3060 52) 60),Z6956,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4550,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1477 29),(R Z5376 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3384,(R Z7166 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7497,(R u1 Z43 1)⟩,⟨Z1132,(R Z4820 u8 8),Z1132,Z1132⟩,⟨Z1751,Z5577,Z1751,Z1751⟩,⟨Z2705,Z6596,Z2705,Z2705⟩⟩,⟨⟨Z282,(R Z4006 u8 8),(R Z7596 u64 64),Z282⟩,⟨Z1230,(R Z5078 u84 84),Z1230,Z1230⟩,⟨Z1956,(R Z5715 u126 126),Z1956,Z1956⟩,⟨(R (R Z2891 u104 104) u116 116),Z6830,(R (R Z2891 u104 104) u116 116),(R (R Z2891 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4318,(R Z7731 u64 64),(R (R Z508 u76 76) u106 106)⟩,⟨Z1383,(R Z5174 u106 106),Z1383,Z1383⟩,⟨(R Z2236 u111 111),Z5859,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3182 u64 64),Z6987,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z905,(R Z4615 u126 126),Z905,Z905⟩,⟨(R u29 Z1503 29),(R Z5411 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,Z6244,Z2473,Z2473⟩,⟨Z3506,(R Z7230 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R Z7514 u104 104),(R u1 Z90 1)⟩,⟨Z1148,(R Z4839 u8 8),Z1148,Z1148⟩,⟨Z1815,(R Z5615 u126 126),Z1815,Z1815⟩,⟨Z2772,Z6676,Z2772,Z2772⟩⟩,⟨⟨Z299,(R Z4034 u8 8),Z7640,Z299⟩,⟨(R u29 Z1255 29),Z5097,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5742,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u60 Z2962 60),Z6853,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4380,Z7761,(R u12 Z568 12)⟩,⟨Z1409,(R Z5322 u84 84),Z1409,Z1409⟩,⟨(R u60 Z2256 60),Z5996,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3299,Z7028,Z3299,Z3299⟩⟩,⟨⟨Z959,(R Z4715 u126 126),Z959,Z959⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7257 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7536,(R u65 Z128 65)⟩,⟨Z1178,(R Z4859 u8 8),Z1178,Z1178⟩,⟨Z1833,Z5649,Z1833,Z1833⟩,⟨Z2815,Z6754,Z2815,Z2815⟩⟩,⟨⟨(R u79 Z343 79),Z4147,(R Z7672 u64 64),(R u79 Z343 79)⟩,⟨Z1327,Z5123,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5775,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z6907,Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4471,(R (R Z7802 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5352 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2303 45),Z6068,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3326,Z7092,Z3326,Z3326⟩⟩,⟨⟨Z1000,(R Z4767 u8 8),Z1000,Z1000⟩,⟨(R u16 Z1612 16),(R Z5501 u126 126),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2553 113),Z6460,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z7310,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R Z7319 u64 64),(R u1 Z10 1)⟩,⟨(R u52 Z1005 52),(R (R Z4788 u8 8) u84 84),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1639,Z5516,Z1639,Z1639⟩,⟨(R u113 Z2558 113),Z6484,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3874,(R Z7542 u104 104),(R Z164 u8 8)⟩,⟨Z1184,(R (R Z4866 u8 8) u126 126),Z1184,Z1184⟩,⟨(R u52 Z1838 52),Z5659,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u103 Z2821 103),Z6766,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z382,(R Z4164 u106 106),Z7683,Z382⟩,⟨Z1336,(R Z5131 u106 106),Z1336,Z1336⟩,⟨Z2145,(R Z5784 u126 126),Z2145,Z2145⟩,⟨Z3038,(R Z6924 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z696,Z4515,(R (R Z7816 u64 64) u104 104),Z696⟩,⟨Z1440,(R Z5362 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3341,Z7113,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R (R Z7376 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z1111,(R Z4807 u8 8),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),Z6544,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z3980 u8 8),Z7573,(R Z244 u77 77)⟩,⟨Z1206,(R Z4893 u8 8),Z1206,Z1206⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨(R u52 Z2852 52),Z6809,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4276 u84 84),(R Z7710 u104 104),(R u65 Z447 65)⟩,⟨Z1358,Z5152,Z1358,Z1358⟩,⟨Z2213,(R Z5816 u126 126),Z2213,Z2213⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6970 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4555,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1488 93),(R Z5385 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,Z7203,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7502,(R u65 Z64 65)⟩,⟨Z1137,(R Z4826 u8 8),Z1137,Z1137⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨Z2736,(R Z6620 u104 104),Z2736,Z2736⟩⟩,⟨⟨Z288,(R Z4014 u8 8),(R (R Z7611 u64 64) u104 104),Z288⟩,⟨Z1241,(R Z5084 u84 84),Z1241,Z1241⟩,⟨Z1969,Z5721,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6837,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u15 15),Z4336,Z7739,(R Z538 u15 15)⟩,⟨Z1391,(R Z5181 u126 126),Z1391,Z1391⟩,⟨Z2242,Z5874,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z6993 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4666 u106 106) u126 126),Z927,Z927⟩,⟨(R u29 Z1508 29),Z5432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6292 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3533,(R Z7240 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R Z7521 u64 64),(R u1 Z101 1)⟩,⟨Z1161,(R Z4845 u8 8),Z1161,Z1161⟩,⟨Z1822,Z5624,Z1822,Z1822⟩,⟨Z2783,(R Z6688 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4044 u8 8) u126 126),(R Z7652 u104 104),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1293 93),Z5104,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5749,Z2041,Z2041⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6860 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z573 12),Z4427,(R Z7772 u104 104),(R u12 Z573 12)⟩,⟨(R u60 Z1417 60),(R Z5335 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6016,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7045 u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4754 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),Z5468,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,(R Z7270 u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7342 u64 64),(R u65 Z19 65)⟩,⟨Z1010,(R (R Z4793 u8 8) u84 84),Z1010,Z1010⟩,⟨Z1647,Z5523,Z1647,Z1647⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6500,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨(R Z189 u76 76),Z3878,Z7547,(R Z189 u76 76)⟩,⟨Z1192,(R Z4871 u8 8),Z1192,Z1192⟩,⟨Z1859,Z5666,Z1859,Z1859⟩,⟨(R u103 Z2829 103),Z6774,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4174,(R Z7689 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1344,(R Z5136 u126 126),Z1344,Z1344⟩,⟨Z2156,(R Z5797 u106 106),Z2156,Z2156⟩,⟨(R Z3046 u124 124),Z6948,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4533,(R Z7845 u64 64),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5367 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7130,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7397 u64 64),(R u1 Z36 1)⟩,⟨Z1119,(R Z4812 u8 8),Z1119,Z1119⟩,⟨Z1723,Z5553,Z1723,Z1723⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6564,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨(R Z269 u8 8),(R Z3992 u8 8),Z7581,(R Z269 u8 8)⟩,⟨Z1214,(R (R Z4899 u8 8) u126 126),Z1214,Z1214⟩,⟨Z1937,(R Z5703 u126 126),Z1937,Z1937⟩,⟨(R Z2864 u64 64),(R Z6817 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4286 u84 84) u106 106),Z7716,(R u12 Z471 12)⟩,⟨Z1369,(R Z5158 u106 106),Z1369,Z1369⟩,⟨Z2218,(R (R Z5845 u106 106) u126 126),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6975,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4593 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6208,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,Z7213,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z7507,(R u65 Z68 65)⟩,⟨Z1141,(R (R Z4831 u8 8) u106 106),Z1141,Z1141⟩,⟨(R Z1786 u39 39),(R Z5601 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2748,Z6635,Z2748,Z2748⟩⟩,⟨⟨Z292,(R (R Z4023 u8 8) u106 106),Z7625,Z292⟩,⟨(R Z1248 u84 84),Z5089,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z1973 u104 104),(R Z5733 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2942,Z6841,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R Z7745 u104 104),(R u79 Z555 79)⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z5976,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3242,(R Z7008 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z933 u84 84),Z4679,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5441 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6364,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z7245,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,Z7527,(R u65 Z115 65)⟩,⟨Z1170,(R Z4850 u8 8),Z1170,Z1170⟩,⟨(R u52 Z1826 52),(R (R Z5636 u106 106) u126 126),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),(R Z4126 u84 84),(R Z7662 u104 104),(R u103 Z333 103)⟩,⟨Z1309,Z5109,Z1309,Z1309⟩,⟨(R Z2051 u39 39),Z5757,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2999,Z6866,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4447,Z7788,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u12 Z1421 12),(R Z5342 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6032,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩,⟨⟨Z992,(R Z4758 u8 8),Z992,Z992⟩,⟨(R u93 Z1590 93),(R Z5474 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6432,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3613,Z7285,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,Z7353,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z4798 u8 8) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1656 u80 80),Z5531,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2588 49),Z6520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3882,(R Z7551 u64 64),(R (R Z193 u76 76) u84 84)⟩,⟨Z1197,(R (R Z4883 u8 8) u106 106),Z1197,Z1197⟩,⟨(R (R Z1869 u104 104) u116 116),Z5671,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2835,Z6795,Z2835,Z2835⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4184 u126 126),(R Z7696 u64 64),(R (R Z405 u80 80) u104 104)⟩,⟨Z1348,(R Z5141 u106 106),Z1348,Z1348⟩,⟨Z2162,Z5802,Z2162,Z2162⟩,⟨(R Z3050 u124 124),Z6952,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4546 u126 126),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1471 29),(R Z5372 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z6136,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z7157 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7492,(R u1 Z40 1)⟩,⟨Z1127,(R Z4816 u8 8),Z1127,Z1127⟩,⟨Z1735,(R Z5567 u106 106),Z1735,Z1735⟩,⟨Z2681,Z6584,Z2681,Z2681⟩⟩,⟨⟨Z276,(R Z3999 u8 8),(R Z7587 u64 64),Z276⟩,⟨(R Z1226 u8 8),(R Z5075 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1946,Z5711,Z1946,Z1946⟩,⟨Z2881,Z6826,Z2881,Z2881⟩⟩,⟨⟨Z502,(R (R Z4308 u84 84) u126 126),(R Z7726 u64 64),Z502⟩,⟨Z1380,Z5164,Z1380,Z1380⟩,⟨Z2225,Z5853,Z2225,Z2225⟩,⟨(R Z3179 u64 64),(R Z6981 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,Z4606,Z883,Z883⟩,⟨Z1500,(R Z5407 u84 84),Z1500,Z1500⟩,⟨(R u16 Z2444 16),Z6228,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3500,(R Z7226 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7511 u64 64),Z87⟩,⟨Z1145,(R (R Z4836 u8 8) u126 126),Z1145,Z1145⟩,⟨(R u103 Z1797 103),Z5607,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨Z296,(R Z4030 u8 8),(R Z7635 u104 104),Z296⟩,⟨(R Z1252 u84 84),Z5093,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2016 103),Z5738,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2953,(R Z6848 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z562 u76 76),(R Z4364 u126 126),Z7751,(R Z562 u76 76)⟩,⟨Z1406,(R Z5316 u84 84),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5989,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3261 u111 111),(R (R Z7015 u64 64) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z953,(R Z4703 u126 126),Z953,Z953⟩,⟨(R u93 Z1534 93),Z5450,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,Z7250,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R Z7531 u104 104),(R u65 Z125 65)⟩,⟨Z1174,(R Z4855 u8 8),Z1174,Z1174⟩,⟨(R u52 Z1830 52),(R Z5645 u126 126),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2809,Z6750,Z2809,Z2809⟩⟩,⟨⟨(R u79 Z340 79),Z4136,(R (R Z7666 u64 64) u104 104),(R u79 Z340 79)⟩,⟨Z1321,Z5116,Z1321,Z1321⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5770 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u60 Z3005 60),Z6887,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4462 u126 126),(R Z7799 u104 104),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u12 Z1425 12),(R Z5347 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,(R Z7087 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z997,(R Z4763 u8 8),Z997,Z997⟩,⟨(R u93 Z1594 93),(R Z5489 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z6448 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,Z7307,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7369 u64 64),(R u65 Z27 65)⟩,⟨Z1095,(R Z4802 u8 8),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z6533,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7565 u64 64),(R u65 Z227 65)⟩,⟨Z1201,(R (R Z4888 u8 8) u106 106),Z1201,Z1201⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5679,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2844,Z6804,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u84 84),(R Z7704 u64 64),(R u65 Z434 65)⟩,⟨Z1354,(R Z5146 u126 126),Z1354,Z1354⟩,⟨Z2209,(R Z5809 u126 126),Z2209,Z2209⟩,⟨(R u60 (R u52 Z3061 52) 60),Z6957,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4551,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1483 29),(R Z5378 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R Z6168 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,(R Z7180 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7498,(R u1 Z44 1)⟩,⟨Z1133,(R Z4821 u8 8),Z1133,Z1133⟩,⟨Z1754,(R Z5579 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,(R Z4007 u8 8),(R Z7597 u104 104),Z284⟩,⟨Z1231,(R Z5079 u84 84),Z1231,Z1231⟩,⟨Z1957,Z5716,Z1957,Z1957⟩,⟨(R (R Z2892 u104 104) u116 116),(R Z6831 u104 104),(R (R Z2892 u104 104) u116 116),(R (R Z2892 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4326,(R Z7732 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1384,(R (R Z5176 u106 106) u126 126),Z1384,Z1384⟩,⟨(R Z2237 u111 111),(R Z5864 u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩,⟨⟨Z906,(R Z4616 u126 126),Z906,Z906⟩,⟨(R u29 Z1504 29),(R Z5414 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6260,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3512,Z7231,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3801,Z7515,(R u1 Z91 1)⟩,⟨Z1154,(R Z4840 u8 8),Z1154,Z1154⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨Z2773,Z6680,Z2773,Z2773⟩⟩,⟨⟨Z300,(R Z4035 u8 8),Z7641,Z300⟩,⟨(R u93 Z1281 93),Z5098,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5743,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2964,Z6854,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z569 12),(R Z4395 u106 106),(R Z7762 u64 64),(R u12 Z569 12)⟩,⟨Z1412,(R Z5323 u84 84),Z1412,Z1412⟩,⟨(R u12 Z2257 12),(R Z6000 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3300,Z7029,Z3300,Z3300⟩⟩,⟨⟨Z960,(R Z4716 u126 126),Z960,Z960⟩,⟨(R u29 Z1557 29),Z5460,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z6400 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7263,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,Z7537,(R u65 Z129 65)⟩,⟨Z1179,(R (R Z4861 u8 8) u106 106),Z1179,Z1179⟩,⟨(R u52 Z1834 52),Z5653,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u103 Z2816 103),(R Z6756 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4151,Z7678,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1329,(R Z5125 u126 126),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5778,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3015,(R Z6909 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4487 u106 106),(R Z7808 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u12 Z1430 12),(R Z5353 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2305 45),(R Z6072 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7093,Z3328,Z3328⟩⟩,⟨⟨Z1001,(R (R Z4784 u8 8) u84 84),Z1001,Z1001⟩,⟨(R u16 Z1620 16),Z5502,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2554 113),(R Z6464 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,Z7311,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7323,(R u1 Z11 1)⟩,⟨(R u52 Z1007 52),(R (R Z4789 u8 8) u84 84),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1641,Z5517,Z1641,Z1641⟩,⟨(R Z2574 u116 116),Z6488,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z174,Z3875,(R Z7543 u104 104),Z174⟩,⟨Z1186,(R Z4867 u8 8),Z1186,Z1186⟩,⟨Z1846,(R Z5661 u126 126),Z1846,Z1846⟩,⟨Z2822,Z6769,Z2822,Z2822⟩⟩,⟨⟨Z385,Z4166,(R Z7684 u64 64),Z385⟩,⟨Z1337,Z5132,Z1337,Z1337⟩,⟨Z2150,Z5785,Z2150,Z2150⟩,⟨Z3042,(R Z6931 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z714,Z4519,Z7825,Z714⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5363 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7390,(R u65 Z32 65)⟩,⟨Z1114,(R Z4808 u8 8),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z3986 u8 8) u84 84),Z7575,Z247⟩,⟨Z1208,(R Z4894 u8 8),Z1208,Z1208⟩,⟨Z1925,Z5698,Z1925,Z1925⟩,⟨(R u52 Z2853 52),(R Z6810 u104 104),(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4277 u84 84),(R (R Z7711 u64 64) u104 104),(R Z455 u77 77)⟩,⟨Z1359,Z5153,Z1359,Z1359⟩,⟨Z2214,(R Z5838 u106 106),Z2214,Z2214⟩,⟨Z3105,Z6971,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4563 u106 106),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1489 93),(R Z5386 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,Z7204,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7503,(R u65 Z65 65)⟩,⟨Z1138,(R Z4827 u8 8),Z1138,Z1138⟩,⟨(R Z1762 u106 106),Z5594,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2737,(R Z6624 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z289,(R Z4015 u8 8),Z7615,Z289⟩,⟨Z1242,(R (R Z5086 u84 84) u126 126),Z1242,Z1242⟩,⟨Z1970,(R Z5723 u126 126),Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R Z6838 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4343 u106 106),(R Z7740 u64 64),(R u79 Z550 79)⟩,⟨Z1392,Z5182,Z1392,Z1392⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨(R Z3234 u64 64),Z6994,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4667 u106 106) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),Z6352,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3534,Z7241,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7522,(R u1 Z102 1)⟩,⟨Z1165,(R (R Z4847 u8 8) u126 126),Z1165,Z1165⟩,⟨Z1823,(R Z5632 u106 106),Z1823,Z1823⟩,⟨(R Z2784 u126 126),Z6692,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4046 u8 8),Z7655,(R u79 Z328 79)⟩,⟨(R u93 Z1299 93),Z5105,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,(R Z5752 u126 126),Z2042,Z2042⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6861 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4435,(R Z7773 u104 104),(R u12 Z574 12)⟩,⟨Z1418,(R Z5336 u84 84),Z1418,Z1418⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,⟨(R Z3314 u126 126),Z7054,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z988,(R Z4755 u8 8),Z988,Z988⟩,⟨(R u93 Z1581 93),Z5469,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R (R Z7271 u64 64) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R Z7345 u104 104),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z4794 u8 8) u84 84),Z1042,Z1042⟩,⟨Z1650,Z5526,Z1650,Z1650⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6504 u104 104),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,Z7548,(R Z190 u84 84)⟩,⟨Z1193,(R Z4872 u8 8),Z1193,Z1193⟩,⟨(R (R Z1865 u104 104) u116 116),Z5667,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u103 Z2830 103),(R Z6778 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z402 u104 104),Z4175,Z7692,(R Z402 u104 104)⟩,⟨Z1345,Z5137,Z1345,Z1345⟩,⟨Z2157,(R Z5798 u106 106),Z2157,Z2157⟩,⟨(R Z3047 u124 124),Z6949,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4534,Z7846,(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5368 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6124,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3359,(R Z7144 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7489,(R u1 Z37 1)⟩,⟨Z1122,(R Z4813 u8 8),Z1122,Z1122⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u60 (R u52 Z2646 52) 60),(R Z6568 u64 64),(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3994 u8 8),Z7583,(R Z270 u8 8)⟩,⟨Z1216,(R Z4900 u8 8),Z1216,Z1216⟩,⟨Z1940,Z5704,Z1940,Z1940⟩,⟨Z2868,Z6818,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z472 12),(R Z4294 u84 84),(R Z7717 u64 64),(R u12 Z472 12)⟩,⟨Z1374,Z5159,Z1374,Z1374⟩,⟨Z2219,(R Z5846 u106 106),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6977,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4595 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5399 u84 84) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3495,Z7216,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7508,(R u65 Z69 65)⟩,⟨Z1142,(R Z4832 u8 8),Z1142,Z1142⟩,⟨(R Z1788 u39 39),Z5603,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨Z293,(R (R Z4024 u8 8) u106 106),(R Z7626 u64 64),Z293⟩,⟨(R Z1249 u84 84),Z5090,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5734 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R Z7746 u104 104),(R u79 Z556 79)⟩,⟨Z1396,(R Z5188 u126 126),Z1396,Z1396⟩,⟨(R u60 Z2248 60),Z5980,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3246,(R Z7009 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z934,(R Z4687 u126 126),Z934,Z934⟩,⟨(R u93 Z1529 93),Z5444,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3543,Z7246,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7528,(R u65 Z116 65)⟩,⟨Z1171,(R (R Z4852 u8 8) u106 106),Z1171,Z1171⟩,⟨Z1827,(R Z5637 u106 106),Z1827,Z1827⟩,⟨Z2796,(R Z6708 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z334 79),Z4130,(R Z7663 u104 104),(R u79 Z334 79)⟩,⟨Z1311,Z5110,Z1311,Z1311⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5759 u126 126),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u60 Z3000 60),(R Z6868 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4451,Z7789,(R u12 Z579 12)⟩,⟨(R u60 Z1422 60),(R Z5343 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6036,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨(R u52 Z993 52),(R Z4759 u8 8),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5476,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6436,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3614,(R Z7286 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7354 u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4799 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1657 u80 80),Z5533,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7559,(R u1 Z195 1)⟩,⟨Z1198,(R (R Z4884 u8 8) u106 106),Z1198,Z1198⟩,⟨(R (R Z1870 u104 104) u116 116),Z5674,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2840,Z6797,Z2840,Z2840⟩⟩,⟨⟨Z406,Z4186,(R Z7697 u104 104),Z406⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨Z2189,(R Z5805 u126 126),Z2189,Z2189⟩,⟨Z3051,Z6954,Z3051,Z3051⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4547 u126 126),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1473 29),(R Z5373 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z6140 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3380,Z7164,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7493 u104 104),(R u1 Z41 1)⟩,⟨Z1128,(R Z4817 u8 8),Z1128,Z1128⟩,⟨Z1736,(R Z5568 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z6588,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,(R Z4002 u8 8),(R Z7589 u104 104),Z277⟩,⟨(R Z1227 u8 8),(R Z5076 u84 84),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1948,Z5712,Z1948,Z1948⟩,⟨(R (R Z2887 u104 104) u116 116),(R Z6828 u64 64),(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4310 u84 84),Z7727,(R Z506 u76 76)⟩,⟨Z1381,(R Z5172 u106 106),Z1381,Z1381⟩,⟨Z2231,(R Z5855 u126 126),Z2231,Z2231⟩,⟨(R Z3180 u64 64),Z6982,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4608,Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5408 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2453 16),(R Z6232 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7512,Z88⟩,⟨Z1146,(R Z4837 u8 8),Z1146,Z1146⟩,⟨(R u103 Z1808 103),(R Z5610 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2763,(R Z6649 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z297,(R Z4031 u8 8),Z7636,Z297⟩,⟨(R Z1253 u84 84),(R Z5095 u106 106),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2019 103),Z5739,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2958 60),Z6849,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4368,(R Z7753 u64 64),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1407,(R Z5317 u84 84),Z1407,Z1407⟩,⟨(R u60 Z2254 60),Z5992,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3263 u111 111),Z7017,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z954,Z4707,Z954,Z954⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,Z7255,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7532,(R u65 Z126 65)⟩,⟨Z1175,(R (R Z4857 u8 8) u126 126),Z1175,Z1175⟩,⟨Z1831,Z5646,Z1831,Z1831⟩,⟨(R Z2810 u39 39),Z6752,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4142,Z7670,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1322,Z5117,Z1322,Z1322⟩,⟨(R Z2056 u8 8),(R (R Z5772 u106 106) u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3006 60),Z6903,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4463 u126 126),(R Z7800 u104 104),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u60 Z1426 60),(R (R Z5350 u84 84) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z6060,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩,⟨⟨(R u52 Z998 52),(R Z4764 u8 8),(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5490 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2530 49),Z6452,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,Z7308,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7370 u104 104),(R u65 Z28 65)⟩,⟨Z1101,(R Z4803 u8 8),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3910 u84 84),Z7567,(R u65 Z232 65)⟩,⟨Z1202,(R Z4889 u8 8),Z1202,Z1202⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5688 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u52 Z2846 52),(R Z6805 u64 64),(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u84 84),(R Z7705 u104 104),(R u65 Z440 65)⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨(R u60 (R u52 Z3066 52) 60),(R Z6958 u64 64),(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4552,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1484 93),(R (R Z5380 u84 84) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3403,Z7183,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7499,(R u1 Z45 1)⟩,⟨Z1134,(R Z4822 u8 8),Z1134,Z1134⟩,⟨Z1757,Z5580,Z1757,Z1757⟩,⟨(R u113 Z2714 113),(R Z6604 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R Z4008 u8 8),(R Z7604 u64 64),Z285⟩,⟨Z1235,(R (R Z5081 u84 84) u106 106),Z1235,Z1235⟩,⟨Z1960,(R Z5718 u106 106),Z1960,Z1960⟩,⟨Z2893,Z6832,Z2893,Z2893⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4327,(R Z7733 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1385,(R Z5177 u106 106),Z1385,Z1385⟩,⟨(R Z2238 u111 111),Z5865,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨Z907,(R Z4651 u106 106),Z907,Z907⟩,⟨(R u29 Z1505 29),(R (R Z5417 u84 84) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6268,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3527,Z7236,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,Z7517,(R u1 Z92 1)⟩,⟨Z1155,(R (R Z4842 u8 8) u106 106),Z1155,Z1155⟩,⟨Z1819,(R Z5618 u106 106),Z1819,Z1819⟩,⟨Z2776,Z6681,Z2776,Z2776⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4036 u8 8),Z7645,(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1286 93),(R Z5100 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5745 u126 126),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2965,(R Z6855 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4403,(R Z7767 u64 64),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1413,(R Z5328 u84 84),Z1413,Z1413⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6001,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3310,(R Z7030 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z983 u84 84),(R Z4731 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5462 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6404,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7264 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R Z7538 u64 64),(R u65 Z130 65)⟩,⟨Z1180,(R Z4862 u8 8),Z1180,Z1180⟩,⟨(R u52 Z1835 52),Z5654,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2817,Z6757,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z345 103),Z4155,Z7679,(R u103 Z345 103)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5779,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4491,(R Z7809 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1431 60),(R Z5354 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z6076,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R Z7094 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z4785 u8 8) u84 84),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u16 Z1623 16),Z5510,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z6468,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R Z7312 u104 104),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33775 ok33775)
