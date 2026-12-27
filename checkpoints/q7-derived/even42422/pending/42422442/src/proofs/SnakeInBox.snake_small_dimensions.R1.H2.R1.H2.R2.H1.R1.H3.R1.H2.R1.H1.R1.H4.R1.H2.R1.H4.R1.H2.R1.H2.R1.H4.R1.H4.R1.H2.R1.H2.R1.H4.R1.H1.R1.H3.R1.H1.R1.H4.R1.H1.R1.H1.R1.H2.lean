import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 963870381587218448) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 8855446071655795523656) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630988) (lf 118759068123150) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1122313) (lf 900827138327379996) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1134993975837786142) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130494775464869902) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 7231952429390097743908) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1135014320159031342) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 1080976068271767592) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 107762542051396) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 130856380661870) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10551960982613777399830) (lf 1135030262339436640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 507960) (lf 8855355985369596788782) (lf 507960) (lf 507960)) (node (lf 7852564517) (lf 882802293115224072) (lf 7852564517) (lf 7852564517)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 131948912214032) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1135039055815114836) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 118759068172308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 86867056287774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 9297978755151535980574) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1130511268676403222) (lf 135804116164807) (lf 135804116164807)) (node (lf 65428660084791) (lf 8781541981979301953572) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 98966046916740) (lf 1144013269854871604) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 9371729710346070769708) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1130534361642156102) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 1071975470918910008) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 810734797835190288) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 891787498379329544) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 95662008287248) (lf 9463472261) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 1134992876326158364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 738675560167014408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 7305658333195195957270) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907278172292) (lf 112163272884264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855638) (lf 963864884028997672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1130538757407031332) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 96768163971110) (lf 2023669) (lf 2023669))) (node (node (lf 819742003734659206) (lf 1080973874818842696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 9298059827641410191404) (lf 8389107765) (lf 8389107765)) (node (lf 1843417) (lf 1130534363923857512) (lf 1843417) (lf 1843417)) (node (lf 3195149) (lf 1062968272603676742) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 131948911853584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959)) (lf 3211601))) (node (node (node (lf 2617368583) (lf 131948912074768) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 9371846795140289593372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1130533257969762312) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 6789149506826970382372) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 96217938911367) (lf 1080958476085649452) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 1135006070465789992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 14496956571) (lf 2056395) (lf 2056395)) (node (lf 1108019664322756792) (lf 1062950678941237304) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1286299) (lf 123158389325908) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8264952088618760306734) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 7305586267904576503816) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 8486322024707295297670) (lf 900815587817930768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9371864823832450269238) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1062968268711362572) (lf 7449960491) (lf 7449960491)) (lf 3440993)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 1144014369366392848) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9372026963314640552008) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 9076861011850404134926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79791760605864921497911300) (lf 1080971123422527516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 8855211861385427648542) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 8560118002699601379364) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161436819) (lf 819754099167117364) (lf 14161436819) (lf 14161436819)) (node (lf 1007677) (lf 1135024762163740712) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 138003206406212) (lf 1826911) (lf 1826911)) (node (lf 17114783983) (lf 1071984266475061352) (lf 17114783983) (lf 17114783983))) (node (node (lf 14966579351) (lf 1144037463741677664) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 1008901980485746734) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1044931879700856840) (lf 15638241477) (lf 15638241477)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 1080981565829988368) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 9372026971011221946454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 1062930883168305172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 1080971123556745246) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1130533258909286422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 1062939679261327396) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691241495) (lf 1080963977066709046) (lf 3691241495) (lf 3691241495)) (node (lf 2056371) (lf 7896017206044386557996) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 16846094416) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 972886384317087812) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 963857187447488528) (lf 1368227) (lf 1368227)) (node (lf 1026932878649893058) (lf 7527172400960118521908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 1044909887320621064) (lf 7986798663) (lf 7986798663)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 107214597963792) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 9371720694350722990108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040681615) (lf 138000521560072) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 96767090229270) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828892453707908) (lf 131954482479144) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107957911) (lf 819750793317302312) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 1130512369261789222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023641) (lf 828753596270444582) (lf 2023641) (lf 2023641))) (node (node (lf 963870386419851398) (lf 1144024269602144328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058221) (lf 9371864818334892130348) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1130537662727225452) (lf 827459) (lf 827459)) (node (lf 3244303) (lf 129756868477008) (lf 3244303) (lf 3244303))) (node (node (lf 30239724199943) (lf 810742494416699408) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 9298167918430513791028) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 972867688861040652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 138551552344080) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 9371864809538799108124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750363153) (lf 1130484879725854732) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194345) (lf 972868789983297572) (lf 16175194345) (lf 16175194345))) (node (node (lf 783713206178758790) (lf 1144008874291871788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 138004682637422) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 118760410579012) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 138551552344148) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 792723703497785352) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 31338833174537) (lf 1080959575597105168) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 9371954895824997842998) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 792723703900438542) (lf 16040943819) (lf 16040943819)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1080973869248479248) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 8855401037858544992332) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 792723704303091732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109960357789828) (lf 1144000075715338268) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 137998642053140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 972885282657959972) (lf 16980549875) (lf 16980549875))) (node (node (lf 5704491029) (lf 1008905283517022260) (lf 5704491029) (lf 5704491029)) (node (lf 1007679) (lf 1135039055815114792) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 1130537660042870852) (lf 8523604055) (lf 8523604055)) (node (lf 17114833137) (lf 882806687403638840) (lf 17114833137) (lf 17114833137))) (node (node (lf 15100797085) (lf 1144046255204073539) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 828737103596027912) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1135030259721961488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 9372081028500401651824) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 792723704437309462) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 1144021518340046878) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857884217955877012) (lf 9298122870339612098590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1044953871812460580) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 1144014369366499382) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227824150015983770) (lf 7527091331768779194412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 138005084799056) (lf 193520556818524) (lf 193520556818524)) (node (lf 3482023) (lf 1062957271447371844) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 95660598951952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 7896125296833490157620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375)) (lf 3408201))) (node (node (node (lf 13221666949) (lf 112163272884240) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 8855247889082935050268) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059348295822) (lf 891787497707888648) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 972878684648570902) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603766799) (lf 139648916504616) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 1135002771930857512) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 118758396526630) (lf 2007273) (lf 2007273))) (node (node (lf 3825377289) (lf 963882483530252364) (lf 3825377289) (lf 3825377289)) (node (lf 16980091053) (lf 9298122878036193493036) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1062977069904658536) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952352403462) (lf 94563637493776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 7527172402059630149686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 828759097855115276) (lf 16175145191) (lf 16175145191)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 107212853018652) (lf 13355786375) (lf 13355786375)) (node (lf 131953275027628) (lf 9372080982320913285148) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396644407632368042000) (lf 1130511268005314572) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057856689) (lf 882802294994272292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361882121) (lf 918829986596020270) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 918844280247222312) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 14496956496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861589) (lf 1008923977362178134) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 8855256906177794457646) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 57728185999397) (lf 918833285130780688) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 8265060189303468556360) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 738668409583337486) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 1080976068271767568) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 9372026965513663807564) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 8560027921910960783380) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 900806791725080606) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1130534358286712852) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 891802891542118436) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 1135006073083625524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 7895990184446622285868) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 118760544624710) (lf 1843423) (lf 1843423)) (node (lf 2072801) (lf 8560181064089500958776) (lf 2072801) (lf 2072801))) (node (node (lf 15033680028) (lf 918820090991050768) (lf 15033680028) (lf 15033680028)) (node (lf 55531042086981) (lf 9298239972726016966702) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 882780299124572168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 107212852920336) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1144052852273938448) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361578709332567834670) (lf 972867689532129302) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95118293049477) (lf 107214597963816) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 810742494416699432) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 1044925283906158628) (lf 14564384969) (lf 14564384969)) (node (lf 135805995245751) (lf 8781695104366632828964) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 963880277192015939) (lf 100615985488007) (lf 100615985488007)) (node (lf 499741) (lf 9297978762848117375020) (lf 499741) (lf 499741)) (node (lf 15101321433) (lf 138004548747372) (lf 15101321433) (lf 15101321433)) (node (lf 3211529) (lf 118760544010310) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565637) (lf 112155286634512) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 9371864822732938641460) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 6051198665889813790732) (lf 16040911047) (lf 16040911047)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 117660831105040) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 7527091322972686172188) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 118757658787848) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 1098997066401480726) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961448981879765196806) (lf 94563637682220) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135801968418967) (lf 918833285130780712) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 138001058758712) (lf 1826971) (lf 1826971)) (node (lf 1908953) (lf 891813893100847160) (lf 1908953) (lf 1908953))) (node (node (lf 153935386148872) (lf 1144026463994478659) (lf 153935386148872) (lf 153935386148872)) (node (lf 516151) (lf 9372026947921477763116) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 666607517010395144) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 9076861061328427384936) (lf 3408153) (lf 3408153))) (node (node (lf 819750800901554310) (lf 1135001672419213328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 9371846809433940754486) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 972878683977482252) (lf 15638241481) (lf 15638241481)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 819741997224230942) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130531059214909452) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1044931881579905060) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1135017065582231592) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 1130533261190987832) (lf 6241755165) (lf 6241755165)) (node (lf 16980549869) (lf 134152230699088) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832607389) (lf 1135024766928781398) (lf 14832607389) (lf 14832607389)) (node (lf 4161241144) (lf 8265042160611307880494) (lf 4161241144) (lf 4161241144)) (node (lf 7852630117) (lf 747672310303211528) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 3154485291) (lf 1135006070465789968) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258756) (lf 1008916274136907848) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 8781388847497343172622) (lf 68727060930637) (lf 68727060930637)) (lf 3195245))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 1008906378532012048) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 9298167929425630068808) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016824881924623630630956) (lf 828740402130911246) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2751602697) (lf 918820090991370268) (lf 2751602697) (lf 2751602697)) (node (lf 16308953267) (lf 1144001175226744862) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 1130511268139532302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16309182643) (lf 7305739405685070168100) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 1144009973803499566) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 1135019264605519912) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 138001863278660) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227967) (lf 134154915545204) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10551960982613777399822) (lf 1135030259721961539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 491576) (lf 9298077843139431333934) (lf 491576) (lf 491576)) (node (lf 6778560549) (lf 891809492369981448) (lf 6778560549) (lf 6778560549)) (lf 3506477))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 138546787287056) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625468997) (lf 1144046255204073556) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 828743700665794580) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 107212987596830) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9371765731446508404766) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 137998776270870) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 9076689887159191650340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966516703364) (lf 100061195821110) (lf 98966516703364) (lf 98966516703364)) (node (lf 2056383) (lf 6715425585324827770924) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130537660177088582) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1108004267937939512) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 819741997224149008) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 8855256909476329340980) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 972886380290555912) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 107214061027344) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 1144000075715117084) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 1130493675550572552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 8560036930209727168534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918820095354028164) (lf 13086916648) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104703966975552176150) (lf 1080958476085461032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778323) (lf 138000521805862) (lf 778323) (lf 778323)) (node (lf 16577896665) (lf 118759068319782) (lf 16577896665) (lf 16577896665))) (node (node (lf 963857191810515078) (lf 1135017065582231619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1098997069622706246) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682161262724) (lf 138546786926608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 8855401024664405458996) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 7231862344203410636812) (lf 1908841) (lf 1908841)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 131954482479120) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 918820091528314908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395921) (lf 1130534357481406472) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 7231871364596804927524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 1080971124496269356) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 1144013269854748712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 16846094512) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1107986675215024184) (lf 2056315) (lf 2056315))) (node (node (lf 1302683) (lf 131948912214083) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 8855247898978539700270) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 675614716265152520) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 31338833174565) (lf 918829986595848208) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101424440460528091144) (lf 8855401025763917086774) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040960235) (lf 9076861010750892507148) (lf 16040960235) (lf 16040960235)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3195253) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 918844280247222288) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 9372081006510169096264) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 6051207677487115059220) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9195012228) (lf 1134996726765027356) (lf 9195012228) (lf 9195012228)) (node (lf 29140480991253) (lf 9297933719155262193694) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1130504671472320532) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 8707691955289546227748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 98966985932852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 1144031961552699432) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135)) (node (lf 17114718399) (lf 1071986465498316908) (lf 17114718399) (lf 17114718399))) (node (node (lf 12819095695) (lf 1135039055815114819) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 1080959575597416494) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1071953477465128968) (lf 15638241445) (lf 15638241445)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1135024762163740688) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9298240000213807661152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1044953870738718740) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217805837) (lf 1134993975838007326) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 8855355976573503766558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 747687708499165220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 1071946878650286116) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838725143) (lf 1080971125167358006) (lf 5838725143) (lf 5838725143)) (node (lf 1400987) (lf 8855247897879028072492) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 138004279394384) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560181070686570725444) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1134993975837704208) (lf 1400995) (lf 1400995)) (node (lf 918844288368394372) (lf 8265042163909842763828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 1062924286098538504) (lf 7986798631) (lf 7986798631)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 109955995164688) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510375) (lf 6641611578635998052380) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 1130504670667014152) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 118759068188694) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 138549404860456) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 900815587817930792) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 137999850012710) (lf 1827037) (lf 1827037)) (node (lf 2023609) (lf 972878685722312742) (lf 2023609) (lf 2023609))) (node (node (lf 1543675913) (lf 112155823800387) (lf 1543675913) (lf 1543675913)) (node (lf 12685058205) (lf 963864884029325356) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 1108015258624950299) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 130856380121168) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120685952419553314) (lf 819749693805658128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 8560027917512914272268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 139648916504592) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 1134992876326518812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 1130494775330652172) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 8560036937906308562980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9346855575561) (lf 1144008871808360492) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1080963973643681832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 138005085290612) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 1044942877501489220) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 139648916504660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 7527091332868290822190) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 57728185999399) (lf 1135002771930857488) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906183) (lf 9298239977124063477814) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 6789140487533087719438) (lf 16040943787) (lf 16040943787)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1135017065582231568) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 9371909871923351961676) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 7231862348601457147924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13422895238) (lf 89620801191966) (lf 13422895238) (lf 13422895238)) (node (lf 93091568025198314593337364) (lf 9297942726354516951070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 138003206012948) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 8560172045895129923620) (lf 16443662517) (lf 16443662517))) (node (node (lf 5704687637) (lf 1008905279020490804) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558540946620442) (lf 1144052852273938472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 2089201) (lf 972885284000137272) (lf 2089201) (lf 2089201))) (node (node (lf 1294492) (lf 1144052854756982908) (lf 1294492) (lf 1294492)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 972878683709046792) (lf 16443547845) (lf 16443547845)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1144037459110920208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 137997836312584) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856929839) (lf 7231862349700968775702) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049483) (lf 94560953106467) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9298239963929923944478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 90170356006948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1062968270321975332) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 918844288233209928) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 138005219033168) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1044953873959944260) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 98959536488464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9076861008551869251592) (lf 15638257863) (lf 15638257863)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 5637693456) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855441318030) (lf 1130512367248523272) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 118757322784790) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603750411) (lf 139651063988264) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 1144009971319816232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1130533259983028262) (lf 1827027) (lf 1827027)) (node (lf 2007257) (lf 1044926379995037734) (lf 2007257) (lf 2007257))) (node (node (lf 153933104447496) (lf 1008918473160097859) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091037) (lf 9371909854331165917228) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1108013066178445416) (lf 3522833) (lf 3522833))) (node (node (lf 100617059360903) (lf 963864884028997648) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 96766419140620) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 774704902311346204) (lf 10134610055) (lf 10134610055)) (node (lf 131953275027628) (lf 774706000279437342) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716465226405969936) (lf 137998105182220) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177905) (lf 891809494249029668) (lf 16175177905) (lf 16175177905))) (node (node (lf 1225023080250851340) (lf 918841538044854318) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3825655849) (lf 109956800512040) (lf 3825655849) (lf 3825655849)) (node (lf 8389369941) (lf 138001057972280) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 127555160834128) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832345237) (lf 1080981565829988419) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 792724803009429512) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 57727112224777) (lf 98961684070416) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 8855355999663247949896) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 972867688995258382) (lf 62129722712141) (lf 62129722712141)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 1135019264605519888) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 9372081008709192351820) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 8707601874500905631764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 900827138461597726) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 8855247890182446678046) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 1130537656821645332) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 972886382169604132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 1135006070465912884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 8264925065921484406828) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 138003206422598) (lf 17114603743) (lf 17114603743)) (node (lf 1974497) (lf 118759604486200) (lf 1974497) (lf 1974497))) (node (node (lf 1835166) (lf 963856087935844368) (lf 1835166) (lf 1835166)) (node (lf 46734412128261) (lf 9372026949020989390894) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 972885280778911752) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 10939072528) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 7526983236581629083676) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 1130481580922486792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143666995246) (lf 8560027923010472411158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093893) (lf 109955995164712) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 819749693805658152) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272265) (lf 1130531060825522212) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323383) (lf 9003056033251550101540) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171532423) (lf 963880284506996808) (lf 118208171532423) (lf 118208171532423)) (node (lf 1024061) (lf 9371765739143089799212) (lf 1024061) (lf 1024061)) (node (lf 1843423) (lf 138005085618292) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1044943972181082182) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436549) (lf 5637472272) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 1080962874132299828) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 6051207673089068548108) (lf 16040911015) (lf 16040911015)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 123156241842192) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 9371765730346996776988) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 138003205914632) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 8707908120375079010326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911371) (lf 963864884029186092) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 963869282075574312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 138001864065092) (lf 1728715) (lf 1728715)) (node (lf 1908921) (lf 101166881570872) (lf 1908921) (lf 1908921))) (node (node (lf 237595) (lf 1144026468625399884) (lf 237595) (lf 237595)) (node (lf 516143) (lf 9372080991117006307372) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 972858892499451912) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 9076870070726705397868) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652258) (lf 1144008871808172048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 918834385179476022) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 972885281047347212) (lf 16175145161) (lf 16175145161)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 810733699330375708) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 918821190502776862) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 1130533258238197772) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1071953479344177188) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 1080959575597277230) (lf 1543675923) (lf 1543675923)) (node (lf 466985) (lf 1144024264971190312) (lf 466985) (lf 466985)) (node (lf 8389369885) (lf 1130537659237564472) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 135251742343248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 1144031961552699459) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4161241144) (lf 8855337970971087274030) (lf 4161241144) (lf 4161241144)) (node (lf 7315693637) (lf 972868788104249352) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 7181033515) (lf 1144013269854748688) (lf 7181033515) (lf 7181033515)) (node (lf 972888033719779464) (lf 1144024264971288648) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 1080963973643681808) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 972878684111699982) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4899086345) (lf 85767544659996) (lf 4899086345) (lf 4899086345)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 12544200348022960848916) (lf 137998239399950) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9224480056519836713138) (lf 828752496758816804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1144009971319988270) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 1144026463994478632) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 118760409694235) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902398014) (lf 135254427172982) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 1135030264486920288) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 96766150705160) (lf 15906709733) (lf 15906709733)) (lf 3522861))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 139646433132560) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 8855446079352376918102) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 972878684514353172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740957921293) (lf 963857187447791646) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 7527172388865490616350) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 138003206029334) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390070) (lf 118758262308900) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1130538759688732742) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 9076861034940148318264) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 900806791724777488) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 9297978767246163886132) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 107214463729680) (lf 11074084997) (lf 11074084997)) (node (lf 11142328842320922066958) (lf 8264916049926136627228) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040681671) (lf 747682759421771784) (lf 16040681671) (lf 16040681671)) (node (lf 17114734831) (lf 8707610882799672016918) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828891447050372) (lf 123156241842216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 1135001672419213352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778315) (lf 1130504672680280102) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 1044931881714122790) (lf 16577896633) (lf 16577896633))) (node (node (lf 963870386419851410) (lf 1135017070347386952) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 918828887621337132) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1130538761970434152) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 9076861042636729712710) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 139646432772112) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 9371909858729212428340) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040712) (lf 7305649320498383061004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375445))) (node (node (node (lf 2617434119) (lf 138549404860432) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 7896125283639350624284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418129) (lf 1130537656016338952) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194349) (lf 7305658340891777351716) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 1135001675037114412) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 900819985864507432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956932425629850) (lf 138004279984232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 891820490170613828) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 131954482479188) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 9297969756748374245422) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 972859992011096072) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 22542605918217) (lf 95663149137936) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 9371909859828724056118) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 6051207674188580175886) (lf 15906726091) (lf 15906726091)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 109956800512016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 1135019264605585484) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 675621313334919188) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 109960357789828) (lf 1134992876326379548) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 6641611579735509680158) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 882786895388696596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798452) (lf 7305793448880598712356) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 98961684193332) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 1135030259721961512) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 1108015262517346412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841503) (lf 1135039060579942512) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 1135002771931168814) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7231952413996934955016) (lf 16443613413) (lf 16443613413)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1144031961552699408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 9372026976508780085344) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 8707908119275567382548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 80999653353768227677749252) (lf 1144003926154002462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 9298077834343338311710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 1098968476817162276) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 9297969755648862617644) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 138004547862608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 118760409792580) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 1144001175226662928) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 9298059832039456702516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1044953869933412360) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 109964249595920) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221931) (lf 9371729701549977747484) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040648847) (lf 882780298318929928) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 1107982275423682582) (lf 17114718439) (lf 17114718439))) (node (node (lf 25839664226315) (lf 138546787147816) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015777091751) (lf 918829986595848232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 138003206160422) (lf 1810643) (lf 1810643)) (node (lf 16577798361) (lf 8560118003799113007142) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825393685) (lf 112163272949836) (lf 3825393685) (lf 3825393685)) (node (lf 16980091061) (lf 1135001672419541036) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 1108015261108060268) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 135254426697808) (lf 3408145) (lf 3408145))) (node (node (lf 88859811084653856798556166) (lf 900814488306286608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 8707601870102859120652) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 139646432993296) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 9298239962830412316700) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 138000521592844) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 8707610890496253411364) (lf 16175194289) (lf 16175194289))) (node (node (lf 44531361898509) (lf 819750800632234030) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 1135007169977434152) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 138005219508342) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 118760544796742) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 139646433132611) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 738665111048454152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 57727112241161) (lf 1144009971319816208) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 9372026953419035902006) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 112155823800336) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 738671708118220820) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13422895236) (lf 878296495940796446) (lf 13422895236) (lf 13422895236)) (node (lf 101716973740197) (lf 9371729702649489375262) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1130531059751780372) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 8707745998485074772004) (lf 16980549861) (lf 16980549861))) (node (node (lf 46732801187861) (lf 1008913530995081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 138001997496390) (lf 8523603999) (lf 8523603999)) (node (lf 2089185) (lf 8560172056890246201400) (lf 2089185) (lf 2089185))) (node (node (lf 15033680028) (lf 1144052852273938499) (lf 15033680028) (lf 15033680028)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 8560117987306438590472) (lf 16443547813) (lf 16443547813)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 89620666875920) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1135039055815114768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 16844980251) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 7305649325995941199894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479093899) (lf 98966985670696) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 137999715794980) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 1071975469576732708) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 109956800512067) (lf 118208171532435) (lf 118208171532435)) (node (lf 499765) (lf 8264961094718503436332) (lf 499765) (lf 499765)) (node (lf 193520556818512) (lf 127557845606504) (lf 193520556818512) (lf 193520556818512)) (node (lf 3383707) (lf 1062968272469459012) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 100059182333968) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 8855355988668131672116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 6051171644292049518604) (lf 15638257831) (lf 15638257831)) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 13086916624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015240155279) (lf 9371756723147742019612) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783528078) (lf 137997836746760) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 1062931982679932950) (lf 1974385) (lf 1974385))) (node (node (lf 9961376916589078724614) (lf 783720897659125804) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 100617327796375) (lf 819754091852234792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 2007225) (lf 1044953871946678310) (lf 2007225) (lf 2007225))) (node (node (lf 153935386165268) (lf 1008918479804039244) (lf 153935386165268) (lf 153935386165268)) (node (lf 1135011022027194524) (lf 9298167914032467279916) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1925349) (lf 792710509358055432) (lf 1925349) (lf 1925349)) (node (lf 3522835) (lf 1108015265201700972) (lf 3522835) (lf 3522835))) (node (node (lf 127005875364007) (lf 1008900880973791248) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 8855337975369133785142) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 118759068106764) (lf 15638257865) (lf 15638257865)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 878296495806578716) (lf 11208351879) (lf 11208351879)) (node (lf 16107577518) (lf 783713199668396062) (lf 16107577518) (lf 16107577518)) (node (lf 5839167571) (lf 118757658820620) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 96768029753380) (lf 16175145137) (lf 16175145137))) (node (node (lf 1225023080250851336) (lf 107214061338670) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 466999) (lf 1008916274136809512) (lf 466999) (lf 466999)) (node (lf 6241820701) (lf 138003206307896) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 129754184122448) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12684861581) (lf 1080981571400237142) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 57728185999369) (lf 1008905279020367888) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 8560027918612425900046) (lf 68726792478797) (lf 68726792478797)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 1144026463994478608) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 1008923970718318676) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 972868788909555732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 918821190502998046) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 7527091324072197799966) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1130504671606538262) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1144013269854748707) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564851) (lf 8855220876281263800364) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130531063107223622) (lf 15101321375) (lf 15101321375)) (node (lf 139654890127584) (lf 1044936275599687736) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1835164) (lf 1144000075715018768) (lf 1835164) (lf 1835164)) (node (lf 97926681115943860034904130) (lf 9372080992216517935150) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 94562496643088) (lf 4630683653) (lf 4630683653)) (node (lf 34637770711055) (lf 810733698323644444) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 1130484879457419272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 8707601875600417259542) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 109964249595944) (lf 112711552835717) (lf 112711552835717)) (node (lf 65425170161703) (lf 900814488306286632) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687688) (lf 1130534359360454692) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 9076861023945032040484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 1008916280780783688) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 138005219836022) (lf 15101305049) (lf 15101305049)) (node (lf 3326217) (lf 1062958370958999622) (lf 3326217) (lf 3326217))) (node (node (lf 810742502000967812) (lf 117653515862032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512007) (lf 1135006070466052148) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 123151745310736) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 8265042150715703230492) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 1044920334828765192) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 9076861016248450646038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480971) (lf 963877534184423468) (lf 10671480971) (lf 10671480971)) (node (lf 135802505322663) (lf 1008905279020367912) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 138001998282822) (lf 2056403) (lf 2056403)) (node (lf 1777849) (lf 118759605272632) (lf 1777849) (lf 1777849))) (node (node (lf 253979) (lf 117653516222531) (lf 253979) (lf 253979)) (node (lf 516127) (lf 810743596075876398) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9076897092324469669996) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 810743593928343568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 8855355989767643299894) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 118756651696140) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 86867056066590) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 1130537656284774412) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 1098975077108449316) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 1080971124630487086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639157) (lf 112155823800360) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 891820483057057819) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 127557845778536) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 4161241144) (lf 9298059828740921819182) (lf 4161241144) (lf 4161241144)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605)) (lf 3375405)) (node (node (lf 11745468587) (lf 900819985864507408) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 8265105225299742343240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 828759097989333006) (lf 62129722466349) (lf 62129722466349)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 1135007169977434128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 9298239987019668127816) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 118756785913870) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4899282953) (lf 107212853379100) (lf 4899282953) (lf 4899282953)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 1130531059349127182) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 972878685588095012) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1144021519413788718) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 138546787287080) (lf 499739) (lf 499739)) (node (lf 1135030266232406172) (lf 118760410406980) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 14093884496544365527102) (lf 1062977067220303976) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095703) (lf 1144037459110920259) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 963865983540953134) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 118759068073992) (lf 16443580645) (lf 16443580645)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1008923970718318608) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 9298167937122211463254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 118757188567060) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143965709) (lf 1080950779504255006) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130531059885998102) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1044925280483409956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080563219) (lf 1008913531129298998) (lf 2080563219) (lf 2080563219)) (node (lf 1466523) (lf 810742496564248620) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 14496784464) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 891820483728162884) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 918821190502694928) (lf 1351843) (lf 1351843)) (node (lf 125907571875973) (lf 9371765743541136310324) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 118756383260680) (lf 7449927719) (lf 7449927719)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 100066497314832) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 9297933718055750565916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13624729743) (lf 1130494775062216712) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 828759098526203926) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828892453707914) (lf 123158389325864) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 1144008871808172072) (lf 101717107957927) (lf 101717107957927)) (node (lf 614427) (lf 1130511269750145062) (lf 614427) (lf 614427)) (node (lf 2023657) (lf 1107982276497424422) (lf 2023657) (lf 2023657))) (node (node (lf 963870385950048390) (lf 1144024264971190339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 9298077842039919706156) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 1130534364192292972) (lf 942181) (lf 942181)) (node (lf 3211535) (lf 127557845188688) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 783720896249823248) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777927) (lf 8855446060660679245876) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 738667310071709708) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 138546787147792) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 9298077833243826683932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 1130538755527983112) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 747687703466000420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745353871) (lf 1135014320024813612) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 918834384642424872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 138004548419692) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 107763951337540) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 138546787287107) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 9371756733043346669614) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 57727112241189) (lf 963865983540641808) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 9298167919530025418806) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 6125057700878335901710) (lf 15906726059) (lf 15906726059)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 1008916274136809488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 8265105227498765598796) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 972859992816402452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 109960357789828) (lf 1144003926019784732) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 7527055295275178770462) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 1130511268542185492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 882795692287361060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704425491) (lf 963869287243235380) (lf 5704425491) (lf 5704425491)) (node (lf 516123) (lf 1144037459110920232) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 2089213) (lf 7305793459875714990136) (lf 2089213) (lf 2089213))) (node (node (lf 8191210140077751713934) (lf 1144046257687216240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 7305739390291907379208) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1080987063388209168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 9076861015148939018260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000833945388945089052676) (lf 1144001175226966046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 9371864810638310735902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 138000521789476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 1107975676206120996) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447049751) (lf 1135007169977540662) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 138004682096720) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3449251) (lf 1044942872669454404) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 94560953106448) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 918833285667848244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1062968268442927112) (lf 16040927463) (lf 16040927463)) (lf 3375433))) (node (node (node (lf 11074183301) (lf 112155286855696) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 7527082315773431414812) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783528134) (lf 1130511267736879112) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 828744800177422358) (lf 16040911023) (lf 16040911023))) (node (node (lf 25839664226311) (lf 138551552344104) (lf 25839664226311) (lf 25839664226311)) (node (lf 135802505339063) (lf 963865983540641832) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 1044926383417786406) (lf 1810635) (lf 1810635)) (node (lf 16577667257) (lf 8707755006783841157158) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825393673) (lf 963882476215304259) (lf 3825393673) (lf 3825393673)) (node (lf 12684992669) (lf 8855401020266358947884) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 1108015258960576620) (lf 942147) (lf 942147)) (node (lf 3440913) (lf 1108015258624950352) (lf 3440913) (lf 3440913))) (node (node (lf 88859811120682653817520134) (lf 918828887084204048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960214593576) (lf 8781388846397831544844) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 11208302727) (lf 11208302727)) (node (lf 11879694508) (lf 9372026939125384740892) (lf 11879694508) (lf 11879694508)) (node (lf 12396716473473078755400) (lf 1130504670935449612) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177961) (lf 828759099465728036) (lf 16175177961) (lf 16175177961))) (node (node (lf 44531361898505) (lf 900827139535339566) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 1144014369366392872) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1130511270958104632) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 1044943977013116998) (lf 2056427) (lf 2056427))) (node (node (lf 10537312397) (lf 139651063988308) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 972867688592605192) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 31338833158153) (lf 819754091852234768) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 9372080996614564446262) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 963882476215304208) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 9371954907919625748556) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 972867689397911572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 878297595452440606) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 6715425577628246376478) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 8781532974780047196196) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 1080971125033140276) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 118760543928347) (lf 15101321431) (lf 15101321431)) (node (lf 2072817) (lf 972886383511781432) (lf 2072817) (lf 2072817))) (node (node (lf 15033680028) (lf 85764591550480) (lf 15033680028) (lf 15033680028)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 85766403489808) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1144046255204073488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 138004682096667) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 738672807629848598) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835723) (lf 107214463729704) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 783720896249823272) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 138003206144036) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421687) (lf 8707908128071660404772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145171) (lf 109964249694280) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 8855256905078282829868) (lf 499757) (lf 499757)) (node (lf 193520556802128) (lf 138004280311912) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178761) (lf 9076861041537218084932) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 109955994943504) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 9298077846437966217268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 792711609138135052) (lf 16577847527) (lf 16577847527)) (lf 3391821))) (node (node (node (lf 1105927) (lf 117653516083216) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 7379517370382741323804) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783495310) (lf 118756382826504) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 1044953870872936470) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961448974183116652550) (lf 918841537910636588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 900818886352863272) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 16443449529) (lf 9076861025044543668262) (lf 16443449529) (lf 16443449529))) (node (node (lf 153935386165256) (lf 1080976073842098252) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564735) (lf 9298239971626505338924) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 792711608869699592) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 1108019663248212084) (lf 3326231) (lf 3326231))) (node (node (lf 127005338427527) (lf 1080958476085461008) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 9298059833138968330294) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145189) (lf 828739302619283468) (lf 16175145189) (lf 16175145189)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 16107577516) (lf 810734797835272222) (lf 16107577516) (lf 16107577516)) (node (lf 16309215443) (lf 138003205947404) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587504) (lf 118759068303396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1225023080250834952) (lf 963865983540813870) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 466997) (lf 1080973869248479272) (lf 466997) (lf 466997)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 130853695766608) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832345229) (lf 1135024762163740739) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 7527172397661583638574) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 7305658325498614562824) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 1400875) (lf 1080962874132037648) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 9371864833728054919240) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 8707601871202370748430) (lf 68726792478765) (lf 68726792478765)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 123151745450000) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1080987063388209236) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 96766956011540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 918841536971112478) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 7896026205547059920926) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 882787994900324374) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 8707755005684329529380) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 98966516703378) (lf 1144013272338382900) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564843) (lf 9297942734051098345516) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1130533262130511942) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1044953873154637880) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 86864103194640) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 8707745983091911983112) (lf 7986815079) (lf 7986815079)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 107213926793232) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 918820090991149084) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1130485978969063432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 792724803948953622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 112155286634531) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 918828887084204072) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1130537657895387172) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 828759099599945766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145159) (lf 1080973869248479299) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 8265042159511796252716) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 1130533264412213352) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 1044953874094161990) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682631049378) (lf 123151745089552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 1144013269855010868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 792723703766220812) (lf 16577781927) (lf 16577781927)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 123158389325840) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 9298059818845317169180) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 1130531058946473992) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662171728) (lf 792724804888477732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 1080962874132037672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 16845766736) (lf 1728667) (lf 1728667)) (node (lf 15638143161) (lf 1044936280431722552) (lf 15638143161) (lf 15638143161))) (node (node (lf 221203) (lf 123151745450051) (lf 221203) (lf 221203)) (node (lf 1040447) (lf 7896017207143898185774) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 6124994647185017716744) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 1035927981061849222) (lf 819750793317302288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 9298077847537477845046) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1062926485121794060) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 900805692213452828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 1080950779504033822) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 1130538755796418572) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1107982276363206692) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 12416630964) (lf 963882476215304232) (lf 12416630964) (lf 12416630964)) (node (lf 15101304989) (lf 1130512371275055172) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 129756869034092) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 1080987063388209219) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 507964) (lf 7896125293534955274286) (lf 507964) (lf 507964)) (node (lf 7852564549) (lf 828759097586679816) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 11611234443) (lf 918834384642424848) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 8855401035659521736776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 96766553358350) (lf 68726792233005) (lf 68726792233005)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p27543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeba858c043011542be06b87490f5142b626d84d5095142463cf881b00d24242855c041011542a6020808ca14f0adc0e7509588a2136c2545015886e0ec22a4c5490a8e150c245905905761eac84a86a6852f0a7c14b83308e67068480a42cf8bbe1812165c5df0e65088e16582cf044542960b78192a09f16cc1c783eb209d428e24e9032a14309447e6509f80be4042837c387057e4164843906f0f5510d621a842f09c9427628f84e48c77169431d509b9d560b762d2900e85af0b5c16e8330a127054470a818520653a9e8498ea6a1330f9c2ee50978f3220523f6c81b0fda154210ac6250c521bec10a50958fb6204a3d1c1a903bd1ca639487a2901f206440750938db23a92848c7a72021084e024816f0136084c06050818b124202847c1a100ba40562d59014a11b0b4c0ef508b89120ad40a35081871a4202844c20506614006800879ea10301448405087834216b40e750858b6a3f3a841c8210fbe14ba840c3f1075d41fe0178ffca0fb06146f8507b8f5641bc0e6507982de0124064505fa0be1dea83bc49f20e1088e1118213066141d60b7819ca0e703340065071829e38da837c7db0ef140ae815879ca0db15943295069844a41a2835c4990b963aa42ba82251d1e41a621b80c4893315c42e54495893212542725067a0c2172a832c5cb20c7403c830cfed0fe13fd60b7811c89630e3c1f48ff4895f12bc26984b09edb0e347b6501b809205bc80d42b3857e0aca82fc7990fee171a82ec3cd07ca172c2ba8e8ea0b700c40168dc6a0b316a424583b685d31f6c39d42e785ce0c741745057808240927f1c19f1fc50ace0d082b2a0ab0114829c071012141460d082b903d6073c7ff85cc8e9320443a4504f893a0f2a826c013001e0502825c00f02850ace2d18065039d0abe1598317055d412628f83b909513e4603e8f90a08f0cec19a833716590526020808b003203120a2c14900360512352c59f0ae619e42e287f11032203c3525045834e012c0de462f88121142315c62f0aaa18aa821c6e509ee02a47ee85ff041e4106412878190121e023c2c79b0f0940fe2d085caa07b1e94808503b8bc6194a81cc099018140de1b682e0a06b15ac014503381fe050a818c5530aaa194a817cf4b1e8e195c7a4502d8f321fda815c8190f4a403a0d8c19f006e082c0d8502981fe0482813c09901d1409604c80c49def3bd477b86571de507862df81e0a0470e3427e83b0a04311e429184a8a03f0b04418878f902e1e3a80ec38d0b2e0ec2061c22f046e07fc061501b8132030a405c81b101540660d581ff0051405e38486529ffb017c7fe50158572073a809c01d0ad940462d6900f870e0ed2806c38700d20eda805c051023940260d485bb0ad9401e3f58736a00b041c24a847ca00714642284fe180d63f82800c81b0e713ffe3f587f08f7f3fb43df4ffd870e0ed404487a510321cda7fdc3e107aa314a7fcc48310461f2640b87c890071b944014ff7871a0fcc7fac047075d3fce2b686ed0cfe139240fc35b06f51cb640f872d1fe31f7c2984fef870a0e7a7f6c8190f493fae15c8ae49fd3067c0d84fe780da023233dc6ed0cf53f961c2857507b60e7a10ac215066119ee33d84e49fc70a342bb803b03653f860fe809f01d1032607f811c818f031c00880c89fbf0d6c7e04fdd868a17fc37a412389ee17e4401411f823e004c0914095834e01142ca82a30385024e04a800f01253f6e02883aa8e4b003439287229fb314cc3838fd78eca1f723adc8170eb53f561ba870c9fa716241d44fd18aee06c27e7c1a905a2077a7e6c1a90b6a07727e5c6a70a8e172a7e4c1850286041c223844b09ca3f1e0cd84ff03253f1614183309f8709ec1714fc186760dfa7dfc05102413ef640c87f09f7703fc0a3470d8dd61c327dcc38d034e014c014480d8b1e10cc1d847fd90321ff2394c72910193ede3b887f29f6b165c02983ac9f6705cc2724fb1830a050401080e88ee3206c3b84faf82020cc27d6c2a7024102860b380a08497093c12583309f5713f47ccc40908751da67cc87688e6b1da439a87dd0a653ea62c886289f4f1bac0f085bb0b7e1c327d2c5bf03bd3e8e0d481e09f4304140a04f9f81fe05027cec40908a93e6e07382669f3320b43ee4f8d9f1a14ca7cbc1a90b8207823a1c8110e851fee40887fa9f2b13f421d4f9390361e7a7c8c5c103bd3e3e3fd88110f411f2e41687ca8eff20843bf4f8d9ed61f7a3e7c7e70f9d1cbe39787cc8f171e2c40b87608e671544399879c9f1700240008575073e172c7c4c79f10361fca7c3c5e30c4d2006400865e90571e2c40b8822900f07f413143818702209a400c82b105a2002398c731100d3de61a18f789f0b06ac0d683309f0707f41194f81881a13927bfc6e906a2188c37e4f6f8dca3dba3afc8210ebd3df61c8839309c93dee23a84909ef313ec2fd86f49eef09ec7bac1fd06920cc27b9c15b09f605aa7b8c27504652da61ad835916d13dbe27d86f29edb164c1d747eb90321dd2390c7210fd615423c4c8090f111e1e41687869007197c37a88031ed7208440f4f6986ba0dfa7b3c82d0ed13d96419876d8fce1db23b2c82d10551cce40c87ea87070ce41bf43818e661d92180c38306020e027b1c15b09de0ce40b54537881610e229ac537097e14d27b0c2f506b20e027afc40f089d) (q (ReplayFast.packedGroup 6 0x8c418c82369eef133c22a4ea98c8e19da71bc10f1d4a3ddc0878ea51c6e019c7548e989f97195c2e2479789920c4c3cb87d69f93011c1f480909f7b05bc08d802101813dde0bc8ea987da024a747c5e30c493a16037808a82f305e47524e75808e0fe21dbc5a1076e3ef481f41798dba05e2733c36d1eed05e60bc83cd1c2b024c08741799d4e05e474281eb1d523a642d0906482f33a9c74c810f1cce01bc0bc83cd07a2432474747978fce1e5a0bcce6702f2043c7e58e14875f03fc7e441799cce0ebc0bc479f808e022a0bcce851d4a053471b8e99021e39d43cf80931d1e12e40bc47a580de1f1a3bdc7990ef5151e0f585468eeb0dcc0cd43b783420e1c3ba87a5039e422c1db4fcb80de42c27e4c2df028d3e960218fe69d5b103421f4eab858e0cc2754c10f1d4e15bc2ba8ff69b8f102421f4cb580d60232659cfff0b911e7e02383f31fcd1bee2f18f5e8a7b051c009808a8a0f14847ea43a183d61ccc1cfcfff0b9508560d482df1f4905e6087806d0116004c00b90ab1b8e00f475385750b420e1c65a8cb30286051c1b7818905aa3aac3d387ab10361f6c3cf87f5073e0e842e28415084a120432a8ea91d5a163410a85650bce1794802833109ca1bec29e81790a0d3aae0d4901505ba07742dd8eaa9f77418c2e44f91a0c217226b6c4db0965043e7528d6d1d4e043c0fa86dd1d093abe09380d48fef149c3eac409089d077e0d481df03ba0b1c12547c783524232087c10f075f1b74752410f9ada3a9c08783df1d1e0e3475283d91d320f343e38051075e154c8618e37093a43723e3d0c71ad91cee3ef872390421f1a24cc38d219d043e0878ea4876b19ec272810708f90a7e1128276821f39d46b68ea7196a32cc1da810f0912125c24d849d1d5e38dc02d814f1d0a0a7c7e58e67035201f42e08f9103ba0b1c16682510296092c0c78e1502e2064a14fc2b5057e42ec733410f876a35b481e87d5207a0ed46b68ea7196a32cc14f8e3700f61cec8358eaf0b3e126470a802f01123f246f886d71d5a15cc2e587f110321dd408785c10b72399c75581a1047e0732087c4991c2a01ec1c783cb1f9e399c0d08ea707ca417474787f30fe20e142ba881b10321e7c3918775074207340879072893301ec7538fbb056a0b4473381a10932073a3bcc34b03391cee1da829f1c6e01ec1c78ea70e7a1cec82d87990fb6399c3fb87790342168c0e782b5028e004c2e5905d0ade15d41d78e8ea0e30e141d0429fa07a3a9c14f8e670b4641ac75782b309331dec3cc87f70932172a835c6cf20790a7e6b6903d076a39d465a8cb3035201f42e08f9103ba052c163824b1c2a05c414f811ea0b71cf43cc87f7207a0ed41c78ea7035201f42e083cb1f220b4c82d503d9ada3a1481e805700b6016471b90931be140f674290c5076a01ec81e90ed1ad940f61da838f1cea35b4753873d207a1e6402b805d00b601643fb8e671c6e37c42e082510796078482dceaf0b3e417281ec3b5071e39d4753873d0e761e643ed87f70ef241c403d903d1d5e167c399905d1cce17041e5503d9d4e16f4868905d0b3a168c755903d1ccd15260d081ce8a8f06842d190a6876b35b47538e99070e168402f8547076a122483b83b6893315cc83543b59d3235b402f85491c6e41ec73390bd076a35b402f8145213e1eac3ed87f50932416c83e509fa13e35b224ccea7207e15d4747804d09310ed675385a1070e0ad41da9086a17b439c74c507b9d32151c2a48e371cea06a416880791f9e07642dd825108a515262a48eaf1d32151c6b6805f070e3a9c82c90778f561f6c3fa90d920d71b5c756503d84a60782409c1a105ba08fc83d45499d321b3c2a3cd6d00be3a9c74285471cce152471b8813093e122475782b91f95204e6b6805f21ca3a142a38e670a9238dc6b6805f1d4e168473a81511c2a204c00c800f00e637c481e905b1f7a41aa409c05f21d515266b6805f1d4e16841c390bd076b1dec3cc83b48a8f3a146b6805f1d4e16841c38e750352438c24483b70f561e943ed88190fea204c39b90771d5e40fc2a385490d4e38dc15a807903b209440a88df121d2385283bcd6d21c641dc74250e39d0a35b402f90c500f2438c3cc873d21db054470a90eba06606146f890e9a0f2416e6e3905b213703ac04443b58f5a0ed20f0c07903520b7c0f0501584a6426a24cc38d1d4e168481f84990ade405475450e79ada017c872c73d0f32438e3d68ea721c316848074fcb8b4606840e7877b0f321fdc40a8fcaa1b706a486d50df81be00a286ec07b07951f5602e90dd0352399a3e6c4c90f9a205c3ea50dd80ba016c7338e3721b70b447c85071a0e235b2841d0830f8d43662b9903ea1af1684831508d8b7e423286acf89207d40b639e902d0b91434e3288fd4a09f01ec827444b88961392868c38f00f6129c1e550cf80a20eba84bc1e900ba16ac84b4fd98a1a3f623fcc81b0ff1115e20484e488a7114c26a84568d1f15fc240868ea19b05f40a1474590321d123ffc8110ffd431e8638e84a19706140a150c9808e0232863c1511c291e4641687910625431671b90c39d0a053c6b64ff79fee3a3a860c0bf023942be85782dc8eaf1e643ab50bf8a86403a85ec2b7210d42ee0d48f90a173010c04650978e6619e435390970ef542de35a82e6a16b1ad425750b3871a) (ReplayFast.packedGroup 6 0x36f48358e6c81a7000c03183cd213e3f8c3d387a90f5a1d043a487c30ef6034c0938e931c7606546e58db901b204a40e84db9847208fc75c8e131d6e1074239865504e9065604b8039083e0354057847102fa05a42958194824f0f3400180d31fc63fb43f887a90e921e9c7c9909f00c642140938db901b208e411f82751c7a19542ba85c49b7305f47fb81931c6636e40b7803d1c15049e1e68dbb1fee049a395d0851d0237047458575044a171432a827681a73f8c7f687f10f5a1dec3d487490f4e427c0d08063070e01b4802872b01a64214093c0d501b2025c11c823f1b9a373c333827480070f3474e8e651d1a168c0308e390aea3a0c00180ed1b8a40148758e350fe2049c3f581d1047208fc13a866d1d41000e1e68e651d3a3a348348e351fee000a093c2bf0d9e3a8a001c57500c2168c0938dc521d61fcc3f88f930e8a036406a8239000609bc7f28225083a3a7a7fbc17d033614ac09590ec824f01847fb8127205541a67468e6500c2068474e806d200a43346e240d7879a011c1f98e691d623a6c84f80611fc61ea47f6808b0e921fc400c90851d6641a46e480ed012e035c11c823f04ea199c75a4e3d9d2a3a5c709c2250cce09c26dcce331c7a3f9411284150291034e7c98061034205f40a18145206603e415a81d101a61c947098dc3007a36e2709d051006a384a877c66d04e940ae1c28061034240aa876c4bb144d43ae84285c51d3e41ae32a829e9fef025c7fb90509c7315d40f585cb0fe61fc47c98e3920a201b4855906aa1d301b404550e79fea3862395c06d2156372c04b80d502fa050c81980f91c3200d43954f638ebe3d8a842c5710cba1712831c58f076138e603087eb1fda151c7f18e34801b024c1e6810f00e20fa40068de71cd6398c8558dbd20c603b404b9051007238e43d0852b0e8602bc757c169033938e67318dbd20c64212006c09307da37cc0d0809307d201c41f6810f00c23ac4748838521563724076809720a200e4866879d1c721d14757800ca19b0e1404b905100721e743a2800d01aa03e486650e587e63a32871c3ed1ced3e46807865b1f2143761f68df2a1b319fc23e50678b42403c2ba9066a1a715d42e550d189fa10e2867c415083a0314864c2251d6541ae6e28dbd1b863f8c2ba8fed0fe240fa815c097007241aa3a3c74701ad37067448dc120563a02863ce791ce240ac6df50c58ae6172a828c03920a1430e2bf9070a17f1b7473b50bd8a4e0dbc0c750a7862a0baa850c64708a5427e2d185ad1d39425e13d82aaa127011c829508d84fa042a845c28102153f467e88e6ea0d741ac828502b807241442d0902aa10f01bc7de4dbb9b7638ec71a8e330b42018c01c902b20a1421601c905108e2173e3e187a08a87173c2a185cca0fb163c6e3507b8a52063a206c40d014141de20f8fee8e8f1d1c3a48f930f5242fc7f750738b0a198c2ee506f81da36fa835c00d0f393fde7fb80d4a0cb018c7f187a90e92035404b8dbea0c736f420f8e62a0c33e2482d505da0b615d401e87f31f2641c282dc5750b9141662dc83caa0a3107c7f24fdd9fba3f8a1d6c58f0759410e01a8724a07b134c26d8450a03b16248595015856a1afa7eec7ad0ef607327e8ce7903d6397a7dec2531f6316ec0ee4fa78996206a7bcc5190c5d20b62e083ca904316cc1e5481b899e114240cc4ef0a610ed67be83b4902f168c82841238dca048a409c0491f790e862d183a0902316944094809868a410a3f7c05320391f9e0398fb08fcb06a47d347db80d6022a1d7c079075d1f6615c90968faf01a483747d3870e41620cfc19f1fa11f463728fdc82d7056c0b5418382ba060a37bc6e50ded06ce0cf81b282db056c0b6439d870a0e720c0c15d030105fe0ae817e83a306840e841cd834207320e5c1a103951c1637387048f371b947bc46f38dca1bca37ac6e50de91c1e373870681fb1e6c07e476f8f361dba3b3c79b0ecd1d4e3cd87528f271f9c3c947bb8fce1f923ccc7e70f751cae3cc872a8e7b1e6439e47278fb61c9a3d5c7db0f551ee640487b88ea320243a847b3902e1eca3aac8210ea91c7e410871e8f6f20843db4795905a1e523e1c8110f851d0640d8740801b206400645518fde1542264c7d909911e563e884c88f271f5c26447558fa61322189c79506251c7e3c9831281fb1d5407e400d8e3e0032393c72700191cae395800ca023159431342dd80c60b72802c06d215515f60349086836315f40d84fe380d240427edc1f11fc53f4e1c68fda901b0e344064fcf871a3f4a7dac0791f9d042e0b2810a8d0b1bb434242078356081a0eec1a903b9076e0d481da82f705840bd41c3834e070a0dfc1a7037d07060d381c083b306a40ec43ab871a0eaa1d8c38d076117b637785ec87970e3c1e54287835a0a1a23ec39308f906f60d381bc831f058c0c746fd8dd21bf27b7c3471edd0eb61c683ac87530e341d4421580f208527cbc52521a53dfe2de90d09d4f01e48424ea580ea428274cc07d1f2d38de1c68fb49c2b14047bf4df180c601a46f34179864a0c7c171410f821e38dc036808b1d4e38547528179021e170c02384b907f105e67528e9902f2018c6f8810f1c6e01b40c2808b0026050a7fbc7450f393a960878e1507da3a920e7c5a303420e7c0e74fd5851205a408f423780de06a412881dc8463))) (q (q (ReplayFast.packedGroup 6 0xb7678682271eb2003c0478db31bde0b72705c7ab201d37be0478db31d4a3f34704823900b2025c07590af1e8a023c6d98def1cba053c7054defa09e3d52113c00f011e36cc0f681f503e63b5c7928f0d1d7a014c027804b1e6e38bc6f183df044e3d1402f8def1cba0b440ec823904a2382404b80eb215d37be047814b1b65089e0478db303ea3c940f68ed721b608760a58e5c82373d6c1138de30236023c0438db28237023c6d9811b1eb208743d3cebd03de382a10ec08f1b6635446a6858b0386084472e821d05bb3b5c0f48e0a843b01e46f74211811e36cc0a7814b1e4a0a84717411b811e36cc041802d1aa235340f681f503e63b5c7928f0d1d7a084400d807d00f201d47a28e5d1c12052c04b82dd1c5e1e9c1508741037a046c10481690159084610e81df0aa6070c0e082950422092c19882cd03b1087610e829d0379385e2e081dc9c2708441984227811e36cc1138ebd03e607bc7ac8e0b9e4a37ee36f8f54844f023c6d98e0b1e4a089c76b81ed1bf5382e0478db303ea37ee7868f59043e37ca113cd511a9a3c34113821f038241142a98555052a077c125801903b6081c1668330844f0a741134df9807e0f440d98fb7207d08de11b87f29bef132c2564df58aa607026f9c58b0381023e0478f0c844f089c0de4df180d642a26f7c5b50b1637ae3d181dd0386399c0e045478b2e070a047c5471dae023c8438deb08a537b62cb81c09bd7024c1f68f548a8f151c7aa4de7843e0702408c3ef0125151e3bd85471c5e024c1f983ed07ee3cdc7a28f4f1eb200f47f187a71f261dc47f29051082a378c0a487ad8412087c75e81e7033d1dee1e680928a8f151c7a280711eaa0fb485c454780863a1476b854701251c7e15b81ce8a8f3d541f98f3707ee3d647a7808f1c12018c2d083cd201e1e9c7c990511bc61eb43bd8043216201b472e85471e4a1c7c0f38ebd043e0a840de471f80c6168480787ad0ef60734408823921de3d6a11bc7710365023e035808f0f3e3cda047c06b011608dc76b8093011e011475e81e71eb20fdc7aa42378e3e3c9404983cd00d63a9411b82511eb2166c2e081d90f1a3d141688de31cba019c80787a71f2641447a7471f811e1c7c75e8de580d6373e022808a8e3f07c40f18f591d4a3b5a047c06b1eaa1c7c79b804707e6023a38fcf550fb6024c1e683ed07ee3d147ac8f4f0b421c7a6e6c20904ed3726035879e8f1b01ac855471f8082378c07d865b1eb6110e786825921dd0b061e683e51e6e3d3c32d905a8517168c0f681cc83f31ce439b87710fd606cc7f481cd0a920cf414581f906c21c7c3c682c0887b10f426784429b8b186c33b4dbd8aea43548284db584be3ec23a3c029026603a207dd06120a103361b782e48007024c066800321ba37ba07cc289023d000e066800300de024c1e6810f0116011c0208ded1b6a37a47de8df901f237d41fb8df281f3169432d857501f24142066c00300de024c08780fb07ee42ac06680ed1b91033600180fb00de42ac2da81dd0472024c1fa83f7079a043c06680631d22372404b841f00721d1a10dc21b0bce18ea07dc10f01f6024c1e6800300de03346de83f31b89372e29887550fbd371603190ab218d370e21b83b09b8303fc7df4dbd81f639da2a2c65b1cf503ee06683b3000601bc7de845281af16fc0ee40cd812615141f680cd01ae000c1e6810f1ce601bc7de90ab1d42371432d80ed01f536ee102856c9b73134c26d84548fff167c73f4545800601bc087854501da42ac6e445458006024c08780d7019a151474d47a985a2051226cc4d909c611423a4c55d0c491cae293818e8e4b17ac31dc09b040d033631d80cd1d3918ee1f683ef1d61151603783cd07da39dc7de90ab1d6a372432d80fba0a2107c07d40f99f121712001c0031bd2000c72f809301f20fdc0018e7681f3000c04983cd0a8a043c7f187ad0ef639e403180f91c62151c85f8e6e8b9f14ac0cd40f99fc61e9c0d08063070e01b4802906f20ca36fc0be80972066050c70880f920851516049800321c639ca0e8c36f03350656038808a824f10747f240fb8b9e11ca06bc0d707da439206bce9b07d23a42001c09300060fdc06b8df281b33f8c3df847081af024c00183f71cd2024c00183f7079a043c03080d71fc61e9c3d48f930e821d243e180d901f6372402090ab0032006c8678ff51c2e049c01e86711fde15ec75941279c2e00f47f782770af6432207dc0ed0329036604983f507ee3a4206bc09300060fbc066c3f71d35003620484388007024c1e6810f001a000c6f38df51be637bc84f83f31be237b42ba909120a236d480280cd1bca1fc43f58fed0a8e1f4c6f586cf1bf5034e1b88330819b42142e2906b1bed000e0068093079a043c06b83f900060e1c03180d90342427c7f180d30f4e1eb40768f930ef6049c7498dcb008240148558e3b0032006c2a28eb7044a0524060841502de386401e80fb1fde1c942bf80cd1d76074415b86d71d11151620e857b1fde00f4873412780c603647f18fed0fe21ea43ff87a71f26427c84281270a8a15d42e2865508ca09dc7f28225007a386c2a090748a8b3a54112827704de195433382390b8a3a5c2a2863a824f018c06c8fe31fda1fc4076909f1b8638e436e872a81b339ac73185a10aea403c3d38fed1f261fc482890850b8a) (ReplayFast.packedGroup 6 0x382627b87d09bf704342424de38f92121a6e6c1d3206d182e30b860b0ad912461af870486830d0434586f28887110c2484db58c6a1c1a6d9c27b055935de2c790b28f271e4c41343138626109a3c8c3410f221bca6b0c5bb03b5357e3b287069a9f07947624d4d878615b26a5c635100120ae3dd852c9003200438347cf86d61c143cbcf6503051e4641582928f130ac43a0c325045d1ce635187048e6f10a43dc876288871f3c41943138f32209a138c595037d08f63af87588477163c11682010c4906f602781bc843b162c0df405b80b6087403480671abd087602d8d7700ca358202dc05b00ba017c72042118b1242620fcc4750f2d046e0808286811f168c02e828b02361522015c08f088600aa08dc27906c2091c3c4831281f3096413840d98902430a057c0751b69023e0478db302363b5c0fc80af03ca37340278ebc815f08440478db31c12016406c8f370066087404482e90fea03e405790d31eb102be6fd80ae81f302bc08d8ed70b4637ec7ac40af9e4a03e4108808f1b66382402c80d91e6e00cc10e80890e721d040fc816902de378c04b80af083e3d3a07cc211011e36cc704805901b23cdc019821d01121ce43b881f90476013c75e858301f206ca11dc08f1b6607e40a780c91cb9087611e8e088423036479b808f1c3236ca06cc1f902363b5c0478db31c1201646a58d4f00a208746e68f5521023d6406c8ebd006208ec108823d811e35346d9423b8aee00c42d180590e721cdc3b887eb033e06cc145854904f20cf411d823d0efb1e443be820e81b3046c76b81f900a23d5410e8de3011e36cc70485970fde382c85984151e8a0f347a780ef01b214ac83a4dcd83f2046c76b808f1b6607940f481ed1d7a3c947408f58843b37347ac81f900a208747b68f5d0ae6046c76b808f1b6607b470480eb012e00b402c90b30756165c20a8ebd1c361ce4108c2110111386e0478db3005a1d043b880af1faa06ca10ec11b1dae023c6d98dcd1eb2168c70481ed079a38f439b87eb00b2152417487f51c3608747924e1b82363b5c2d1808f1b6607b40fc8051056e39742e580ff0aee15cc75e8fad1eb9087608d8ed7011e36cc7048dcd1eb2168c0f68e3d05d21fd410e85ca9b9b07e48408f5483f3023c6d98e2f03f2386a3d6c04b038107e67178f55011e36cc7048d4d011e36cc0a581f8843b15bc2bb85731d7a3d740298dcc83f338246fd8f591e1a023c6d9802f00b2046c76b81ed043a022439b87eb03420bb42d1854920fe3d147a7802b056a1ce43b88f931a96353c72e807b093a051c82c801307ca3cdc866857520e2378c0fc84810f5a3af47ae8595038119f633e82869bd7165c0298dea9d17013c2ca82a7038538ee02683aa9c170f94859411b82363c322e6c5930761125e1038330858317ac103411b8056094c877402b9eb6046c71d8f59092e0b0475e802b0aee1674746402b8b9a397424b802b1bc63d6c71d8f590b3a046c0478db30fea0ba47054e3d805a016484d4e1b82a23c92160cf5b1c763d647458f551c360ba43fa84970056378c7ad8e3b1eb2167408d808f1b66416c2e48f370ade3d3c0298e3d05823d1270dc5cd1cba125c0158de31eb638ec7ac859d0236023c6d98e0b9c16015c02e805f1dae3d147a7865b01f63cdc7aa849d07ca20b2705c497011e36cc0158de3005a046c70545cd892e023c6d9802b1bc600b408d805b0b9a382e04480f11e9d173624b8f5b1c763d642ce811b05d21fd47a7865b0b990b0616090b29aa3165c6a84dcd8546070a6a8c05321651dce016859d01e2196c8168088892f38ec7ac821d811e08446d94213892e124c272402b9c763d640478db3005608461f08f4e805738ec7ac82111d7a15dc7ad859d0236084c01582e90fea172a109c08f1b66015c02d805d00b2397476b8e09030a409c1288f0c80571dcc08d808f1b66022471d8f5904223af42bb877300563d147ad859d0236023c6d98f4f0cb603bc2e48e090fe61fc403b87710fd6067c0d982090512204c717814b02a2084c72e8f25204e436c74b42118ee6046c0478db30422382402c821d011235360778f4e843b37347864213811e36cc0a58e1a8423012c0158f45071e069c03b809900520844717808f1b6635446a68f0d043e409481c85030896041c10e42119e1a35446a6821f02de084c40982a5053208441988e5d030e064a6e6c04b05d21fd474a47a7847e0a2a3b9c08f1b6600c40198ebd1e6e165c786821f0f4d00ae0478db300be3d6c71d8f590b3a046c749802b009a012c79b8ebd0aea3eec7ad8e3b1eb2023c6d9805f0b3a382c71d8f591e1a195408d87731b9a067a74bc23905163b5a74acf5b1c763d642ce811b043e07042b785ca9d273d3c0478db300be3d6c71d8f5902363a442b785771d7a379c7864e918b3a3e42746c5c91d17196c7a74e8380a23db2225c44708953a062c58e7f8542070a732c28f1cc939b62c18fee9ccb16040d94e638b0641da2d2c5a51c7b00b40788ffc9c771b647aa4e39881617b271ac27b05c938ce0c290a49c37061472e4def856e2b923d3c08f1b6600ac01881c11d79077e03e81de85bb169c02e80ef047e0224113d0070399046e7ad808f1b66046c1138f591bde0b746f1804b0f4d37be00780130022023c6d98def1e6e38661ee8f4e9bdf023c6d98fb90f4d)) (q (ReplayFast.packedGroup 6 0x38c89850df86ce060a072c0e521bd3dd60b2827d1ee91e0627d83470f0205aa866c0e122693ad608c8eb48f030e047b747638f021d8a10bc349042e433289dc2350ce608b2891c3490c2e06dc11a4f8f9f1e1812587c117023200a21d7c3af0e262c3a385c48120b90ebe1d78b0f0e16448a89cc47d09c944c606e802883c307843f280750865448e89186af067644e25d0c4b9218d1c2e5878ba121da0ebc3858709067644c489cd11706fd430602490c0a26309ec17282e3225716ec873c07903b90bce31090e6838f071c1798ebe875f44c45878ba121da3e5c1d7819a8a0f0c9418c832b1b750ebe360850722560dd4073909b04ee0eba89bc32506320aaa89ac0db00513d761c88f5c875f099c132832506320ebc156511da23a0c9418c912ea26709fc34251318ca22c3a347c68f01b144be15582ad009e0702896c2f5166944ae328819b22530dd487e81fd01ce426c10a826a8a0f1ab42835127881e17b2892c27d005141de1a48f751f0a09fc2b64e9f868a13ec83b8e9ea24743f40cd51218a0605ea35dcc5d05611ade35d86b6a23f136c227511d84c6446c1334dbb9f0a36ec198511786b6445a88dc0750f4544661d88402a22f0d645b7511584fe0cc2889c0d10305444613f82b0a21f435c1584fe987223fa2886cf7d2031442e2008e1387f2011c874429586920a547095109809a0ec2883c021028d441633f856ca20705ec0ce5101813e081a87fc295066143f629483770e192e865d08b0e8d6f1adc2b64ba197422f2287dc35906fd433e2ff90ce97432e847ef8b609c73080471c4ba186760dfc1ac8ba121f31abc7cb50f78c62197a87ac50321e702fc6e350f1869e02fc119480986762024186837ea1df0dbc19850ed85da0c026f3c04b1bcd38be2fc8e2ea1d7028c08c817a9d3f13ec74f4b0f86020bec58750e787461662872c79b09f60e0474f50e385f60c0286ec56d21a6075417150d7864a08d2344c6890fd94356118823503fa09d2869c6ab0d6615b2867c0a9041d43360b782a8a19718f4320856c819b09ec06650c98a3e1152863c3b9095d18fe31f86430ad9352e1b48d4aa1870f3c86b4fd98dce3f62748c3d51d2140ae2d1902a9bf30cec1bd41df8b82077a2c1c5831bf136f61ea8dbc81f70f6c07d506787a2419a75bc5931d6d36d61b48db4a0fb102483e4fcb8a163dea7acc59d1f9516062b98fb885231604148417f8a2605fa731c07321951e9e02e87a682bf00dc73140fd82be03f21a1c3431eb11ce61b28738a17f14647ce416d868e05b2736c4fd1b8d32e601f8e6c8fa716dc65c41bf8b2a06fa1a0c4f3068108462d9821081b300f406c46f7868a1bda033c0670fa5426e293909aa0d3164c8345043871e410a6f6c0531bd920b603e882ca17b1ba40b083530dfa187430684e508ee15b2857c4eb08c214ca7acc4f91eb142862798111068e05aa39cc5110e71427e19b83789d6f0ea42818eb6a0df13e4837509b86e6039c0c750998a1a14c283ed07d087531de268817a9033142c40c4c7598ee31d42725081827a42f283fc513025606027ebc5311fae1c123a0c3490e820aaa0b6c4fb02d941ee0b690778ece20a437a507580a235da837c0a702d941b6349856ca0d7045c80c443386ee41ea162c42d08661392161c2c506160b0a145c05d051541a602883b09f9715c47e54291852206ca748c0691d21333e7c98cce996714ac38e41cd9966073268cc39f0399341e68c8d07079e349a832c06b08a13f760348fdc864301dc1905013803e404a827c44d04c13f762d68fdc9f1b189405e86269b87163c0268dc2999f15d47f74cb98bc61c24332865299573e3437a4c5d8096413a622c04f1c8131060298e408e5331146208c5c8d1f1ca43474c45988a333c0f28cb8988b07b40f98caa988331140f38c40a0c319c42da8ff6a09f164411581c09c830884720504382ca059c0d4807d005140d60f28088a05b14540c1502b8ae207b42e4500789f60d1c37a4e1780fa385a3b9c3e10aee07cc3b945a587ae16927fbc5850bb93fd635684a89fd30e3c227432186560c840b3816301d211341314fd58c62113a0cbc16102c6065a3e7c5150f9d3f362f190089f770e341c783fe9f73167c2e54fb182c2058c0c94ce19f6233822b4c16502ce15a481a4fb781e220ea7d8c16102c615040cb4fad85722b527c8c50f1d653db624d82e49ebb0e3c22c4f5b86ba0df20bfc12b02fd37ae2e0807d1bd506fe15181be9eb302ac0b646158c1218542b64f5587260e3c2554f4f8a461ad409e84ac9e8b0ee407390a09e6f0d641be45e98dde17a42724f2f835606a41304f25826a04ec0144f0d8406099a76bc38d072210e2303c6130c0e15b275ec4091d6e10e275dc53501e63ae63a987e89d6f164c74190b31d6b02ec0bd44d589b613542564eb383061da63b485309d4b1d947b3836b1d02060c3188ea381961162750c51f1ada116274fc343014a05b274ecf2f1b520f4c79d47938dca1e4a243c475090d09a6328826584d20c7c1324e9b8d5a3e5a3e8c4eb1f1a1f4274bc69d05c51e4e3c986f483b716fc0ed4e9588f2042a749c3c50c5d3a3603a81d89bc7378c4114e8186d614543834e5d88220282720c591038138f62af906c9c5f13dc37a4e1b8206436270cc6e70dca302a705c3b308b11bde2ff84f70ded) (ReplayFast.packedGroup 6 0x1bde28f916083af43b41b081d1033a05841a581d704f60db484486f7130226140cd90dd1e191bde0ce81d706c20db413d834b02c207440cd8f0d0d0e26243758529066207dc5aa88df0dee25525aac19b04f63c345aa8dcc9e1b2d5413d83af06da0d2c0b08559855a046408b816f1e1a15648974f0d80524334101918a93132d5419d898904f637361a5836d02c2422486e4b5586da06a4797818523290ebe09c8dcc83af075c5f3835903a2190c5aa41d783ae0a2438e86ff075d075e0eb832522e20d82740c11903760aba0ebc1d103ae2d545f3892786b2190e17a909e83af1c4c8ec819d06c2066c0eb864706c2074432185590ac24472321c34b0556069c156811702320d848668f0d04ca466401441d7833a0d841a591d902c21a6434981d70c861b4c740892705ea3b72740d0890ada36ec49282f519b1075e34986990336074436086d3225a0d140eb8989a2d626220ebc36123b23a040ce834b02c242242b691d31d0204640eb51d3833a0d841a591d903a20aa48eb8013001e012c0bd84cd0996474c132818f217612a40a3512da25a2cd41ac8df883af045c8668f0d04ca075c01451d98eea0d82770c2031cb93a060d581a904c5082e7708e6f041637423cbce8106d614543cb51d7855247040e051d58b22189a8e9c0e706c1437613d86990d264372844c6ef21114746325864f0ad9473e09c813300514456155804f0191374e37691149aaf012402582ae858316ec3d1409f813e0b02076c0ed1aae03ac0778dd2a3770d7c1bc4eb58a060d2c75a4b1ba16242ac0bd4361a1da2c6c3878360a2f711e42724361963606741a585050d2e1bf40e891cf237645ec1b09154a2f7067458d834b0a0a1a5c37e81d122f6473e13d8798a2f73d8459a41af84f606ba58dc1d122f62c6c5aa91cd86b645528e5c76b238b1d6c0aa517b972a2c6e58d86ff22f530be0d381ad05552c6e58d91c5185e07441b4915516a9472613786769a9b1154229840f1a9945b61b7916ca38f1444351873908ea04b4221495582c23df428189548f5b47043d682a8a38b3f7c58d4b97a07a12ca58dc1d1172a2c6c5cb834522d5470e1b2837ea3830aa42ca82ac835f0dbc0d750759b8e41d47cc51bf80f6051a8dec5ef1b8d43be13d90eea377074458d8b97041b0cdc8b541af85560cc40d781f704191e661558591225d1e0e081811c898f083c3be8783098e1e6421547638ec6083a8dcc073028140e60269038a36f148c0c751b18d5e0b92867c5290c8a102487e8f7f089d32e620e8cb8a0831a6434990ca8def0d1437b9041219d35f62938f9c86c30d841b48be89aeb07c47624d679aea359c0f88d7c9d4714a47be40f38f6e1d4421580f3080a3a8a11ec23d02b10a9e27a82a6a33742ec22c41d1a1da07426a7d19b1cf2353c6c4519ba36207b40f98e5ea21b01c41fc4189831204e4099910ca2d313d419c82a7822205aa0e8d16903a21ba40cb8e6723650a6e0eb826a83a345a40e8871704e9085e035806f04c107460e891690dd2065c0ce850523361be41a482a7042e0c9414d822e854f0d2411882a702f5466e28286e906921bf48db83252372466c15751b986920a6411551b786920cc410c82aa83a307448d951b581d635fa8d9cae9060108ae115817aa36335a40f38d72a35f0ec43f7804d045946b62dd8652a35702cc05051a9868e41ba8d3c6311d013dce1a38f72a34b0eec22951a3a2c61c728d0c4770d521a4c899519f8c16449e893856ca2970dac28a914b1d014676073826aa33705bc116519980f2426a6d0c3d11b413d961b58f64a32f1134257519584f60b828c9c4b3099a05ea83dc34709f641ea6ffc7650e7136de898872a9aaf355c6db80f11bfd35566248cd903ea3392076cd571aaa03b46c25191881211628c7ccd9198607a4624518d8772447e28f844e98ef147c88f429586920a5410f82a118ed462e19884e10141462608e82a8a30f01ac045801101d104be289836b0e7204bc8a5516f86ce45ba8c2c2990661460e1a481b502320aa2816c27b0d5e0b8a3c7c06d028d0b0e3c782c29ecb07f41308807019618c47b2902c8eb31c8c3ac453d80da14f28c0c013028d45fe6ea8d8701d638028bec3cd0b9545be31a91131ecb3d947405169a2de45ec8b486ff0e3945ee14483aea2f34134874517784da45d60fe8f9aa2e70bec4635169a2d209b40fe917183363e6e1b98f9aa2d345a48b7d0e3161945b635a813d05c945a619d916922d70d7c1bf51699fbe1c4c5cb515b8a3e0dc435e915aa2cf0d6c1bf516589ee108437a51638a46176c25c83b908020fe4023808b00da038c8b0d03d0955076e0ed8e9903b201e4257513d84f6450473386ed22792ba617d82f515d1457e19282b08de70cec379515d8d7a1c328adc6450e19085e0b0821706613e6e3238f9aa27b09ec733836d0dde4372836d13d20da0aba86bc34921ae0aa28acc5db0801455e182837ea2ab0cdc1bf4c0f88ca303a102c205224d447e88f84aaa2a70ee41fd41e186ee14a46b081e121f9454618f8234a29f0ce4837514d8772114a8a5cf650301451e2938647228d452626684db0881451e0738f9ca28b06b489251298ca244a28a1c6ef04020cc28a0c349036e1a6415551138a2a444a890c0bf224144fe13f8693055944f60db8699055d44d602580c4a263)))) (q (q (q (ReplayFast.packedGroup 6 0x3bb47748d871d8607b4833471f8a56066c073826f033a062c6ec818501c60374293834b06ce3fa490b91191d1a449c76291391b0a3bcc76d8ee71c923b042ba83df0e3d449e2e885d70da219bc89781ad064a449a90bc26f0e2e1b6c36e86771d122c3c8834e8d9d1a035c71a51fb89d613a450a5139a44e485c4db511b829e392a88cce3707523f4c2c982aea21f053c72950d78cde407421c50c1866e2a2a531c19b01c6298a6e2c35f1f8135ae018823694c735ac0ce43eb89de13ac2748a6286cf1c4c1f584cb0e2e45642ed86dd0da60ff486b83491b8a19cc136910904fa102421f844f043e149c157920b218109f61c680cb0fde48541d882ab0ab6154c13d827d223644c46b383671d660d7c1bf833b15014426029910e9b8b0d2433b8dc50b1e46bc3f79136a1af0fac2ed83fd22b21b4c36e852b1bda0abc02890d723f609ba86bc52b0cee163c86b83b086cf2b4c1b38a82a1ff13ac274894ca1af10242278fd78a4e066a265c4cb24350fae1f592229f6f14347eb43eb87d601dc1c7852b0cea19cc0cd818b01ce037413790f51f3645147db8acd22821b4c88c4fb7a28a0d2c0b086d50dba0a5420182b10762156c5874f9b823202e40da805521ae1b548874e1f8a0210e2406c27d1019186636a82b08c27184c30c83b087d70fac911480d865209fc89c43eb80ee0e3c29583eb101a1b743698d6b959a03740cd4acd8696451415682ab034e2c3a406c3eb069605841dc80770a56176c33b8403101a163c1d88dc5086e35ac0bd81171cc60e3c0cd818b01ce36dc70b8f851a9e31b46248fb719bd1dce281843887d70d2c29581191d6a1dcc1f586dd0da60abc15681b5064a09ec0cd8f9b21763b145668ecd08c6387c6c281511db53b364d891cd135d2b3655f91cd15991dce2ed852b0336039c70b8eb50cee100c6b887ef0ee53a262ad85670c5903a627684eb14350046008800f01d139ae4e18fdf13611dce77e8dd51b0e39dc7618ef11e0201743b945a79e3e364c76581ed0b4d398679c8f4707b2369a3c4c3490f11373e2c783a89ae3163c88447698a1e1da40c0429d853a43fa069c6eb04f6034a6b5cded1b9e100a6b3cd711cc235ac0f381f31acd39866b881f503d6359a6b5cd6b03da39826b8cd711cd6078c0f78d669cd73b340f28d949ae33a2473581e91ae1489e234845b13713ac6758922703ce07cc6bd52279ade07b47344eb19d6236b40f28ed4a21f0d240268051221d48962ce85c89d8b489475f8ec503ea35ca912d2251b1207ac6bf522583da07a476f515f8796157c23e40c3818608c4117804922bd1286250844aa44714ac0ce46f389da1bca910c46917e9487e1a58161224b3e148928330a43b186c87a521b899e113a7c8c2f51bf13c8677e8d8707b23bb26ecc34b02c215948808dd28b4f3b2c7908dd91e363c7c78985a701f50d9e1b38f90a43311a42318b76a42f118c578521589da13ac2748c0ca42705ec01484cd02153ace287835d1d65484626d8458a41f0bec17a89b4a41b3b746c381511c41441e7258d8702963882702c33706762762246c50b091903ae7028d9301d6376200cc019220d0b660b182d9031d3e1e2c28f86a40b17bc87a471f80ba1c7a16cc2d906612f9e5f38bc885b30b64902520b8042006c07451059efa44142725209889a0fe2903c2870661481608286818d020a1a901c4cd209148062c6869a903f0cec177881ea2430d3c8904fa180f23e826d4c1e71b51444e1b49112a3c3478485851ffa162010c8f051fd84f204528fdc0e7033547e6027822ca3ef04f484d51f5844a09ca8f9d1eb0d3501fe09d83c500fd47c619a837ea3df0cec37a51eb8d5211dc2544e938a3e058428184091b8e02ec05a8f2523d60c8c272847922623a4c01451ed8d521ac430551eb8a4605846db816f23d311e4085832909c93fce2de8ff2a3cf117c07b51e58226121a8f1c61b21e1478600d8120a3bf00440108120a3bb054424351db817205ea8ecc67b0d35475e17b8300a3a70d4419851c5820e13928dac2ef06f937f62c88624822b0cfc08a8dfca3671abc38651a98a4a15b435b864d0e191e2e1a3878aa3371a0c23c82869eef132c7bb519988f61a128cac6c90da61a123c8c68b09e6044c3c8518b877210025f3c2ef17cd46066fe838106810a4e17b8378822b045414951738aa6194a80fc12d203d2fa61ac835f17d145c6204825308a945761b8915ca2c316cc2b6425da38a1d8204fc25d013d44b60e28242a03f0d94351901f0e7144760fe8f83045e012c786c58b038509260f98ede848b092418682449c0717bc21e4dfd867e13d408a816a8f1746a41c08e2e8a8f014c2a342938f160a4a6ebc0130036022a6e8cdd71b2203ac70143619ba246d46fe41d7918a460406241d1833a075c1b0819b03a2447413b91b30d2e0bf478646bb82de1aea88ec71703ad427e19b820e9e5f179422c4dcd869a1e6437e4b559c0e37740758da6918f0ab402782aa8f5b05bc3d648c58032003c0624779a3ae01141544559a33609aa0ebc7792366066c0eb836104f60bf40ce83af02c60db40e888c50ab20db417e88c504f6422486e86c1002e231c8b982e30116020c625824a918b00547c288c501160bec0418c4a93131c744c2c52901ce1024328845493030efc2004955840602d420648df8772) (ReplayFast.packedGroup 6 0x115433b860b09b609fc8ca41df80aa149c7ce80190caa14ac0ef822b0ce619d41368453137a099488c86071ace087c2d38d811b5a07ac6bd4d8183ea07a476a426588a626f42938455099e1b546b882651d62181e89c860684cb0d24295821f0542440a115c22b003201542938d810a56077c7ce911904ca3a0477e8ee91b0e3804776805920cd3a0677e8d8703ea3b72132c52b00aa00640ef822b22ea26f42938d811f3a09926c1d1a10786184a565c699159536067ae83490ba2175c36386d10cde115422484db2266184a6b8d10907552b2e0db85988c2715b4100919e84571b6c00c91750a5601540ef85271f3a11542298677099e26f490d819d06920a8411541df8a4e3e747ae8349234a176c8ac845508060ef426d840f08221fbc30986731df21b5488483b1228a156c0ef82b08c2719dc3098617069235c43f783b11d1a014483646138c2e0d2436a86cb2266182c0d591ae8c0f3d2c7a38e071b4e3b44796823f07be2b2a0ebcd891b020f446c141bb8aa60f2a00cc52700aa14ac00c866508aa114c7ae8f9d081e10440dd87170dba1b4c3168e890b220abc3d6872b033a01ec58741bb8a56015400c81bb0cca149c22a840f1f3a114c33781d70e2e18b434c85910dc21eb47bf872a83af015429380190cca3e7429581bb08aa103c22986730cde1c5c17e862d2176164490d41bb8cca149c22a8411081e3e747ae84530cde46941de81d70376100c36987170c5a3a242c882af03bf2c3c0ce41bb8b1e18b437c81ba83af19942938455081e3e7433787170dba18b42c7840283770d3430987ef002a014488886068033149c02a852b03be006433686751f3a114c0dd81d704de426c24e84bc83af015429380190cda3e740ef852b0cea06ec754826f033a114c84d807b06e61a64349852708aa104420784e1099e3d741a58e811a9a437458781d702f53aa622986e11efe426c13741bb8a4e1154208840f09b6114c7ae91a5077a3be420186c90da644cc75481a70ada06ec566819c9df31fbc75486930d3215b400a83b09d530674157811915993a060b18f8506e609ba6b5c34d0df920ae41588329abf357c3ee47738a1a1242132d11904c90066295819d0032077c2938055069635ac33b8ea90c8235847628e810d921b4c3b94ecd882211423b9c5270a5612f424487d90ee644e23eccedb1b0a3b0477d87d91df13a060ef80550a4e0d2c6b586770c823aa46b08ec5003226de7788efd1b0e38041f080ef136d35ae2eb86d10cd244bc7ae827f224d0066295801903391eb618e8315055500662ed8ea90cee077c02a8d6b0d921b4c25c86411ac2149c00c862f0f5935866b081dd06de04e439547ad8a4e3b1400c84510722104474080c501da3b3200cc52702c60e3c22283bd1d022b343d680a1063e05e400c872a8f5b0d2c0bb880d0f593a061a58015118e3a04749c27f219535ae2ed8ea9079a0a2420184011bda385c7628ef11dfa361c77f8e771d8615c42d18d6b210926f674c9081105915e602e881683bf488c293816300aa0d2c36a85790cda09bc7ae8f9d08aa114c84d8373099e138420881df00f609ac7c28b0f064a0ac489a817a8af31b7436582fd0db61b5429380550e263c043238d610af226f43b9c5031b8e05bc31785031d6a0d2c2938163071e11143b990b31aa2156c1588e93101926f67788d871dfa3b0c0f691388af30f3420191631bda353c7788d871dfe3bf47828e011d863c0c07780590af2073c4e286a313793c0636d867684cb09947808d871dd23bf47008ec307be08fc0f68aca9d7b361c7748eff1dfa3c147258e011d8601642bd83df057e07b40e74a638042004c06247d788020ff436987ef0e8111260d390d681870d24061427d8dba338a02dc5050df90156295819d0fae015422684490cca14ac1a5805b1d6a1dcc281838d14c61b4c8ac8ebc80b71c5c3eb80550cda113433480af1d8a09f488c913900b509f61a5871700aa113432386690e2610041fe86d30fde09f408c82ae8faf14ac0cd80550cda1134323866901c606143eb429d9a9e0a746728c4903da330a877c35f1fb13e6e26b84e1089d3a360d381ab2275055e04281568d770f7c796460982c643ba02ac52b0336182429580550c360a5687a819c80ab06140c580e301ba149c0b186090a5601547f48295033a19cc1a48f9b228a3a3435d82a89d1b069c10f8e6a852b19cc1a486d5033a3e6c14a914505621aee80d8117203244ea1b3c6d3055901560c280e301ba149c30483670a563fa490986771b9e1aec295819d1b9e06140c580e301ba039c746921700aa298c369921a8d770d2436a819d242e01548a286bb227606ac7354055823202e402a521b9d6244e47785217834e31740da8e6aa4271b6c368866f0e8206d453151c9809a42ca875cda71ca6052c71350d7835608ba549ce0915251c7e2c8862c8c130d9c295871f081206740cd8eb50a06149c07390d71fd247240718eb501ba45140c2818b01ce140c1a586091aee44047cc921f02de13740859131034e18641544f219aae4092735c34b161e45149094dd99b4e394c0a78f1a80b714ac0cd818501ce038c0c58e8d00b63b14293819d0696032c6ec84bd0d921b4c2598e6b0726133475d90eb14c51f5e17e86cb0dba076477e8eed1b0e392c7828ec31e4207b43eb4dd99dfa)) (q (ReplayFast.packedGroup 6 0x352462e8c7c823b31a4027906b07661dec08e83f70afe31cc64d83fd15e2109464c8d2ca35f162c37786e90cde1892654c8c11fb115fe62e8d2d0afe337a64dc6d91a5115fe83583b30ef61ba46f3821f0b160ff457c8af10bfe2af21fbc11d20d6337c1fb8c730293087c0a443f7823a41ac6348ca91a5a3a2c698857f0ef610948818af11f26326c3f983f71df634aa881c039220532a60278c999c82337a08ecc691932107420f8ca90239430e31286631f35419e2c5906718f532a6027858b19523174833cde719cd32a663d8e4118d9047620f841d235e04740498ca918f230e402f90c31df532a662e8cf918c2053c83c8ca8823b013c1d983fd20ce375c08e5067883e013c045805702de419c63c5213a15631ea8d7ce8b07661dec3748e7f054216446a491d5235e0ff264ccc6920d623043bd8af1009e0ecc37786ed034e419464c83fca0cb138426b9065011548461d98f9a993741ac460877b15e20ecc37786ed034e0fe464cc58b1fb131a663486dd192531a68358c912422324c3698c9107661dec37786ed06361ba419481a719360ab48ea81c3002e0114025856d187a0ff463485a50b5e3262908c31b0dd20ca42c885952382325c64d841d15fa2c0c3458ad8a3c33fb437786ed117a15b42df8fe3198d475657c8af30d162b5a8d7c045054247828d6c69f0fd9467e03483a0a31f1bbc3758253235939fe0278e7ea11f07a4847502d8db6463a80fc6d918b53f662ea856c8ef73f643bd902d079a354436c901ea0d71384268843b18ba10e2820cd1b18b60f5c6944fd99fb21dec8169040a06b41ac62983d1189d3f66816877b079a3f6481a8c529fb340b41e683df07b23f627fdcffb18aa0f6468a51959dc238da82acd091a360f3c694502d879a465482a902ca32b46548cc83cd233e354468551a5a3323392770c4e109a23104770843ea33f46541e683e11aa2340a302c5df0cae1812816d195079a40b28cad19507b60f7c1e6905518a946568cc919518be0f3482a5199834e162c897519587ba34aa836c6ed0dd616f48364f6da1763db44165175a10633da385ccf719de33ec645865d0e151a26019812684571bbc376838f045518063fc86890c010b7e24f82dea2c3196c67442df8dda1bac2df82df0d7d3eee7ae8fbb0ae633aa7ddccdf07c23eec2e451459f123be289ac2a30d3542f62a0871c8ccf199c85e5041879a4102899c151192944be37786ed071e4582893c04b043e409288cc38f1fe54446016802f18d1417e82f908ea21300b407880889fbb1bbc375865304723f72881c4251fdd437e3368cd4a1af053c65450bd8dde1ba411091d4a107053c653506d89361afa835c3d907be33fa820cd511e3140d61e8902d9aa2313a80fcc5b1a360f4c684500d9a120f6c6944fd99aa233fa7ddc65b19ba3e462dc8ce89ebb1bbc37681a7071a165c2b64f199a3a342c1e98c5e9e0315d42b98d109dff11842fc8caa94333bfc51a85ff14313bfe2fe85fb14353bee2ba83d1207d3be62d185ca839b168c0e6425d82220974153424786b60dfc18282469ddf18d47ec4eeb881610fa772c03120693b8610f8dec8b5b16b4806482b8a1a20ac2484a119dc2284422d8a189dc311a42318bf29417119c2368a0a890f17f4562436389d2142c8418486825304a41b187689dab13fc0bd4ebd8fbe1d7c7b5816d200e380e0518e029d5309e480f4d6b8d2e35aa752c65f0e621f8a6f1c3410d16378a0efc1df08a50a4617e902c807700ec1484e9381be3b82746c285233108163258204811f07b404743b780d20eda744c50521791e4e19d87929d031454752474780e61d1a655c4ed1955363e1a58b0f228a0ac26c1c33906f135861ac8f909abf1ad42544c2f8a1a357c29849b7893a09923ebc35f06b60d645ba47899b360f6c6d647419b0a0794760463d89ae11421c0c3811c11181e1ae907e81a3034486f44d389ae138422a44498a3e12aa14ac4d32421099603d83ca845717042b640198032173a0efd0c90795030e10a84a880ab07cc0f28ed2803308ac06181df0cda00641a48665089219a429380550a561b74132862f207a114488c83910da61b2456591332195099633683490cca11241c790410e8206dc86591a1097908ae06181df0cda19a433280190a4e015436e86d30d9208ac31787d684571d040da81b7069211241c783bd0456432c14c9199023a00a480c80b3046508ae1a484490e820ab40db8e928187077c334866d04560154323864100323584762852b018626da115c52b00aa00640ef80c30cda0d2433284490c7a190433485270daa1b2c115862f207a11446b8913307222b2c2b6422b8a5600640ef8665052a0e3c02a81df0c8e19046b086cb05fa1b542958019018619b41a48665089219a46b88acb219609fc8d09199237e3af2061c66922b2100c1de8fbb0cda0d24332844920820a5488483490fde030c117906b0f11077e00c83490a4e01542958f5d1f3a077c36986d90dba1b24617822b0ce6115422984db226609946b884bd1596360a132c453234a0f945658612845700641a481df0da61b74617852700aa3d74295822b0c0e185c13284528c0f077c36c867683af075c30383d907be3b926c0cd8d07a2363a303ceeb07a63bba2d3cf1507a63c62132cd83097908ae1a486d30dba30bc36c8f5d234a) (ReplayFast.packedGroup 6 0x25636e8d28807b340c3bd804b208a070414485951a6200f41508c910d1e19e43658d32807b00e468a91991a56012c0e085951a6231746968d030aea0e1461a906b0ef61b8c37486eb19e600f4694806715f22c4c58183ed0976105c21184b918aa2c345838b090a1a053c23f87cd091d019e03386c91a65019e2c086790b3e1fc4031c063157e22cc2fa872080c717dc2ff88bf0e4100e68358067007231cc66f83b309c2135c2d6403d99e607d462a814919bd00e6835803d00c6019c1fb8d2b0766025405880391a5a15d42d0877b09c2135c8818f930fe617c40de82a119e607ac6658f59038634ba2f8c57522063e4c3f984251a621ba46488481168a30342fd85c4816303ec66f40398412018c03383f71a5615d43bd8d2d007234bc2ef8657016231cc2128f8f220502c603380b08073019c01c85d398e602c610f8cde8073019c696820900c60fdc6958575007a0ecc3bd84e109ae0c8c01c842522061e840e18743199607b462a80451bca321404b80b102d243a40c78192812b15d43bd84e109ae165466f80fb1bce34b4639842522061e843fd857d0412181469781c3199607b40f580948afb16540e081bf008a33cc0fa8c54812b315404a8cf287ef0ecc7cd8067076619a437785af09c2135c375865308a2096466f406780c641ac1d986ef09c21bb426b86eb034e4844033858b0b5e15b400b8df307ee19a43298451015e09640738ce706461bac20e895b1eca227a1fbc6ef0dd2198c312406780c6019c20e841f07ee34fc62e8c7887ef17c4908806300ce107420f866d20d60ecc27084d7023a34fc63d85ad07ed019e908806320d6174c31e8ce5023a34fc2bd877b231e334403391270afa31e231ec5d320d60ecc3bd863d17e60ff402287db00cd18f690885d30be2463c835811d007a0ecc27084d70cba334c0f68c611bca11422f8c3f72421174e908866d19ca484433683f78766138426b8451015e330c01e81ed07ed16b6025821f204a11422bed09122050fde6f28c48823b1bbc3748dfc80c741ac1d986ef0dd2018c685858b023a430c686411d80c6342c68183b30dde138426b86eb023a195432c8d0f19b616bc1b3c65304b2114208ed2110bde018c685858b1a0641ac377832d0dda0c6c0d385af0ada005c0e0811d18e208cc210866b12ad04760318d0b0b160fda033c3b309c218f2031cd0320d61dec2d080671906018c3d587f519b603ec8428d0c81f71bbc3748591044218b2033c03d0766379462781ed198e02bc7cd403da0d61dec01e8d0300ce323c74580fb1a161684780811d18e23174686865d0b921fc47f680632036320a031c06321c1047601e80fb1a16019c647804f1a0641ac1d98cdb1c823434210865d160219b47cd40fb807a41ac37786e90b1603ec686811d0c49019e01e906b0dde1ba40338d0d0b221894332921080cf00f4681906b0ef61bbc37686e90dd6069c2f780fb1a1616842b8865d0b921fc403388bd15f22bc457b85ff08422af4638821f0cee0d9c8f090091a2616b466343678ef61ba42ca81b723aa3442033c03d01f6342c2b885a10ef6340c32e85c90fe21fac08683b30dda1bac1fc83fd00ce154c2ca83671a26174c663857d097240522e9c10d0f4a0b7c385814d19410d9e01e80fb1a1615c42d0877b1a0619742e487f120d60ecc27084d70dd21bac2d69211198e070e057845080cf03ec1d983fd008a0fe401e8d0b0ae216843bd8d030cba17243f88fed20d60c6c37486eb0652070c2e98d1300ce328490885ad198e16ec7da83668b5b3fb43f58387034215f42d686a10d461c8458985f51609174e1d980fb0d920fe207dc77b034e162c07d83b30dde1bb445e856d0aff16bc7cd40fb8b1600f4681877b0dde1bb40d3811d01f619646878cdb0b5e463c7ee8cc687ef379c66d411d876619a47cd40fb8bb623247ec403da0d61dec37786ed034e03ec01e858b023a10746548af0823b326c01ec0fb023a00f4835877b0dd20fdc2ca85d30b4215fc6988481160e2bf42fc905c8aff049c7c4857e8ba734ac6a1841d09022bf21fbc0fb0af6047401e906b070e1dec37786ed0dd21bac0d383f70ba634ac20e8b03118222fc5828fef160217c42b6879d0cb2166c3f58d410e4240242db8cd11a8a1a7c2be45d387ee03ec83585d3083a197458045d381f615ec3bd8cdf1bce31cc8818f930fe63bea1fbc0fb0af6047401e877b0caa174c2d085c920ba1fcc2408f93024e0fda2e9c65501f615ec08e803d20d60ecc3bd86ed034e34ac20e8af111823fbc1fe87a1008a1fec0e08209059e432c6a040fb823a41ac3bd86ef0dd203ec69685910c4a19543378d2b0b42417424083f79a521b4c69840fba0d61dec0d380fb07ee16542e986ef0dda1ba469c8d370c4a17442ed88bd0ad9174e27084d709a213746de8d3918ba31d21fbc11d01f60ecc3bd83f70b860fe457984811a750fde08e80fb20d60ecc3bd866707ee120457988c307f2174c83340fb823a41ac3bd86d301f6199c1fb848115e6230c2e990671a7d174e37786ed0dd2069c62e859118f215b42e986248ccf043418d84d10146107c0bd8afd022228fa07dd06b0da604742d08c7d083e03ec57e865b090233ac6a986671a9131f608e906b0da616843bd83f709022bf482e8465137531a68048f9a8aff168432e905a87ef))) (q (q (ReplayFast.packedGroup 6 0x3d742e180390776100201ec005007a025677087ee807b00147ae803d0b7600e41f283f10b36151c3bd80950cba15c403385c90fe23fb466e8fe319850256002803907e23392033c081065a0cbc191829d1aa900f6002803907ca3e6a01ccd51000b00e40338e1700fa036401c919919ca069c01c8067045615bc85d80fb23320014040803d0ef6197466d86891f261fcc2a18d5505a633b42cf85c480cf025466d803d01f61dec002803923320254672865d0d123e4c3f98066812b03ec01c9199000a00f43bd80951a1600cc2bd841d1fde1e843e1811d0dd21bac2388473029314ac32a871c823b00e48cc8005007a41ac07780f1190e449c63c409581f6001401e906b0ef61bbc375865d0ae2047466385a303da017481580950fe208e43f58549029210846388de7224e154c64187a71a1e19b43294149856a00e48cc8005010241ac3bd86eb15e22c14201906d1a261a8c25c8afe823b00f407d865d000a1dec3448f930fe640ac08e81f5198a42142cf8cd70d9e333208ec77b000a03ec01e865d0d123e4c3f9902b083a41ac580905b0b3a437a07dc03923320e3c002803d20d61dec37786ed034e047407d8d0d1a7e00cc20f8c7b0292351c2dc856d0b2a35240d18cd30b4607b402e8ce7224e3224077808905d21fd486241a381f600e40a48d4700fa3ef4673414981f6339c07d80390292334c70b86310121052607d803d023a343420f8c7b0072466469f8005006641ac3bd81ed05ba32248938ce681f7047401e906b18ba03ec0a4841f18d9052683581be823b41ac0fc8039233241ac0d180050066020401c9199007a0694201906b0ef615d47f28f930fe605240de811d04e2195491241bd8aea05243bd81bd1df2334a0dec575029200e4002877b034e08ac2ca8d490b0200ac36782df21ae33e20a4c039000a00f4835877b029207d40f680fb19f2334c367807d1f7a00ac6a3859f0cb617120d2c03923320014835877b09c22bc40a480fb1a7e07b46698e170b8201f47de825103bd052601c9199000a069c6728ce703da16441158cc2807341ac01c81491a3e03ec66e4149807233fc0a48d1d007a001404083fd20d61dec27084d7083a1a245788f9303da1fcc66481c31eb234820a4c005007233fc0198081007a41ac3bd86ef0dda069c2c581a51a3e15ec20e8fef0f421fec0a48209037a34842d7856d12661b641fd41bd8cb20b3a0a4c03919fe00f40d28d1f083a0014019877b0af63fbc3ce87eb0b160e1437786ed034e08746f980170ada16c42da81491a4a3324691908f054633c20d2d06b235d001601c800523320692002c039000a06966298063808a4192002d06b000a06940318c6101f63122031c1bd00c634e4138c38f20d61bbc37681a70b2203ec7c8856c837b41ac0de81f99a1a06fe07d8cda837b1dec2ce803d0cb615d42e287f31f264144038906b2426317407d8c6c80c701c40228062834b001483581a39a7e03ec6724005832a001206ccfbd01230944269406387da0242002c1a3071e00f4835877b0dde1bb40d38c5f18c6313c2b8865d0b720e1420e856d0b2a31940de8c39037e42143f987f11f26202c09380d9073a001461e86010a9a06946238c49043e411414482a10d1a312c0f58062837f317c2d1859f188e319c03e8fbd0f8e355457886c9080506f632e857120a23e4c3f985c50b46311c0d2c07d1f7a31220d1c03d0ef6065462f8c4f0b3a31240d18c3920a23e4c3f99084834718c4835912709a5065602281948293166c2d785b10b6a34846928cc90bbe19e40d0872081631b7469b409583da01740e64067a056330a01ed06b007a02c4696403d807a340c01c8d15233234ac2ba877b00ce34bc0de8f5880cf025467980391a2a4664695803d1a0615d43bd86ef0dd616e41fb80670caa194c66f821f04a631cc66591452205019e01e81a70dda1bbc01c8d15071e16e42b681b9036e4664695809519e60fdc0338d311a061dec2a187f30fe23e4c06c8c910292168c2cf8ccb1a6601f410a8ca3029e42c462a41499a62340c7c980d9192205243648d28829333cc6958d311a0615d41c286e91a6619e40a490bb199606841d082b90e423e2c2fa8aec82930c8c194902905c9025601c8d15233234ac0338d31007a08246818c350ef61b8c04a8ccb217601f415a82d31a6605246978fbd19bd05262cf86790aea0e142ef86571eb21a943f987f10e061c043fc8f930fda203c3028603034600140d286a7082e108c37881f920e1025601c8d1500ce34c401e8d03012a06e48cc8d2b0aea1dec0a481bd8fe63e4c88185d282933be40f6819518a902568cc8d2b0b4606842ba8385071e1dec37784e10dda0cbc26b84d1034e3fcc73f856d1a6632442dc867901b20b2c6974067807234548cc8d2b071e340c3bd86ef09c21bb419784d709a21ba40d3859504563fcc2b6859b0b7234bc32b91351a66332c2ba8323065233cc17181eb0572417c5728c5507da34a201ecd03007234548cc8d2b0aea41ac3bd831b0dd20ca40d3803d18e60524696842522063e4c3f980671a621654745857d037e09c41158b03157e1de466585fb20563152033cd030aea440c7c987f3084a0e1404a8cf31eb234bc0de83f700ce34a21fbc1f503d6337c62a9087199506f63748b0317ea34a40fa83ed18a9052637786e90e3d) (ReplayFast.packedGroup 6 0xb3a1c9c5cf032a1b642bf854309ce07e40d287df1ed61f8c3a892230a5612f41c98709024a0f3437585290a9a0e8439887dd0f961e1c3188713065e197c33082cf1f2e0e76285857106020e7423a8fcb091e467c2b0835b22ae090a2b0c8f30bf224021c9c6eb0b9e14a42a683a106ee0e3c1c6818f01960cbc1fe8081070303d442888690b4e38ba197c46107010a9e19d8e2e83f31c4c2e781f9097214a42be8393071e1ab4259870f0db2005c74d8fe7054e25147ef88ee832b173c2948713071e0e4c0ca86ad09661c3c09e898d1ac224aa0cac7130b9e150c27383770a52058c3758561003e25d428585ad0d5e1c3c4c68531067606543ef854d1ed6259437a8341065e245c73382fd03ba3f0a2d6c7130b9e14a449583590a5606741d08fc11319169e19d870f10d116964ab846310c506960d28534832b0654444459b89de13a4443457f8d9243f22bec57d10c611a44a0457d88da119c426457b9422118450542a7871e0e341538e9d07a20f661ec8d98854f0e3c1c68f2705963cea11ec2a7022208f22bcc7350c0d15760958768873b0e744b4454382c6150a2a6c1610a063df22a1c6eb1d450fde1fb85a71b2914ee303812b2395146e090817a8a131a7471a44cb8242448214ed1d7053911fe1a9817a88e71a5c238c34d0559108e13d837123610fde6c083d907be3c3a1f8c48b1cb10e8637481610a0a3df21cecfdf11e90e062368850868b0da461742a186be3eda148c3710521070e2318532837f0a84166838f072214640df84510c62032c1a2816109fe06440e1889b0f2e25221a2c2cd071e0e4428c845111020ce40c98185213623bc1ad837905f622f2197c32f12ae17fc471432f8bf217ec46b411d823a3bb216fc517095503563a280d4859b005c1e6801f011a0b3216ec73b09090b4e29084e4859f25444ba85f912f107e629281f8859b0e3c1c682cd1b36368c1e78da6859b0e3c1c682cd07ae0f7479442cd871e0e3479683d31e7106fe28c8fe8832b06547578541071e0e341668d07037d0b361c7838d20a90b2e1ef8da085470e041a142718fbe14d20d1c4fb0626401a0cac1a30546150429f81951a52349c29d8f7c83f30e3c1c98ff48347065429a81a303f20e3475e41a3834609c43ef875f1ed605b4212900684e3065429a41f9832a14d40d187df03f225320efc0a70e6d068e0ca8eaf071a340c68081be832b06541a384fb0542077c0d184b9097625c44b08475054e04440dec7610f9212120d1c2a109f606f40d18270837b0a8427d81bd04e31f7c25c81a4837b0e343af8f6b0379077e27d838d04e20b2c0ef8961059a1f7c3af8f6b02da401c05185ef087a2532166c38f0a62143c28688a312de25343fb864512ca11b442a41df83be2532165c195054213ec8c081f90fbe0b2c25c829d034b069429842cb89760a82151c29d23022582150c38d071e0fec00f801701150a7642f81d1122906fe29d853f1ef906f60b69007014617bc21e90a112990696286850b0a120e3c1c8897d089e19144ba846d10b1068e1a3875f1ed645940b64195871e06f40df893d109a0694231846d053a24cc4a0882f0fbe068c26588190c621914323893b129223bc0ca83690e0d06960df81a512790a761a3838d0ebe3dac0b69007014645942f7843d126509c620f841d20f507e63af8f6b1ee612047b741bf837e24cc0efc4fd034506fe426878b0e3625020dec347037a24cc0df884d20de1d7c3ef88190a8224f20e1c6eb0a363df20dfc1bd126606fc1a384fb127612dc49e85310fbe1d7c837884c837f06f4499838f072214240e1893b096e24f428681be838714241c783910a2206fe4a4844f0c8a25043c5884c837b06f4284834709f60e3c1c681a309fa24f4287850d113625243fb862f0c621914065884d128211b44018e031d7506f627d838d034613f449e8ebd0a6106961a385350fbe1d7c153893683470e441c68ed7087617bc051907a832b1424287850d1eaa226c8678948823b3c142458e4a81f70f842ba80331fde400402c4095859a3aaa033c5e30bce099a031c5530aba18a202cc05901de0f8404440538aee172201ec3450bf613b437a40398bc645cc312402d80a600148218dea800b00b400287ef1dc2337a017c6b1095100b60318039000a00b4017803d233246946208d3e807b00f4002402f800a00b401c802f007b347c6208cdc805f001404a81a7000a165c1158cc3000a3d742dc91610a8e04740d385970456170c033803d09ae0e3426886ef09c20cbc7f980fb054600b401c859b0ef60174017808905d21fd47dd411d800a00e46308c41189103ee07d8c4901f600b40028f5d023a170466e411d81f600b408e91a519b9047607d802d19ba00147ae8597071a1dec37784e1065e135c26881a71fe616e48b08cd91986017440b8cec81f700b401c8005232a310468f83e51a7100b6002809507661bbc002838d0dda165c6348c49007a00e40028f5d0b36151c3bd8ce718ba31b401680fb00ce3ff207dc5af19d240b42d2403d807203c46738c5d18d900be2e180050b2e1dec017803d18ba00ac64b88171cfe33e201ec0050b2e1dec01691111cfe00f201cc039023a3124031c19500c500f663c8c6b18fe15e46374039807a02040028f5d01f604748d2857f080200e208ec095000903ee01e8081000a)) (q (ReplayFast.packedGroup 6 0x8ac01f87f3024e3dfc652814f00c9049e0028cb719ea07c42bb8fb91a7900fe0028cb7007e33d40f885771f261dc40d98127034107b60028cb7007e33d40f885770dda1ba468d8583207e0a240d087f31f261a6c093c58d1a72049c694406580ca316a0e6c27d00bd01960328ce28397017c04985ad00be00dc0e4c6eb037e2bec3748dc515f106fe00281c9037e32c20e4c00503e207ac65641bf83e2079c66241a199ea0a3c69d405f8126017a0afc15f03422c942fc8b2a834317fc2fd8bb482bf2edc59685fd1795017e02f815f203d067e63380051886312c1918329188e0b8c0f18fac82bf017c0af80370cea1b643688c9b09ce067c82083dd042234220cfc00506520c6c1558cf51a7607bc20e415f80be1b6467140b18dde1ba42c286248123001466c8caf051e33aa047c5850cde189a02fcce5000a32ec01b8cf70126317c0f7803100be334402e808f0ac202446a287330eee1dc47328d430da634da048ccf71efe420a047c0370126017c668800519ee32ec62f81ef06460ca41c88d45011e3dfc65382e11bdd023e01b8cf70126017c66880051976317c0f783911a8a1bbc27084d70dd63e6c33685b706cd017e62f917500be20b424e8d3680bf33dc62f805f000a0c6c194808f01223a0c1558fbe812344cc67b408f99ee03fc899405f98be347402f8d0b03f2054464a808f20f231e2047c005197607bc695815f20024422032d0870121014e021817a806f02c401b86d50ae500de01b86cb0dba34f201bc0b10b36167c01b8065037e014c3f98ef880a7067c02980b10b3606fc2d181a10ee2023c3f6419f8b36167c058803700ca22ea029c59b0b3e02c401b806500a606fc15e82ed0dd21bac34f8df91815023e2cd86db044e167c058803700ca06fc3758afb0b46001437185cb0fe21fd43f582e9051618dc0fd8d2f197a30dc01881b3033e016419e808e80cb00140f681f31959014e01b80b10b3e1b6c2cd8227000a014c65e8cd50aee01740e74053806e02c42cf80050392017403280530d9633020e4c59b037f1b7466640658b3a001402e85490fd61fc42c080530daa32fa029c577039d00de00b80930162167c36d859b044e0bb400286e3189231546238c63188630cc2d1865b0aee079c0298e910fe61fc46298f930ee21fac3fe823f187601dc01b80a3013206fc00080650366067c61f833d04123dfc63381c90396073411c902704e604f433983cb18c2158c65c8747009a313a0e6c6eb17b21c0c1bd41c9867a00240d081c9057a09e40e691ad0c7107362f085df0ef906fe0028c4303ce168c02987f30ee200dc03b87f10fd615dc0e682390d96409c63382b3030a30fa01bc00518861bbc27084d10dd230e401b81b1033e31841048673037e189a11fc23f00c20732058c6db0161167e36d80b10dba09f604985ac844f09f433686dd0daa1b2c049822704b209d22b9c0050aee15cc65f422789c2135c22880050dde1bac2dc86530472171411385ab18ce310c61d8c470b3e15dc03081e71a3116ae2d58577006207cc2f887f10ba61fac1458cca8be33be42e5859f19ad174e3f887f50fd60ba41458059190116ae0028cad197e33040f6828b1ffe1602113c005197634ac6688d45190e16ac0308c5f03ca03bc11345c59a6e40342d385ad98b60f8469445a780e21e7a2cdc59b04fa19b48c7459b84fa02447cd45619ff634ac62f83d71a3902460488e168a9b334466483d51995132e36e84ac844f089c772442580e242a2210c0471fcd10761478ad687430c8c19482e300f20b921c8c32306521a741718fea871f0f0c750438d864a0c6415441bf8c56163c21d41a58026412a0cac195034a377420e8dda834b10842128f2c832b3d246f0841f1e69009e3698e14802f005c0df401f810a366200bc017003e0c0417d88d2802f005c0138dc510d1009e1c688390e2e218c374816106be143401385350fba1d946da8f6106024554421884905ee20fc7338844804f06548aa883e802f0d7c00b9155004e37144734027871a21d41d0871711c611b42b0835f1ece147c29388dd20fe225200bc35f071a005c2d3802706fe0cd40d2816106021ba47b082fb116e399c45c41a586020bec43841958e2e06940ca4027871a21dc28686ff0e2e0e8447e846d0a6a1f743b28527071e0e4200bc35f0a9a169c00b8c2f06fe18d419a8717122d005e01380170b36132c87f454d871a15342d3c35f06fe0cec18082fb119d153628687170d2e38540ca85350fba3d9c3b291131b6a22242a688a88b4b11b429a457f9ec61f7a2bec33923750e464588db5112d0e3e7b3838f0722241c1b58e8120fe147c47c45618fba14d22a6c5270741150e236836986d23bba0e1c50d038514be75c852e853b3f4414e81e31ae9139e0028cb6859b0cb4166439d87aa0f846cb43938e82043a14ecebf03ce3b7a0dfc29d0a8206fa1c6c52b1d5d0e061ae9154865f3a9429a42cd800a08ba0fcd0351e3106961c8838d0a0602fc21d4195865e169200fc1f9032a173c2a184e706ee14a437583930e1e488c2a6832f003e063c0b980cb034a0b34180814f059f054470742cd8fbe1f8c7b587510701007e0ca85cf07260b3437585292446153419785430e1e07e42738713004e007c09281470d5e43e487e8631034a1f743f187870f961cc432f8661073a) (ReplayFast.packedGroup 6 0x140c1b342cb87b60b2a178c2f11d5118e63318f868ae7010c874456d8a4615ca211c0130ad90c6e17e8422837f0c7c0df42cd86360b32195c6111c7106261958188846f0db411b42278a3e089a31bcdcf1ae10a7e0fd829e864f0c9c406432d84a245c211fc371047d06ce17e81b280ff038c03f41bf865a06fa309c17d0b9d17d614186848be311a42368af68acf0d4c70a8623017e448474590d4897f07f48f140c18dd2474a011c7190dd2008c1a880c1032e3e120c6c50d1a95030638c819d0c2a0dbc1ab87170182063425f85f4831b1c6449281d112220cd48da40c180460d441bc861480471c5c00a80230c2603042f887190eea1c640cd80150046184c0628409018217c40b0817702ea1ba42b3856306f206340c586531b72139215fc719057d185638c819a8c271c640ce861304de1c643ba85f08c27005400e808b0e3206740cd85f1031603b22fbc4b5218d141e1dc8506897f12fc2f8836f1ec224a225fc50506b611b42fb84bf09d225ac6a585ef1ad60dfc19a890a8bef11b42f8835b1dde17dc8f8891e8bef0dcc0d48015003a069c34b87ad0db609d40458d4f11a117d61b783731ec223b20b5c33909f205aa0b6c635229502968cb90fc804b1c54012830105da17d41a480a502da0834472416d9b8a0296012830105da17d41a485f7132623a4052816d0ece20a438d879b131d0296052886a8c0b0d641c1460388960ee401b45f7911606a46b083011b8a21f417b888f052221e2185d1f106161e421bcc16306f1177e1d98125091d172e27685308923062c14b447f86963b521bcc6eb06ee3e1215fc5f103390ae6282847e856f0de415b82b91c8d0ade15f82b71d7d0de677182b71c990cfe7378d7f03ca3afa177c2ef06010096012890b004a1c5415d896a847b1b2c175411586ba0d7c45640258e32156c0d48015004a15ac0d6869b024217dc1bc81930b960dbc38a8603047a045443c890f123e45a4288875d0afa1d941768e970921045600a801d0d16045441a808b0c0a21ba11ec9190bbe222c432833f047a020c46545cb8e3217dc1bc85cb0c260cec34590fb1211184e38c83791232177c445892d067e3cda2e5c6131232222c2e5892c8c27184c3c088788c27182c3c0887c8c170bdc13c87908c0706a40d6836f027a1ad417543798322180c1bc460581063572301c6010e2a0aec456460186ba47c21bcc71906f117de38c811306f3246438a8dc5123d045619f82f7022a0c2c1bc4293867e0a4a2fac015004a06b40d391888be3058437483531f09178635e8f968bbf0bdc48c45d3862a0b822e5c2ef23f9171e039807b1f4d171650c89cf13ae17e44ec45c38b86358c72781511c19170e2e18d59029e388a2e1c14d02963642133c267034209822d6c1d1141d16ae28f83b90c5d168e37284f30ea9167e18082fb15d5166e37b8453024a18c48a545839d7203d22c0c4b9209115de28583908ae711e409a84ac8adb008400d801681a3143c06845618a0a188c879454d8a1a13a439683408a930ee422440df83fa02cc06f8e5c85770d7c8f842298c9a192401f4219843208a419842b785760adc76342b99c9a0ae471f4507a07a412226bc3d508de1efc87044d18b5e41ca20ec5e30b7200fa1cfc33b1ed10e462748530867b1d7440e833c86cf0e9405d843a867b05b480380a30bde39b2171c4750a16123a154c3290dd20c6c00282a90d350af60268dc30762164c37e4017802e2b32159c0171b1d0a7e00b8612851f005c735428b802e449213ec017161d094e00b91ce847f005c8d44239802e47b211bc01721b908ae00b91d0844f005c6a641fb802e432a0fcc0171b6d039600b80e483db005c89841d9802e43320e6c01720ed072600b8dba837f005c28341b3802e44f20d8c0170d6d068600b8fcc833f005c30540d7802e3a22048c0170c7d019600b90d280bf005c792405d802e185202bc017203100fe00b856c8053005c01440318b4601742bb81ef006200fc2a482f1046e3be201fc5a30aee07bc1cf403b8ce20a7a01bc03f0d92068406b803700be019401f803b012631241f08cde8077170c18d84d100761534665807707c20244623403b8da615cc0df80050dd21bac2d190bd0caa19cc2e387f30fe21dc43f5803b0056330469981b107c231fc6f88c6680770ca419182e3037e00141598057196233ec64e803b00e606147cf8c8a80af1bac37490bd0caa168c2b9800506520c6c15581bf09a2417c39980570122067c632828f1885068601b805f00ca06fc01f832306521b2436982e30342330c66c800506520c6c15581b305ee2b520d9c2b919d9068627084d70dd21bac85e866d08a9035e01b805f00ca0722048d0b9036642a40bd4065806e024403290e70b760682032c037012200fc06b84e109ae0c8c194806500ea11420d9c5410339024604882530365072e2798de2812300fc01b80d7012600fc0028329063600dc36982ab00be170c6aa80911ff62b5a048c6d3012106ce01b81a1807e035c7cd4127808e0eaa06bc5c106520c8c4db8f6c80cb035c17281d8807f00fc0e6805f006e001418d8329196e33d42bb81f1024e346c81f87f30ee23f6c6498e8300c9049e02f8005196e00dc67a81f1007e07340e581a906360ca4115859300cb0aac0d08ad6807f07340e581a900be00dc67a8d0903da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226207ac35d0e2a1c6407a8fc1132903d61808dc505f6233200fc15b0992007c44c8657096e24e200fc34102b6077c23580850d0a068c3d787b50f66028c7b38753100a03d4065801f1cda42fc2f790f6803f007c44e84b706ba166a0adc01f02b6252c27a86e283030214235818082b7077c1a084390a8206440ad846b0d41056e264838b071221fc49c87150e32056c4a389431c32144419e84fb0f291a86264808503030e141c381808873132401b8439030a10240b184fd0a32132401b84e508f210e40d382650dea12dc15986a1095e1f4c73646f58812058c27e8519099200dc27284790872069c23b82650786124c22686a11f5641f4849805100520cac352c273220d1a861c2804d017a09cc774443982c6102427e851909ca099485f862f0786128c21986530aaa178c73691c90871099620484fd02c6146484d80e7217e18bc3278265094613de01b84e486831c541a0886c87c70ce48b543418e32371443341df8e2a264438c8dc51315007e38a801e8303369c79c90931e59007e0c0801e837b0e141c583410d163fe20c0c541082a13241c2838b071206440c081bd09e213dc0ef845f010a1a143d887b70e4610a4241848501521a1c089887310f618dc0498d9a8303132449a81910d4a221200fc6a106be1b9c00f871b12c6229c28a838509e20e2c1c4815d0f2a1f1424287af099224fc1c381810296218422f83e28d4b077c42946a1803e1a920efc45f03bd1a161c28387010a0f8a32ac3ab0752003c0dd41bd837a20da27bc4f510fd068e0428385070e03dc1f187b30e9d007e27b81a30a2a057432a8719003d19561c583890d09007e0d1835d003e0e0c446401f8992250c22e801f0caa15048498867010a369a32ac3870a823ce200fc4c9128611741c283871e4e0e14264894308ba219c00f80710992023420a86550082010c76a834f0a8218ac0ca44f789ee0c4c38c871513290c4e1c28389062513de26484f68caf144c32b41a38e32068a27bc45d08ca212a0d1c4f70d42068c37f44f78d42068c2648385071217e427b833b1c5e20943dc842708ba064443f46a189920e141c4889908ba1c6418988aa83471a84264870103461c6437a429386be0a4a380c45d1095068e1c2838903451bd6350886686270cec27b83128dc7064444144f9867613dc37144c9899213e437a871911561bfe0c8888c8deb1c6427c83390e2a45ac4ca46a188ca077a27ac385071604420dec3850716214c088c4f5022206f48b444f99b8a1a8438a84f912d91bc613d916c8dc70e141c48465062717e41898e2e8d431c5426486a10322371445746a18e2a1a821d3c3b9089231dc37b847708f219a490481ab074e069a27cc4fb070a0e2c08881bd2141077e1c28389229e13e40ef459ba0fe253a264c7190b3506060ae838b071213243b781808b370e7c38a89950a2a166c4bb86578cae181a2cdc39f0e2a26542a0851506d6060e2cd80cb03061f3c3b6869d1066469c1dc86b7a15a463232bc76b0e5e195a352c71b13211a866e288908d3f0cec7ad468d8d5a4122342c4f70bf21e4a0d1c5f90345166e1dc859a8caf0e2c1c3812b091d193604182f902b1191e0b791f9024116b63438f6b0de515ae0cf818e809707f418b8281045e199402580228ac7488460a447184f611c2261c3b31ef1072e1a081cb104e130c3dd83908ab701dc410441d808e0fd480e41c389d6070a1bcc6571fcd07a62d68baa83cb07a46c981e51d0d07a60f181e91add0dd673481ef1d950afe0278f0c856714643ea429f8bc63cba147c685099a136c21f87ee802b0054326427d802a1072114c0150451094e00a912e847f00541594239802a0a7a11bc015051d08ae00a9104844f005413e41fb802a44620fcc01504a507b600a823e83b3005411c41b3802a08da0d8c015045506b600a8226835700540fd41a9802a07e2072c01501c9069e00a81ec833f00540ec4199802a06ca08ac0150361035e00a819e8123005406b4065802a024202fc01500c9017600a805e807f005402e4029802a00fa011c0150051007610c81c0802b066401181a70352045400a801d01161b6c6a741998332005400e8023022a022c346419985f6008a012c6ad21f9008e0118199004a067435288d103320de41a591d7116906660cc8023804620ea0ccc893073e232a08ac2bf0d3e066432381ab022a3f040d641ab835206ac1b9919c857f1c4c0cc41ad83321c4c15f89930d3e066415f835f04da45544724199857e06b465981990d3e44a413b41998d3e0dd437581ad0a561a840cc4355867613b423685fb100506b634f82bf0ac6156c2b581ad0d6e1c740cb885b03a21bac1ba81c90dc6066489483548dc71adc15f871d0dd61a7c1ba86a18d4209da35bc71521c62344352c2bf1b8a232a34fc69f04e91a860b0834f1f091a7e38982bf0d3e240c7ef89928d3f0afc6e290e3119500960c880248d3714647eb468f8692034a15fc023057e1c640cd836f1ec2211a346c1a9034e0cfa061d0bb01850b6e16d82d506611a260d380290406015c6fa81dc8cd70a0474a4667899a0ee47a28fa70fce12aa332c26d1f05016e1a9805a8caf004c0078146858f0b44163810a86f70d7c17d837a8c9b094c84d463f8196049437b463d9c4a052c6c9423785fa08da154c6ed05510866002821886cf) (ReplayFast.packedGroup 6 0xd7c0b18561142e13ac23090ef1dde18c44f3837303fa426c07380c104d60b540828340870b0c4c10683478e1e28b219ec71706270cf45168a2b04e226a419d871314523bfc1a38a1685470a8c3878312868301e40a34313945a0f8c4cd42a394560c4c15189d304e226a48948310862714ac38e82a313a628ac13889a922ee0c4c4f342a39456266c13889a90546285c1a08347930a0c421a0ca2d067b3714515431386b6266c1a3837e84e3184c513871504e10c467ef89e685bb371451642bd8796006c23e4271945a184c5138dc5037b1c6451541bb837643f2003c00702d211c20ddc44d086506062c4822882bb1ac4354802882b7187c37e409d813a008a0a9c52302c210242d584e506ce11e40d3413185ee0c2a07ac52300ba063a052c0a5086502d61dc87070e0a18c434e86b680170d4c0058eb702ba0ae2044c0b50176008a00fc5870b0a016a003c01f0302001c373850d09da0e2c1c48dcb060e0c42003c0f5000e060400f850d0dce0e2c1c4895d09d2372c1878088800f007c0c0800706be1434373896707160e242748dcb01130c1c1bf4007803e0604286847101ea09c40868007037615840de400b80a23a0c6bb805a80131b4c02d4007821a1434373838507160e24003800909d614b43ee87df0f2a1edc21385ef00b641a43698d04800f04342868007001306ec4a5400789d6118c22d850d0dce056c2a7800b0012001c2a5853105420af43f082f505f61d6c35388150e7a1d5c044813102a509c62388181003e0b74890835f05721414374850d0dce05841c2838b071209c42988dcb0fbe1c8c189805b0d0e120c19e4313870a0e1c21b84311a0a084c67e42dd803e0604238850d0dce0e141c5838707120d040d18dcb057a341467e8c8d093a053464f427189d210e489081bd841a23620ddc385071613a416e8390830306ec00f415d9b86016a068c44b0965007e23880f504e210a400f815d130625dc35687131316219c2d287dd1ece1e1c06888ab21fa18c47cb88ff048e032c8408f61125d034600f80d11305057600f815d10ba06040de871310c106f623083128303215c42786ad09da060441e9121021a06f490291ee837b0e141c588230f9212144294181a2aa0d6c7cb884082bb06040de84b1091a057445285a50fbe3dac01e8fdf11b644a447b44b18d5a12c487e87131f2e18c4276833b1fbe23c447d850308da0d5440188d50bde43ca258c01f033506f600f81d1122606f44af448d8e2625ca0c0c4f9003e0604389897e830313e40ae84630a6a1f7c7b58fdf0e26229c47d9129030110a62388271003e0e141c48995130e13b4246895910da118c27c8535101226443ef88eb0f6e0d3c21384291fbe17bc05186651209123607a897b08e209c44ca896d091a1a2c4908eb5003e261c0ae88af0962132623c8135022e4232258c01f130e05744578fdf1ac22414498819f210112364b6801f130e13b41c2838b09061f24411801f0de6261a138c01f070a0e2c138870f0e2e261c4ac899112da13a4258868709061c8c3ef848c8963007c4c384e9070a0e2c02d8e150bde23ac25887df0efe1c8c242810d0572028c8aa830d213d12c600f8987091b169443642718e2e007c3878987132211844b684eb070a0e2c1c48271084e17bc02d868709061cec29a42718f6e09c20aec50f02b911c600f819c8873007c1a0895f09e2254a1a0c4e909d6252a188c4ed0dca0e2c1c48dcb061e0dfa068c0d11f2e23fa0aec15d07120e2c37284ed0eaa1f7c2e541bd89e606f20adc38b071205746e540f581ea056c44242bd87160e2429883110fba0c24183879482b703d415e83410872049409684b102b613b4491894b12ce0dbc18082ed05ee1cac07180dd121a3ad434b801682b7142c491836f08e22434285838b070e14c43ee87cb091a1a740ad44b18a160e2c1c384eb0a621f743e5848d0d3a248c238836f02b62432238c33505ee0c4221cc0f5068204ac450431187160e241be830f0622372a1a0c2bd070e0e2c285848f0e5e1f8429a853109da03d41a089670e22214c236896286830af428583870716123c39787e10a6213b427580f512da252c4b3835f23e2243434b8e15067b455446c42bd81ea007c4af41a386a6141415e82b900a241a41d8858f00b503d60d180f50377007c19e82bb1225068e07a85110912007c1c2838709d2068c0dd8d0519fa12f41f68439189906ee07a81a309d21444244801f070e0d0425e8d17037610e462b434181ea068c2748511070e0d0421cc531070a0e2c1c387dd0fbe1f2c391848f029612121a0c3411a2e0fcc628434187ca0fa462b41bb80e206ec25841df85fa11c20d1c4e90a221b9c1c583891b9503d60d180f503bd056e17e8e3481eb13cc0de8385071603d424287230fbe15dc00f833d122503d627981bd0dca007c1c58387071203d4489833b0a160e446e587dd061e1f2c0ad40f5867a142c07a8390867b007c0e8885c81eb0e2c1c383890fba1f2c3ca848f061e0c1c07a41df803e0e141c583871306265428584e907221f743ef87cb0e46123c2428125025a044c497831b1235068e1c2838b070e068c28584e903be12141c887dd0f96123c0a6830083bf1c8c7f841a3803e1c3c4c3418193163824470415b891e03d60a6837c803f1c6c0ef834102b6007c07a84c90302)) (q (ReplayFast.packedGroup 6 0x17542ec802880a714ac0cd818506ae02e409e810b069e1c7402981db02f602e47bb866d0847024c07641db8a56066c38e9177030a04f47d2804f0fae14ac38e80ed0cea0bfc0ed8d671f822c4a029c5230772199c0299158870f14ac0cd810b0e2e0e1c25c857b0a6a1f743c386a10dba12e4211816f092f024c2e1442382c2148c37485050012187c307815d0da61a9c36c909b0dba12e438b82b905b642e424b804f0846032c27d84db08ee124c88f81a10c62359c1238ad28847426c21146a788f23a3406884e5096611140d646a1827a195a1c3c52b03361a0c1c3468587861ac425743878a460d3c2e583c5078610ac2b684ad092e11dc27a805b0d2a00a405c8201070e0ae2215c6a90d8210aa341c52b033604f408586578c660c022b5c3730ad5190623b84ac8c670bd417b8ba68c47044c0e545f38a6a3ae407b45cb895e47ac36086b10855042e295810b0ac2166e90e871c8b0f152401b45678276061402e855180ae1032013ce150c46148c01386c10ada12b47df91488217042c27484eb05762eba1abc13b026a015c1ab454f817201722a5d1770e39042e085852d86be37141bf8335098b438c5704357826a0d3c02e8121016605ec26780a0821714ac0cd8717021604f409a813b030e061424b80b9098a0ae41ab842384ea03b21abc16103fa030408d855f0f4609ac318835f185d042e38b852b0336426c13a852d0e560c741ab84230772042c04980b901d9108e28690990fba1d9438384230e09042e1e28497011611e4076816f021514b638b852b0336426c13a85050a460d3c0b084fb08ee11e40d380b90572191c027820121aa187c014835f084d13ee37484f9889612ac36480d0884f1ac41e18d6d084d131605c84b180860ae224bc121004602cc15c442b89ea016a213c3c31faa30ba1aac3550acd083e059820e88471a743188ea0871f468421186b10c820e3a211c0d70472175c56543b59fbe3d845d243af83fa09b411640b5897202d21c4c3b907fd0e1e0278234867b069c09d832b80ba015c19e4311812a10c4032826285b7006c0078120820300840808496854740e4006429b8e320c4206fc3110e32037a138c32b0051037e06f8717062108667498022841f02e401140df81be06f40e891d71781037e0ce819b096206f406f820f08da0862107c0df096208640de831101be12c410782710a0a058437485272136102407383b500b617bc14d850d06be2004318845485370c0417b82f5178a0d045f24271862209c41c4915484e32d4c138850502c21ba4293909b08120ed48b58301066a0bd45948341166509c613884e91695083e1078219969e0834614420f841e0cdc0a38422841f0c0417d8ac0840710cc4aa81f8828f0cdc23684eb015217f410190af098a10ac3de8785028d080e19b87df0efe051e0a3830d22a9005e10183af002d051e05485fd041d04160428d8681bf06740cd80df037a074418882190ace309421380150209037e18882190ace06f40cd850502c20a6c0a3801586a20dcc0b081fd08621ba406f80e72136005416d80b904d6068c15c81b1009e007c34a861f0b31051e151810582c207f41b980c101ce426c08281470f1e19f403c805b04c2089417f83871ba10a6e1b981fd06a21ba46b58dd30c3e183c014837303fa039c84d81b105360b7227ac61f0c1e00a210cc1bd04322e3c0e88bc1097f0d6c8f84219833612c40de8311054614140b08351097e13d427c836f05fa09ec34b82191ad512fe25f830105f62b3a25fc31109f6158425f4511877600a227dc3110a0a05841a886971ad617bc0c68f6117ca0dbc17e827b0433086415544f9871247c45e144bfa3ae2f1425f8bb089eb3d845f144bf89d60da2258c70f0621123631985f30cbd0a8e2b082a285870b0c41844838aae4042238c4e50d0611f21c4c35f0711108e8b58c12800f108c003442788da303a188c427062110e627991ee884f062438a842688631bb47e24429a2aa2c62003c0070aa1108e0038726871707fc0fc438586ba0d6c54843679cda35dc7d54347810a479a0c4c189037a309c0e88bc105ee0c2c60e41898622066c1a3818886ab09b425f4347837a0d1c404820d06aa451c3898c1286ab0834389838a868f0d1c19d917722d61c4c5a943478e26108a0c4c311067606f40ce819b031211b4231846918222ffc20483671fbe2e44073909b130a25540fc8c292386167a0c4c311033606240de820d062630a44048c11130a0d1a189c03d0626209a1a3c1bd041a0d1c8aa835506b60d64318838517250e1e17d82f715b50626188819d033606241c384279b8a0c0417d8b0a870f44a487c8d61166506261c3842303123f7c5af82f706162e1a0c4c3770dd63f7c58c8b7f2242140c75a8117034e06a40c4830105ea2db21c3c387084737141c5cfc107130d6c5c94387868e0cec27685f910063f04318835b06b20e1687e86af16d90d1e7ef8b9086833ad41a5827b05fa36cc1d78423044e067c4aa418983f2062419ec41123550c4e3dd85a486230c0417d8b0885bb3dd47338146854711b42318c1084e32d4c58c8369169d012e06b804a837b06f43878a2b062228ac0de90f91ac228020dec271145a143451382dd037909c61388a270e3228ac1388a271b8a1c54516427184e226a41518313067a0e144e983471452) (ReplayFast.packedGroup 6 0x14ac7d283d9033603fc74d85210e1e0ddc36c813d027604fc36e87e50232013c6b389b3138626ec907830a806b14ac14284cd0b0214ac1429121069e08242bd85c7006a12741c38fa70216409a01ac4cd02d212a47138fc702ee06140be8ddd137a381c01a80971da202b4030807e850b0d3c1c6817a848b14ac122838d004e0914142832307b21c4c890857b069e05ec7e3818501262d521ecc6ad0a4214ac1ec84a303361bac0b090fd088a3eca1ecc6ad0a4212a40cd83c9830a40f2142c245069e14ac24e8285071a0e1e0bd8fa7030a3f1a142c245004e0c8c295819b1f4a03fc74d87130d5a12241bb86d9027e04f436986dd009e07846b385f105090c8e29580d58772066c25c86ad0a420ddc06a4245804e1ab4290834f0a560cf4122838f01720c8c259903d08f20e1a1c7c52102f613347e381bb09650cf6052819a848b009c3568ba10a42091485c83c500d62e5a122c0270d5a2e84389852b03b215ec7e98323037314d43ee87870a56009c356871317423a6c2908489096640f426d847708f2032c88f819b0c6208a436c81a703721b4c36e832b0b3217bc14281c5065e09145bd41d98a0602fc83a40d5827a042c2b6834f02c212a485684cd02f606140ec811923d60d5c14380d4864706ec0cd428584ea1f6211bc2851d2904fe19e81a881d304fc09b8022807302bc19140278b9e009c01c80e923ae27ea074c18f1ec22822029c6b1085500e6013803901d20d7c8fd8c2f00a6173c318871706be058411b8635071e07f484d80e706e604d409d826b01820054143855f0f450e3e1af91f113b908de8f889f680a7009c01c91fb01d214142958d6b234213d40cd835f069e148c213810b030a014c0bd40e9804e03a40e5835f01d2009c1c740e981d214ac38e8019812600620c7c2fd0de103a6295819b004e08dc84083b5046e009c01c80e905421a740c7835f071f37148f889f8831f12e40c7810b069e014c901817a831f15b4291834f031e12bc26a838f063e0f04107817b0142089a11bc027046e072c25c803901d20a8434e8185218d08de013803901d208dc34e86b505420ed651c8d61141108de29584c909720d3c0c58185095e0e3c03b820f02f608dc38e438f899a37da1c6c10b0335072e51289fb022628e451281cb13f50e1e0d3819a864709ec17542958c42184401441a18aa2008a06ad14303b501fe06a873e80731584295859a804f14ac0cd8523007202fc01384c91d6a159c2b591210a060d3c8d08295031e0c7c1c3840d044e01fc1e083c92166404c308840b088101fe01c9121004e02fc14a852b0336148c2648eb50ace063c18f840d044e0d3c2b58387064646842818161081216ac8c884e5216645240d0809300fd0a5601380391d6a14ac0cd84c9034d011634b8e14807314ac0cd802709920d3c022803902de02cc05c81a7052a19d214bc6dd095d08e62c18534846f04641a7816100ee0efc02b8dd302ba035c11a4039808a14ac0cd802709920d3c14b8039046e08e414ac523031e0c7436986dd055908de1a780390a56066c0138045052e132411b819b047308e40da81a6846f148c1a7817b099a12b425584cf031e0c7418f80a1052a0f1411b4295869e06d48c186c5056100e6295819b004e132408c81a70a56066c022803909723f4c0138297071e1c7201cc52b0336009c2648119034e00e20aec005230900e6295819b0a46011401384c9023215ac14b834f031e0c7c1c383b102ba08dc1c783c509560a5401c8f7082bb028426a841302b90e1e18f81b7224609d411642978992148c28282b90d2e35ac08c829709721b740d3818f0f5a311421142978a0a35ac307861f02ba468427a82b902321a5c37484c90a4605842e584d5079216cc11380570dc212440504045808a1274295819b02160614291834f052e206c0bd432b9d3a0b2c1ec8f26852f14ac013819b030a014a022c52b004e066c264813b030e06140858045069e014c0bd84cf03b206d411cc71d22760c9430c838c83b304ec02e80570141014e08c8052821702cc2a740458a0a35ac307861f02ba468427a86970dd2058415c8119044e015c0508297215a16cc3704027808a448405f852b03361a0c013859a811b475c5dc4053827604d41954045821614ac0cd8523070e011425c8037011a426c02986b5210207640d380b90d6a148c1a7871d0dba45b417383252276385c027919283b3058423c828101a205cc74a408d827a152c029c7d723e20ed45b3404582160d3c295819b070e014c84d808d017213ec33380450316148c38e81d902f6133425686cb092d07661a780b909f600dc0b081731fa6013c89d83250402076435a90b51c2e0baa0ecc633047212bc36386c103b216640ae42398786112c23b80d70472175c2cc86d51e350116046852b0336014c0858387008913ee00983b90a9212bc26686c706ae05ea022c523031e0c7c84080b9069e14ac38e913b008a0bfc27d408d8a56066c0298161011a05dc0b780b30a3600dc33a8449834e11e422584488ceb148c0c7831d1d2a008c1e286f68a370ee42a48479034e1bda046c52b0336014c0858523069e05841ff8f4f095a152422483c5011a146c0b986670d96170a333c46908c62fda28dc03708961b2c27dc63301d50ffe26684790a35014e1c3805286af3efc02183fe83b7))) (q (q (ReplayFast.packedGroup 6 0x1cc32481db071a022a10ec51f172d07862fc91ee800f0e6c1cc800681f32f7c18d8bb680bb173c02e8027043a08e407c81e11b8a2e144048b2083c3271c4f181e113d908e65c189eb163e051c1068b990e262e7210ecfdf06b6009c02e80f90032063c2ca821c81f3009c02e8523003204f4840915d22b6032c07c844d040e39242de8edb029e08e210ed1f1179d0176374852b004e00641b7813d2102067402e871704e639246c28ef1029e1b7476d41e18a1a1f420d6cd610b3d03ce3ef80f30fc5065e3898b5b0c862fba082cb590bf22d6a080c29713b103768d086990051027e018905280bb14141a981630a3e00c482b81a7057205dc2078100806301042584019803212e41dc803122b2017404f918711bd027e1dc805d097245e48ac40318a56066c00c80310a56027c07180dd0772147c0ce87e703160d2c26482270846081c5d081a9099a1b046ab817a813f006425c83b906e90066295819b006200640cb80e301ba027c01880270a5606743f381050696141411382070d2e3c840bd41978062006404f8163004e14ac0cb81e10339065e082809f8062166c04f819702c6111c1e280190a561134012871d069a037401b8027033a1414113821302f6415c8834197813e14ac01883c50032468428f85c3236e10cc0ce8697069a0c7402d80a5219236e40d684110996089c8e040a5a06209f204fc031003212742cd857b1de100c601880270a56065c0ce819b014a0d4c28f81e10fce062c21184db084e027c22741e18a0a1c3c38b851f06ea114c81e800900c6125a052c52b033600c42cd821d00ba029438e405d8972176c02e9158814b147c25c91eb079a066c356802503c202941149021027615bc2ec82ff07b20a741908eed1dfa3b0c8cf8f0486433afc76f83b71db10a5e6b089ca843b00c408287130b61081e365829683cb1b2c36e90ac820b14ac0cd859b091215ec38e86ad03c207943f3810501490796356848906ea041636e86d301261f62018c59b1d3200c4190844d088e0ee401b80270a5606740cd87e70316041438b850506a615ec22584a10426109c88085e700b61b543688ef701260e4c15b8aea820b00c4226852b033600942d840318a56066c082802507723a642cd851f004e122422a840f00621c5c0f286770c5a373c2c88207053a024c89c8ef31b0a3b9c1ef84f4840f147c0828455081e00c438b80270b36122474c83b90a56066c0f286770c5a155c20882071b72065c01b82ed0dba0d141998ef10ac63cdc1a841e58db61b6436386d1012608743ec81e5227100c6013851f020a11542078411040e3ddc6dc852b033600940ce8197077200dc74c859b0af61c741a981a303961bf43148557003e1644087834501263bcc76d8ec11b0a3b9c1ef8030868b1b2c36e84cb0ada061c90341cb8d221a540d6410587723a642cd80270c62171c32287170cd248540e58563068a024c76280ed093604121a2c5630dba3bc20e5c58b068a072a2e3c445077214ac0ce8197006e166c2bd85c30a0a084c77845c3877215ec295819b0b361c74219849d1de116f631585c51de916c601385950cad126e409849a8b37009c13744cb8d96132a2b1c52b08c611a490c85631752207c5e84595a08e45aa025c1fd00950b4e21382d28b1727ac4f2862313b9160e31a8c2e8b03011c1d841eb9c5607ac70e43a7938226c44dc89c509d60e9a2a8c467144113661dc84d90772147c8a68551207a125a2b5ca3708c22872239d121017e11ca077ce0101de361a2b3c4db223d0ffe2f185af0cc6194a141c4af095241341ff404b83a6012c670833080970a0c0ea804a85a71bac16944ab88ee12aa2afc40f219115461dc8fa689bf083c0b78137826e19aa1bac51f08a61144856840f06e912ae35c85f486eb16dc80b41d983b23c0a0f2c4ab03ca0dd2206c4df0819153e02385cc8a9b043c2a681f103c63b4a2a6cf1d03ce3b222a5d1a103b514862a987488a37137c213439381c61a140ee8ec50bba162c1c944fb82ca3eba082c10509eb2b5c57d8af90a9a2bca267ce211dba053472544ab83ca35ea24dc49d078a42a42e144978bd2194a1b4ca8314ea0da453f4491878a12ba239c22d046639fa220d20b00220482119c2330b2208b2215c0370661109e26e919b06610286011820f0141108e25986c909550f66370859507b1103623b919b228600a21ecd1f30dc10eb616d8f9e874f11841b4438f8d2e4454239438d87f2011c200438786b20d6c4ef405d9cea01721a8c9fd08b627fa19ec5bd0b621002191c3a90b2618da185c3b918ed0bce1af835915450636236818c850b06dc34c85d905e5091635e80a48413354411841d99c42120477441bb893606ea0d0c1a1144901761dc851f074e017406e8ecc8373011c1d641a1933a27ec8c08a388303069c08c417782ca45ea0b4c409089e41f4114415ba0c608d20a9c3510d2a056a013c027244504fe1a885d50da213d437e4119834202dc01140d59aa235dc11a40ad88020fec2c483b0812f0ee48c691530302100201ac1d92241009e01a8713004d00d62958035033501fe2818152806b00d401386ad21fa10cc1bb8521069e14ac5d080e3089a0cf425984cd08ee11e4114820f035241f41c7804300a215ec0dc406180e63e7a01ac0270a5603540138521048a1ab43898e9b006a) (ReplayFast.packedGroup 6 0x142c00380a106020bd459d8393028e1c5c2cf42e39ec206ca050c007019a006406f846321c6142c91180150a560b8c0cd80a108b50b8e871801505b9028628286e906960282079c0f323ae2d9a003c015000e438c18082f515dd001e871922302c20054003819905bb475c5714007a1c60054295800703362b4c7ef80fd803a2c4a003c019019a037c23185350fd21f8c39887df0e461f743e5850b09d6488c00a830105ee24745b391671fbe0c241818307179e1c5c5e6848d177e11d46e58407068a3aec2f980cf029e05448ee82e31ef603f424285a90cf2001a0d9cb3b239a2dd2066c015019903ce1ad91cd23e22cba066d0e31389007613d836f02c603040ff834922860c3200ac4eb00320054079846301be20ac10686a321c6488c00e8abb003200540799223003a438c06f8463041a0b7413d834b02c213ac415869d07360bf4539836f019a3f0c099813903662ada16ec34b21c613ac231820d0736150c7ef8ac50dd2141418880a18e2e0ab200ec16121c613ac23190ef0c62037c41586a30a5600740508ac90336070e1b980e72136149c16e40a189d6118c06f882b0d46150c7ef859f0e2e2bb200ec34b02c2037c2758463073609ec05086e90a0a399c17e87170d2e35ac8c1836905560dbc00e40a1a1c602840b081991b8a2b42050c1c30fba1e1c275846310561a741af852b22ce0c1418082ed033609ec8c1834b06de03347e181330272071402b82410c12032c27080a081e703cc1af9155063106ce84481b3055636cc463868902b90c6687189ae855b1a5c2398d6a82d70c9418c82ac81e713ac00c80f3037a0a8435190e3136903ce07986e9002a1c5c0b581611cce438c1d3436989d6438c53f846106d105ae27590990fbe1d7c87181df021a05ac4cb441786763bfc0d6438b87160332079c01509d600640de82a10d4603cc6e28a0681e706f4275810101e637144d589eb02c60662079d0e31fbe270a00ac20d057600548718ab8802b127c24d82bb09d6118c00c80df10561a8c659801521c62b5200ac1c3057613ac23187df0ebe453c1cd841701e60c0417d801514ed03ce275846321de18c40e182bb01e645ac18387df0ebe453c20b87230fba1f2c1cd850d0dce2a34180852716ba11d46e58405068a17cc75d814f0196382c1714417a1c628f2079c1c305761f7c3af914f0fc61d4439187dd0f9613ac23190ef0c620e6c28686e722ce150c1838a9b14a20c042938bbb08ea372c20b83450be603cc0a78468868b028c20c8344893f1c5c29644178836105c07b81510909126e15d8497a1c626ca239c60905fa179c7d4913688d30ecc17142dd83fa09ac2ac807909c20b72233c4fb0241077e34b81de88b72c4c3e88ac688871a8c22144599bfe1f72213cb1d1c122e62186c2fd0d2e4504463805f03f238d2080c36b0ab9006600c8e9b02020c341d79155004e3d8459843b59ec22f821d7c35f06b22f821a8c2fb05ee2b620abc2f702ad09a61af835d155d065e2748bda82af0bd45cf41298062022a080c5cf0032040401387130a46426c2f08f9701ce127c25280c304ee09a2080c5cf0032009c080846108c604a42b589d723ee0cdc8e18a04825300642e7810102520cdc23191f722c643ec1a841018b9e0064080815723ee065c19b83af028e43ec5f643afa3ee0ebc0cbc0271ec22cea0abc35f22aa0c347b0802721c62aea080c7170202009c2e7801923ee055c1da880917de0d640cb43b582ae00642e7802723ee2d6c6b08b3a82af083408081c30fc21d6c1af80190b9e009c8fb909b22c604941da82f51ac2055c5a043b59f822ce2080c5cf00321c5c08043af924e2822080c02723ee0ed470284eb0a1a14cc3ef8f6b020246ec70482f5140d04a60138f4502510e6629180e707861162186c5cf23ee0062055c33722aa0c34055439397de1f4459d4347868e0bd46b090c11e6d0d1e54387d115410d166fd82b886231c5c544404b800a012a119c1fd075e3ec4119800506210d0e0bb8022864317fc61840ab868602ac3b141378a5e0d1a094c45b08c6273207ccab31c122a2205aca931509017609e8137035100661a280b50032017407c8dc5170647340138b4681f3306c1cf8aae80bb017405a801901f20a5c013839281f300641a2852b2345025e19b833b168d00661a2805d016a00641908713012e0e64213921502520c0417b82b50ed204947ef80f8825304a417a8bdd08ce2f42094d215084e0c84094837d06762f7a213caab08ce2a9200cc05d0e261ab42bd8ba1027a00621a2c717068910461a784728143015c05042a582ca47a200ec591003902d620a80b4814b38f405241bb893a06ea122c13d04890576152815c87b312e434642d585aa3e82179c35d05e50ede01380de8737144c2bc434580ba0d142bd439996ee119c5c043458e1e12e41a292230346454c01887da87270e4c2349155139d0e4e8aa8b3c86430d6c1ae8a8e816b02d402e846308b60c8438b8a131fbe2782190c0b50af6017205ac4eb00ba118c1dc84b90726025c19080b51d6618fc3b440b5864213ac4d6850d016a20cc3dd90988727458c2308463004e27a48e689d6868b453426c85b70a0d0c861ad835f06ba2a5218ec35b06be27b214ec33b0672299a14bc35b06be2e1204bc51f077212e48f586ad174242b4283918d012e)) (q (ReplayFast.packedGroup 6 0x276a050c50d1b6a45ac41983370f760e444e8403d802a03f4003846d007a02841db8e15008a14d434387df16ba1d7c8b483631496043489040a1807a03f400a80a1162a1c3c1068b66814311b400385010dd2058c1a686970e1e35ac2f7853506021f7c17682fb0efe028459082e3066e06ba050c35f22aa2ada01ec0fd08da0054003835b007a0edc022850b0a6a1c3c1c187dd0eca36d42b08a54807b03f400a803d01421c3c07940a18a8645ac2748337164d00f623680070a021ba41a6870f1ad617bc306818d06020cbc17a86310366182429391011f39005607e801509da033c7ef89dd007a271c1db8d61019a277c3ef85ad014100f6276852b22aa00f41c38827031e1eec0668188819f005419d80fd000e11b406780d3076e142c6b085351f8232ac18087df061e17bc17d8f6b0de61a1c08a92230a0602fc5ae84750b46101421f411581422b22069c0cf01fa005419d846d22d60c4c00381630a562c8458a852924460d2c28181150312142c6b08cab162e17bc0a380d30e4a371a08ac18f1ec22c5a067cfdf002b03f40038163002a27e45b2846d06b6149c20480cf076e009c285853506020e0c3ee82ed05ea294c3b28787174a140c890834f1b6a0dbc5e786eb0d5e051c27286310206055c218847c819f2d948239166802b03f406789eb022a28e40a480151ec2281a0a4c35b026f38141bf41158a1a36d48b588331c0a1eec1db85771445033e07e80cf029204dc00a8114826f03f40a48529019e11b4003816324460d2c28183010b4a0bd43f18b730e62034c0a387250c6246f432f40cf829204dc00a80ce826f0524294835b08da058c911834b0a6a1f743c391551ec20c0459c82ed01a61abc0a3863102ad03f609b81ad03da001c07e81ff16c60d6c1c18a510ac2455459541ff8a020bf413d8697008a373207ec007026e06b40f68bcb17320bf41ad838314da3ad461084e906fe0cdc5ab90e303fe005407e41ff84f60dbc7db869d05ca3f0c0998079030107b638b84c5000e14ac0c7818903fe08043ee836f05fa1c4c5ce835f0a4e10240f68475171908062bb8b8c83ff0bf438981ff0fba1d943c390e322ce0c14589835b0a160dbc38387730c621a747e181c50482032c6be41ff8aee20648e68a6b243a2d320f6c50b0eca1f2c38387730c621a7422785df1c6906b609b81ad03da3d845d141ed83da001c02281ff1ec22dc20ffcf61239a2cda0f6cf6117d506b638b80ce826f06b40ff8fdf16c60bf40f685290d5e04da0ffcfdf0e2607b68718fc106be2b4a0d6c1ad0e2635847ef8dc516e907866c88d9507b6363203ac07508a5077e18b90a6839f1b1c87e41c38f12369a0dbc07b028506d60a58e288033373c00c4197862e174a0bcc32502bf09fc133415d8df21e620abc1f7225a05e20a3c371236504de1b88fc31c6a44ac38641018ab6115200ec4b522a500663f78234800f00640038f6121c62b9a00cc0172446173c0da834b0dd61824357831b052243f412d912a802b0bf413d8163002a1a3c10091410d2607b200bc00702be005c00e80070032037c0ae808d17ba065c003808d026e0d7c0b18019185e18c431a8b6b22aa040209bc157060104060e18b30811b14341b286a3011a13047db401d802e051c37481010a0a0d4c09b81b5003a0ab20dac00706a20c0209bc0070c26438c53d4101836a051c003810106de04dc1a6827b05fa0fac1c78509054104de00382bb06be0e0c52741018202077c086813709de184c51d4137826e15fc0664101820213bc51d8601149d040609b810105262a620dac00700320f8c532415d800e14340ae84c109d206d40468a9c836b04bc5ed415d8202033422c8a9c828f32cc00bc717242a005a046c739025a110a00bc717028e05840038019036a304c60d80cd06761f743ef8f671ed6181c37990fb155e1a1c5f0836f011a0d2c17e827b014236cc46382ab169205748e6801717090236003808c836b001c6e290e31605051e0038717028e057e18082fb1609051e14e916a826f29a40808a3a81f3089c0bd40b58d164792050c34902c60dbc17e827b1b66231c15591432282057402f838a800f006400380a10e261c3c31580df0a1602d47cb865121f21b1c364841701f2118481740b5800e02d405080190e261c3c06f84eb019a1f7c7b587dd0f0e0c047b082f7026e051c230823906b6459c182815f239a2ce20afc6af21fa18c4197815f225a0a420a3c427239a2d5a09bc1e11fbe109a07ccb57124e167a05ac019000e028438984eb026e142c06687dd0fbe3d9c7b586070e1e13ac07c846103c20d1c87c80b4826f1c3c09b8d611fbe051c87c84170a1e2a7a0a3c385085104de5a88381156102d654591cd0169028600c80070142173a08acf6116e5028638980df01421c3c28584eb0a621f7c7b58147019f438c7b08aec81431c3c894850b09d614c43ef8f6b028e475c3f187310fba1e1c15a86af022a43f43188b65177a2f2c4fc90e308ea11848b38247065e19841848307019e02846e5841b026d051e89484eb082e07847ef8115171604c45b141158d5e0c6c148912b21f90336285853081430d6c1bf83050cbe090c2b881ce8073438c562401582c61a3c17e91370dd60d2430481ff06e209ec0b19143036e06d408a81f921fa00e4219400780320054066846301be) (ReplayFast.packedGroup 6 0x47ac2ec81db0da21b1c5d0819f0e3a08a40e7419f8a46099a075c0eb02ba075c389819e83af08fc075817301520124028804302ba06741018309041608e409882470a0a1c3c1138f99043211940eb81e501ce113410086351e9507965aa823e83af08fc29181d7030a11440f28dd083af081c78d402f8a4600bc1e4868481d705cc0548051008604cc1e6823f03ae05cc0548049008605740ce86d104820f0c7fb80eb00b611340e7871c848308fc36386db095e04f41204267830a0a7c02d4241810a0c746c941d7847e02a4021805102e61c4c024819d02ba04cc07580e7010a361c6d3867104de117c87a82e305760902075d08105fe0c740754173897200dc25c80a902ba05cc840872b093a075c10182ef0619075e84080510086057436c82ff063a0fda0b9c19d02e6075a0eec20316d247c20ebc163027212e40548051008605740ee86d901ce09d40eb420b85ee080a0ebc1d7040612fc10041dd833a05c40c280e701520124027815d05b6148c13385d10dbe1b342eb81dd096642dc23b851b063a1034014826f0bce0adc10582ac84cf1c4c25c80a902ba099a150c2f70541099e02880430596067e10180f58576089a054c15d23be0674291816320520a8c07a8173015213e425c80368153057415190290a9200dc0cf403d807a0c12053c0a701520a2211fc23f04ce05741678131060d08fe0ae82cf0e1e0aec11f415d802e063c7b08318827f10240ae8e1e80a7014c282852717420ee425c8135021647ac15c813f031909fe1a4827f0d260aaa18bc3d51b59015608780551b5235e2070c3e101c10c3e18a915085970c3c19582cb07390c4e109915e861f0cac18783dd079e3692187cd9d07ae3caa15ad0e316010a8e23c8120853b0a7451b83130e32371451a429d8e2a0c4a104cdcf041100e66e2829d0e3200e214ec01705690a2614e828914921c646e28a4685131c5414e4183896a060a0f4c2f7022614ea052c4090a323de40528454831313f41518e6c801b13f400640f381e63942082c10503d217f40c441e98642306201ec317061e182c01e41c784020a240e3830c800f001c0f4432f800e135a192c00717d10c760038ae88637001c88b4319800e280a18bc00717290c4e0038a2e8623001c615430f800e2dba186c00717a50c260038bf8860f001c50f4305800e2e22181c00717f90bce0038aa685c7001c5d942cf800e27d2161c00717910ad600389d4855b001c59a42a1800e2b7214ec00714890a4e0038a5c8523001c4df4289800e2bd213dc00708dd099e0038a3084b7001c60f4247800e300a121c007185909060038c16847f001c5194239800e3002113c007180908660038bf08407001c5d54201800e2de20ffc007167d07e600381f9179a2f1c38c8bcb06760dec56f41f9800e1c545e341838a2a060a0f6ce871e3e079c76541d199ca07cc62441c381ce064a025c6171f62012a0e0cfd300a20d9a0d6c5851d1d05e637686ef0051054e03883ca8273111c1094133838604cc7a383dd1e6504ce1f086ba80eb3a6403a8fa2811b0d3c02b820f045901160038be680631aac2fa40278a32139200bc00703a100560a98028800f488c0038017002a173c8a385cf23ae011400a813906be4554018802723ee3d84591403182720d7c099915521c6173c8eb8045000e005c00a80df011a06b40bc8031164506b68eb8045000e005c00a83551b8a2b8209cc00723ae011418082fb15c504ce8eb8045092d035e204909c8123148c1b983530dd2140c0b0840900fe426c0d6817709ca002c09d80910cfa022423b91490b1a0722018c35501ce426c4aa8139026607e4044803104ee03b2025c1fd06da10c4032826d03fa0db421881af03aa012c06b822e802b173c8eb8014800f475c2e78015130a001a0dfd0e3137506ce0368142835f09b440341558d46055200cce3b003106b63278398816b13cc05a405d86de017201ec03d16c1047e323811e833f058c22440d18a3e03420c6c357024105a62928168831317ec60d4179965a3714597415f811208620aecdb9014a40f20acc35b06be29320abc1bf0bd905561618738820b04145a4414785e60dfa08ad0ad0b76447a022c0450b9d043620581da81df42b421d4045800e0a2401e9147008903861eb8f3e81b703bc7784045851200f4295804501b60c6c0ce81851d6a080a06dc19d06821a5c38e4045851200f429580db008a262206dc277051200f44c28289007a14ac91185031d6a1c7434b8d6b008a187406d852b24461c742818d6b0c3a057402286971d6a0454144803d06e60a2401e8179069614ac24484bd0126055c0e082ed056205bc15c917f021a03842bb85350aa22832070c7dd0fc21d943ad814702aa0564096808713f9036e06d80e1038208fa0aec289007a039c08a8489051200f41b9852b2446140c75a89550e3a1a5c6b580450c3a057436e86db038208fc00d909b237e442a0aec6970696055e0e0815d226e057a08ac52b051200f406f811503390526729848b1e71051e4da8739138904561b984c91d6a067c4aa80f481fb155c2a986be81e70b3c6b240d38dd6149422b40cf8d0a1772050c099004500f62e78015800e005401e80a113ba011438789c7063a4552050c03d002a03f41ad80a10e1e27cc4fd84e90b0502861ad8007008a1c3c05080cda2aa)))) (q (q (q (ReplayFast.packedGroup 6 0x5447188e11002e37020e2c6d91cf207146b48133021d071e36e8e6e838b1b6473c810f02aa04f473890931ce506ee20f8dbf02a2053c70890791c6106b680d814b1c2106a67288f1709163c8a0c6c18d1e85068e0628051013d016e02d80c4833f0f2c048417fa1c629f2065c51302563d9c3e5817f091e032c261418d87e23d5a0c3cfc1148105f61e685c882f70f348384173879a403a003c3df000d05ae22f800682d311ac003415d87ba001a0aac3db000d04fe1eb8006827b0f54003413b87a6001a09cc3d1000d04d61e7800682670f8400340dd81ba3cfa000c3d5000104661368118825338ec10441258cc606b2091c719002d04661b68232822b05e4115411382f20732085c2fb05ee0bd456a40f98082024425a83a881eb1aa432040dd9cae122c7a940c98ae603fc25d80f500f6100c02880230192477c27f81912066038428b80dd0dc103d625d804081c303fc0a086b52065037634c8167077e128c06e817908261392042c085000d035e23d81b0805f3bdc070802e813f027c06b40f39b0a362432d8d8a81d711ec226827081c33bdc32d865d1e15027e04f80f281af18f407940d3a236361a068d10f1b4d033e2e085b5012103160998403000d02a622e8006813f05340a78d5a813705ac145400184f60cbc3e08001199d021e043800680831004020800681230ff41658006802f005c0314075872e001a031d0e3052100e61a580f8800f001c01c8090800f1c54003403981523714003809f0136001c031835f00721c6403a409b80c6001c4d2839f0135018e1af800703220e0c03140a98e32001e00380f50e1e091c00381310611027e38d8c0681371c645094091a1c62bea03fc99f137607a44d9405d85f60a8201cc07f01220d747e080390e2a302a01cc35d1f8245bc7b0838316fa017403180390c022eb201cc1610332083401c409186ba3f04123807f82fa185203acfc11551018e0318a5f0e320a4a031c0631b8a2982031c715052500e638a803916850176186871517b2017417d8ae480bb0c341af87191bf22f5a022cfb5008a17042df811480131c4c00487150335002638a8008808b436c75382d1038a0494176805d00c6100403f80750f520644022805d1d4e018c200807f05a2071409282ed0122026c530833904ba2fea04dc15501bd0246048871917ad02464fe819114ae14743c58bd1030a18ba03fcea700c6100402e82d100f20bb416082150e2a43f438782f30d3e091a022c07f0e261c54022407f9d4e018c200805d05a2071409282ed00ea3a9c031840100ba0b440e2812505da0a6c38d8bd502aa302203ac303061a0554113406385a214f202ecea705a20f341bc804080b7022c886809280a7039408c404580a6011412182bb03f1014e14e801703f21c3c188813104b5011600b829c8083398407083171b4500f60bc81c8805f3c1c32c8f08804b13f42048026803f007c0128487160500962fd85f9157d007e15a8ac30bfe2c4200ac1130c99002e1a791da8013067411f815d0a46058c004871d0dd60ddc0128631001600540dd801f0812140c0bb849501a606a423b80bb02d1007e8eb82c3000e0b8c0fc833b08be048a00ac0090e3a3a6c0ae8245063600f47ef82c3008a0cd41be400b833a002438e80251d361ab4054815d077212e45d083d9215a04f4266831b00160ccc1bf400b827a0ddc0b182d302f6042c3924009815206740ae852302c61ba41a982b900120dcc84d91f7026a042c04881a300160ee425c91eb050e0cc4844809b03b603140208388801706740ae800923ee02440d1909b027602a415c823f2152002c36e86d9093a0b2c1018309041608e410c811308ca388a005c009213604ec11f80a9033a0ae4854815d23ee02440d1810b026a039c1b980a30e1e14141a986e90a46058c00590950946139420784450396016c2f786290aae007c14381330662080c1848227061a08e410c81ff03ee0cd419284f10dce09e423284c68017002484d813b0152067415c90a902ba039c1b983530dd2148c25386cb05b2114c126920c801302a40ce82b90e1e1414374852302c60024204807f01ae02ec0bb800b034e04fa004c0a9033a0ae41a9815d0a4600541e186b1005e002410d80630172042c02e8423043a062c28d40158152067415c83530dd205742918163002a01d41dc84b900a647ac4628273013e04f40c38185050e0cc431d87250abd027e25c8129220d0056054819d057214142918135054a08dc531840f002901d6054819d05721c3c28286e902c6033c07580090d9240ec8fa8075030a04e42b380d080eb067411f908108a601d404f819e81d7067405482b901d60dd41e2809f041e09cc90640eb8152067415c80e3030a42a410786a4819f02a40ce82b90dba1b5402d91f5019e038c0c290a9220d033e0ae908105fd02a6054836f02ba0bfc06780a906e60dbc0b98e99047e057416d80eb21720c7c18a819d033e063413a419f863a35fc04281c6831b0c74137921d0032077404281e0819f02a40758377033a061c0c6871d0db2007c067418d847e057416d80eb217202a41b78373033a0bfc18e82bf031605bc1b08671061e09ba0b9c0a9030e02a42918423031640f2075c0a902ba148c1dc84b9030e108c25784790d8e0632054c19d0a4602a4021805102e603ac1dc91630712) (ReplayFast.packedGroup 6 0x145c00a804b00060d3c0c884ff1f5641f424c80e507720a0a040c19b00d600540258003032201fc0a280df010602046b2812d152e0bdc6c9408382563594045812f06d6020c8f889ee8107020c3008ad48117020404580830c022b8a045c60113f50206040808b135a0bc44d0408b810629dc1788a828103268c0418a7880ff1c540cd406b80060bfa00cc19b09760d3c00c8051017e0352025c19b0a82000c085819b0006012c28c834f09fe2c6c03580710c5e0672025c19b0a320d3c0fe819109fe058417f80931bae45e458d806b00e2114446f845309c2037c12b83310d0206a2021c71b033500ae38c819a8007066c38c8002802b15040cd40038336010c1a78ed5016613fc005800309be03a425b86b50921000e0cd834f0086448476a80a302c207f41b684310322037c001804b223a09b4871814d00fe00ac07b80150109012e01d812504c500ae0b58015840a076a001c19b01be1c541a784ff0086448476a80b30146002c0fe836d0322012c05a808121d2024c04587db02e601c4135826d043e18c406e80e100060054015812b22960b72015ca7b08ca29fa00ac19b097600540a782f903da05fc36586d5031a00ac3458ab2829f07e42328a98802b066c31884bb0256452c0f186cb0056308c0fc8015186103860cd84bb01ee03840a6c74d1ed61d2c0a68a7b15020a9c53f414d9ece181a06ec19b069e010c76a84ff001602d40458173043e024c25d807121d2037c0c880dd00fe03860a486cb0a9903760cd8043224213fc00580b5011605cc136829d069e3b5410f87db012612ec03890e9032202cc02580df02c2000c80184e100fe00ac11181e303da05340f5402b81ba079c32e8ecf0056122c72240b5833605840c881fd069e0db40219121016a0064020854701c206bc76a80b3009608bc13680df0312053c0fb817f14f62ab400a8a9883ef18041cf8bb6829f066c1a78ed502c211940fc814f036e0a041988eb11926139c5888a7f051a1a7a0d7d0eb036e0a0469483308313066c0fe834f0086448405a80190a8e064406f8eb100fd053e04f86cb05d60a041de820e81c3066c1a781fd03223b5489080b3009608bc13680e100f643ac054c16b0152018a00cc19b0976006205ac19b0086448427f800b069e3b540cd8191069e02cc025816103fa0db421884ff00b6024429c84bb016a087c070801b00ee11f413581b1088a166427286d70d860e82070c36d069e07f40b0820f050210aa05ad04f04c5012e1b681fd18ba012c112826304c20624747844d0b1e0242021c19b02c207f41b6834f0862064427f81f7001e02e4027804300a206bc11a920101c202d410086db018a12ec048814f079508060cd84b70d6a12bc06285b3040502d60cd81a5059212dc19884dd016a0314077c58504a503860cd80510086003c10081a501c212dc37082030a4216cc0774203833600747fb4201801e0b9c85b86b3033e1b1c0d1419f83361b3425d819e83ef0db41a78161040207da0f1c1ed03e2078c7214201869e05840be836d065240a411e41ff9f56066a0fbc17d20520ca417041f58336150402041af835e019430b866483cb1b6436d809e83c300cc19f81e303de35ca0ebc0c51bda353a0e5c547057e03120c4cfe10f1a08b20c2c191096a0ee42d580e301ce06140bd81cb001a39b40c4804d0301044623a8110839711e416f40a98152075a098c1cb18b1018e03189f10246286c0f0839f134d018e0988a1b0e32018a098c131142907860f281e1143907960318191133215f417d89b883c31c54031419d8022024c1fc838d21d21f6c37b845301be047438480fd0b01004604985d91bae0fbc0c886c70022037c0d9811c802317dc8248507215a43a423b8011036246320cdc19d002e066a02ec3fb0db2024200bc0170322017418041bb89fa3ab20b5c16902d60ad20dac1b5037507767968da702763ce20ebc2b502d60a720e7c15d0a8236ba0e6c4a90d8e01020e5cd27026634d2003c007039605740aa8d94800f3c446c880071e39072e6c681331e2907266d7813f1e81030e28b90bb01860b7a0e3c15d1e69071619c8337051106ee7a48f3d136e39520d6c1652389023e205808e82fb07f41b68e6708cd05ee204918d0fa617da0b9c36d03fa085a05ac517096e357a00ac0150eb202d20a4c1491e99039635483b92316076c3258f5e81af039401280d70565054601a819281f710dc07d414f9f56148207dc66f018901a64168090802f064400b405980e242aa019ce77000315040e280011ce60fb46b4805900ee00cc7378151029e38447188185214500ce02c81c91ce207140008e7307da35a401986d91cf215d408780690fe63e4c8288fe502f636fc20a81c507da35a40d68e311c66384436b84811cf901a602c8069000239cc36c8e79039239c42ba810f038a11342a28e7b0b3a05f202cc069039239c40e280011ce60fb46b480330db239e42ba810f1bd2016417487f501f6071436c8e790d9e1ffc8be40fb838a1b6473c81c91ce2000473983ed1ad201a408780fb037639ba034c1c5000239cc1f68d690db239e40fa81c680030724738810f0db20ecc04881cb000600043c68dbe80031b6473c841f00d202bc2a2800080d31b6473c90510f3a3fb42d081c51cbe01a40b941cb897207120e4c1c507e635a436e8e6f029e)) (q (ReplayFast.packedGroup 6 0x4057807d00ce3f240ae80871b0d0006057807d00ce3f2401986db005a057470b8409000e0f9400082130299019e057800700fa00cc36d8f99002a42ac062400183a20002019c0af0066019c077c0430421019e01980af000e00347cc80ef1f62009400a858502b6057405790bb1c2e0db403e80fb0d8e00ac08480890326070c03c80670c723e340c04109820e0424172415b902202ba019c02d02ba02bc03e800700663f248558f98805b02bc016814e8067056c01981ef03e236220aec0af1c2e1a6c196415b82b600ca057c08b015e02520adc2491afd055e00b8a53067201fc8b58bce81ef0fec07b4135802a0312024c049026a406a0aac23b046101168838045241904ce6c381331de1053e0068c5d03fd0536416808b04be02520a5c26906fd04fe1c18186827b01ec020413b82061e0c805804903fd04e670d8024826b1e0c012412f8d361392096cf5b03b205fa092c007087d03860038101058a35dc0708013001e0c4a08fcd8503e63bca08dc0370049046685481fe81f3011c07c410b806e0402070c42d1b9d035606a810b027e00547a440d581aa038479e410b81aa36ac070c01503910356070801501a903867d880e10232042c037800d009a046c80e8f508237003420480070426040208ccd3f1a1a1624129410b821604647988015038d046632a810b01c20f0c08c89b71fa63f3c716814b1cb504667e78f50821703846cf8db10b120ea42c491c900dd038607080151b5d038609980e10232046c32a8fb10215046e09983b31f62124c08d8d2d0049046e7e983a90aa606d208cc1331e91042e696810180de009402690b30aae154c15e40e182663cc206ac0d51e91034674684ab0281026e1a4809a804f005401381191f9e042a013c027002a024c6e780c4804f1a6c0138015006e1614337802b0db6189409285e51b9e024c08080e11f62139425180a901a1046600a80dd037207d2085c09301ed01d603a8f2c81f332d404540f783ba03dc6cd81351b4503de0ee813f02ba3ca2032c02900ca055a06bcded0fde02dc06b40f5815240bc15a40e9838a45aa072c00702ce3e02070cf1b1e2605746c940dd81ba3cb4794813d1e65037606e8f3902723d1a06ec13502aa3cfa06cc1850335035e0dd819a801b00340cd40118022066a06ac1cf0335032e065819a819f035c0cd40c982f6066a061c0c903350306868819a804b00940cd40b98306066a052c0a5033502d60e0819a803b00740cd40b386ce066a058c26503350256159819a81173de40cd408388fe066a040ced5033501e685f819a80df39b40cd406ba046066a034cf950335013e28b819a807b12d40cd40278a7e066a00cc4ff0335001e27e819a800b066c27f8b1a8007066c27f816103fa0d3c001806f1636001476a91210016083c003836d08620754140803d0662137484582c7042a006404080d9059900660cd84bb006d001e3d185530762033a002c19b09fe0d3c0378b1b00d6000c0fe800705fe001425d80190dbe01a2002c19b069e07f40b0809503aa06448528179000a05840fe836d069e10c408c8235052a02c42c780c4800f066c0c8806b00de40cc27f834f1636000c0fe8161000e042c1b6843103aa013c03c82d709f6083c01381cb0469009e0cd84ff02c2020401485e508fa009a040c5850b1a1b8203cc329000a05e417286c7006e100c1a7858f00c208d2027c19b0006001c08581d506da0644035806f206613fc1a78b1b03fa12ec00c804f0652067c172404f8336000c035882d06da13fc1a7806f163607f40b0817d09f602e40278083046a41840484007833613fc1a7806f163601ac00181fd00f212ec00c882d0102001c06787a2810333c4625813b19dd001e0cd836d09fe0d3c0378b1b000607f40b084fb02fa083c041804f046a4184003407983360644035806f206613fc1a78b1b01be000c0fe816100f2146485d882d06da10c485281cb045a08d47de825109a611540be85e503b6068a03cc1a90b7e1e8c67a82d680df0b6c0cd800300de01e40e982ff069e064476a854100c101ae0cd8003069e064427f806b1daa44840058e850102074c03c82ff096e0182040c19b0102137c3d185530b6a03e2040d0bb00fa137a035c2db00d604840cd816103220d3c001806b041e020c1278517010212dc0fe804f046a022c12580c109ba1bb406184ad0952480416880ef0dc1022e0cd84b70a2e02047de825105aa135422a4083869e07f408f40818b7e1ad43d1406b8006006c23c80ff00d61e8c35a819b0a2e12dc256406b8336145c2df85c109650186852809e80970ee41fc400383360054025806b01061c6c89080610102000c085808b016602a478d40b38d8e141a045c19b09fe002c89080c500820ee41d54083833601ac04584dd0dda1bbc01b81db0192020a045c19b000606441d6819b0102145c00a8003069e07f40b080f502360cc40458083833601ac02580150102145c25686c7069e07f40c890a5010603140d181cb02b5022e030834f03fa040c08f82571b7101860cd80810a2e01ac00a804b00060d3c0fe819102c2022c03080f5023602cc1988255016a040c08f40b5833613fc0b0844b05bd02ce0cd80030322012c00a806b0102022c03084dd0b0d022e0cd851709fe058404f91b908f2180c0e6408383360644852819b0102) (ReplayFast.packedGroup 6 0x17636886c7002a02cc06081db215a01ec068403b8bb217540bc802b00ba01ec0ff800d1f620094083847d0aca043c077803a824f310414740438bb217540bc803103b6103c7d8812e8027010c009401f8d36007a091c04302a901ae34d806a81cb1a6c072411f8d360732003c169000d02160428006814f029c00341198d364762082c0430209036e06d8006822b1a6c0bb410f8086120a085c69b064d042634d81fa82071a6c8f541018f16001a076c0ed000d03ee74f800681eb202400340f1a1ca001a077c0431f1903ae34d867a81c7119400340e180862fb206bc043186103360218b9a8197010c61140c98086189a05bc0430ca502d6021862a815f03c400340a9808607e2052c04316ad028e0218b588133010c5364091808629ba047c0430569021e043802b21c60e7c0574087808601fc55a802b1b8a2aca031c16100c501d60b0808680cf0e0c7e08a7080c70664001400f80a20792003c02b037e010c14e800700c6003c8b4876710520a9c19c807f22d628e2007c00f21c6265a007c07f00ce371400b806702c226ac00780750122037a03ac043053a07a48e3812b070227e4503816d13b206644f5400f808600540038063015201d402180071fa6049c1d5800b001d019e51c80671f81021e733800280cf005c04c4053887a023c034400780fe001a01dc0b7052a021c01140078076001c065820d06be47c44e4403b800e032c1af8123026d001e18082ed05ea010c00380a30326448405f90f501ae07fc30880a5016a1104064854b0185001e34d80a3002a001c0b180170812036405884f708ee11e409d80cd05da038401d808b01c6069c033805281c3010c139920d099e01b40338fe6819b032c1af8d83002e00044cb40cb8056032c0518017133a06840c786051411032e04c80cd0326158451c80991f81028e0de80e1144a11d407589ad01de028c4ce856121ea28e42f780cb103a10e2051c0e1144a028c0de40ef8702276a075c017133a028e088839503fe003405185ef20f600ac51c40e1805600046e289c281bb0e8c00640d782c200040018199136903561a59096819f1a6c1948470817b10940ff40598086016201ec03d130102e61fc80dc809700f402540b3800e14da057c0431621021e0b280868143010c13b400b8032002a04ec04304e9026e00a86e081330d741af89ac812700ac04c4055802e058c02a40578126369a02ac05700a902660a3833b1ec22f7a02bc35f00c601fc021802b075e29a415a8c1b21ca2d248eb8199177101561bf91f11ec20ce40e28a4f03322962029c09508121a6c2288007008203dc2d78589009200a437d843e809f375c0d9404d803201c458d4039803200e2013c03d11bd004e13b800304e9002600483b9040d002636d8009002a024c020400f8056009c2e280d48013005402780070db6013409880c50012014c21b842d0d3613dc0598013001e457a029c009009e013436d8015018a04c4085404f802a1b6c02680c500121952026c0090db600542d3807102a642a482c81ff008600ac290819501e900ee00383c3078a060414a80bd087d007e27084e309b610d4531804d0139002602186db003e013c00a8007012604c4062803700120f1401283c308f211dc251803b00a6371c044804d032642cc84d90308077102400380c508aa012483e803b04ee0112024c04d0141007e0498043004e035436d8015018a38dc054802b00920bf485d80550646007a024c6db05fe015c13b827523ee012202bc0d5002a031471b80a900ae04a400f409186d602e2043c6ed08f6009203ec073011501ae0d2814300d606b203bc01501b9019e023811880cb02fc01d405984ee047202bc11f021d01260018192807f013c4c083c102f20d0a01dc00700520a5477540338442087c21e4001806600ec01f800f077a42cc019803b007e01dc03c85a701de003c1de804900a60f1c01683c50002165c394810080a7163c13e40498aae42ca01fc69b006600ec0778409000e01241dd83a3074a00fc02b827504ee01642b28569022a19ec746805280b300a414a820480af00ec01980ef00920eec0168ce1004a015c081810707ca169c8834057807600cc0778049074a0f9400085a71d8a075c0c080570822064a01fc03b006603bc02483e50b4e000402c803f0c36075a01fc69b006600ec07780490002169c02c83a50812001c67083bb074600fc33d802d004a19fc746802301ae353a01fc03f035619da02cc03b006603bc02483bb005a001c1d283a3081219cc3368dc700f202647d88023004a11ec075806504dd012601b80330076169c00a8131004a012402c810122be004c6bb40598946010c13a827721360542024c037007600cc204869b000e3384024821301c10126019803b0b4e01160998efc807700cc0038f9900b204d40a780071f32003401980010b6619bc36d8ff707de00ec0f04033800e022c04a8045001a3e6401984d10f1a0172022c015011637240038fb1012a022c00080410cd21b442c485af0bba05e403f86db074a033c13a83ff0ca607846e385eb1be6151c06b90f1032601240c580e3013500ce04580071f321e34048400182ba338405785c100ce0004016c179074600da000c0af005a385c2e0803300fa019c7e483a500023ed484d802502ba02bc70b807d0326057c0818044805b))) (q (q (ReplayFast.packedGroup 5 0x314009804b009d0046009807f0bb217540bc801b002a00ac07b86c70db60044011917921d240142b980530106002c76d80b5032a0d42008c01501c6004402980928037004c2ec85d502f201fc00c801507de0074071801b01260c0402980d2803b005436d83ef0032376400dc6d107de00740a281b7020e010a009c007002a021402b400983260054043802f0012004c06280bd0171004e0048015006a004c2d380a10089004e07c80408013006c01880290012004c1de842d02c20064019802107d200548c583bb005a009423e90d901d6026a019c42d086e0e8c1d283e9002a00ac0b08019007e00e408c809b067a04240168611027202840194013802a00c40628071215607fa004c009003600543658029006200ac00982ff006e043c01e8049017610dc02d40499de200640408dd503be02bc70b81ff20fa06c41f480f2807b3bc40b791ff01da375422680af01e500de1a780bf2242000c026844101d9002600d801500121b54014803100563ad402d83a3006e020c73f8117007a043c1de815f013a023201ec47d007a1442014c029060100de1a58019214a02fc2178ded02160ac2014c02b00fe058400c82ed0052155c2b290f500de05d4852913f208e00dc04d840901d500de02f916b0c6500a6018801b01ba00541dd80290166102c1f48061024900ce00a84ce80630054020838d0fb6022a017c015010e064c00d86db0d8e1b4401785d90baa00c425780df00b2047405f912100ca0274001827f0532049c019403187de0f9c0ff801500361b6c030402f802a021c0c9801b0d8e001c011802f083a02f2017c0870326006c00a80070db63762011c149095e037a00dc161003600dc011802f002a00c403b8421008100c60b0811b09b600c420e806d215201a2018c015005e00ac07b8035012a022c31c8073009201ba017c03702c200bc0db84a3004900be01b8023820e009200dc0150056006c01180ff020e448402e80c500820e8c0358145007a017c0178030807b058400c86ef007900be064802e8063058404d82a9004900be36a8031014200a42dc802e80d700548c5405d9bae008a01ec40b025d008e00a801b0076050c01183b91c25008e01d80c5008200f41d284a3005a0394011403b80da04f200dc0150db61b442ec85d500760f9c1fa83a50036047c081810700ca02846f9807d02820354090920c803700ec2ea85d902f21b44363805d00363a34086806a80bb17542ec8179028a014c01d83f5002a398c06d4053813a01d4050403b80a6013c01d40538baa17640bc86d10d8e00ac00c801500ba01ec068829503b6014c2058115011101ee1e0806d01ed) (ReplayFast.packedGroup 4 0x2c406c80df000201fc0e2916b001a2b1c000807f002e290c015800101e22c4a006c0a30122035c07d80cb0bde04441ca800c801f01fc0078339002245ac19c802b0026459c5ce401386720404009829706fd004e0008fdf15a5004601583e301ae3f7c066400f8006005c0ac802b00ce000c015801721c63714520400b811e029404c80ab22aa0d7c03f8104801306645e7400781221814070400597de0d640334003a1da00540028009010e000c00380850756011c6d3400383260024002800b000617641fa800f0761000e0048005010e064c005807f002a00ac001816f02e241a4028809b0762155c2a985550026004404e40138fde3bc409180e3012e052a008c01500221afc03180a080071fbc00c807f02c2005404f84cf008e16042a78e850aae154c2aa809b055e004435f8197010202740019037118a298c00f80ce8023009c1858259016d002e03f8015001600ec06180110b26026c00980fd0282375c8c540138136005401d86b50286375c00a920d0142018c04e40118b020ec48c581a4801700541f383f500224834050800b0159004600a83f507ce014405640058326002400a80870022004c00280b9018a01c402d90b10016028426740058022005417686d501720314038805b216200140058333014204b2009c011002a)) (q (ReplayFast.packedGroup 2 0x1fc00b8163001a001c00291d70011001e03f8163000e06648eb8010800f01fc1da80071ac2296a003c101000d00465dc8a55020202a2006c01721c600ac1af813e8003000c007807f06e6039c0b180010162022c03c802b0776192c006801105ba45ac19a833b02ad00461428112801b000c00780170056) (ReplayFast.packedGroup 1 0xc007800100fe005c0028055005603a405380b5018e04146ef80e3014603d400540058056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27543 : (runProg 6 (evenMask 217) (s27543,get4 s27543 0) p27543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h32 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128 h160
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z4843 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),Z5779,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2755,(R (R Z7111 u24 24) u44 44),Z2755,Z2755⟩⟩,⟨⟨Z141,Z4152,Z141,Z141⟩,⟨(R u93 Z1292 93),(R Z5206 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7512,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4416,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5386 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R Z6538 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3228,(R (R Z7669 u24 24) u44 44),Z3228,Z3228⟩⟩,⟨⟨(R Z747 u16 16),Z4702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64) u160 160),Z5555,(R (R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64) u160 160)⟩,⟨(R u49 Z2531 49),(R Z6819 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R (R Z4885 u72 72) u106 106),Z1134,Z1134⟩,⟨Z1940,(R Z5848 u106 106),Z1940,Z1940⟩,⟨Z2779,(R (R Z7231 u24 24) u44 44),Z2779,Z2779⟩⟩,⟨⟨Z244,(R Z4227 u106 106),Z244,Z244⟩,⟨Z1347,Z5256,Z1347,Z1347⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨Z3015,Z7535,Z3015,Z3015⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4467,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1491 93),Z5430,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6588,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,(R Z7714 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4771 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z6848 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3995 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R Z5086 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u103 Z2819 103),Z7323,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4280 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1383,(R Z5321 u84 84),Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6396,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7570 u24 24) u104 104),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4576,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z5471,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6660,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3373,(R Z7777 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4795 u72 72) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6948,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4035 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,Z5156,Z1195,Z1195⟩,⟨Z2044,Z6012,Z2044,Z2044⟩,⟨(R (R Z2865 u24 24) u64 64),Z7490,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z343,Z4355,Z343,Z343⟩,⟨Z1407,(R Z5350 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R (R Z6466 u24 24) u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3102 124),(R Z7638 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4656 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6770,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨Z988,(R Z4816 u72 72),Z988,Z988⟩,⟨Z1837,Z5679,Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z7017 u44 44),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,(R Z4848 u72 72),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5785,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z7165,Z2763,Z2763⟩⟩,⟨⟨Z164,Z4176,Z164,Z164⟩,⟨Z1307,Z5218,Z1307,Z1307⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨Z2952,Z7516,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),(R Z5406 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,(R Z6544 u44 44),Z2382,Z2382⟩,⟨(R u128 Z3242 128),(R Z7674 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4708,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6823 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R Z4890 u72 72),Z1139,Z1139⟩,⟨Z1946,Z5859,Z1946,Z1946⟩,⟨Z2783,(R Z7267 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z263,Z4240,Z263,Z263⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨Z2236,Z6276,Z2236,Z2236⟩,⟨(R u124 Z3028 124),(R Z7541 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4498,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5437,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R (R Z6604 u44 44) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,(R Z7734 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4778 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u106 106),Z5608,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),(R Z6857 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4004 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),Z5101,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5984 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),(R (R Z7335 u24 24) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4300 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1389,(R Z5328 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2312 45),Z6416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7580 u104 104),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4588,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),Z5480,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6680,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3385,(R (R Z7798 u44 44) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z953,(R Z4800 u72 72),Z953,Z953⟩,⟨Z1811,Z5645,Z1811,Z1811⟩,⟨Z2651,(R Z6952 u44 44),Z2651,Z2651⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4044 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z5164,Z1199,Z1199⟩,⟨Z2048,Z6036,Z2048,Z2048⟩,⟨(R u128 Z2871 128),(R Z7494 u44 44),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4366,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1411,(R Z5358 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z6480 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7645 u24 24) u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,(R Z4668 u106 106),Z671,Z671⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z6794 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩,⟨⟨Z997,(R Z4822 u72 72),Z997,Z997⟩,⟨Z1848,Z5701,Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R Z7083 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z4864 u72 72),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5803,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,(R Z7203 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4187,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨(R Z2212 u44 44),(R Z6204 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2973 124),(R Z7524 u44 44),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4450,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1476 29),(R Z5413 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z6560,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3292 128),(R Z7689 u104 104),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4719,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5573,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6831 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R Z4896 u72 72),Z1144,Z1144⟩,⟨Z1960,Z5871,Z1960,Z1960⟩,⟨Z2787,(R Z7308 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z272,Z4252,Z272,Z272⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨(R u124 Z3033 124),(R Z7546 u44 44),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z538,Z4511,Z538,Z538⟩,⟨(R u93 Z1499 93),Z5445,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6620 u104 104),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3335,(R Z7743 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R Z4785 u72 72) u84 84),Z906,Z906⟩,⟨(R Z1763 u106 106),Z5619,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4016 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,Z5123,Z1180,Z1180⟩,⟨(R (R u103 Z2025 103) u104 104),Z5993,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7346 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z308,(R Z4310 u84 84),Z308,Z308⟩,⟨Z1394,(R Z5338 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7605 u44 44) u104 104),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4600,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1535 93),Z5497,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,(R Z7818 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z962,(R (R Z4806 u72 72) u106 106),Z962,Z962⟩,⟨Z1821,Z5663,Z1821,Z1821⟩,⟨(R u124 Z2659 124),(R Z6971 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5192,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2052 u39 39),Z6064,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2879,(R Z7502 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z366,Z4387,Z366,Z366⟩,⟨(R u12 Z1416 12),(R Z5373 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,(R (R (R Z7660 u24 24) u44 44) u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z709 80),Z4676,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),Z5528,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z1004,(R Z4829 u72 72),Z1004,Z1004⟩,⟨Z1858,Z5756,Z1858,Z1858⟩,⟨Z2736,(R Z7087 u104 104),Z2736,Z2736⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R Z4872 u72 72),Z1128,Z1128⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨Z2774,Z7209,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z4215,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R u124 Z2987 124),(R Z7531 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z502,Z4462,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5425,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6574 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7699,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4759 u72 72),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1729,Z5582,Z1729,Z1729⟩,⟨Z2574,(R Z6840 u104 104),Z2574,Z2574⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R Z4903 u72 72),Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2809,(R Z7313 u44 44),Z2809,Z2809⟩⟩,⟨⟨Z290,(R Z4268 u84 84),Z290,Z290⟩,⟨Z1369,(R Z5314 u84 84),Z1369,Z1369⟩,⟨(R u124 Z2276 124),Z6378,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3041,Z7553,Z3041,Z3041⟩⟩,⟨⟨Z555,Z4567,Z555,Z555⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5452,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u80 Z2468 80),(R Z6636 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3352,(R (R Z7769 u44 44) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z928,(R (R Z4790 u72 72) u84 84),Z928,Z928⟩,⟨(R u103 Z1796 103),Z5624,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),Z6903,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4028 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5129,Z1184,Z1184⟩,⟨(R u103 Z2029 103),(R Z6002 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R Z7380 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R Z325 u39 39),(R Z4343 u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1402,(R Z5343 u84 84),Z1402,Z1402⟩,⟨(R u109 Z2321 109),(R Z6452 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7634 u24 24),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4619,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5505,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2509 113),(R Z6756 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,Z7835,Z3433,Z3433⟩⟩,⟨⟨(R Z983 u84 84),(R Z4811 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,Z5671,Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R Z6985 u44 44),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5196 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6080,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7506 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4400,Z406,Z406⟩,⟨(R u12 Z1427 12),(R Z5380 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2338 45),Z6516,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3195 128),(R (R Z7664 u24 24) u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4688,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R u32 (R (R Z1627 u16 16) u24 24) 32) u160 160),Z5546,(R (R u32 (R (R Z1627 u16 16) u24 24) 32) u160 160),(R (R u32 (R (R Z1627 u16 16) u24 24) 32) u160 160)⟩,⟨(R u49 Z2527 49),(R Z6810 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨(R u29 Z1044 29),(R Z4836 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u104 104),(R Z5769 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,Z7091,Z2748,Z2748⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R Z4844 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),Z5781,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2756,(R Z7120 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z158 12),Z4155,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 Z1293 93),(R Z5207 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),Z6132,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2939 113),Z7513,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4418,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R Z5388 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),(R Z6540 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3229,(R (R Z7670 u24 24) u44 44),Z3229,Z3229⟩⟩,⟨⟨(R Z748 u16 16),Z4703,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64) u160 160),Z5557,(R (R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64) u160 160)⟩,⟨(R u49 Z2532 49),(R Z6820 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R (R Z4887 u72 72) u106 106),Z1135,Z1135⟩,⟨Z1941,(R Z5849 u106 106),Z1941,Z1941⟩,⟨Z2780,(R Z7240 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z247,(R Z4228 u106 106),Z247,Z247⟩,⟨Z1348,Z5257,Z1348,Z1348⟩,⟨Z2230,(R Z6264 u104 104),Z2230,Z2230⟩,⟨Z3018,Z7537,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4487 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),Z5431,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6592,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z7716 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4772 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,Z5594,Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R Z6849 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),(R Z5087 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1976 u104 104),Z5976,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,Z7326,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4288 u84 84) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1384,(R Z5323 u84 84),Z1384,Z1384⟩,⟨(R u45 Z2302 45),(R Z6404 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3081 124),(R (R Z7571 u24 24) u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4583,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),Z5472,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7779 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4797 u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1808 103),Z5639,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z6949,Z2628,Z2628⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4036 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z5158 u106 106),Z1196,Z1196⟩,⟨Z2045,Z6016,Z2045,Z2045⟩,⟨Z2867,Z7491,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z344 103),Z4356,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1408,(R Z5351 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R (R Z6468 u24 24) u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z7641 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4659 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5517,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6771 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨Z991,(R Z4817 u72 72),Z991,Z991⟩,⟨(R Z1840 u44 44),Z5694,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2708 113),Z7029,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3843,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z4859 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5788,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z7174,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4182,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1315,Z5220,Z1315,Z1315⟩,⟨Z2209,Z6192,Z2209,Z2209⟩,⟨Z2965,Z7517,Z2965,Z2965⟩⟩,⟨⟨Z455,(R Z4442 u106 106),Z455,Z455⟩,⟨(R u29 Z1473 29),(R Z5407 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3246 128),(R Z7678 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4715,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5568 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6825 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1140,(R Z4892 u72 72),Z1140,Z1140⟩,⟨Z1948,Z5864,Z1948,Z1948⟩,⟨Z2784,(R Z7272 u44 44),Z2784,Z2784⟩⟩,⟨⟨Z267,Z4247,Z267,Z267⟩,⟨Z1355,Z5281,Z1355,Z1355⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨(R u124 Z3029 124),(R Z7542 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4500,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1496 93),Z5439,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6608 u104 104),Z2435,Z2435⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4782 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u106 106),Z5612,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),(R Z6858 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1175,Z5102,Z1175,Z1175⟩,⟨(R u103 Z2021 103),Z5988,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),(R (R Z7336 u24 24) u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z300,(R Z4306 u84 84),Z300,Z300⟩,⟨Z1390,(R Z5330 u84 84),Z1390,Z1390⟩,⟨(R u109 Z2313 109),(R Z6420 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7581 u44 44),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4595 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1532 93),(R Z5488 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6681,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3392,(R (R Z7799 u44 44) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z958,(R Z4801 u72 72),Z958,Z958⟩,⟨Z1815,Z5648,Z1815,Z1815⟩,⟨(R Z2652 u60 60),Z6953,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4046 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R Z5176 u106 106),Z1200,Z1200⟩,⟨Z2049,Z6052,Z2049,Z2049⟩,⟨Z2873,Z7495,Z2873,Z2873⟩⟩,⟨⟨Z354,Z4367,Z354,Z354⟩,⟨Z1412,(R Z5359 u84 84),Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R Z6484 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7646 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4670 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),Z5523,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨Z998,(R Z4824 u72 72),Z998,Z998⟩,⟨Z1852,Z5703,Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z7084,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z4866 u72 72),Z1124,Z1124⟩,⟨(R u109 Z1917 109),Z5806,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2771,Z7205,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4190 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1330,Z5233,Z1330,Z1330⟩,⟨Z2217,(R Z6208 u44 44),Z2217,Z2217⟩,⟨(R u124 Z2976 124),Z7525,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4451,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1483 29),(R Z5417 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7690 u44 44),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4730,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6832 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R Z4897 u72 72),Z1145,Z1145⟩,⟨Z1967,Z5874,Z1967,Z1967⟩,⟨Z2791,Z7310,Z2791,Z2791⟩⟩,⟨⟨Z281,(R Z4253 u84 84),Z281,Z281⟩,⟨Z1359,Z5308,Z1359,Z1359⟩,⟨Z2241,(R Z6370 u104 104),Z2241,Z2241⟩,⟨(R u124 Z3034 124),(R Z7547 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z550,Z4556,Z550,Z550⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6624 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R Z7748 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z907,(R (R Z4786 u72 72) u84 84),Z907,Z907⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6876,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4023 u72 72) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R (R u103 Z2026 103) u104 104),Z5996,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R (R Z7370 u44 44) u104 104),Z2835,Z2835⟩⟩,⟨⟨Z314,(R Z4312 u84 84),Z314,Z314⟩,⟨Z1395,(R Z5339 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6432,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7606 u104 104),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4603,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1536 93),Z5498,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7821 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z979,(R Z4807 u72 72),Z979,Z979⟩,⟨Z1822,Z5667,Z1822,Z1822⟩,⟨Z2660,(R (R Z6974 u24 24) u104 104),Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5193 u84 84),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2053 u39 39),(R Z6072 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2881 128),(R Z7503 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4388,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u32 Z1418 32),(R (R Z5375 u84 84) u106 106),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 Z2335 45),(R Z6504 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R (R Z7661 u24 24) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4679,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),Z5530,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R Z6806 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨Z1005,(R (R Z4831 u72 72) u106 106),Z1005,Z1005⟩,⟨Z1859,Z5757,Z1859,Z1859⟩,⟨Z2737,(R Z7088 u44 44),Z2737,Z2737⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R Z4874 u72 72),Z1131,Z1131⟩,⟨Z1934,Z5816,Z1934,Z1934⟩,⟨Z2776,Z7210,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4216,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,Z5243,Z1342,Z1342⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R Z2997 u106 106),(R Z7532 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4463,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),Z5426,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6576 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7705 u44 44) u104 104),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4762 u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1730,Z5583,Z1730,Z1730⟩,⟨Z2575,(R Z6841 u44 44),Z2575,Z2575⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z5960,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2810 u39 39),Z7314,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z291,(R Z4275 u84 84),Z291,Z291⟩,⟨Z1370,(R Z5315 u84 84),Z1370,Z1370⟩,⟨(R u124 Z2285 124),Z6380,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3043,Z7554,Z3043,Z3043⟩⟩,⟨⟨Z556,Z4568,Z556,Z556⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5453,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6644 u44 44),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3357,(R Z7770 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z929,(R (R (R Z4792 u72 72) u84 84) u106 106),Z929,Z929⟩,⟨(R u103 Z1797 103),(R Z5634 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2614 113),Z6918,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4030 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,Z5137,Z1187,Z1187⟩,⟨Z2041,(R Z6004 u44 44),Z2041,Z2041⟩,⟨Z2846,Z7383,Z2846,Z2846⟩⟩,⟨⟨Z340,Z4347,Z340,Z340⟩,⟨Z1403,(R Z5346 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z6456 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7635 u24 24) u104 104),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4620,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5508,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2510 113),(R Z6757 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,Z7844,Z3434,Z3434⟩⟩,⟨⟨(R Z984 u84 84),(R Z4812 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,(R Z5673 u106 106),Z1830,Z1830⟩,⟨(R u124 Z2671 124),(R Z6994 u44 44),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z5199 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z6084,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R Z7508 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4407,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R u12 Z1430 12) 32),(R Z5381 u84 84),(R u32 (R u12 Z1430 12) 32),(R u32 (R u12 Z1430 12) 32)⟩,⟨(R u45 Z2339 45),Z6524,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,(R (R Z7665 u24 24) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z722,Z4691,Z722,Z722⟩,⟨(R (R (R u32 (R Z1628 u24 24) 32) u64 64) u160 160),Z5547,(R (R (R u32 (R Z1628 u24 24) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u24 24) 32) u64 64) u160 160)⟩,⟨(R u49 Z2528 49),(R Z6811 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R u29 Z1057 29),(R Z4837 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u104 104),(R Z5773 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,Z7093,Z2749,Z2749⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),(R Z4845 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨Z2757,(R Z7121 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z159 12),(R Z4163 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2158 u44 44),(R Z6140 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2942,(R Z7514 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4419,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R Z5389 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R Z6541 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3234 u64 64),(R (R Z7671 u24 24) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4704,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6821 u24 24) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z4888 u72 72) u106 106),Z1137,Z1137⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨Z2781,(R Z7241 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z261,Z4231,Z261,Z261⟩,⟨Z1350,Z5268,Z1350,Z1350⟩,⟨Z2231,(R Z6268 u44 44),Z2231,Z2231⟩,⟨(R Z3021 u60 60),(R (R Z7539 u44 44) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6596,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3320,Z7725,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,Z5596,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4000 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1171 u24 24),Z5097,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2015 103),Z5978,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2821 103),Z7327,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4294 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,(R Z5325 u84 84),Z1385,Z1385⟩,⟨(R u45 Z2303 45),Z6408,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),(R Z7572 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4584,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5474 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),Z6668,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,Z7789,Z3382,Z3382⟩⟩,⟨⟨Z936,(R (R Z4798 u72 72) u84 84),Z936,Z936⟩,⟨(R u103 Z1809 103),Z5642,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2649 u60 60),Z6950,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4042 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z5159,Z1197,Z1197⟩,⟨Z2046,Z6020,Z2046,Z2046⟩,⟨(R u128 Z2868 128),Z7492,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u103 Z345 103),Z4362,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1409,(R Z5353 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2328 109),(R Z6472 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7643 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4660 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5519,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z6772 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨Z992,(R (R Z4819 u72 72) u106 106),Z992,Z992⟩,⟨Z1846,Z5697,Z1846,Z1846⟩,⟨(R u113 Z2713 113),Z7054,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R (R Z4861 u72 72) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5800 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z7180 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4183,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1321,Z5222,Z1321,Z1321⟩,⟨(R Z2210 u44 44),Z6193,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2968 u60 60),Z7522,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z459,(R Z4443 u106 106),Z459,Z459⟩,⟨(R u29 Z1474 29),(R Z5410 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,(R Z7680 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z760 80),Z4716,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6829,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,(R Z4893 u72 72),Z1142,Z1142⟩,⟨Z1956,Z5865,Z1956,Z1956⟩,⟨Z2785,Z7278,Z2785,Z2785⟩⟩,⟨⟨Z268,Z4250,Z268,Z268⟩,⟨Z1356,Z5283,Z1356,Z1356⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨(R u124 Z3031 124),(R Z7543 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4506,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),Z5441,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6612 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3331,(R (R Z7741 u44 44) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4783 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z6863 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1178,Z5114,Z1178,Z1178⟩,⟨(R u103 Z2022 103),Z5989,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),(R Z7341 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z303,(R Z4307 u84 84),Z303,Z303⟩,⟨Z1391,(R Z5331 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2314 109),(R Z6424 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3086 124),Z7582,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4596 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1533 93),(R Z5492 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3393,(R (R Z7801 u44 44) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z959,(R Z4803 u72 72),Z959,Z959⟩,⟨Z1818,Z5649,Z1818,Z1818⟩,⟨(R Z2653 u60 60),Z6954,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4047 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,Z5188,Z1231,Z1231⟩,⟨Z2050,(R Z6056 u24 24),Z2050,Z2050⟩,⟨(R u128 Z2875 128),Z7496,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z357,Z4374,Z357,Z357⟩,⟨Z1413,(R Z5361 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R Z6488 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7653 u24 24) u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4671 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z6798 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨Z999,(R Z4825 u72 72),Z999,Z999⟩,⟨Z1853,Z5704,Z1853,Z1853⟩,⟨Z2731,Z7085,Z2731,Z2731⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z4869 u72 72) u106 106),Z1125,Z1125⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨Z2772,(R Z7207 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4196,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1335,Z5234,Z1335,Z1335⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨(R u124 Z2983 124),Z7526,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z478,Z4452,Z478,Z478⟩,⟨(R u93 Z1484 93),Z5418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R Z6572 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7691,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4731,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R Z4899 u72 72),Z1146,Z1146⟩,⟨Z1968,(R Z5922 u104 104),Z1968,Z1968⟩,⟨Z2796,Z7311,Z2796,Z2796⟩⟩,⟨⟨Z282,(R Z4262 u84 84),Z282,Z282⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨Z2273,(R Z6372 u104 104),Z2273,Z2273⟩,⟨(R u124 Z3035 124),(R Z7548 u44 44),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z551,(R Z4563 u106 106),Z551,Z551⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5449,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6630 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3341,(R Z7749 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z926,(R (R Z4787 u72 72) u84 84),Z926,Z926⟩,⟨(R Z1788 u39 39),Z5621,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z6887,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3660⟩⟩,⟨⟨⟨Z87,(R (R Z4024 u72 72) u106 106),Z87,Z87⟩,⟨Z1182,Z5126,Z1182,Z1182⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z7372 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z322 u39 39),Z4315,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1400,(R Z5340 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7612 u44 44),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4604,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1552 u96 96),Z5501,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2507 113),(R Z6719 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3410,(R Z7825 u44 44),Z3410,Z3410⟩⟩,⟨⟨Z980,(R Z4808 u72 72),Z980,Z980⟩,⟨Z1824,Z5668,Z1824,Z1824⟩,⟨(R u124 Z2662 124),(R (R Z6975 u24 24) u44 44),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z5194 u84 84),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2084 45),(R Z6074 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2884 128),(R (R Z7504 u24 24) u104 104),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4396 u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u32 (R u12 Z1419 12) 32),(R Z5377 u84 84),(R u32 (R u12 Z1419 12) 32),(R u32 (R u12 Z1419 12) 32)⟩,⟨(R u45 Z2336 45),(R Z6508 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),(R (R Z7662 u24 24) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4680,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1594 93),Z5531,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨Z1009,(R Z4833 u72 72),Z1009,Z1009⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨Z2742,Z7089,Z2742,Z2742⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R Z4875 u72 72),Z1132,Z1132⟩,⟨Z1936,(R Z5838 u106 106),Z1936,Z1936⟩,⟨Z2777,(R Z7220 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z4219,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,Z5249,Z1344,Z1344⟩,⟨Z2224,Z6252,Z2224,Z2224⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4465,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),Z5427,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6580,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7706 u104 104),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4767 u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1733,Z5586,Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3991 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1165,(R Z5075 u84 84),Z1165,Z1165⟩,⟨(R Z1973 u104 104),Z5964,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2816 103),Z7315,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z292,(R Z4276 u84 84),Z292,Z292⟩,⟨Z1378,(R Z5317 u84 84),Z1378,Z1378⟩,⟨(R (R Z2290 u76 76) u106 106),Z6388,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3044,Z7559,Z3044,Z3044⟩⟩,⟨⟨Z557,Z4572,Z557,Z557⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),(R Z6648 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3359,(R Z7771 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4793 u72 72) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5636 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4031 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z5152,Z1190,Z1190⟩,⟨Z2042,Z6006,Z2042,Z2042⟩,⟨Z2852,Z7390,Z2852,Z2852⟩⟩,⟨⟨(R u103 Z341 103),Z4348,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1404,(R Z5347 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z6460 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7636 u24 24) u44 44),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4651 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z5514 u106 106),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2511 113),Z6761,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7846,Z3451,Z3451⟩⟩,⟨⟨(R Z985 u84 84),(R Z4813 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z5676,Z1831,Z1831⟩,⟨(R Z2677 u84 84),(R (R Z7009 u44 44) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5201 u84 84) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z6092,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),(R Z7509 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,Z4408,Z429,Z429⟩,⟨(R u124 Z1443 124),(R (R Z5383 u84 84) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2357 109),Z6533,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R (R Z7667 u24 24) u44 44),Z3209,Z3209⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R (R (R u32 (R Z1629 u16 16) 32) u64 64) u160 160),Z5549,(R (R (R u32 (R Z1629 u16 16) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u16 16) 32) u64 64) u160 160)⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3527⟩,⟨⟨(R u93 Z1070 93),(R Z4839 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),Z5774,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,(R Z7107 u24 24),Z2750,Z2750⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,(R Z4847 u72 72),Z1091,Z1091⟩,⟨(R u45 Z1880 45),Z5784,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,(R (R Z7145 u44 44) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z161 12),(R Z4164 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨(R Z2159 u44 44),Z6148,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,(R Z7515 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2381 u106 106),(R Z6542 u44 44),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R Z3235 u64 64),(R Z7673 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4707,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6822 u24 24) u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R Z4889 u72 72),Z1138,Z1138⟩,⟨Z1945,Z5855,Z1945,Z1945⟩,⟨Z2782,(R (R Z7265 u44 44) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z262,Z4239,Z262,Z262⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨(R Z3023 u60 60),(R Z7540 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4496,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1494 93),(R Z5436 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6602 u44 44) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,(R Z7733 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4775 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5597,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z6856 u44 44) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4002 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1172 u24 24),Z5100,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2016 103),Z5980,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),(R Z7332 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4296 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,(R Z5326 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2310 45),Z6412,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7576 u24 24),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4587,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),Z5479,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z6676,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3384,(R (R Z7797 u44 44) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z941,(R Z4799 u72 72),Z941,Z941⟩,⟨(R u103 Z1810 103),Z5643,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2650 u60 60),(R Z6951 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4043 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z5163,Z1198,Z1198⟩,⟨Z2047,Z6024,Z2047,Z2047⟩,⟨Z2870,(R Z7493 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u103 Z346 103),Z4364,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1410,(R Z5354 u84 84),Z1410,Z1410⟩,⟨Z2329,(R Z6476 u24 24),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7644 u24 24) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4667 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5520,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩,⟨⟨Z993,(R Z4820 u72 72),Z993,Z993⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z7082,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),(R Z4863 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5802,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R Z7181 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4186,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1322,Z5226,Z1322,Z1322⟩,⟨(R Z2211 u44 44),Z6196,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),(R Z7523 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z463 12),Z4446,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1475 29),(R Z5411 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7688,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z776,Z4718,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6830,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R Z4894 u72 72),Z1143,Z1143⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨Z2786,Z7285,Z2786,Z2786⟩⟩,⟨⟨Z269,Z4251,Z269,Z269⟩,⟨Z1357,Z5284,Z1357,Z1357⟩,⟨Z2239,(R Z6356 u24 24),Z2239,Z2239⟩,⟨(R u124 Z3032 124),(R Z7544 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z531,Z4507,Z531,Z531⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6616 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3333,(R Z7742 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z883,(R (R Z4784 u72 72) u84 84),Z883,Z883⟩,⟨(R Z1762 u106 106),(R Z5618 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6864 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4015 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,Z5118,Z1179,Z1179⟩,⟨(R (R u103 Z2024 103) u104 104),Z5992,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7345 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z306,(R Z4308 u84 84),Z306,Z306⟩,⟨Z1393,(R Z5334 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3088 124),Z7600,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4599,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1534 93),Z5495,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),Z6683,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3394,(R Z7810 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z960,(R Z4804 u72 72),Z960,Z960⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R Z2654 u60 60),Z6955,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5189,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2051 u39 39),Z6060,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u128 Z2877 128),(R Z7501 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z360,Z4384,Z360,Z360⟩,⟨(R u32 Z1414 32),(R Z5362 u84 84),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2333 45),Z6496,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4672 u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z6799 u44 44),Z2522,Z2522⟩,Z3467⟩,⟨⟨Z1003,(R Z4826 u72 72),Z1003,Z1003⟩,⟨Z1854,Z5707,Z1854,Z1854⟩,⟨Z2734,Z7086,Z2734,Z2734⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R Z4870 u72 72),Z1127,Z1127⟩,⟨Z1930,Z5810,Z1930,Z1930⟩,⟨Z2773,(R Z7208 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z4200,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨(R u124 Z2985 124),Z7527,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z491,Z4456,Z491,Z491⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z6573 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7698 u44 44),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4752 u72 72) u84 84),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3979 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R Z4900 u72 72),Z1147,Z1147⟩,⟨Z1969,Z5938,Z1969,Z1969⟩,⟨Z2802,(R Z7312 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z283,(R Z4264 u84 84),Z283,Z283⟩,⟨Z1368,(R Z5313 u84 84),Z1368,Z1368⟩,⟨(R u124 Z2274 124),(R Z6376 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3038,Z7552,Z3038,Z3038⟩⟩,⟨⟨Z554,(R Z4564 u106 106),Z554,Z554⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5450,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6632 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3351,Z7761,Z3351,Z3351⟩⟩,⟨⟨Z927,(R (R Z4789 u72 72) u84 84),Z927,Z927⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z6889 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R Z4027 u72 72),Z88,Z88⟩,⟨Z1183,Z5128,Z1183,Z1183⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6001 u44 44),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,(R Z7377 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z323 u39 39),Z4336,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1401,(R Z5342 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3094 124),Z7625,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4608,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6736 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,(R Z7830 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z981,(R Z4809 u72 72),Z981,Z981⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨(R u124 Z2665 124),(R Z6984 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5195 u84 84),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2121 109),(R Z6076 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u104 104),(R (R Z7505 u24 24) u44 44),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4399,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u32 (R u12 Z1425 12) 32),(R Z5378 u84 84),(R u32 (R u12 Z1425 12) 32),(R u32 (R u12 Z1425 12) 32)⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R (R Z7663 u24 24) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z712 80),Z4687,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),Z5542,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z6809,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩,⟨⟨Z1042,(R Z4834 u72 72),Z1042,Z1042⟩,⟨Z1864,Z5760,Z1864,Z1864⟩,⟨Z2743,Z7090,Z2743,Z2743⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,(R (R Z4884 u72 72) u106 106),Z1133,Z1133⟩,⟨Z1937,(R Z5843 u106 106),Z1937,Z1937⟩,⟨Z2778,(R (R Z7230 u24 24) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z5252,Z1345,Z1345⟩,⟨Z2225,Z6253,Z2225,Z2225⟩,⟨Z3012,Z7534,Z3012,Z3012⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4466,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),Z5429,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6584,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3317,(R Z7712 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4768 u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6843,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z5079 u84 84),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z5968,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,(R Z7320 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z293,(R Z4277 u84 84),Z293,Z293⟩,⟨Z1380,(R Z5318 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6392,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R Z7567 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z558,Z4575,Z558,Z558⟩,⟨(R u29 Z1506 29),Z5468,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6656,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3372,(R Z7776 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4794 u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1799,(R Z5637 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z6947 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5155,Z1193,Z1193⟩,⟨Z2043,Z6008,Z2043,Z2043⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7489 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4352,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,(R Z5348 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2324 109),(R (R Z6464 u24 24) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3098 124),(R Z7637 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4655 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5515,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2512 113),Z6766,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R Z986 u84 84),(R Z4814 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z5678,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z7011 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,⟨(R u93 Z1287 93),(R Z5204 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,Z6096,Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R Z7510 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5384 u84 84),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2359 109),Z6536,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,(R (R Z7668 u24 24) u44 44),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),Z4695,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64) u160 160),Z5553,(R (R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64) u160 160)⟩,⟨(R u49 Z2530 49),(R Z6818 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩,⟨⟨(R u93 Z1076 93),(R Z4840 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z5775,Z1868,Z1868⟩,⟨Z2754,(R (R Z7110 u24 24) u104 104),Z2754,Z2754⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27543 ok27543)
