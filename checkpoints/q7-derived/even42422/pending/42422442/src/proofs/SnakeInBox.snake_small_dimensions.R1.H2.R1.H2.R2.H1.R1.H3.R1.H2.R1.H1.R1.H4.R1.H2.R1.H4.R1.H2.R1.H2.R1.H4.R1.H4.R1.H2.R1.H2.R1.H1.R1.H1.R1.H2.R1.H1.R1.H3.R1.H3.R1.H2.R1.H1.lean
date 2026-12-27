import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s10141 : Store4 := (node (node (node (node (node (lf 1204357) (lf 131957033582820) (lf 1062924286098440200) (lf 1204357)) (node (lf 130303739125925) (lf 140204310192311) (lf 9076897092324469669996) (lf 130303739125925)) (node (lf 4899528713) (lf 3211625) (lf 4899528713) (lf 4899528713)) (node (lf 6241820749) (lf 117661435084876) (lf 6241820749) (lf 6241820749))) (node (node (lf 1188989884648439812) (lf 110016382146554406048989228) (lf 1044912086343778316) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 141304224719085) (lf 103916265447589) (lf 103916265447589)) (node (lf 1679437) (lf 3506559) (lf 1679437) (lf 1679437)) (node (lf 2097368) (lf 1130493675819008012) (lf 2097368) (lf 2097368))) (node (node (lf 5704687637) (lf 1974385) (lf 1098959680724041748) (lf 5704687637)) (node (lf 2056363) (lf 2105597) (lf 2056363) (lf 2056363)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549))) (node (node (lf 1315106069726666756) (lf 141303419347177) (lf 1044943972181000260) (lf 1315106069726666756)) (node (lf 2097340) (lf 3195205) (lf 2097340) (lf 2097340)) (node (lf 135804250415303) (lf 109963242962996) (lf 135804250415303) (lf 135804250415303)) (node (lf 15638257863) (lf 1130537661385048152) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4630618117) (lf 7449976939) (lf 8707836055084459556872) (lf 4630618117)) (node (lf 846771849111306380) (lf 1112522164304265398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166948361) (lf 3195245) (lf 48933166948361) (lf 48933166948361)) (node (lf 1024093) (lf 131955623329876) (lf 1024093) (lf 1024093))) (node (node (lf 11610988677) (lf 8855504637150434525356) (lf 1152998479011282956) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 115457138711704186634616894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7315496973) (lf 1409068) (lf 7315496973) (lf 7315496973)) (node (lf 1990885) (lf 1130522263121756172) (lf 1990885) (lf 1990885))) (node (node (lf 1499283) (lf 7584211049) (lf 9445624759837960749076) (lf 1499283)) (node (lf 499757) (lf 3211529) (lf 499757) (lf 499757)) (node (lf 64327403610181) (lf 139651667968076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443613413) (lf 138004547862596) (lf 16443613413) (lf 16443613413))) (node (node (lf 125355869642884) (lf 140753663525096) (lf 1153049056546455620) (lf 125355869642884)) (node (lf 11953940565910847266820) (lf 3293511) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 5973401685) (lf 112162400469046) (lf 5973401685) (lf 5973401685)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11074084997) (lf 16040943787) (lf 9445795890026731372552) (lf 11074084997)) (node (lf 1062952877763625100) (lf 2072827) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125705) (lf 3449251) (lf 119310502125705) (lf 119310502125705)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045))) (node (node (lf 1147016) (lf 1957999) (lf 9445777877827245113356) (lf 1147016)) (node (lf 12416639143) (lf 140754603163886) (lf 12416639143) (lf 12416639143)) (node (lf 129756131049612) (lf 1474612) (lf 129756131049612) (lf 129756131049612)) (node (lf 133056612319460) (lf 1130537656284774412) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 466965) (lf 7584194665) (lf 9076861015148939018260) (lf 466965)) (node (lf 2072765) (lf 3195173) (lf 2072765) (lf 2072765)) (node (lf 102762974726248130400632852) (lf 138554572243056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167))) (node (node (lf 15436529831) (lf 68727329169461) (lf 9445777909713082318918) (lf 15436529831)) (node (lf 15436677319) (lf 3424599) (lf 15436677319) (lf 15436677319)) (node (lf 119311374647496) (lf 9371864833728054919240) (lf 119311374647496) (lf 119311374647496)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841)))) (node (node (node (lf 2617319431) (lf 68727060930637) (lf 8707601870102859120652) (lf 2617319431)) (node (lf 12282405043) (lf 70926889558125) (lf 12282405043) (lf 12282405043)) (node (lf 127557845983368) (lf 3416479) (lf 127557845983368) (lf 127557845983368)) (node (lf 17181671640) (lf 1130531058946473992) (lf 17181671640) (lf 17181671640))) (node (node (lf 1220629) (lf 131957436268774) (lf 8707691946493453205524) (lf 1220629)) (node (lf 12416630964) (lf 17249067249) (lf 12416630964) (lf 12416630964)) (node (lf 630857) (lf 131954818023496) (lf 630857) (lf 630857)) (node (lf 7047258181) (lf 137999849914406) (lf 7047258181) (lf 7047258181))) (node (node (lf 729097) (lf 925801) (lf 9076861023945032040484) (lf 729097)) (node (lf 8523341879) (lf 3506491) (lf 8523341879) (lf 8523341879)) (node (lf 1098999269653364884) (lf 139654889193596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798631) (lf 1130538759688732742) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020201997) (lf 65428660084791) (lf 9003074085033454960744) (lf 3020201997)) (node (lf 4899528773) (lf 3318163) (lf 4899528773) (lf 4899528773)) (node (lf 1728715) (lf 138551887888456) (lf 1728715) (lf 1728715)) (node (lf 1621357445551800392) (lf 8707610875103090622472) (lf 1621357445551800392) (lf 1621357445551800392))))) (node (node (node (node (lf 1196164) (lf 128108541542600) (lf 1098953083654275080) (lf 1196164)) (node (lf 130304812884133) (lf 1144050111280365782) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286981) (lf 3228009) (lf 5973286981) (lf 5973286981)) (node (lf 8389369941) (lf 131955086458956) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004101) (lf 132507057873069) (lf 1062926485121695756) (lf 13490004101)) (node (lf 101716973625493) (lf 9445872513900345000124) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241755205) (lf 109962706092076) (lf 6241755205) (lf 6241755205)) (node (lf 1594336947366314084) (lf 1130494775330652172) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 116558232961156) (lf 62129856946281) (lf 1153002877057794068) (lf 116558232961156)) (node (lf 137451571396778) (lf 2105585) (lf 137451571396778) (lf 137451571396778)) (node (lf 1089988771796639890) (lf 131955086458956) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 6778560549) (lf 1130512370469748792) (lf 6778560549) (lf 6778560549))) (node (node (lf 1315106070263537668) (lf 132507124990184) (lf 1062958370958917700) (lf 1315106070263537668)) (node (lf 2097336) (lf 3227973) (lf 2097336) (lf 2097336)) (node (lf 14564384967) (lf 7822338320538517733428) (lf 14564384967) (lf 14564384967)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 4630683653) (lf 16040960235) (lf 8707908112678497615880) (lf 4630683653)) (node (lf 1062952877763674276) (lf 1144050110474928310) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 3244397) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810645) (lf 131955757547606) (lf 1810645) (lf 1810645))) (node (node (lf 13758734477) (lf 9298240007368015970476) (lf 8707754992490189996044) (lf 13758734477)) (node (lf 1499191) (lf 115457138711704186097745982) (lf 1499191) (lf 1499191)) (node (lf 59928551661581) (lf 138550008840236) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351))) (node (node (lf 1761427) (lf 7584211049) (lf 9003056024455457079316) (lf 1761427)) (node (lf 1024061) (lf 3293449) (lf 1024061) (lf 1024061)) (node (lf 48933972254741) (lf 1736788) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676901) (lf 138004682096708) (lf 15906676901) (lf 15906676901))) (node (node (lf 125356406513796) (lf 7986913395) (lf 1099008059235991620) (lf 125356406513796)) (node (lf 1630279) (lf 3244369) (lf 1630279) (lf 1630279)) (node (lf 14564384981) (lf 131953610063926) (lf 14564384981) (lf 14564384981)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 10000375941) (lf 15772246187) (lf 8707529812508821061644) (lf 10000375941)) (node (lf 909351) (lf 2089211) (lf 909351) (lf 909351)) (node (lf 128107668906121) (lf 3187075) (lf 128107668906121) (lf 128107668906121)) (node (lf 778327) (lf 1130494775062216712) (lf 778327) (lf 778327))) (node (node (lf 1220755) (lf 8523751535) (lf 9003074034455920082956) (lf 1220755)) (node (lf 16577405111) (lf 140204511772910) (lf 16577405111) (lf 16577405111)) (node (lf 129757137707148) (lf 1490998) (lf 129757137707148) (lf 129757137707148)) (node (lf 1876069) (lf 137998641954836) (lf 1876069) (lf 1876069))) (node (node (lf 729109) (lf 7584194665) (lf 9003083046053221351444) (lf 729109)) (node (lf 12685058221) (lf 3309861) (lf 12685058221) (lf 12685058221)) (node (lf 134704738771093) (lf 139654083887216) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079))) (node (node (lf 368683) (lf 1135041812513980628) (lf 9076861042636729712710) (lf 368683)) (node (lf 126458200129735) (lf 3490135) (lf 126458200129735) (lf 126458200129735)) (node (lf 12765696389844770111562) (lf 116561655005256) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13282160193960349040712) (lf 6051198663690790535176) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 4764803079) (lf 68727060930605) (lf 9445471633052583362572) (lf 4764803079)) (node (lf 12148170899) (lf 114852675792889672658288700) (lf 12148170899) (lf 12148170899)) (node (lf 630859) (lf 3441021) (lf 630859) (lf 630859)) (node (lf 1802456) (lf 1130533257969762312) (lf 1802456) (lf 1802456))) (node (node (lf 434197) (lf 139654084813034) (lf 891794094777991188) (lf 434197)) (node (lf 11585104751533025017898) (lf 17249067249) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 925773) (lf 1638472) (lf 925773) (lf 925773)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149))) (node (node (lf 5973155849) (lf 1056881) (lf 9076861025044543668262) (lf 5973155849)) (node (lf 1040447) (lf 3350935) (lf 1040447) (lf 1040447)) (node (lf 1761367) (lf 109962706092076) (lf 1761367) (lf 1761367)) (node (lf 6912794663) (lf 1153059506604736582) (lf 6912794663) (lf 6912794663))) (node (node (lf 7315234853) (lf 69826975031351) (lf 9076861061328427384936) (lf 7315234853)) (node (lf 57729259987013) (lf 3514795) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056403) (lf 139651399532616) (lf 2056403) (lf 2056403)) (node (lf 1621357445551784008) (lf 8707691939896383438856) (lf 1621357445551784008) (lf 1621357445551784008))))) (node (node (node (node (lf 2483101701) (lf 131957033582792) (lf 8560181037701221892104) (lf 2483101701)) (node (lf 130303739076749) (lf 1144050111280365750) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 3309929) (lf 7047028805) (lf 7047028805)) (node (lf 761941) (lf 138552156323916) (lf 761941) (lf 761941))) (node (node (lf 13422895236) (lf 132507057823917) (lf 1098955282677530636) (lf 13422895236)) (node (lf 134702591025317) (lf 9445872513899808129212) (lf 134702591025317) (lf 134702591025317)) (node (lf 7315497029) (lf 112161729380396) (lf 7315497029) (lf 7315497029)) (node (lf 1892581) (lf 137998105083916) (lf 1892581) (lf 1892581))) (node (node (lf 116560313360530) (lf 7584211053) (lf 8560181044298291658772) (lf 116560313360530)) (node (lf 4094074925) (lf 3187075) (lf 4094074925) (lf 4094074925)) (node (lf 1744981) (lf 1671244) (lf 1744981) (lf 1744981)) (node (lf 15906709733) (lf 138001997414468) (lf 15906709733) (lf 15906709733))) (node (node (lf 125906229502117) (lf 140753663541484) (lf 1153030364848504900) (lf 125906229502117)) (node (lf 11953940565911115726917) (lf 3293509) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577667287) (lf 112162266251316) (lf 16577667287) (lf 16577667287)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 4630814725) (lf 15906726091) (lf 8781713103371979554824) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1024123) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7047028745) (lf 3309933) (lf 7047028745) (lf 7047028745)) (node (lf 1810637) (lf 138554572243056) (lf 1810637) (lf 1810637))) (node (node (lf 112161729912964) (lf 9298226494919463764140) (lf 9445624755439914237964) (lf 112161729912964)) (node (lf 65424767508519) (lf 115457101795695841518534718) (lf 65424767508519) (lf 65424767508519)) (node (lf 129757137707210) (lf 109963242962996) (lf 129757137707210) (lf 129757137707210)) (node (lf 1990887) (lf 1130533258238197772) (lf 1990887) (lf 1990887))) (node (node (lf 14362787986) (lf 925807) (lf 9445777882225291624468) (lf 14362787986)) (node (lf 1548469) (lf 3326217) (lf 1548469) (lf 1548469)) (node (lf 51132995510293) (lf 1753174) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547813) (lf 138005084799044) (lf 16443547813) (lf 16443547813))) (node (node (lf 1324114369164140550) (lf 16577896691) (lf 1108015258624950340) (lf 1324114369164140550)) (node (lf 12027736550504451858438) (lf 3391829) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 14564384969) (lf 8855355999663247949896) (lf 14564384969) (lf 14564384969)) (node (lf 16577781927) (lf 1108015258960576620) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11074117765) (lf 1941613) (lf 9002677717688710758412) (lf 11074117765)) (node (lf 925741) (lf 2056435) (lf 925741) (lf 925741)) (node (lf 127557845983430) (lf 3219847) (lf 127557845983430) (lf 127557845983430)) (node (lf 8523604055) (lf 137997836648456) (lf 8523604055) (lf 8523604055))) (node (node (lf 1466515) (lf 1040495) (lf 9076861010750892507148) (lf 1466515)) (node (lf 1515577) (lf 2105473) (lf 1515577) (lf 1515577)) (node (lf 614471) (lf 112163608428616) (lf 614471) (lf 614471)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437))) (node (node (lf 5972860937) (lf 925805) (lf 9076897043945958047764) (lf 5972860937)) (node (lf 16980091061) (lf 3162407) (lf 16980091061) (lf 16980091061)) (node (lf 1098999269854716114) (lf 2064508) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 15772000427) (lf 1135041812513849524) (lf 9076861052532334362712) (lf 15772000427)) (node (lf 15436792007) (lf 3440987) (lf 15436792007) (lf 15436792007)) (node (lf 1810635) (lf 117661166649416) (lf 1810635) (lf 1810635)) (node (lf 13282160193960349040712) (lf 8707529810309797806088) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 4765048839) (lf 62129722466349) (lf 828739301813977100) (lf 4765048839)) (node (lf 1482805) (lf 114852675792889672121417788) (lf 1482805) (lf 1482805)) (node (lf 15772262603) (lf 3539325) (lf 15772262603) (lf 15772262603)) (node (lf 17181671640) (lf 1130534357481406472) (lf 17181671640) (lf 17181671640))) (node (node (lf 696341) (lf 139654084813030) (lf 1044916484390289428) (lf 696341)) (node (lf 1548459) (lf 2105599) (lf 1548459) (lf 1548459)) (node (lf 925769) (lf 138551887888456) (lf 925769) (lf 925769)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117))) (node (node (lf 172045) (lf 132507192107241) (lf 1062950674377506872) (lf 172045)) (node (lf 1540280) (lf 3547567) (lf 1540280) (lf 1540280)) (node (lf 12618104422856315822162) (lf 8855355984270085161004) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16040927463) (lf 1130531064315183192) (lf 16040927463) (lf 16040927463))) (node (node (lf 7315234829) (lf 140204310421687) (lf 9445795942803289505896) (lf 7315234829)) (node (lf 40136939708425) (lf 3162467) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056395) (lf 8855392030659290234956) (lf 2056395) (lf 2056395)) (node (lf 132506789404873) (lf 891787497708224520) (lf 132506789404873) (lf 132506789404873))))) (node (node (node (node (lf 4630585349) (lf 131957033566408) (lf 8707754990291166740488) (lf 4630585349)) (node (lf 130304812884109) (lf 1144050111280234678) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899512329) (lf 3342697) (lf 4899512329) (lf 4899512329)) (node (lf 8389369933) (lf 139651667968076) (lf 8389369933) (lf 8389369933))) (node (node (lf 5167751181) (lf 9298240007368016167116) (lf 1107962482066489356) (lf 5167751181)) (node (lf 134702322458773) (lf 70927023792239) (lf 134702322458773) (lf 134702322458773)) (node (lf 5167947789) (lf 131952938975276) (lf 5167947789) (lf 5167947789)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349))) (node (node (lf 116560313360516) (lf 7584211053) (lf 9002902902068126203924) (lf 116560313360516)) (node (lf 8389107765) (lf 3178761) (lf 8389107765) (lf 8389107765)) (node (lf 46734814781461) (lf 138552156323916) (lf 46734814781461) (lf 46734814781461)) (node (lf 15638241445) (lf 138004279394372) (lf 15638241445) (lf 15638241445))) (node (node (lf 125356406571173) (lf 140753663541480) (lf 1062977062656868420) (lf 125356406571173)) (node (lf 11953940561512800755716) (lf 3162439) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1777753) (lf 131953475846196) (lf 1777753) (lf 1777753)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10000343173) (lf 16040943819) (lf 9076861008551869251592) (lf 10000343173)) (node (lf 1062952877763674252) (lf 1040507) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 3252619) (lf 128107668906183) (lf 128107668906183)) (node (lf 2072797) (lf 139654083887216) (lf 2072797) (lf 2072797))) (node (node (lf 1155209) (lf 9298240007367613317292) (lf 8707908114877520871436) (lf 1155209)) (node (lf 12416639155) (lf 140754603163894) (lf 12416639155) (lf 12416639155)) (node (lf 120960038027404) (lf 116560312827956) (lf 120960038027404) (lf 120960038027404)) (node (lf 1990891) (lf 1130534357749841932) (lf 1990891) (lf 1990891))) (node (node (lf 172041) (lf 70926084186217) (lf 9003074038853966594068) (lf 172041)) (node (lf 1548461) (lf 3522845) (lf 1548461) (lf 1548461)) (node (lf 64327135043605) (lf 1966192) (lf 64327135043605) (lf 64327135043605)) (node (lf 1892455) (lf 138005219033156) (lf 1892455) (lf 1892455))) (node (node (lf 1884327) (lf 2007157) (lf 1153051255569743940) (lf 1884327)) (node (lf 14362935495) (lf 3424597) (lf 14362935495) (lf 14362935495)) (node (lf 14564368585) (lf 112163608428616) (lf 14564368585) (lf 14564368585)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11074183301) (lf 68726792478797) (lf 9445399575458545303564) (lf 11074183301)) (node (lf 3691421747) (lf 2056427) (lf 3691421747) (lf 3691421747)) (node (lf 127556839325832) (lf 3391869) (lf 127556839325832) (lf 127556839325832)) (node (lf 17248788697) (lf 1130512367248523272) (lf 17248788697) (lf 17248788697))) (node (node (lf 1728659) (lf 140203907735787) (lf 9445795892225754628108) (lf 1728659)) (node (lf 12416639157) (lf 70927023841393) (lf 12416639157) (lf 12416639157)) (node (lf 909383) (lf 116561655005256) (lf 909383) (lf 909383)) (node (lf 7852597349) (lf 1130533259848810532) (lf 7852597349) (lf 7852597349))) (node (node (lf 466953) (lf 8657969257) (lf 1062939679261229092) (lf 466953)) (node (lf 516151) (lf 3309863) (lf 516151) (lf 516151)) (node (lf 990910679573217428) (lf 2080894) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535))) (node (node (lf 1417261) (lf 1135041811574325428) (lf 8781713156148537688168) (lf 1417261)) (node (lf 1646665) (lf 3490139) (lf 1646665) (lf 1646665)) (node (lf 2056413) (lf 131954818023496) (lf 2056413) (lf 2056413)) (node (lf 1621353597059760200) (lf 8707601867903835865096) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1122313) (lf 68726792233005) (lf 8707691942095406694412) (lf 1122313)) (node (lf 101716973740197) (lf 114852565098911132447113276) (lf 101716973740197) (lf 101716973740197)) (node (lf 15705145547) (lf 3408255) (lf 15705145547) (lf 15705145547)) (node (lf 2097372) (lf 1130484879725854732) (lf 2097372) (lf 2097372))) (node (node (lf 5704687637) (lf 139654017663206) (lf 1062930883168206868) (lf 5704687637)) (node (lf 2056381) (lf 17249050865) (lf 2056381) (lf 2056381)) (node (lf 184725470281800) (lf 139651399532616) (lf 184725470281800) (lf 184725470281800)) (node (lf 7315693637) (lf 1130533259983028262) (lf 7315693637) (lf 7315693637))) (node (node (lf 1279072875734794252) (lf 141303419363561) (lf 9076861034940148318264) (lf 1279072875734794252)) (node (lf 17181409464) (lf 3178821) (lf 17181409464) (lf 17181409464)) (node (lf 14564384979) (lf 112161729380396) (lf 14564384979) (lf 14564384979)) (node (lf 16577798375) (lf 1130533263338471512) (lf 16577798375) (lf 16577798375))) (node (node (lf 95119232770189) (lf 140204310323383) (lf 9076870070726705397868) (lf 95119232770189)) (node (lf 7047028807) (lf 3178857) (lf 7047028807) (lf 7047028807)) (node (lf 137453719142602) (lf 116561923440716) (lf 137453719142602) (lf 137453719142602)) (node (lf 132506789388489) (lf 1044909887320522760) (lf 132506789388489) (lf 132506789388489))))))
set_option maxRecDepth 524288 in
private def p10141 : Prog := (q (q (ReplayFast.packedGroup 6 0x6c20cec1c30495062607f82cc829b07540f440db820a0b82031c0db00c504d60e8814c81fb06dc09a40af806a02ba020c0d90081003600684ac80db060c03640d1801603f2063c0d1018d01060ca8040830f0b0c0cf4181802600b20a6c1b5029905ce0e484a2810b00540e5808500d105760f2823882a30b5407340cb8312032c14e413583a607da091c2a706e1046e0d5822c81e7071410140ed892e0082074c30d05ca039a06bc20d023d03260a0816902a1031e0c780c6818b034416080e0817702ec18d40278192009c13882cf063a0312063c2c1090d01860c58060818b087c0c3828c81770bbc0a84097844a088c0d840738392089a036c0c704e20a6a033c05b02b900a6014800280c708cc155405f84f60e2a020c27b0551009e0628181004e010402f406182d6067202dc2f30641016605b848280ab071c033401d838e0044034400581e600742078059055a116c00c805508b200140108277060a016c078806108f6043c18c406183ae06ec12c81f480b711cc02d8059055a116c0ed80f3003a103c02a8459000a00641f6802105920b1c17e82d1047a0a940308063056203b4062809701ae01cc0c980bb08da04d407380e9024605040b9405b8236015602c801d081e015407b80f1095d015602c806d08e6079c07a816300aa11440378481003a103c02c82ad08b601b423980f100b611ec0db81d708ea07dc18082fd059611b202dc017003a103c08784b700b50156036847300b2079c07a801d081e01540b1847480db01b425e40fd829e0bda036c06d08f6005c25b80fc80db0074207806d00ae117a036c01d081e01b4051804f08a101b625e801d081e0164156845b0032005c019806b036601b2084c1d703ed03f618a845e81e711b400e840f01fa11cc0848475021603cc23d40a7835a0ba2037c017039a029c035405985f2016421a847f00de11ec0e8824905c211b217cc01d081e01bc086847a80b301bc23d801d081e0434037847b097611640dd847f03a20164259827705f1016625c8473003a103c00c845b00b211d40b1848e896712cc00e8021081d12ee25d84bd88a20074027840e8977005424244b3803a12cc20744b9826e11fa037c47f00de04dc239406f88fe024c22d81e100dd12de0e384b5814601aa259c00708d912be23980fd08d912b60e180e68633016423a4315803a015c207405b88be016c23a41e984b203fc0fa411b88b2070c236410382260b9a00ec01d08f6040c079847308da040c089802f086a04c409380f906dd00760f4845b02060074239811102350b4e0b180ee8237024c18a401d88da07a422d801d03ae040c0b383ed037203ec16d811b00da00cc228424b801a03ec169806283d30c6423d806f03d211fc1258263069d12860088111004912560f7806e85cf0044012410388ea040c22c8011000600cc24a42d385a20c0416d410388da040c0178434820700340e1807900c20b4c17282e7020611d224ac05308a10c660f1806e862b03c423f413385a2018a098c13102ea04ca166c1b9059a0b72170c2e105b908060ee81c504ba0802189c125054502be057804c8623079c07a430f837207da17dc18d02590b7600482dc85ef070407442f182f204ba175c18d03350b5616a82e285cf049c07342e1840e06e40fa41d983b20ac216ec127054507ee0db81fa85b30b0c07142ad83d201ba14fc1b5095d091e12384ac808f011c136428d851a0a7a147c28f05590aa614782a885370a3414d429d851a0a72155c28f05550b3e16e82ce82e70bec0b942d5861e0baa0b9c2f702e502ee16c80ba8563007425042af85260aba05ec2930561024606680b8811b023405e8090829b090c0f940f183ce03c20a3c20b044d01b60ea806d092a0b6a036c2d505ce01b407680ab02b6013208dc00b06020bfc18a831305c20b9c07380e901da05340a38193023605cc178815c85db0c6417642f5836e07da178c2f106220bd2258c1b705b50a6614c838c859b081c16d428b85160b32257c25303e90c2618a8308895b01f40df812b05ad12ae007802489530aec07044a781a602a2174c1af04710b5e104822081e7078408780f283b30b5c17440ad8032076405644a5800e03a2251c49f044d125e24b82e08597001c16544a183b601b2038c1e300e10be618281f685af0be416b449f835e09ca165c1c1029203a213bc2f9059503ce0b180f284eb062c0b7819a845f09dc0d48274845708bc0d3822a860f063c15f819e85b707540fb428b85b60c1a143c287035a0a2a24ec03702fd02b6056806c8937007407640998132030a24cc1e90361057e01b815f0285125e18a82c885df0c4417742a586260b9a151c1b9020a039a021c03300850a061498281055d011e14982bd055e0794068818f054a082c023426d85260af4158404785220a8c152826d039206c2022c0450002011a058c011039a02940354071816201c20fcc24b03a207e224ac31305fd124e019804c85670a4c15942e585f20b92168c31505a112460f080f0891f07bc07a448d81a20382185c30f0615122e13682728913063409740d5831e0354243c29105490bf618a82e085e70bec179420785c20c541804205840a069410342c58282057211ec31305a908ee11d81ab0479068e16282fd034512160198002862f0c6418b4483819a037208ec11d0259) (ReplayFast.packedGroup 6 0x2400f812d002e04bc1e28011022e006c1e98085074e049c19a401b802e0f140088009003e045c096812f024a0cd2008c009002e0f14003812f038e00441e981bf024a039c171830b003a01dc02a801b07a9015612282d6803b005c1e2801107a604940048007025e06fc07382df047a071c14b829500aa06c40ef81e301f60f641dd83d7015a02941e14009802e030405f800903c20e5c00e8011005e023a008c01703c20f140e3812d025e0a5c14a8293010a010c05583a704c20f5409383db0362077c0fe812307b1002600b8011072e005c09783c507a2036c1e98009005e0e9a004c2510372002403782ad07a9036e00b83c5037204b4097808500860e9c12082dd05fa0c0403782ad03d20f52037c15101b50046096801101d601bc1cd8395010a010c0a283910482074406d406f821604d40a280ed021604d4250814507be0a5414b83e903ce06c40e683eb029201bc096812706fd05160968297052a02140e58043036209040e781e701b60eba09ac297052a0f241e581cb03ce06c2085c10b079204560e581ed01260ee2085c12f03a209240dc81f306020bf416e80ed010a072c0f6810381260e8a076c02f075901be0bb817b02ae01bc0aa40eb80220a5c14a83e3039607b40d880e5877a079c04983e48023004407280eb07ca03b40bb819a81d703ac078c1bd079503b608880f081d704941288215025a06f4131834281cb00440de839c802303ac1228231042a04b40978103036a098c076812500120db4088802f00220ea40e680e5076103b6122802f042a030405f808f074a04a403e835c81cb03b40724011802201a403b81b5025e042c1d28129026a074c110410b802201a403b81d1036a04bc092822106120c0414f4103848a08541e38125078e08c4096812f02ee05ec131836d02220f7408181cd07ce05540a4837c820707b404983bc81f7073c0ee81df07aa0f64104826b034503b617e824281d7024c24a83928033125c00c40e982c20012068c297052208b2055c297052209741134065824a09541c14043852e0a44111401b852e0a5413e4017852e0a4c00b801b076607e410381a5026e08fc1e5401b802e006c1e4808500ba0e9200dc039002e04b40978297052a0a44149821500860f1c0ea81b504a207d417f801b067a0cd419c821f0646098c032825309320f3c07483b880cb04bc0bb829102f607340328159048e0f3200dc017008604bc075811501a2069400d83cf03b202ac1dc401b802e010c1e381b503aa04bc12881f505fe04b4148829301d2006c15683b881a3010c00b83c7036a0754097825103ea0bfc0968297052a0a4414980d1079e006c0748499077103a6152823d056203a413c827b03460d6410b834881a3005c14b82950362079400d4043802e071c14b82950362077400dc1370795005e0968283003607ec00b80390036055c075812f008607c408a83370296053c1f04043802e00e400d8157025a03ac09780fb0086053c19b8115020609fa00dc017025a04bc00d80ed01a203ec021814f066e040c13f83e282070a5c14a8291010a072c1d581b103fa089a07dc1270682053c1f5827704020f9a068c017003603b4097818901f6034402140ed852a0a440ed401b825e05bc19d4017825a005c0938344802f09cc037817b02ee005c0aa812d050601bc021801b028a03b40b784aa81db03b41cd81eb07c503b609780850722042c1d5404387d602141d8401b828a01bc14181030086006c04281c107d5006e0978043010a0e6c00d800701da1292141c1250689042e08584b0802f005c139427f838e0a5c14a81b103c607741df809307d109f60ee81b08087071c14b8291075a089c12e8137075d005e00b804284ef04dc1f7427384e604b41a24273824a049c1da8085073d094e14b829505260cfc0d881e5046a0f2a123c33d066e09c41964243860204d20fdc1cd03f5081e00b84b483f70a54148806f02ae09ca097c1fb025e040407c8394825f07ec1038397020e0f12096c17d02ee04bc042812c840f03dc10382e7048d081e10381e1021a0f1a110c20904860882123c395040f04140f08107073207ee07b82e683c3071c0f040d1840e03420f7c007062507b614b829503dd07660b281d883d703ec085c2070215076614a829303da0a0a0b0c295052607ac0b08282821706e408584a4837b0a5c14981bc82b707d4145801881570a541498283050a056c05581d901d1078614b829503c107e605f80dc83b7073413941bd83ce08fa072c1bd029204940724191852e0a540c881b1039e079c18781f9079506460e581cd0322075c1df83c104a607ea0c8c29f05ea0faa0a8c1d503ae0eea095c125037e054409f40fb837203ec16d402183220bc40ac401980320082074c1db09350026095800901d2091a125c02b0119087610e832a817701b413880ba83df07bc0d8422d839608b2112c1c9093e08b208dc1a5023506ce04d80a8814302840d941e983a207d206cc0d903d1088e0e5822683d306540f4420d819e03820f0c1e1036101ae00a81c700d5003607b800c83ef072411641ab835e06ac14441e984f60a3a0abc17b02ee055a0e9c30b0605027e069809f03a5032601e80c883a7020406141c3832a018a0dbc169058901d614b8075018506b613f81ac82bb0abc0ae80bc8367027c06141ad84fa)) (q (ReplayFast.packedGroup 6 0x9407881dd01d900fe15a8027022a0b6403081710952037c0484027857202b40138083008e0434136825d048206840b68311003a011403180b90036112c220802f014e1052013c2b9004e07fc05e80e4804f0ae41344005820e0012012c2c304c9003e0078170803f007c00784ab05a60214015801b003a0086161834e803f0b4c031400f803e05bc013806102d60b0c102803f0062009400780210056033c04f8059012900fe0178062804f05bc0b580ee803f05bc0138060802b0b0c102401184ce03ac132400d84b6032a003c01104aa001c089834f058609a2003c007069e09540084007801a0904008816f000e00c406382c300ae023c17d8181009e08bc05c8440801b0904008816f0062031c161822f04d2015c035820d05f6060405c8403024a003403383f2802305bc02280510062004401f82c300ae083417d802c802305bc063822f00a2005401f816d02de0b0c13282690622004400f403f82de00fa028c0c702de044c017822f017211e4235843300830964053403f818e08bc009802b01fd00e61c58389071a0e3c0a0803f00820d9c02c836a8023013c074803901f2014c02880e708020fdc068841104b6003409383f102da05bc1cd80710126103400880b3041a0332008c005055e08ec07882110022020400d40d181ce05bc1cd8197026e10340ee825f01a205fc174815e81f3013c09083f701ce10040068241049a042c20640e9809e101a073c0e701f1024e04983f881cf124407480e70922119a073c0e70801021608c808501fa10ea08cc44501e610f208bc2c304cd045616181a081ef066c0d0818d004d018603081a102de02da074c0fd01d100de0bf80370005009e161802b004e0e0a024c0490005003607b82d5001904360e4848a821706340ee8201023a08e2029c053009e102200fc0c7003e113a084c297052207da078c0f104c9041e0928129084d01be037846681ff0254064844e81f303fc07980f9080103fe23180ff080d0416133831100c50406094846e81d303fc205401180220d32066c09f0059032e12a80ca817b03a411b80bc80230044199401f84de02e4066801f009a124c0d940f781ee04fa013c139004d03fe083802681fb041401340f98202009a079c0f9004d039e0868026814f04140534007800e03f206ec25d01e5030e061817e819f05bc0a9802701de033a01ec03d0711018e08b8063004f00ac1bb82c3060e01f40478187003a0de41b7835b03160d840138372819f033c22280f90879033e07f81050875032e12c847c81930d9c1c682710711017e1c7805f06d502e61aa834b04e20cc2057c0af017208741a340b98436086419240af87060c9c10f8350814f049c16e82d5027d025e105811b047d025601d836680ef08d41a9406380c6041403b406d80da04a4092841c80db1174093841e80c7018c08380f90809018e1ff810108c1015e0ba819e809704a40928420805700ac0258057015603640c6802900c5015e09e833a8057090405380c500ae09d4036807d056a0d5c04a802b019e037401880af01b2012401981310172025c054826f06960d340e1831f05da032204ac095065101b6031820d056a032c11980e7038604ec18f838506fe0c5c036836500b2016c1b440e782760e0202bc05700fa083403140cb82760e1a031c13b012a0d7a02bc057027a0dd202bc2b5018a064c09e837906f6018c04a831f02760d6c18b836f0056032c018821505ce092a028c0e700ae01441fa410384aa093412c847681fb041c09540b7834202dc0cf40fb82da0baa079c1c5028d028605081428083065402040c9830a0322012c025006103c611f81dd04d100a6014803081cf0fec027843881b3008c001405b81ce016c06c40e7832a039a076c1a70405029e1368083057a07940538043051103ae08d80f281d306b41574067807600f41b1404180ce0102073c27b036d019e13d806681cb038404880e281bf0aec14040c3823e084c0614069839601a201fc169007d036e0b282ae81a3083c08f40a18352028205dc18d030d026615e81a0811f0b0c1064081819a026203fc07f011d01a60408068816f062c0b840ad831605bc0cc40ab82da066a052c2a102e502860d78228813f000402640818012020204bc009013d023e00480a080c70adc0314083857a0aba040c0810106030a045c293093901f60c6819e80f7002403d807d076d01ee03d80790759004e009848480fb01f41d0408581fe0cea00dc03b003501de07f810d07f900fe0c18141007e02ea037c127085d007e066801e80ab002406080bf0115010e15780b301c5007e05b80de803b0334070401b807a0cba00cc1bb0299005e1278298802309ec1ab40098022125400880090772024c0784009802e04bc004801103c200640f782fd0602064200cc3c7077a001c0df81250032039a00bc01103c20024097801707920f8c00381b900360efc0eb825902b5006e24a8010802f005c008812d052a02140e5804301a2025c0f681e70036049c08183ae8037006c00840178022005c1e4801b822a04d200bc01103c204b414a801707c6072c02180d1012e07b407240178012001c00f801103c2005c08c812d025e06e415182fd0602006c0218145048207a200dc1b9025e006c08483be8037004409781ed039a0fac07e80e8802f04b409783348023) (ReplayFast.packedGroup 5 0x100fa0af4000807d05d6059c15a800d01f609d416080bb005600e2000c001031e000c002823b057a020c04c80db02ba010c0d54005801a009c08a82c3041a025c00e8006800700040c7800d04ea000c00280310026003c1618025041a007411280b90036114a002c02b001a0084005400384da00ac006800300160b0c03b400384da00ac0188003022a01da001c0130002063c0068275032e00741068007045e08ac00180b9003604dc2234003800600340b6810f020900060cd800d000a001c0008015002100060cf82c30336003405580010092001400380d7011609d40cf80a505820a1c0068275008a00ac04a80c900be1152002c0170002026c0028031005a03140698009030e120c009849d00ea01fc253807300a9002600b8001000a00c401680d3013605e40be80c2800b005c00080490336003405581130012035c08f820f0356098c08182b3005e017c0028382801300bc000809b033e00cc01b80bf01820024054808902120b0c015807b064d005e00680ab00b2013200ac00d01b200a2008c0d7033e0034055827500220afc130811b01ea0364031401184560a44050817e801f00ac1a7400d801a081400782c30005003e07b800d040a003c008825f03ba080c0d380db047d0046018800d040a0c1c00a807d04ca004404380e0802b0054006c01f01ed000e246800d0016000c03e8046801b06840058205003d002e017800b001a000c02b8489060e00fa005c00d0016000c02b848904ae0e0a006c0c5034200340908113006a0062006c00b034204440b7811300060034134800701aa013c0368121002e01040948023014600f421f402388ae023403c8326802f005c04e80650856067420c80a3007a104a00bc423002e1094058808d015d002e0d08113005e002c011813104d20e0c025806e8047008c1838023034200bc02b8489022600d61338027011e025a011c02f00ae122400cc0c5041a08aa005c25b00070684017805100b6044c0118057000612242428053001610c402e844c8017121401a800b00820174221400b890a10a420b81b900160064034841a80330064180803b0265014e13480cb07060184093805308d101862148125086d016e0288111022611942388041005e10b2028c05102c602da028c02f00a203f4079847100b610b2028c02f08520174028405b8342044c07984ab00ba1122029c1310706029c08040518956110a027c0b5056a038a01fc047007e0ad408a8061004605b4089811704620dfc1c3838100b601241b44047807e0ad408a801f008e03741068010808f)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10141 : (runProg 5 (evenMask 217) (s10141,get4 s10141 0) p10141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h20 h24 h40 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u40 (R u24 (R u16 Z373 16) 24) 40)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u72 := (R (R (R (R (R Z4796 u8 8) u20 20) u60 60) u84 84) u124 124)
  have u14 := (R (R (R (R (R Z5085 u20 20) u60 60) u78 78) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u79 := (R (R (R (R (R Z5205 u15 15) u20 20) u60 60) u84 84) u124 124)
  have u96 := (R (R (R (R (R Z5370 u20 20) u32 32) u60 60) u84 84) u124 124)
  have u112 := (R (R (R (R (R Z5409 u20 20) u48 48) u60 60) u84 84) u124 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u111 := (R u112 (R u109 (R u79 Z2412 79) 109) 112)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u69 := (R u79 (R u72 (R u71 Z328 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u11 := (R u75 Z512 75)
  have u23 := (R (R (R (R (R Z5337 u20 20) u60 60) u84 84) u87 87) u124 124)
  have good : Claims4 f s10141 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2676 u84 84) u124 124),(R Z6843 u98 98),(R u65 Z21 65)⟩,⟨Z1128,Z3044,Z7846,Z1128⟩,⟨(R u40 Z1825 40),Z3794,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u45 Z2334 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z2757,(R Z6995 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1344,Z3195,Z1344,Z1344⟩,⟨Z1924,Z3885,Z1924,Z1924⟩,⟨(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),Z6048,(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨(R u14 Z478 14),Z2840,(R Z7254 u98 98),(R u14 Z478 14)⟩,⟨(R u93 Z1497 93),(R u112 (R u96 Z3306 96) 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2084 45),(R (R Z5383 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z2877,(R Z7735 u98 98),(R (R Z906 u17 17) u20 20)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z3633,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2223,(R (R Z5614 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2604 113),Z6644,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u49 Z2682 49),Z6864,(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R Z3049 u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1833,Z3811,Z1833,Z1833⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5847 u60 60) u124 124),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u72 Z285 72),Z2783,(R Z7000 u98 98),(R u72 Z285 72)⟩,⟨Z1358,Z3234,Z1358,Z1358⟩,⟨(R u40 Z1940 40),(R (R (R (R Z5324 u20 20) u60 60) u84 84) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2508 113),Z6076,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R u40 Z2846 40),Z7264,(R u79 (R u75 Z550 75) 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3352,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2150,(R (R Z5389 u20 20) u84 84),Z2150,Z2150⟩,⟨(R u113 Z2553 113),(R Z6552 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z2892 u88 88) u104 104),(R Z7758 u98 98),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z3649,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u12 Z2246 12),(R (R Z5677 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2720 113),Z6877,(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R u109 (R u93 Z3141 93) 109),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1853,Z3861,Z1853,Z1853⟩,⟨(R u109 Z2360 109),Z5956,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z2787,Z7026,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u75 Z1394 75),(R (R Z3261 u95 95) u111 111),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R (R Z5349 u20 20) u60 60) u84 84) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6092,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R u40 Z2852 40),Z7285,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z3489,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2159,(R (R Z5413 u20 20) u84 84),Z2159,Z2159⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u84 84),Z2965,Z7786,(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3719,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5760,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2628,Z6726,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2748,Z6954,(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z3169,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z1870 u98 98) u104 104),Z3875,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u112 (R (R Z2482 u104 104) u111 111) 112),Z6008,(R u112 (R (R Z2482 u104 104) u111 111) 112),(R u112 (R (R Z2482 u104 104) u111 111) 112)⟩⟩,⟨⟨Z459,(R (R Z2836 u87 87) u103 103),Z7243,Z459⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R u112 Z3298 112),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u40 (R u39 Z2031 39) 40),(R (R Z5378 u20 20) u84 84),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R u49 Z2525 49),(R Z6412 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R u40 (R u24 Z2859 24) 40),Z7559,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1566 29),Z3595,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2187 u98 98),(R (R Z5417 u20 20) u84 84),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2590 49),Z6596,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z1107 24),Z3015,Z7834,(R u24 Z1107 24)⟩,⟨(R u40 Z1819 40),Z3756,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u109 Z2322 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6813,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R Z2678 u84 84) u124 124),(R Z6845 u98 98),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1139,(R Z3046 u124 124),Z1139,Z1139⟩,⟨(R u40 Z1829 40),Z3795,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u45 Z2335 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z180 72),Z2764,(R Z6996 u98 98),(R u72 Z180 72)⟩,⟨Z1347,Z3207,Z1347,Z1347⟩,⟨(R u40 Z1935 40),(R (R Z5317 u20 20) u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6052,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z2841,(R Z7256 u98 98),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R u112 (R u96 Z3310 96) 112),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R Z2133 u97 97),(R (R Z5386 u20 20) u84 84),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2532 49),Z6500,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z2889 u88 88) u104 104),(R Z7736 u98 98),(R (R Z907 u17 17) u20 20)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z3635,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u75 Z2224 75),Z5618,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2708 113),Z6869,(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R Z3050 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,Z3813,Z1834,Z1834⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z5857 u60 60) u124 124),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u72 Z289 72),Z2784,Z7004,(R u72 Z289 72)⟩,⟨Z1360,Z3235,Z1360,Z1360⟩,⟨Z1943,(R (R Z5325 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R u24 Z2847 24),Z7280,(R u79 (R u75 Z551 75) 79)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3357,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2151,(R (R (R (R Z5400 u20 20) u60 60) u84 84) u124 124),Z2151,Z2151⟩,⟨(R u113 Z2555 113),(R Z6556 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R u49 Z2895 49),(R Z7760 u98 98),(R (R Z933 u81 81) u84 84)⟩,⟨Z1765,Z3691,Z1765,Z1765⟩,⟨(R u112 Z2269 112),(R (R Z5702 u60 60) u124 124),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2726 113),Z6912,(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u109 (R u93 Z3147 93) 109),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z1864,Z3866,Z1864,Z1864⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5980,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u23 Z2796 23),Z7028,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u75 Z1396 75),(R (R Z3263 u95 95) u111 111),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R (R Z5360 u20 20) u60 60) u84 84) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2522,(R Z6196 u98 98),Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R u24 Z2853 24),Z7287,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1531 93),Z3495,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2178,(R (R Z5414 u20 20) u84 84),Z2178,Z2178⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z2993 u124 124),Z7789,(R u29 (R u23 Z1044 23) 29)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3722,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5771 u60 60) u124 124),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2649 u60 60),Z6750,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2749,Z6958,(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z3181,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z3876,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),Z6012,(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z2837 u87 87) u103 103),(R Z7248 u98 98),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R u96 Z3299 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u40 (R u39 Z2033 39) 40),(R (R (R (R Z5379 u20 20) u60 60) u84 84) u124 124),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z585 12),(R u40 (R u24 Z2860 24) 40),Z7625,(R u12 Z585 12)⟩,⟨(R u29 (R u23 Z1568 23) 29),Z3613,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨Z2189,(R (R Z5470 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u49 Z2591 49),Z6600,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 Z1108 24),Z3018,Z7835,(R u24 Z1108 24)⟩,⟨Z1821,Z3763,Z1821,Z1821⟩,⟨(R u109 Z2323 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6834,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z2679 u84 84) u124 124),Z6850,(R u1 Z38 1)⟩,⟨Z1140,(R Z3047 u124 124),Z1140,Z1140⟩,⟨(R u40 Z1830 40),Z3799,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5814 u60 60) u124 124),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z2773,(R Z6998 u98 98),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1348,Z3208,Z1348,Z1348⟩,⟨(R u40 Z1936 40),(R (R Z5318 u20 20) u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2506 113),(R Z6064 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R u40 Z2843 40),Z7259,(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),Z3318,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2136,(R (R (R (R Z5387 u20 20) u60 60) u84 84) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2549 113),(R Z6536 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z927,(R (R Z2890 u88 88) u104 104),(R Z7740 u98 98),Z927⟩,⟨(R Z1733 u33 33),Z3639,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u75 Z2225 75),(R (R Z5622 u60 60) u124 124),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2713 113),Z6874,(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),(R u45 (R u29 Z3115 29) 45),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1837 40),Z3816,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z5869 u60 60) u124 124),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z2785,Z7008,(R (R Z298 u69 69) u78 78)⟩,⟨Z1369,Z3237,Z1369,Z1369⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5342 u20 20) u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2512 113),Z6084,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),(R u40 (R u24 Z2850 24) 40),Z7282,(R (R u75 (R Z562 u67 67) 75) u76 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z3359,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2154,(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),Z2154,Z2154⟩,⟨(R u113 Z2557 113),(R Z6560 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R u113 Z2921 113),(R Z7761 u98 98),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z3708,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u112 Z2273 112),Z5757,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u113 Z2616 113),Z6683,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2734,Z6914,(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R u109 (R u93 Z3150 93) 109),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R (R Z1865 u98 98) u104 104),Z3868,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u45 Z2394 45),(R Z5992 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u39 (R u23 Z2807 23) 39),Z7029,(R u75 (R u65 Z446 65) 75)⟩,⟨Z1413,Z3264,Z1413,Z1413⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R Z5373 u20 20) u84 84),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z580 12),(R u40 (R u24 Z2856 24) 40),Z7290,(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),Z3498,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2183 u98 98),(R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z2995 u124 124),Z7825,(R u93 Z1077 93)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3737,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u109 Z2315 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2651 u20 20),Z6759,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2750,(R Z6982 u98 98),(R u1 Z104 1)⟩,⟨Z1307,Z3182,Z1307,Z1307⟩,⟨(R u109 Z1905 109),Z3879,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6016,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z2838 u87 87) u103 103),(R Z7251 u98 98),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1486 93),(R u112 (R u96 Z3300 96) 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z5380 u20 20) u84 84),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z2867,(R Z7692 u98 98),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z3620,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R Z2212 u11 11),Z5477,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u113 Z2602 113),Z6632,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z1111 24),Z3038,Z7836,(R u24 Z1111 24)⟩,⟨Z1822,Z3765,Z1822,Z1822⟩,⟨(R u109 Z2325 109),Z5798,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2660,(R Z6839 u98 98),Z2660,Z2660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z2680 u84 84) u124 124),Z6851,(R u1 Z39 1)⟩,⟨Z1141,(R Z3048 u124 124),Z1141,Z1141⟩,⟨(R u40 Z1831 40),Z3800,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u45 Z2337 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 Z267 14),Z2781,(R Z6999 u98 98),(R u14 Z267 14)⟩,⟨Z1353,Z3216,Z1353,Z1353⟩,⟨(R u40 Z1937 40),(R (R Z5323 u20 20) u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R u24 Z2844 24),Z7262,(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z3351,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2145,(R (R Z5388 u20 20) u84 84),Z2145,Z2145⟩,⟨(R u113 Z2552 113),(R Z6548 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z2891 u88 88) u104 104),(R Z7754 u98 98),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),Z3642,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2242,(R (R Z5647 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2719 113),Z6876,(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),(R u45 (R u29 Z3121 29) 45),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,Z3854,Z1852,Z1852⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z5870 u60 60) u124 124),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z2786,Z7022,(R u72 (R u71 Z380 71) 72)⟩,⟨(R u75 Z1389 75),(R (R Z3260 u95 95) u111 111),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5345 u20 20) u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2515 113),Z6088,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z2851,Z7284,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z3458,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2156,(R (R (R (R Z5412 u20 20) u60 60) u84 84) u124 124),Z2156,Z2156⟩,⟨Z2575,(R Z6564 u98 98),Z2575,Z2575⟩⟩,⟨⟨(R (R (R (R Z985 u67 67) u81 81) u84 84) u87 87),Z2946,(R Z7762 u98 98),(R (R (R (R Z985 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3710,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u112 Z2279 112),(R (R Z5758 u60 60) u124 124),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2742,Z6916,(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R u109 (R u93 Z3151 93) 109),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z1867 u98 98) u104 104),Z3874,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u112 Z2473 112),Z5996,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z2815,Z7030,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1440 96),Z3266,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z5375 u20 20) u84 84),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R u49 Z2524 49),Z6384,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R u40 Z2857 40),(R Z7526 u98 98),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 (R u23 Z1564 23) 29),Z3505,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨(R Z2184 u98 98),(R (R (R (R Z5416 u20 20) u60 60) u84 84) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z1095,(R Z2998 u124 124),Z7833,Z1095⟩,⟨Z1818,Z3739,Z1818,Z1818⟩,⟨(R u109 Z2316 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6801,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨Z141,Z2754,Z6987,Z141⟩,⟨Z1335,Z3183,Z1335,Z1335⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3882,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),Z6036,(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z2839 u87 87) u103 103),(R Z7252 u98 98),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),(R u112 Z3304 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R Z5381 u20 20) u84 84),(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R u40 (R Z2056 u8 8) 40) u48 48)⟩,⟨(R u49 Z2528 49),Z6432,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z2871,Z7725,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z3632,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u75 Z2219 75),(R (R Z5478 u60 60) u124 124),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u113 Z2603 113),Z6636,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z1127,Z3043,Z7844,Z1127⟩,⟨(R u40 Z1824 40),Z3793,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z5799 u60 60) u124 124),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z2666,(R Z6842 u98 98),Z2666,Z2666⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10141 ok10141)
