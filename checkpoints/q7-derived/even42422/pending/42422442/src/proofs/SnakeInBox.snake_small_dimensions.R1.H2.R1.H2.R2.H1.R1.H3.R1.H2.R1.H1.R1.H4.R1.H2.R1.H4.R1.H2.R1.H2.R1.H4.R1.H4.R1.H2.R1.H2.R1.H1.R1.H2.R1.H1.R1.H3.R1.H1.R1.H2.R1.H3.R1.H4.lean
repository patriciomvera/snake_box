import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24035 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155906297886) (lf 90117) (lf 90117)) (node (lf 11511056563710617616408) (lf 1130494775867523092) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 140752589668568) (lf 8707601874500905631764) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 1153029269094957112) (lf 3424567) (lf 3424567))) (node (node (lf 12080816274) (lf 14227767374) (lf 12080816274) (lf 12080816274)) (node (lf 11806208975238779502624) (lf 1044926383417786406) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047258185) (lf 8560172038198548529174) (lf 7047258185) (lf 7047258185)) (node (lf 3506557) (lf 9076897090125446414440) (lf 3506557) (lf 3506557))) (node (node (lf 15369347237) (lf 8855355984270085161004) (lf 15369347237) (lf 15369347237)) (node (lf 990904631520952460) (lf 1130534362850115672) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011731837160) (lf 1044943972181000224) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 94568939438124)) (node (node (lf 1369155862660497452) (lf 8855446067257749012544) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106505241) (lf 6124994650483552600078) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224653501) (lf 9076861023945032040484) (lf 141304224653501) (lf 141304224653501)) (lf 94562832187416))) (node (node (node (lf 1543626759) (lf 105564793733166) (lf 1543626759) (lf 1543626759)) (node (lf 1548443) (lf 1130512368188047382) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 9076680871163843870740) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 9076897063737167347768) (lf 3342661) (lf 3342661))) (node (node (lf 10604437650) (lf 6715398556030482104350) (lf 10604437650) (lf 10604437650)) (node (lf 1630403) (lf 138003205521456) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 1153051257046138902) (lf 68726792233005) (lf 68726792233005)) (lf 10939383832)) (node (node (lf 15637880999) (lf 864786791201767470) (lf 15637880999) (lf 15637880999)) (node (lf 6510190665) (lf 1108016358136594459) (lf 6510190665) (lf 6510190665)) (node (lf 68727329169461) (lf 1108015258624950304) (lf 68727329169461) (lf 68727329169461)) (lf 98966985883700)) (node (node (lf 64325255864341) (lf 698136016963354636) (lf 64325255864341) (lf 64325255864341)) (node (lf 778267) (lf 7231862345302922264590) (lf 778267) (lf 778267)) (node (lf 141304157569248) (lf 8560262118987189125158) (lf 141304157569248) (lf 141304157569248)) (lf 98961281417240))) (node (node (node (lf 1207006484530044932) (lf 131953475846196) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4094074925) (lf 138004547862560) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 747680004065984534) (lf 15638241477) (lf 15638241477)) (node (lf 3490135) (lf 9003056050843736145988) (lf 3490135) (lf 3490135))) (node (node (lf 253979) (lf 86867190546462) (lf 253979) (lf 253979)) (node (lf 47834057990151) (lf 1130512370469748792) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298226494919463764140) (lf 882796790993436704) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 12885450816)) (node (node (lf 59926672416805) (lf 8265006135112823734324) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 891789696731185164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 882795691481890852) (lf 7986667575) (lf 7986667575)) (lf 131954482479182)) (node (node (lf 65424767508519) (lf 1130512367516958732) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 7969876223440722624526) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1044942872669356080) (lf 3277077) (lf 3277077)) (lf 1008911876090232856))) (node (node (node (lf 1171597) (lf 123158187999296) (lf 1171597) (lf 1171597)) (node (lf 516151) (lf 1044925283906158628) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 8707601875600417259542) (lf 7449927719) (lf 7449927719)) (node (lf 3244399) (lf 8781713137456840015942) (lf 3244399) (lf 3244399))) (node (node (lf 53330676293663) (lf 810742496698466348) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758980235) (lf 1130537660042870852) (lf 13758980235) (lf 13758980235)) (node (lf 131957436235950) (lf 882806686598234144) (lf 131957436235950) (lf 131957436235950)) (lf 15033172035)) (node (node (lf 61026049777679) (lf 918834385313693750) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 7305793435686459179020) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852466233) (lf 8560172045895129923620) (lf 7852466233) (lf 7852466233)) (lf 16912449560)) (node (node (lf 9076653869361651925158) (lf 1130493675953225742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 7231799298206673846292) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 140751984590896) (lf 3211559) (lf 3211559)) (lf 138546787237912)))) (node (node (node (node (lf 1204363) (lf 100067101294636) (lf 1204363) (lf 1204363)) (node (lf 12953526453) (lf 1130512368053829652) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 7305658332095684329492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 8781541992974418231352) (lf 3359035) (lf 3359035))) (node (node (lf 14228553877) (lf 16912449614) (lf 14228553877) (lf 14228553877)) (node (lf 141300197728441) (lf 1071947981182058534) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145189) (lf 8560181045397803286550) (lf 16175145189) (lf 16175145189)) (node (lf 3408255) (lf 9076897092324469669996) (lf 3408255) (lf 3408255))) (node (node (lf 10847144912193109418018) (lf 1135001672419491884) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1062970472097415308) (lf 1130533264412213352) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663525096) (lf 140750776483872) (lf 140753663525096) (lf 140753663525096)) (lf 810743601377476654)) (node (node (lf 3691421747) (lf 131948912164936) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 738668406630514702) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 1107976775717486630) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135001672419213336))) (node (node (node (lf 4764917767) (lf 116559910174766) (lf 4764917767) (lf 4764917767)) (node (lf 1564827) (lf 90170355646496) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 8707754996888236507156) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768341) (lf 810734799580200990) (lf 18143619768341) (lf 18143619768341)) (node (lf 42336097181701) (lf 138004547862576) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104127639757) (lf 90163174998048) (lf 139104127639757) (lf 139104127639757)) (lf 138549404860440)) (node (node (lf 1908901) (lf 1080959575597318190) (lf 1908901) (lf 1908901)) (node (lf 1513271052682756168) (lf 140753864188020) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 139104664461525) (lf 140753461166112) (lf 139104664461525) (lf 139104664461525)) (lf 100066497577014)) (node (node (lf 134702591025331) (lf 85221546655756) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 8781388847497343172622) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 9076843010646034153510) (lf 1157563658807279808) (lf 1157563658807279808)) (lf 864791188308672536))) (node (node (node (lf 112161729912970) (lf 112162400469046) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953559213) (lf 17181138976) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 972859988789952534) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 1153051260133146692) (lf 3375457) (lf 3375457))) (node (node (lf 1302559) (lf 1008893184392675358) (lf 1302559) (lf 1302559)) (node (lf 15436669122) (lf 1130537659237564472) (lf 15436669122) (lf 15436669122)) (node (lf 7584210991) (lf 1071947978161569824) (lf 7584210991) (lf 7584210991)) (lf 1597512)) (node (node (lf 130303739125901) (lf 8265060178308352278580) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470319301) (lf 140746883858444) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577872054) (lf 1062939679261065252) (lf 16577872054) (lf 16577872054)) (lf 11543085080)) (node (node (lf 65424633159703) (lf 1130531059214909452) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 9002893891570336563214) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 140750642249776) (lf 3440927) (lf 3440927)) (lf 116553870278680))) (node (node (node (lf 3422740499) (lf 639048) (lf 3422740499) (lf 3422740499)) (node (lf 12953575607) (lf 1130534359360454692) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 8781397859094644441110) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 9076897071433748742214) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 819749695953223724) (lf 319523) (lf 319523)) (node (lf 7315497029) (lf 1044943975603830854) (lf 7315497029) (lf 7315497029)) (node (lf 62129856946225) (lf 1071957873766367264) (lf 62129856946225) (lf 62129856946225)) (lf 16107724912)) (node (node (lf 131404458746023) (lf 1008906378532274230) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 9002893890470824935436) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 8560181053094384680996) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 864777994168942616)) (node (node (lf 9076653868811560468630) (lf 882790748645785614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 81367081943060) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 1071986461069115440) (lf 3326247) (lf 3326247)) (lf 131948912230424)))) (node (node (node (node (lf 1597587) (lf 11543363628) (lf 1597587) (lf 1597587)) (node (lf 499755) (lf 1130537656821645332) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 1044916484390125588) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 8781623057767711047736) (lf 3375425) (lf 3375425))) (node (node (lf 47830836387863) (lf 16107044950) (lf 47830836387863) (lf 47830836387863)) (node (lf 140750441922748) (lf 140754334040102) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726091) (lf 8560262110191096102934) (lf 15906726091) (lf 15906726091)) (node (lf 3539327) (lf 1153056760509939822) (lf 3539327) (lf 3539327))) (node (node (lf 15503581351) (lf 7084369475098456277038) (lf 15503581351) (lf 15503581351)) (node (lf 61028197523471) (lf 1108013062084804712) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 140751984590880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841538044854318)) (node (node (lf 16308936883) (lf 1135019264605536332) (lf 16308936883) (lf 16308936883)) (node (lf 15034163412) (lf 891790796242812942) (lf 15034163412) (lf 15034163412)) (node (lf 210014640652350) (lf 7969876236634862157862) (lf 210014640652350) (lf 210014640652350)) (lf 95662746484760))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 2056371) (lf 16844718112) (lf 2056371) (lf 2056371)) (node (lf 7047258149) (lf 9076843000750429503508) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 9076689904751377694788) (lf 3178833) (lf 3178833))) (node (node (lf 48930482233367) (lf 8264961087021922041886) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681115943859833552900) (lf 134150821412912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091565) (lf 972867685371379744) (lf 139104396091565) (lf 139104396091565)) (lf 11544059948)) (node (node (lf 3154485291) (lf 1080959575597367342) (lf 3154485291) (lf 3154485291)) (node (lf 7718232147) (lf 7305577262904345001996) (lf 7718232147) (lf 7718232147)) (node (lf 1135041812513980596) (lf 747687701318516772) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080969474624847936)) (node (node (lf 6936804533563976614036) (lf 747682759690207244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 7231871352502177021966) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 882806686598234160) (lf 3416479) (lf 3416479)) (lf 954863182198259736))) (node (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 90170355744804) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041038983332) (lf 1107967979624333334) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539297) (lf 8781623065464292442182) (lf 3539297) (lf 3539297))) (node (node (lf 86441664369572064459407374) (lf 1080950779504410654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5973286983) (lf 891820488761327684) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 108856349163552) (lf 7449731119) (lf 7449731119)) (lf 1335374)) (node (node (lf 1062952877763674252) (lf 864791189248278582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307415701) (lf 7969732107153134878732) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913385) (lf 140748494602276) (lf 7986913385) (lf 7986913385)) (lf 12885426200)) (node (node (lf 93696104730989123407757334) (lf 1130534357749841932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305037) (lf 8560262105793049591822) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 1071965570347876400) (lf 3277089) (lf 3277089)) (lf 138546787188760))) (node (node (node (lf 12013723795) (lf 16107044936) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 140754334023716) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 972859988790083606) (lf 16577847527) (lf 16577847527)) (node (lf 3449251) (lf 9003056061838852423768) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 100344827939107644646129676) (lf 1130534361642156102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194665) (lf 972885277557686304) (lf 7584194665) (lf 7584194665)) (lf 810737553727979550)) (node (node (lf 1071952929991475342) (lf 8265060184905422045248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215052822) (lf 8560262104693537964044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 9076689887159191650340) (lf 2056427) (lf 2056427)) (lf 954849988058529816)) (node (node (lf 3825655861) (lf 1044920335231418382) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1107966880112705556) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 140753461166128) (lf 3211569) (lf 3211569)) (lf 98966650126366)))) (node (node (node (node (lf 4630618117) (lf 131952938975276) (lf 4630618117) (lf 4630618117)) (node (lf 11584834534455200006170) (lf 738675561106538518) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 9076843020541638803512) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 138554572243056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 581699) (lf 138001863180336) (lf 581699) (lf 581699)) (node (lf 68726792478765) (lf 8707908120375079010326) (lf 68726792478765) (lf 68726792478765)) (lf 98966985670680)) (node (node (lf 12416508069) (lf 8264961095818015064110) (lf 12416508069) (lf 12416508069)) (node (lf 7583948877) (lf 1099008061853302892) (lf 7583948877) (lf 7583948877)) (node (lf 8389566549) (lf 1108013059601661984) (lf 8389566549) (lf 8389566549)) (lf 864790095440904244)) (node (node (lf 1482805) (lf 1135039055815114830) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 140747018076174) (lf 778333) (lf 778333)) (node (lf 141304224686305) (lf 7969885243834116915238) (lf 141304224686305) (lf 141304224686305)) (lf 1135002771930857496))) (node (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 138001997414432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 9003083046053221351444) (lf 7852564517) (lf 7852564517)) (node (lf 3359063) (lf 8781623064364780814404) (lf 3359063) (lf 3359063))) (node (node (lf 48932092911641) (lf 864777995108745246) (lf 48932092911641) (lf 48932092911641)) (node (lf 125358554259650) (lf 17181138992) (lf 125358554259650) (lf 125358554259650)) (node (lf 9298240007368016167116) (lf 1098968476816801824) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 12080930868)) (node (node (lf 11745452171) (lf 7084369478396991160372) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 7305586270103599759372) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 7969741127546529169444) (lf 2023543) (lf 2023543)) (lf 13086867528)) (node (node (lf 9002857884217955877012) (lf 1130504670935449612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 7231952417295469838350) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 1071957873766367280) (lf 3195149) (lf 3195149)) (lf 918839882200645656))) (node (node (node (lf 10671480971) (lf 112163071557696) (lf 10671480971) (lf 10671480971)) (node (lf 4362592287) (lf 1130511269615927332) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 7231862349700968775702) (lf 7047274567) (lf 7047274567)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857))) (node (node (lf 999903581552459918) (lf 783720898934194220) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047028805) (lf 1130531062973005892) (lf 7047028805) (lf 7047028805)) (node (lf 131957436268774) (lf 130849266073632) (lf 131957436268774) (lf 131957436268774)) (lf 1335382)) (node (node (lf 26941189316623) (lf 100060793208886) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 891789696731316236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 8560118002699601379364) (lf 7986815033) (lf 7986815033)) (lf 14227767320)) (node (node (lf 135802102669479) (lf 140754333827084) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 9076842997451894620174) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 1044953867785797680) (lf 3260709) (lf 3260709)) (lf 116553870327832))) (node (node (node (lf 46732801155093) (lf 13690912844) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221944865) (lf 882796796832153638) (lf 35738221944865) (lf 35738221944865)) (node (lf 16577781927) (lf 7969822184643240591382) (lf 16577781927) (lf 16577781927)) (node (lf 3391869) (lf 1153056759033544792) (lf 3391869) (lf 3391869))) (node (node (lf 10773348927599370608674) (lf 94563771940908) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130306960629957) (lf 140754334302278) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107241) (lf 1098986069003108384) (lf 132507192107241) (lf 132507192107241)) (lf 94568939323436)) (node (node (lf 62125695688749) (lf 1080969471202017344) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106603545) (lf 6051198666989325418510) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585126035516) (lf 8707908128071660404772) (lf 1711436585126035516) (lf 1711436585126035516)) (lf 1134993975837704216)) (node (node (lf 35737953542169) (lf 1071941932995690510) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345490649) (lf 7231862348601457147924) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 8560172056890246201400) (lf 3375413) (lf 3375413)) (lf 112160789856286))))) (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (node (lf 106115288719541) (lf 85222083657748) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589652184) (lf 9076536755975767752724) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506487) (lf 7969885253729721565240) (lf 3506487) (lf 3506487))) (node (node (lf 14228299922) (lf 704590) (lf 14228299922) (lf 14228299922)) (node (lf 11806208975238511067168) (lf 1130531060959739942) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7584161865) (lf 8707745990788493377558) (lf 7584161865) (lf 7584161865)) (node (lf 3539325) (lf 1153056760107286632) (lf 3539325) (lf 3539325))) (node (node (lf 1026919682631049378) (lf 94563771990060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062962225558880396) (lf 1130538760896692312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990184) (lf 1062958370958917664) (lf 132507124990184) (lf 132507124990184)) (lf 1080958479508570156)) (node (node (lf 1369155863667154990) (lf 1080976068271767624) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5973401625) (lf 675618012652552206) (lf 5973401625) (lf 5973401625)) (node (lf 139104127525053) (lf 828753594659766310) (lf 139104127525053) (lf 139104127525053)) (lf 918828887084204056))) (node (node (node (lf 2617368583) (lf 11677532206) (lf 2617368583) (lf 2617368583)) (node (lf 2056381) (lf 1130531059885998102) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 1153029266679037972) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 1153055657374416952) (lf 3162439) (lf 3162439))) (node (node (lf 12215050386) (lf 783713201815928862) (lf 12215050386) (lf 12215050386)) (node (lf 1663171) (lf 127553751547952) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 9076897045045469675542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 116559171977240)) (node (node (lf 1908903) (lf 864786791738638382) (lf 1908903) (lf 1908903)) (node (lf 7583932489) (lf 1130538762373087342) (lf 7583932489) (lf 7583932489)) (node (lf 139104664576213) (lf 140753326932000) (lf 139104664576213) (lf 139104664576213)) (lf 954870335466537012)) (node (node (lf 64324987297813) (lf 698139315498287116) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 7305649321597894688782) (lf 680011) (lf 680011)) (node (lf 141304157569216) (lf 8781623047872106397734) (lf 141304157569216) (lf 141304157569216)) (lf 98961818288152))) (node (node (node (lf 11610988683) (lf 138550545711156) (lf 11610988683) (lf 11610988683)) (node (lf 8389107765) (lf 138004682096672) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 82466593570838) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 9076843027138708570180) (lf 3391835) (lf 3391835))) (node (node (lf 1302683) (lf 1080950779504295966) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 1130522266074546232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007367613317292) (lf 891803990382395424) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087801408)) (node (node (lf 59926672416781) (lf 954862082686779444) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530437) (lf 1044912086343483404) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 891802890870849572) (lf 7986667575) (lf 7986667575)) (lf 138551552344142)) (node (node (lf 65424767508503) (lf 972862741059141644) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 8560172033800502018062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 1062957271447273520) (lf 3277079) (lf 3277079)) (lf 1080969471201902616))) (node (node (node (lf 1163404) (lf 131954281152576) (lf 1163404) (lf 1163404)) (node (lf 4228243487) (lf 1130531060825522212) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 747680004737122326) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 9003074066341757288518) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293657) (lf 8264952087519248678956) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053954476615417994) (lf 1130538759554515012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 891813885987192864) (lf 131407344877742) (lf 131407344877742)) (lf 15033983072)) (node (node (lf 91277957943850287122169870) (lf 954863182198456374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 7969876222341210996748) (lf 65426915254295) (lf 65426915254295)) (node (lf 7047159865) (lf 8707745998485074772004) (lf 7047159865) (lf 7047159865)) (lf 774706000279355416)) (node (node (lf 9076653869361651925142) (lf 747682759824424974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 7305586274501646270484) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 1062977062656868400) (lf 3227943) (lf 3227943)) (lf 116554004594712)))) (node (node (node (node (lf 1335435) (lf 105564659515436) (lf 1335435) (lf 1335435)) (node (lf 105565532897460) (lf 1044920335634071572) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 882786895388868628) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 9076689898154307928120) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 1130534359494672422) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957033582820) (lf 8707754997987748134934) (lf 131957033582820) (lf 131957033582820)) (node (lf 3441023) (lf 1153055660864077932) (lf 3441023) (lf 3441023))) (node (node (lf 10847144907794593103878) (lf 1008900880974135340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 1130534363923857512) (lf 7449731143) (lf 7449731143)) (node (lf 16577896691) (lf 1044953867785797664) (lf 16577896691) (lf 16577896691)) (lf 864786796906020910)) (node (node (lf 92487031301390908245950482) (lf 138546787237960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288921) (lf 747675606019473422) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513899808129212) (lf 7231952430489609371686) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 864786790262095896))) (node (node (node (lf 4765048839) (lf 11677646894) (lf 4765048839) (lf 4765048839)) (node (lf 2056383) (lf 137999715434528) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 9076689878363098628116) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 8707755023276515573828) (lf 3342663) (lf 3342663))) (node (node (lf 31337759301653) (lf 819741998432305182) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943860034904130) (lf 130849266073627) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104396091621) (lf 828752495148040224) (lf 139104396091621) (lf 139104396091621)) (lf 10940039198)) (node (node (lf 1908921) (lf 954858784151945262) (lf 1908921) (lf 1908921)) (node (lf 1513271053890732108) (lf 140754334679156) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 139104664461493) (lf 1108019656671526944) (lf 139104664461493) (lf 139104664461493)) (lf 107214598225974)) (node (node (lf 134702322573477) (lf 137998104789004) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 9002749776382260445198) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 9076861025044543668262) (lf 3187075) (lf 3187075)) (lf 100060390408216))) (node (node (node (lf 1171471) (lf 12214452278) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 17181925408) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 1044917583901622294) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 9003083072441500418116) (lf 3408225) (lf 3408225))) (node (node (lf 18144022421519) (lf 1080950779504345118) (lf 18144022421519) (lf 18144022421519)) (node (lf 4899528773) (lf 1130538758749208632) (lf 4899528773) (lf 4899528773)) (node (lf 62129856700463) (lf 1107976775717404704) (lf 62129856700463) (lf 62129856700463)) (lf 13691543628)) (node (node (lf 846771849111306380) (lf 1008905279020580916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007239381) (lf 6789140486433576091660) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259766) (lf 1071946878650023972) (lf 135805928259766) (lf 135805928259766)) (lf 11677319192)) (node (node (lf 93696104730989123407855654) (lf 1062934733606715404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 7969885230639977381902) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 972886377069330480) (lf 3490079) (lf 3490079)) (lf 5771952152))) (node (node (node (lf 10134659219) (lf 14227767368) (lf 10134659219) (lf 10134659219)) (node (lf 12953575599) (lf 1098968479434702884) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 828744798566744086) (lf 16577798375) (lf 16577798375)) (node (lf 3375481) (lf 1153056757825585222) (lf 3375481) (lf 3375481))) (node (node (lf 352291) (lf 8264961094718503436332) (lf 352291) (lf 352291)) (node (lf 5167947789) (lf 1130531063107223622) (lf 5167947789) (lf 5167947789)) (node (lf 7584211049) (lf 1107986671322202144) (lf 7584211049) (lf 7584211049)) (lf 16912769148)) (node (node (lf 131403384938639) (lf 1080963973643943990) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 8707755005684329529380) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 86866250678296)) (node (node (lf 1515577) (lf 1130511268139532302) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 882786895388737556) (lf 778319) (lf 778319)) (node (lf 3457325) (lf 1099008059235991600) (lf 3457325) (lf 3457325)) (lf 1080987063388209176)))) (node (node (node (node (lf 106663500726410) (lf 116559775957036) (lf 106663500726410) (lf 106663500726410)) (node (lf 516147) (lf 1130538756333289492) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 1062930883168043028) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 9002983986652628320312) (lf 3408193) (lf 3408193))) (node (node (lf 47830433718279) (lf 16912449622) (lf 47830433718279) (lf 47830433718279)) (node (lf 140750441922744) (lf 101165472088112) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943819) (lf 8781623039076013375510) (lf 16040943819) (lf 16040943819)) (node (lf 1335320) (lf 1153056760912593012) (lf 1335320) (lf 1335320))) (node (node (lf 15503646887) (lf 819750794525327406) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644899552838074382) (lf 1130538761970434152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1062977062656868384) (lf 2007157) (lf 2007157)) (lf 95668451000366)) (node (node (lf 12282388627) (lf 131948912230478) (lf 12282388627) (lf 12282388627)) (node (lf 1777876) (lf 1062927584633028622) (lf 1777876) (lf 1777876)) (node (lf 210014640521278) (lf 8560172046994641551398) (lf 210014640521278) (lf 210014640521278)) (lf 954858784151683096))) (node (node (node (lf 13624254603) (lf 100067638165556) (lf 13624254603) (lf 13624254603)) (node (lf 1400987) (lf 107762541953056) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 9003074038853966594068) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 1153030369411907652) (lf 3244369) (lf 3244369))) (node (node (lf 48932092846103) (lf 8855256897381701435422) (lf 48932092846103) (lf 48932092846103)) (node (lf 125908377247941) (lf 138005084799024) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057627309) (lf 1044925280483049504) (lf 132507057627309) (lf 132507057627309)) (lf 13087637548)) (node (node (lf 11745468587) (lf 8855392014166615818286) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 9076464693983683182604) (lf 5839151123) (lf 5839151123)) (node (lf 1135041812513849524) (lf 6789149506826970382372) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 112161125400648)) (node (node (lf 9002857885867424759972) (lf 1130494775330652172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 7969741115451901263886) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 891813885987192880) (lf 3449251) (lf 3449251)) (lf 1008906378532012056))) (node (node (node (lf 9961448981879698046982) (lf 131953610063926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564735) (lf 137999715532836) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 6125057705276382412822) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 9076770970644182138950) (lf 3162467) (lf 3162467))) (node (node (lf 855771350710796430) (lf 9298239963929923944478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028807) (lf 1130512371275055172) (lf 7047028807) (lf 7047028807)) (node (lf 110620845065368920025317422) (lf 118753161773088) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 639043)) (node (node (lf 1062952877763625100) (lf 864791189785149494) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771093) (lf 9002749775282748817420) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913369) (lf 7231952429390097743908) (lf 7986913369) (lf 7986913369)) (lf 589848)) (node (node (lf 101717107957927) (lf 1098963530625744908) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 8781623034677966864398) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 1098987168514752560) (lf 3178789) (lf 3178789)) (lf 112155421147160))) (node (node (node (lf 14161207443) (lf 16912449608) (lf 14161207443) (lf 14161207443)) (node (lf 12819226783) (lf 91269867372582) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 1071939182068629526) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 9076843038133824847960) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 8855301941074556616748) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 1130537660177088582) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 1044942872669356064) (lf 62129722695729) (lf 62129722695729)) (lf 783720904101576748)) (node (node (lf 1071961176664260750) (lf 954868679756595264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 8707836057283482812428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 1153030367264423972) (lf 2072701) (lf 2072701)) (lf 86867190202392)) (node (node (lf 35737953558553) (lf 1130531059349127182) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 140747420729364) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 1108019656671526960) (lf 3244337) (lf 3244337)) (lf 100066161770526)))) (node (node (node (node (lf 2483200005) (lf 138550008840236) (lf 2483200005) (lf 2483200005)) (node (lf 1564861) (lf 1130494776001740822) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 8560172037099036901396) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 8781713129760258621496) (lf 3178821) (lf 3178821))) (node (node (lf 84023517546404981246148614) (lf 6715389548831227346974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 614467) (lf 108862053597232) (lf 614467) (lf 614467)) (node (lf 68727060930637) (lf 9076843001849941131286) (lf 68727060930637) (lf 68727060930637)) (lf 107214463729688)) (node (node (lf 1368229) (lf 8855256906177794457646) (lf 1368229) (lf 1368229)) (node (lf 6510207049) (lf 1130537662727225452) (lf 6510207049) (lf 6510207049)) (node (lf 8389566517) (lf 140753058463776) (lf 8389566517) (lf 8389566517)) (lf 878307492533633076)) (node (node (lf 64324987412501) (lf 1008922871206690900) (lf 64324987412501) (lf 64324987412501)) (node (lf 761939) (lf 6125057700878335901710) (lf 761939) (lf 761939)) (node (lf 141304224686273) (lf 8560181054193896308774) (lf 141304224686273) (lf 141304224686273)) (lf 819754091852234776))) (node (node (node (lf 42334217674757) (lf 12080234548) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575925) (lf 127553751547936) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 9076897043945958047764) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 1153040265016705092) (lf 3408215) (lf 3408215))) (node (node (lf 84628054252200188107210772) (lf 7822284265248361283614) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 17181925424) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 1107975676205760544) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13087703092)) (node (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 738667307118886924) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 8560036937906308562980) (lf 974963) (lf 974963)) (lf 954875284275494988)) (node (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 7305739393590442262542) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 1107986671322202160) (lf 3244301) (lf 3244301)) (lf 105558351282200))) (node (node (node (lf 11745222795) (lf 12885540928) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 891802896575283236) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 7305649325995941199894) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 9003056051943247773766) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140077751713934) (lf 8855220876281263800364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047159881) (lf 1062957274601717828) (lf 7047159881) (lf 7047159881)) (node (lf 1080995317913796782) (lf 134148203610144) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 704579)) (node (node (lf 61026184060967) (lf 100061330079798) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 972854491231944716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986683961) (lf 8707691955289546227748) (lf 7986683961) (lf 7986683961)) (lf 704536)) (node (node (lf 135802102669463) (lf 85221680873486) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 9076861011850404134926) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1062968266563715120) (lf 3309861) (lf 3309861)) (lf 5772001304))) (node (node (node (lf 83418980840614172431630340) (lf 123158993305676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953509409) (lf 1130511269750145062) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503777959) (lf 8781478923887937257494) (lf 15503777959) (lf 15503777959)) (node (lf 3416479) (lf 8781713156148537688168) (lf 3416479) (lf 3416479))) (node (node (lf 10773348923200854310916) (lf 1080958476085690412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793800333) (lf 1044953871208480856) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363565) (lf 1107993268392067104) (lf 141303419363565) (lf 141303419363565)) (lf 918828892922937388)) (node (node (lf 62126769446959) (lf 8265096213702441074752) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 7231790287708884205582) (lf 6510288983) (lf 6510288983)) (node (lf 14020088509751603462204) (lf 9003056033251550101540) (lf 14020088509751603462204) (lf 14020088509751603462204)) (lf 783720896249823256)) (node (node (lf 4362543157) (lf 1130534357884059662) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474265) (lf 7305649324896429572116) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 8707746009480191049784) (lf 3391797) (lf 3391797)) (lf 10603839518))))) (node (node (node (node (node (lf 155659) (lf 138549069316126) (lf 155659) (lf 155659)) (node (lf 12416639157) (lf 137998641790996) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1153011674492731412) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 8560181064089500958776) (lf 3522871) (lf 3522871))) (node (node (lf 116560313360530) (lf 15033172046) (lf 116560313360530) (lf 116560313360530)) (node (lf 11806208974138999439392) (lf 1062940781927301158) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 13282160193960349040712) (lf 9076680872263355498518) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359103) (lf 9076870070726705397868) (lf 3359103) (lf 3359103))) (node (node (lf 1368103) (lf 1008900880974069804) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 140754334449752) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541484) (lf 1071965570347876384) (lf 140753663541484) (lf 140753663541484)) (lf 1080971124496269356)) (node (node (lf 1369155863667154988) (lf 5772001352) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6510288981) (lf 8707538820807587446798) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 882796790993518630) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 94563771711512))) (node (node (node (lf 4764852231) (lf 112161863598126) (lf 4764852231) (lf 4764852231)) (node (lf 1564851) (lf 1130534358420930582) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 7969885233938512265236) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 1153056756886061112) (lf 3211591) (lf 3211591))) (node (node (lf 12215107735) (lf 8855220868584682405918) (lf 12215107735) (lf 12215107735)) (node (lf 1728707) (lf 138004279394352) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 1153056754604359702) (lf 139104396091627) (lf 139104396091627)) (lf 116561319460888)) (node (node (lf 1515685) (lf 8855301942174068244526) (lf 1515685) (lf 1515685)) (node (lf 7584096333) (lf 140754334629998) (lf 7584096333) (lf 7584096333)) (node (lf 139104664576181) (lf 1099009158747635744) (lf 139104664576181) (lf 139104664576181)) (lf 98966985949236)) (node (node (lf 93091568025198314593337380) (lf 1130484879725854732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765570287955020955674) (lf 7969732108252646506510) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304157438144) (lf 9076770953051996094502) (lf 141304157438144) (lf 141304157438144)) (lf 1008905279020367896))) (node (node (node (lf 13758472331) (lf 105565330604086) (lf 13758472331) (lf 13758472331)) (node (lf 8389107757) (lf 138005084799008) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 882787994900365334) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 9003074065242245660740) (lf 3490139) (lf 3490139))) (node (node (lf 1269907) (lf 918821191174160414) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 1130531062167699512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1044926379994693664) (lf 1957999) (lf 1957999)) (lf 1335368)) (node (node (lf 59926403915789) (lf 1008905279020531764) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771155) (lf 1062926485121400844) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577872102) (lf 972867685371478052) (lf 16577872102) (lf 16577872102)) (lf 1135039060579942512)) (node (node (lf 65424633258007) (lf 1130522263121756172) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 8707745986390446866446) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 1071964470836232240) (lf 3424537) (lf 3424537)) (lf 1135012667535654936))) (node (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1062939682415673380) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 7969741119849947774998) (lf 7986798631) (lf 7986798631)) (node (lf 3342703) (lf 9076861042636729712710) (lf 3342703) (lf 3342703))) (node (node (lf 10625756967207516225560) (lf 819749695013699628) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1679437) (lf 140754334285892) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 972878680487821344) (lf 1974385) (lf 1974385)) (lf 16107462768)) (node (node (lf 91277957943849737030778894) (lf 100061330128950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 8560172032700990390284) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862825528) (lf 1153029267752779812) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 783713199668314136)) (node (node (lf 9076626847213796245654) (lf 1130494775464869902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054863) (lf 8559964871516177481748) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 1071984262045827120) (lf 3260711) (lf 3260711)) (lf 1135023662652096536)))) (node (node (node (node (lf 1597579) (lf 11543314476) (lf 1597579) (lf 1597579)) (node (lf 516157) (lf 1130531059751780372) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 891794094777827348) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 1153030368606601272) (lf 3440955) (lf 3440955))) (node (node (lf 17044108140563) (lf 131955623329876) (lf 17044108140563) (lf 17044108140563)) (node (lf 1153027620231151800) (lf 1130537658029604902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 9076689879462610255894) (lf 7449976939) (lf 7449976939)) (node (lf 3473791) (lf 1153056760375722092) (lf 3473791) (lf 3473791))) (node (node (lf 10847144912192639614982) (lf 1080958476085805100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302181903) (lf 1099005862830047336) (lf 5302181903) (lf 5302181903)) (node (lf 16443662547) (lf 1071975465952673824) (lf 16443662547) (lf 16443662547)) (lf 878307492130979886)) (node (node (lf 12282405043) (lf 1135023662652096584) (lf 12282405043) (lf 12282405043)) (node (lf 5973286937) (lf 78068547059726) (lf 5973286937) (lf 5973286937)) (node (lf 9335178535360133824700) (lf 7969822193439333613606) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 95662343831576))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (node (lf 1466539) (lf 137999849668640) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 1153030366190682132) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 8781541999571487998020) (lf 3457357) (lf 3457357))) (node (node (lf 48929945346069) (lf 7527091324072197799966) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 130852286480432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823949) (lf 882795691481792544) (lf 132507057823949) (lf 132507057823949)) (lf 10603749406)) (node (node (lf 127555698213028) (lf 95663283617838) (lf 127555698213028) (lf 127555698213028)) (node (lf 1513271053890732104) (lf 140754334695542) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 139104664330421) (lf 140753863868448) (lf 139104664330421) (lf 139104664330421)) (lf 107215269199936)) (node (node (lf 134702591025317) (lf 738675560435449868) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 9076536752677232869390) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 9076897053841562697766) (lf 3260675) (lf 3260675)) (lf 918834384642424856))) (node (node (node (lf 25840603750411) (lf 116560447045686) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058221) (lf 747687708499165220) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1062931982679539734) (lf 16443547813) (lf 16443547813)) (node (lf 3490145) (lf 8560262136579375169606) (lf 3490145) (lf 3490145))) (node (node (lf 86441664369572614550798358) (lf 1134993975838097438) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933166964805) (lf 140749837656120) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 140748628738080) (lf 7449960527) (lf 7449960527)) (lf 13690830915)) (node (node (lf 1062952877763674276) (lf 1080962874132250676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510599237781) (lf 7231862344203410636812) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577773750) (lf 1098968476816900132) (lf 16577773750) (lf 16577773750)) (lf 12080021528)) (node (node (lf 93696104730989123407855638) (lf 1130533258238197772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 8560181040999756775438) (lf 8389369933) (lf 8389369933)) (node (lf 3178785) (lf 1044943972181000240) (lf 3178785) (lf 3178785)) (lf 123151745351704))) (node (node (node (lf 12013707411) (lf 704584) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 1130537657895387172) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 882787994900496406) (lf 15638257863) (lf 15638257863)) (node (lf 3408249) (lf 8707908156658962727000) (lf 3408249) (lf 3408249))) (node (node (lf 417827) (lf 7527136367765052981292) (lf 417827) (lf 417827)) (node (lf 7315496973) (lf 1062958374113345606) (lf 7315496973) (lf 7315496973)) (node (lf 62129856913457) (lf 140749836845088) (lf 62129856913457) (lf 62129856913457)) (lf 16912449603)) (node (node (lf 855780147877691534) (lf 105558351347776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 8560181039900245147660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 8781541981979301953572) (lf 2072827) (lf 2072827)) (lf 918821190502694936)) (node (node (lf 35737953558581) (lf 891797947900542990) (lf 35737953558581) (lf 35737953558581)) (node (lf 6375989279) (lf 1044916484389994516) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 1108015258624950320) (lf 3457327) (lf 3457327)) (lf 94568603549726)))) (node (node (node (node (lf 1409392645) (lf 11543429164) (lf 1409392645) (lf 1409392645)) (node (lf 516123) (lf 140754333892628) (lf 516123) (lf 516123)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 9076770962947600744504) (lf 3506497) (lf 3506497))) (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (node (lf 140750441906360) (lf 138001057775664) (lf 140750441906360) (lf 140750441906360)) (node (lf 9224444023324234301610) (lf 9076770944255903072278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1597464)) (node (node (lf 127005875364007) (lf 819750794927980590) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231113) (lf 140754334580840) (lf 5302231113) (lf 5302231113)) (node (lf 64329148440629) (lf 1071984262045827104) (lf 64329148440629) (lf 64329148440629)) (lf 1080959579020197934)) (node (node (lf 16308953267) (lf 138546787303502) (lf 16308953267) (lf 16308953267)) (node (lf 1835225) (lf 1071934784021987342) (lf 1835225) (lf 1835225)) (node (lf 210014103650366) (lf 8707745999584586399782) (lf 210014103650366) (lf 210014103650366)) (lf 95663283355672))) (node (node (node (lf 13624270987) (lf 105565196386356) (lf 13624270987) (lf 13624270987)) (node (lf 2056363) (lf 138001863180320) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 9076861015148939018260) (lf 7315693605) (lf 7315693605)) (node (lf 3342673) (lf 8560262135479863541828) (lf 3342673) (lf 3342673))) (node (node (lf 31338296188949) (lf 9297978755151535980574) (lf 31338296188949) (lf 31338296188949)) (node (lf 116561924366530) (lf 135250333057072) (lf 116561924366530) (lf 116561924366530)) (node (lf 139104127590573) (lf 1062939679260966944) (lf 139104127590573) (lf 139104127590573)) (lf 11678277678)) (node (node (lf 11611234443) (lf 1008901980485763118) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 1153002877862707212) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 7231871364596804927524) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 112163272884296)) (node (node (lf 9002857885867424759956) (lf 85221546786828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 891790796242944014) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 972878680487821360) (lf 3482023) (lf 3482023)) (lf 1135007169977434136))) (node (node (node (lf 9961593105863866925062) (lf 138550679928886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362592311) (lf 1130504672546062372) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 738672805482364950) (lf 7449944167) (lf 7449944167)) (node (lf 3195235) (lf 1153040265150922822) (lf 3195235) (lf 3195235))) (node (node (lf 999886538786652302) (lf 783720897994670124) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745223) (lf 1044942872669356059) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192090799) (lf 127550328537120) (lf 132507192090799) (lf 132507192090799)) (lf 1597518)) (node (node (lf 1433647) (lf 8265006136212335362102) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 828739301008605196) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 7305739405685070168100) (lf 7986913337) (lf 7986913337)) (lf 13690830872)) (node (node (lf 135802505339063) (lf 1130537656284774412) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832804045) (lf 9076770939857856561166) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 1107994367903711280) (lf 3195173) (lf 3195173)) (lf 112155958018072))) (node (node (node (lf 7748434236364146507923) (lf 13690847308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 137999849750566) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1107967979624464406) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 9076861052532334362712) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 918828887084433452) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1130538759688732742) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194609) (lf 1062957271447273504) (lf 7584194609) (lf 7584194609)) (lf 810742501865848876)) (node (node (lf 1071961176664227982) (lf 105558888267840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 9076861010750892507148) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 8560262117887677497380) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 1008893184392282136)) (node (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 6510288929) (lf 6125057704176870785044) (lf 6510288929) (lf 6510288929)) (node (lf 3260721) (lf 7305793459875714990136) (lf 3260721) (lf 3260721)) (lf 105563719991326)))) (node (node (node (node (lf 4630683653) (lf 98967723868206) (lf 4630683653) (lf 4630683653)) (node (lf 1548467) (lf 85222217875478) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 8707745989688981749780) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 9003074058645175894072) (lf 3195205) (lf 3195205))) (node (node (lf 100615985488019) (lf 774706002158518302) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 138001997414448) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 8781713111068560949270) (lf 68727060930605) (lf 68727060930605)) (lf 105557411520536)) (node (node (lf 15637733541) (lf 864786790799114286) (lf 15637733541) (lf 15637733541)) (node (lf 7583948873) (lf 140754334613612) (lf 7583948873) (lf 7583948873)) (node (lf 7852564533) (lf 1071986461069115424) (lf 7852564533) (lf 7852564533)) (lf 98966985834548)) (node (node (lf 31339638464533) (lf 9298239993616737894484) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 738668407435853838) (lf 761883) (lf 761883)) (node (lf 141304224555201) (lf 8707755006783841157158) (lf 141304224555201) (lf 141304224555201)) (lf 864790088797028376))) (node (node (node (lf 9887797121270128132100) (lf 12080300084) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575917) (lf 138004279394336) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 1153055654958497812) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 8707908145663846449220) (lf 3424599) (lf 3424599))) (node (node (lf 10330573028832560988180) (lf 9298023791147809767454) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 47834058006599) (lf 882806692436803640) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855504637150434525356) (lf 140748494503968) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 12215148598)) (node (node (lf 1417261) (lf 8855256909476329340980) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 76969035431948) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 9002758795676143108132) (lf 974935) (lf 974935)) (lf 1080976073842098252)) (node (node (lf 1499191) (lf 1130511268005314572) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 8781478919489890746382) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 891820483057057840) (lf 3244303) (lf 3244303)) (lf 954868679756480536))) (node (node (node (lf 11745353871) (lf 116561118134336) (lf 11745353871) (lf 11745353871)) (node (lf 4228309039) (lf 1130512369127571492) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 7969732112650693017622) (lf 7986864231) (lf 7986864231)) (node (lf 3309929) (lf 9076843028238220197958) (lf 3309929) (lf 3309929))) (node (node (lf 35736342749209) (lf 7084360466799689891884) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663051) (lf 1130533261996294212) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 135247849455648) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1597526)) (node (node (lf 61026184060943) (lf 1008906378532159542) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002017000365523092) (lf 1098955282677366796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597337) (lf 7305793448880598712356) (lf 7852597337) (lf 7852597337)) (lf 15033171992)) (node (node (lf 135801968320663) (lf 137998239006734) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 9076870019049658892302) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 1071975465952673840) (lf 3326245) (lf 3326245)) (lf 123151745400856))) (node (node (node (lf 10182981059645083369476) (lf 131955086458956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11806208975238779568176) (lf 1130512369261789222) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870068535266164902) (lf 9076626829067826954262) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441021) (lf 9076861061328427384936) (lf 3441021) (lf 3441021))) (node (node (lf 10773348927598900822020) (lf 918828887218683948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 1062968269717995608) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363561) (lf 140750642249760) (lf 141303419363561) (lf 141303419363561)) (lf 918841537910636588)) (node (node (lf 62126769446957) (lf 1008911876090413120) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 7305577264003856629774) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 9076843009546522525732) (lf 141304224719085) (lf 141304224719085)) (lf 810742494416699416)) (node (node (lf 3825639449) (lf 738675560972320788) (lf 3825639449) (lf 3825639449)) (node (lf 123709958095064) (lf 7969732111551181389844) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 8781532985775163473976) (lf 3359031) (lf 3359031)) (lf 116558836432926))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95669054717996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953526455) (lf 1130504671472320532) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 7231871355800711905300) (lf 876647) (lf 876647)) (node (lf 3211577) (lf 8707755016679445807160) (lf 3211577) (lf 3211577))) (node (node (lf 116560313360530) (lf 16107044942) (lf 116560313360530) (lf 116560313360530)) (node (lf 141300197744825) (lf 1130533259983028262) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175145191) (lf 7969885235038023893014) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 1153052362329145452) (lf 3383707) (lf 3383707))) (node (node (lf 10846928735012479320070) (lf 1080958476085739564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 1062977065811017832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663541480) (lf 1107994367903711264) (lf 140753663541480) (lf 140753663541480)) (lf 1135014320024813612)) (node (node (lf 1466419) (lf 123151745400904) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 8781325797102559870990) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 972868784883105830) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1008900880973791256))) (node (node (node (lf 2617434119) (lf 11677581358) (lf 2617434119) (lf 2617434119)) (node (lf 1564843) (lf 1130538756467507222) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 8560181044298291658772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 7969885260326791331908) (lf 3227975) (lf 3227975))) (node (node (lf 100066162565266) (lf 9297942726354516951070) (lf 100066162565266) (lf 100066162565266)) (node (lf 1613893) (lf 129752774836272) (lf 1613893) (lf 1613893)) (node (lf 132507057873101) (lf 747687700647411744) (lf 132507057873101) (lf 132507057873101)) (lf 123158389325848)) (node (node (lf 15637880997) (lf 95662746697774) (lf 15637880997) (lf 15637880997)) (node (lf 7584096329) (lf 1130538762775740532) (lf 7584096329) (lf 7584096329)) (node (lf 134706483601589) (lf 1108016358136594464) (lf 134706483601589) (lf 134706483601589)) (lf 100066497511478)) (node (node (lf 93091568025198314593337364) (lf 1130485979237498892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 8560027918612425900046) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 1153040263003439142) (lf 141303352131776) (lf 141303352131776)) (lf 1080962874132037656))) (node (node (node (lf 13758734477) (lf 12214403126) (lf 13758734477) (lf 13758734477)) (node (lf 12953559221) (lf 138005219033120) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 891795194289324054) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 9076861041537218084932) (lf 3318163) (lf 3318163))) (node (node (lf 1269899) (lf 86867190595614) (lf 1269899) (lf 1269899)) (node (lf 1630402) (lf 1130534360702631992) (lf 1630402) (lf 1630402)) (node (lf 7584211023) (lf 1062940778772611104) (lf 7584211023) (lf 7584211023)) (lf 589891)) (node (node (lf 90673421238059478307651596) (lf 1135006070465953844) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307530389) (lf 1107962482066194444) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805928259766) (lf 1044925280483147812) (lf 135805928259766) (lf 135805928259766)) (lf 10603446296)) (node (node (lf 65425170161703) (lf 1044920335097200652) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 8781532962685419290638) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 1098986069003108400) (lf 3359007) (lf 3359007)) (lf 5235081240))) (node (node (node (lf 1543675923) (lf 13690830920) (lf 1543675923) (lf 1543675923)) (node (lf 516127) (lf 1130533259848810532) (lf 516127) (lf 516127)) (node (lf 6912794663) (lf 8707610882799672016918) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 1153051260267364422) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 7527091331768779194412) (lf 303139) (lf 303139)) (node (lf 5167996941) (lf 1130522267014070342) (lf 5167996941) (lf 5167996941)) (node (lf 7584211053) (lf 1062950674377408544) (lf 7584211053) (lf 7584211053)) (lf 16107044931)) (node (node (lf 131403384971407) (lf 1008906378532208694) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232641372183) (lf 8707745985290935238668) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693418338862694456) (lf 7969885242734605287460) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 819741997224149016)) (node (node (lf 9076653869361651826838) (lf 85221681004558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 738671705165398036) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 1108013059601662000) (lf 3309863) (lf 3309863)) (lf 123151745466392)))) (node (node (node (node (lf 1335443) (lf 112161729380396) (lf 1335443) (lf 1335443)) (node (lf 499763) (lf 1062934734143586324) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 972858889278455828) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8560262128882793775160) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 15033172054) (lf 30238650343447) (lf 30238650343447)) (node (lf 1153027620231151800) (lf 1130538757541249062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 1153030366324899862) (lf 16040960235) (lf 16040960235)) (node (lf 3506559) (lf 9076897093423981297774) (lf 3506559) (lf 3506559))) (node (node (lf 12282355879) (lf 8264952088618760306734) (lf 12282355879) (lf 12282355879)) (node (lf 7449731087) (lf 1130537662458789992) (lf 7449731087) (lf 7449731087)) (node (lf 16577880275) (lf 1108004263508508704) (lf 16577880275) (lf 16577880275)) (lf 95668450951214)) (node (node (lf 12148170899) (lf 123151745466440) (lf 12148170899) (lf 12148170899)) (node (lf 15034163412) (lf 882783596853854222) (lf 15034163412) (lf 15034163412)) (node (lf 210014640652382) (lf 7305793449980110340134) (lf 210014640652382) (lf 210014640652382)) (lf 918829986595848216))) (node (node (node (lf 1006739467) (lf 131953073193006) (lf 1006739467) (lf 1006739467)) (node (lf 1466523) (lf 10402267168) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 8707908119275567382548) (lf 7047258181) (lf 7047258181)) (node (lf 3457359) (lf 9002902928456405270596) (lf 3457359) (lf 3457359))) (node (node (lf 31338296188951) (lf 819741998834958366) (lf 31338296188951) (lf 31338296188951)) (node (lf 97926681115941660810297348) (lf 138004682096688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091597) (lf 891802890870751264) (lf 139104396091597) (lf 139104396091597)) (lf 13087522846)) (node (node (lf 1400875) (lf 1008901980485697582) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 140753998102560) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1008913531800387648)) (node (node (lf 134702591025301) (lf 1130493675819008012) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 1153011674090078222) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 1153056755678101542) (lf 3350935) (lf 3350935)) (lf 100060793061400))) (node (node (node (lf 25840603750407) (lf 12214517814) (lf 25840603750407) (lf 25840603750407)) (node (lf 16980091061) (lf 1130494776941264932) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1071939182068498454) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 8707836089169320017990) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 1008893184392740894) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 140754334187576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927759) (lf 107756703318048) (lf 7449927759) (lf 7449927759)) (lf 13691805772)) (node (node (lf 1062944631225090188) (lf 1008905279020646452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771141) (lf 7305649320498383061004) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259766) (lf 1107975676205858852) (lf 135805928259766) (lf 135805928259766)) (lf 12214255640)) (node (node (lf 93696104703966975552176150) (lf 1071941932861472780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305045) (lf 8707754993589701623822) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 1062958370958917680) (lf 3211553) (lf 3211553)) (lf 131948912115736))) (node (node (node (lf 14161191059) (lf 15033172040) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 1130538757407031332) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 891795194289455126) (lf 15638257831) (lf 15638257831)) (node (lf 3424633) (lf 8781695132953935151192) (lf 3424633) (lf 3424633))) (node (node (lf 1351843) (lf 864785691690139692) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210993) (lf 891820483057057824) (lf 7584210993) (lf 7584210993)) (lf 16913031292)) (node (node (lf 1071961176664260774) (lf 918839882334961728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511405016791359471638) (lf 8707754992490189996044) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056435) (lf 9002902910864219226148) (lf 2056435) (lf 2056435)) (lf 86866653331480)) (node (node (lf 31339772813337) (lf 1130512367651176462) (lf 31339772813337) (lf 31339772813337)) (node (lf 778271) (lf 1071938082556870676) (lf 778271) (lf 778271)) (node (lf 3178801) (lf 1108016358136594480) (lf 3178801) (lf 3178801)) (lf 95668115193886)))) (node (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (node (lf 417835) (lf 137998775877654) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 9076626827968315326484) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 9003056044246666379320) (lf 3522881) (lf 3522881))) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 107762541953072) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1153040261929697302) (lf 1941613) (lf 1941613)) (lf 89620801110040)) (node (node (lf 1035927981531652258) (lf 819750795464851502) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510207053) (lf 1130534364192292972) (lf 6510207053) (lf 6510207053)) (node (lf 8389566565) (lf 1099005860212703264) (lf 8389566565) (lf 8389566565)) (lf 819754099167117364)) (node (node (lf 16308920467) (lf 1135030259721961550) (lf 16308920467) (lf 16308920467)) (node (lf 15034163412) (lf 1107963581577822222) (lf 15034163412) (lf 15034163412)) (node (lf 1720439936224313406) (lf 9002893904764476096550) (lf 1720439936224313406) (lf 1720439936224313406)) (lf 1008901980485435416))) (node (node (node (lf 7453250302387237781643) (lf 12080185396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056347) (lf 108862053597216) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 1153051256911921172) (lf 7852564549) (lf 7852564549)) (node (lf 3424597) (lf 8707836088069808390212) (lf 3424597) (lf 3424597))) (node (node (lf 48930482233365) (lf 864777994706092062) (lf 48930482233365) (lf 48930482233365)) (node (lf 125358017388738) (lf 138005219033136) (lf 125358017388738) (lf 125358017388738)) (node (lf 139104127393965) (lf 1071946878649925664) (lf 139104127393965) (lf 139104127393965)) (lf 11677491246)) (node (node (lf 15772000427) (lf 1080959575597432878) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 7305658340891777351716) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 10939383880)) (node (node (lf 9002839869819446395028) (lf 828747552983023628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 972855590743572494) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 1062950674377408560) (lf 3547567) (lf 3547567)) (lf 105557948629016))) (node (node (node (lf 9961593105864873598982) (lf 12885491776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362592303) (lf 882795697320525860) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 6789140491931134230550) (lf 7986815079) (lf 7986815079)) (node (lf 3260771) (lf 8707908146763358076998) (lf 3260771) (lf 3260771))) (node (node (lf 999903581552459926) (lf 783720898397323308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286981) (lf 1044942876092203076) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058031) (lf 129749620228128) (lf 132507192058031) (lf 132507192058031)) (lf 14228676692)) (node (node (lf 26941189349391) (lf 8855301946572114755638) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834406084) (lf 882782497342357516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815065) (lf 7969822192339821985828) (lf 7986815065) (lf 7986815065)) (lf 639000)) (node (node (lf 101717107859607) (lf 1130538755796418572) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 8781695092272004923406) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 140750776483888) (lf 3227941) (lf 3227941)) (lf 1080976068271767576))) (node (node (node (lf 1220629) (lf 116561923440716) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 1130504672680280102) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781959) (lf 7305739397988488773654) (lf 16577781959) (lf 16577781959)) (node (lf 3375485) (lf 9076897081329353392216) (lf 3375485) (lf 3375485))) (node (node (lf 1351717) (lf 94563235069996) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 140750776483867) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161841) (lf 1071964470836232224) (lf 7584161841) (lf 7584161841)) (lf 864785697394393132)) (node (node (lf 35737416622125) (lf 1008911876090347584) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348821) (lf 1153051256375050252) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585662906428) (lf 8707836070477622345764) (lf 1711436585662906428) (lf 1711436585662906428)) (lf 1080950779503951896)) (node (node (lf 3825655833) (lf 1130533258372415502) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517664) (lf 738671705970737172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277107) (lf 7969876246530466807864) (lf 3277107) (lf 3277107)) (lf 10603790366)))) (node (node (node (node (lf 4630814725) (lf 100067235512366) (lf 4630814725) (lf 4630814725)) (node (lf 1548459) (lf 1130504671606538262) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 8781532965983954173972) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 9076861034940148318264) (lf 3293509) (lf 3293509))) (node (node (lf 100066162565266) (lf 8264916051025648255006) (lf 100066162565266) (lf 100066162565266)) (node (lf 1614019) (lf 118757658394672) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 9076861016248450646038) (lf 62129722466349) (lf 62129722466349)) (lf 107215269134360)) (node (node (lf 1515687) (lf 7527136368864564609070) (lf 1515687) (lf 1515687)) (node (lf 7584096335) (lf 1130537662861443182) (lf 7584096335) (lf 7584096335)) (node (lf 7852433461) (lf 1099008059235991584) (lf 7852433461) (lf 7852433461)) (lf 918833290969448500)) (node (node (lf 64325255864357) (lf 1135039055815114838) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 6789140487533087719438) (lf 778323) (lf 778323)) (node (lf 141303419248833) (lf 1153030367398641702) (lf 141303419248833) (lf 141303419248833)) (lf 98960878764056))) (node (node (node (lf 1207006484530044938) (lf 123157382692916) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8389140541) (lf 129752774836256) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 738672804677025814) (lf 16443580645) (lf 16443580645)) (node (lf 3473751) (lf 8781695121958818873412) (lf 3473751) (lf 3473751))) (node (node (lf 10330573028833030774804) (lf 86866653675550) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 56630687899719) (lf 1130511270958104632) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368015970476) (lf 91262686642208) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 12886237248)) (node (node (lf 26941055082509) (lf 864790090273521716) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 882782497342226444) (lf 64327135043605) (lf 64327135043605)) (node (lf 974903) (lf 828752495148138532) (lf 974903) (lf 974903)) (lf 1135019269370642508)) (node (node (lf 31339772698647) (lf 891797947766325260) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 7305793436785970806798) (lf 2056395) (lf 2056395)) (node (lf 3326223) (lf 972885277557686320) (lf 3326223) (lf 3326223)) (lf 105558888153112))) (node (node (node (lf 95668115988618) (lf 12885606464) (lf 95668115988618) (lf 95668115988618)) (node (lf 4228309023) (lf 1130522264732368932) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 8560027923010472411158) (lf 7449927751) (lf 7449927751)) (node (lf 3195245) (lf 1153049061244076102) (lf 3195245) (lf 3195245))) (node (node (lf 53328528793625) (lf 7527082324569524437036) (lf 53328528793625) (lf 53328528793625)) (node (lf 15772262603) (lf 1130534361507938372) (lf 15772262603) (lf 15772262603)) (node (lf 131957436268718) (lf 17180262432) (lf 131957436268718) (lf 131957436268718)) (lf 15033720928)) (node (node (lf 61026049810471) (lf 1080963973643829302) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 8707691942095406694412) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597305) (lf 7969876235535350530084) (lf 7852597305) (lf 7852597305)) (lf 16107044888)) (node (node (lf 7010591510958326464662) (lf 738675560569667598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1153056754067488782) (lf 6510338127) (lf 6510338127)) (node (lf 3162407) (lf 1108004263508508720) (lf 3162407) (lf 3162407)) (lf 131948912164888))) (node (node (node (lf 117110136283283) (lf 138552156323916) (lf 117110136283283) (lf 117110136283283)) (node (lf 11806208975238779568160) (lf 1130522264866586662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 7305793441184017317910) (lf 1908841) (lf 1908841)) (node (lf 3473789) (lf 9076870068527682142312) (lf 3473789) (lf 3473789))) (node (node (lf 12148121765) (lf 8265060173910305767468) (lf 12148121765) (lf 12148121765)) (node (lf 1062970472097464516) (lf 1130533263338471512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419347177) (lf 972886377069330464) (lf 141303419347177) (lf 141303419347177)) (lf 94568939372588)) (node (node (lf 11216124835161333678124) (lf 1080969471202082880) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973401673) (lf 6051207674188580175886) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719037) (lf 9003074047650059616292) (lf 141304224719037) (lf 141304224719037)) (lf 864785690750451736)) (node (node (lf 4362543129) (lf 1130493676355878932) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668572) (lf 8560027921910960783380) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 9002893914660080746552) (lf 3408183) (lf 3408183)) (lf 10603905054))))))
set_option maxRecDepth 524288 in
private def p24035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabe14b82ae821b03a40864f8f81d23eec0b08f8e9f0303a47c04fd786a20e4a7eac45b1f293f4e217845509da12127e8c1db0a913e96285844b1f493f3e0de85489f9b11e42a24fcb89e612121cbc3530f9e0e5c2cc84c2868f0d1c1e145c3804e170a7e4c3d506b513a6188848d09d2134a32fc6750cbd198633486609f8f177c0c0467381d219ca332c4d30bd2183c3324fc588820d4415c46098d0e182410c4fc388da3e9a7dfc76b1f7e1e327cac0e91f293f0619d83929f7f09cc0694fbd887a123c27c84bc9f77117c18882c29f7306fc7cd46738216060c2efc6730bbd3ede20785449f6b09a40ef821d05153eae14f8faa9f67076c0524f5581d23d527d8c33707853ebe20c841b00253eb614c81c903ce3e6c7c6cf8d0c513eae17e82b69f530bec17a83c29f4f110424546558cea19542044fa586aa06bc29a4f5588ca3d527d1c4f908d213727d0c4f909b93e7e7bf84b89f3b03a423281c902193e6e074846702193e6623484e29f2f0d447984f9582b2042a7c9c1bd0a953e460aa805e9f1f18a40858f8d8c8e179a7c5c3b305fd3e262388ee3083a136a7c3c4710a9e3e1620e84e29f07188c32c4f8182b6042a7bfc41d0a5d3df6225834f05713ae614f8eb888c707247bc41e788c60da416241e583ca08940f34f3581ce3cd27bcc0e91ef1014e07481590216014c7bdc5e30b7b19a42de4f7988b6009c08645c381d2019c05581bf021a026c2f281bb8cc6170a0dbc1bb043a06da794cd2d197a068c5f9453784b20f8c794453380d60202261c537081e14ca25fc4c3081a12fa7bbc3d30b320ffa2f5c6670bd53dd62d184009ee704c40b14f71889e040a7b7c1dd03b604b27b6c26f03bd3dae03580a09ed3102c20684da9ecf0e143ac4f65888e1a127b1c06b010915362b685a48a93152420b854c9d93030c76483c29ec309ac7834403844e0532200c403074e10027afc1cd0ce31a2c300c6710c013d7620584da9eb70fc41fe4335866a14427acc0f3026a004a7abce9b01013d560e0810c9ea709ac1454e7788ce0b0e14c82c29c4338842af855d1c29388671085631ced3d4623984d89e9f0a6401582c49e9b063411c4f4b8aaa154c7074f4981e211d42134f4786860ae22f9c6690be53d16242810b1e873adc32c46738ce617ba7a0c6230c613cfe5598551156d3cde099816c94232b240ce8a108c6f19f4338863685730a7c15c450f884e15bc28783c28293111427d857d0972052417e8f3709753cf60fb8cea8cf3095c13e45b18cf216c432583f68cdf19f42b385b38b6619ba156c2970559188e33986229d570ebc1e0830081f7039c07d450d90ae1fdc06e8752835311a42454149829213ec222857d097612e42d181a904523ba474d8530835315f427d85a107f60fe42d18249088a143418083bf09be3ba47558edd026606a2286c44505ee14342978531068a0f0c1158e9a8a1b15bc286414989f611142be84bb0972168c2d0824907a23cdc1fe8149076a0edc26f8ee91d563b740d4c531035208e279dc297085e0b641564f398b76175a79bc5a30492137c7748eab1dba04cc29881ad0295143628683c29e6b0674218801b01f93cce29685889e6301ac0414f299e520fda797c0c104be023c0664f198182098c02880ce8a53095c78c45238a52148c2134f2d8a7a163a795c245094215e2794c2811e4f1934327861481af030c06b458b86da18f42e4429587b2162a149c29504360a4a792c49305c53c8e2ca8f219d3a19222e2c6710b893c7e21880fa832b065411c4f1d87aa0c1278dc18d03c13c6611f82809e2f00240504f15849e09440814f1380d6028a4fdc29f01de004a4fcc9fb13f20f0a788c44f056d187e323861e8bab19d42ea4f0b88da0b222eec06d047116be2d785dc806f031c01b42c785420b1a2e3cf0b0b8d3ad626281728c5f3ad43174f0f891e136208bc0f1022d3c36035809e9e171a1c3244f09883a14c2783c13302e53c1623b82c985420b2223dc2a108f60b22781c0f108f6045a2ddc6690b753c0612582908b83198c2e04eff8a1614ba77ec3d106013bee2b6858a8c3b19d430e46398d0e18e22dac5b50c5d3be6753864a8c83193c320463d8b6618f277bc61f0c8e176a77ac2491da93bce30e86750cb53bc628d82430aed1a1624784ba8bf31a1434385f89ddf04cc0b74eed88d6122a775c40b0a8d3ba620b841d09b13b9e205840d09b13b961f58eac9dc711c42a34ee19d3a19da76fc3eb098e163a76ec24905153b6e10781cc9db303cc07a82389daf3b4c13f4ed582660542769c2830b293b4617083c29d9f087c0b74ecd8ada094425b858c9d9703fc126814a9d9301cc06b45fb8cf617ea763c2a3054a0f0a762c18d1d813b0e11f88729d8304cc12682389d7f3a9c3094ebd8312073275dc43f09153ae622582b89d6f19cc2ef44e180a23ada26fc4df082a138275bc4cb1729185e348827d0b6f16dc30b4653899214fc2c845ab8b56194c2044eb58cce1a32759c5951d63058c34685ed8cce17b2757c3ef0b293ab626385949d5709ac2d14ea980d6004a06cc0c301b13a9e33d86789d4b1844751c6870b8d3a861f680c1098e099c2ca80cf1d3f1a3c2e5c64f0b953a7634386849d37082474cc24705153a5e126814c850b0a04141c6850d0e1842106c285041a0a0a74ac2df05fd) (q (ReplayFast.packedGroup 6 0xb4c0128d3b08ce05644b6867301ba1d5a7c6cf8d0c553fe6070832a9fcf0dec1c587ca8ccf199c5d38ba3173613dc65b8e768ccf199c19686311d6e188c7f38d691cee34ea7f3cfd51a6e3f9c7fbc45905853f560118fd48ccf1a1c27b8d3b08ce25b4333894c8c4b34c46a18e770c4a32da7fac42f09093fce6ac82d31aa93fc65d382d317453e366b48d3705b2116c4b68d5d01923df47d98d6f0aa235c27bdcf4b0d0e13dc5ff82cb1f5635827a5cd4305a6351a7a0cba705b22e8265cc45909ee0b0c65bcf4106592f9e5d282db174d25b6011815902163dec02b42bf857e0b1c4b684e91e95253673b8f8d1f3519860c185df01d113a609181eb171232bc6548063194e0094186815908ce32c408582cb0bc632b43308f7d1f8a3eac0db8cb917ce32d40d084f509d2253465b84fd19793d2e15f8f4a9fdf3dec0744f4b92da0b1c5c4838f195e0c34658c1231af525b61638f4b196225b27c7c2eb1e7532c65c48caf061a32c27a5c2c70cad3cb616982cb1ac134e67f38ba51a8a35e469c4d7b971232bc6538ca9004a35e623381590bd317a473b4cb3888e0ada658cb89196632bc654802508b213dc7964bff89ee13d46bc4bfd86be2eb24b6ccb10ac632ca33dc2b706b9195e65982d3195d0e3e65882d1195d0bee7a28ba3061e35b215fc1eb057e048c17d86570cf60e547dc896d061a2e745d38b7904f613dc1c7496d83d61f1c05a8bf717fe09ec27b896d0cea262233dc2c703d6350c343827b072a3ee45fd838f816a0e3a32bc2c703d6195c33d8fb917fa1f1c1868b9d174e09ec27b838e97fb02e405a8bfc8cf721a41868ba507ea02e43e6465783d6350c3438d6704f60fd405c87cd071f1edc33a87ce85f70afc09182c70c560bec16982cb174e35841868f7d1f2e35ec0f58bff036e02d433142fb858e18ac32b81eb1a8635a413d82d91aba3df46b782fb1f722fec0db80b5034219ec33a879c85f735bc0f5838f06a22fec0db80b503421e8418d87a4857f07ac09682bf1e963e3c1ca8fb91fda02d43e38f45061a11a45ce827b05f61eda7f6cfe717ee2de45fa8fcb9fd6119c0ac85e89f831f1c4b680e3130d3e3e0f5812d0bea0fd405c87cd0f8e1f2c2008f45061a0d7c27e8469175a3ba42a24f4b858e07ac6a18ba304f63e3c1ca8fb917f602d47a54f8f9a8609ec0f58d6707ea02e43e68f4b8f8e1edc18786751ada19a677381a88ba33ba47ed42fb8cea3e3a15fc1eb025a018c2e88fe705a217d41ca8fb905f6139433a82bf173a2de413d80b50f760af43df42bf85960c34334827b0f7625d405a82bf17ea35460ac86728ceb167c14942fb85963f9c0f582fb1aa22de45d080b51efa1d5c0db8bab063a19d26a8c2cb061a19a43ab80b517ea2fe423381591f5619cc27a8c008cd307ac5fb8d41016a3df40db8d4d0cc706843d042fb84f619a45298a511a82354420582b71e8e0bd417d83f9078517d60f586628ba307ac09682c71a8634dc5d1827b02b2008c2fa87a7072a3ee45fd80b51e9613942e84fb980d63dac0518fad84e23e9e1f880d89e97008c6a181591e960c7418786731ada114c7c7cee709153d2e6a187df09de13d46b68d6b1abf11a478745f584f6357c6b38fab07ea02e46b584f50ba3060c2f785f51d6e1744074866701c9198e6a28ba504f60c343314f45861a0c2c5d44d7580aa3dec085462b8cae359c1698d748bd318ac2f4810a9e6713d43394d5f9e66359c1658d5e9e670b5c1688d5c9e5b0b0c313860b1e3f0cb43d3c3f3072918966a28bf7173a351c01284f108b20b0c6a486251f5618746a0842f003a3f0415746879a8613dc6b4467b83d6359c6a18d6917f613dc16c8d5d1efa06dc6b7867583421e9a334c27b1f4e3502333c0c9037a0292331cd45025a34e478581590046359c2338673021613d42f185e71aee16f43148055058600bc1658b511f56357a269c66109a5195e16d82d11ad1014e01180528a6f038429b464f88b63d12326c42b1f95191e22f8f8e89d3117c2744149891e0522322c02b1f59079e14c81e68c8700ac7dc46338aa23d2a316c0e71e3d18662b68f3285630f9c79640cf8182033a07cc0e701f103f607380fc85570a5c1554107852e0ac2068c0c101a1033606080cc81d303a408342c585320b12085c0e90215042607481088c0b186430243a58c9e0e92307c64f0c9916fe30785be8c53191c314460d8cce18b22fbc67b0bed16b633d85ac8bfb1a1c2fe418b8cc6062a2e8c6630ba1182e33486328b7319d42dc44098cae10221d2c645074917de32183a48433183410c45ad8c1608620c5c5f70315001e2d680069fd7119c015830d05853eee0128fba9f3700ac7cd4f7181de3dc219ac56f066939de0158e769e4b0a8c79242958ada0a5278cc3ed1e313fa61358edc9e2b03bc78a4075818a01d2288c56f0a210b8e15182e2820703bc08142b5853e0ad224ac571092916262b685888b0f15b42c345858ada161206ac0c301a9036e06180da81a7030c069458d8ada163215bc29f056d3c4614f8f109d9b0f647664fe7804a00ac5cd4fe5845a089c0f04fe389ca13620a9c0590025053e0a7821f02a53f8623982c89f57111c7d54ec584de3b127efc5f303053f760cc80848bd3183c2f44fdb88e215127a2c0e902b613b47a24fd99e8612127c1cf830909) (ReplayFast.packedGroup 6 0x22fc1578c3506763cc2460c2d71ce922fe19e82ae8ccf199c73a460b9b56047c30548b788d23fea455c1231b55199e09281290ccd1f3e21d80fb1dee0aba3e6c017027e10c422d862d0baa196c3d5c4f709091e9e0588d208eef0924145822702a11dae7f08e848d0f0b6c1688e7d1e163992333c60b1cf9189e2e085d88c17158c70f4309803e0abc07e833b1fb9015e22d805686070c0c1d583088bd3119c015815b061617a2029c45905a60b0c31386230c161964029462582d611d408b415380d6054c7b5434d8c4a13a21a3c34d068d198e134828c8cc313dc2758d4a8caf04ec213464383ba152231ac415097118ae13d8d508b9b231c04789648b7b0f4c2c24405835e0d5a195c26b051d0afe0118fca80af3f5427b85bc80ab0f4417f402180aa015c01082bf16fe11ec5d18123023e2e9c5ce84f7173a2e7c5c480af04f61f2c3e787b706c219d41ca8ba4857f0084091805500ae0084195847b023e0afc20245c380fe01d2202cd43080a3552274c0191f1d134e2858fda880b32bc06580af04f61dac80387b68657317c23d8c5b08b2009418682c30c4e182c08f8c5d18aa13dc78f402180ae0154010832b02562e6c5bf8b9f037e2e745c480af04f61eac7da87b6857f0c3415f87c6871f10dc157432b80aa015c0108f0b02560cac1869001071e04ac6998cb1015e1f1a1c7c0251af23ff469f432b82563c2c69b8d431aaa056452d8c5b195e032c0578fbe86530ca4460808f12b50ca604a809111550afe4c28095012225647ff88be804300845cd8ba7173a13dc22d805516fe009c02b8b89057e0b1c5d18f45065202a40588b79174a3f5c5d08ff50cb23adc3118f79058b0254162432996fe2e9c5ce806309ee116c01387cb06c22e941ca8baf1e5a2e843b58ff5012e196475b810c857f13dc22d8b7f057e2e8c73b86270c46182c32c83291fea1214172900517410afe22d80271e0a3f845d68ba908c6056c32785e3080a134a010c2c700ae0154010405386521214172900480430afc010830d1ad234dc65786671a86116c0658b4f005e014a010c2bf004235ec03180cb0cce1f1c19580d31e5a09b47e0432b825a230404a894d115634ec698820708b213dc45b82c301c632da15fcc5b061a400a055c7cd1e5a1daa02bc05701562e6c23d81231fe102ae02a805716fe0e3c15f8f0b130e3f145bc8f7d17562e8c233812b173e06dc05581a10b860af43d042bf9fe22e9c7a08f051efa2eb42a88baa80af015c0918057071e015408f847b1e963fcc69c865700c602bc065827b1ef60e5479687770cea1da2033c441056d015e15f812b058e015403185cd0042015c18e830d1aaa34dc6578d43037e056413d866080af015416382bf02560e3c03185cd00ae34dc6998ca7059602bc69a8f7d1f8a34f40db866317e9015e15f812b058e015402b8d551a7e32ac343405780aa0b1c15f812b071e018c2e684e9037e0084065806700ae05646a182cb1a81015e7f7805680cf032c05781bf004211047e28fab056e0b9419584670c8625b42f28bf70376019c04c45cd98b6315c62c8c5318aa30fc01284671f56056413d8f3318c10cae0108caf1a861e9c6b580cb02b213d419542bf858e17341c780551a723d2c2fa82bf0cae018c065896d061a35b45fe8d73072a0e4c1fc83cf068635622fac45b08ce35a22e6cd3705a634ea2dfc1591ae90e3e2df838f17ce2e9478582d1174516fe23d81230c550e3e1c782c71f190cae02b832b0b7e18d21c7c055058e355c6b7838f1ff2173416885f48b9b09ec06580af00423c9469b80e5037e05642e68eb701d1401e13680d2a00300948008c52a00b10a415b4c5d98ba315c2b18c5ea007314c0118c5b200335e462a4fff84e2034a7fec1bf12993fee27e848a9ff335141688d42922b24b404b89149fdb064c03a4f8d825618aa62ccc5b059631627b7c3d106023d0e1d983fc88970adc15a844b06b53cb61f880d49e4b359c1fa8cae9adb0c3c1868d6c9d730d5475c4d579aaa0b446ab4d6f98ba0b4462d4d599aa60b4c5318a610785354e52d8a5d078534e662f82d318b532ae62b80cb1955261e5d182cb17411a1e233896c8c4b3bcc7fa45bd9e863fd215fcf2d1ad20b646ae4055857e0b1c3128123025634fc6998b9f1aaa119c0118159061a042c6bc896d0bc60b2c2de860b1aa60154220802f056e2d2c17282fd1ab632ac27a8ff90ce5189615f82c71ade018c3128687023e2e7c1868d548d0f0b1c333830d1e8a2e745d384f708b21a1c1ca839306762ebc7dc8ba1130e3fb25d7c393079e27844ef834317fa0f0c1fc8bae97fb00cc17a8f24930f3fd4217801d0cb618741574687971204b45d283f50d0e02dc7f68f131f72076c5fe898e8d0f2e943e5835f1ede2eb2333cd69174634dc6a1868708b63f5475b8659090a3fd42158d5d1f5635aa312c2c70c4a047c5cf8d591aaa34fc01284f708b20b0c31386230c16196419484851fea0b9421482b71aa518961638d7b1f1a261c69c86250f4e199a312cd391a6225340de8f130f4e18924c3c2c71af61f1c1fa80b7130e3ee47f64f8d9ad22e8c69b8d430d0e116c01181590cce25b407086729adf0b1c15f8ff3023e0b1c0318f7b058e3fc43158f8d061a35a416c8d5d1efa35bc2a88d711edf3dbc2a44f8d858e195c7a58ff11f1a))) (q (ReplayFast.packedGroup 6 0x3d061f08d811e420fda799c417081614d231fc5b50c7d3cae13284d11d6518de06785c78b8e0fda301c26d0b4d15ee1c4837f0fcd143608781708797180c2864341879614842bd863706813c9624882e286830cbc1bc834082eb1134081417182ea089c0b84f1f895e0bfa6bdc3e91af53bce7f2816e9957164c5d281fb19553b6e1418592931b146c28f898c8f8f0f4c3e34ebd89a23ac42cb4eb587923bc2757c24b1df53a36125859d052135ce1f782670a863ad2630c2671d5d317618f88688f8f167477d4671879a15e2301c6710fee180c3a982671d1a20343e38873049616745d1886918ba208c772813102f2014475847c787de091424e87c70d121a2c753863d0af20e6c4368091070614f41b647c79ae621a2147c247051d19c643887f71d1a19d40f5859f08020dd41f782670ce2092c123883710da21cc28d853d0f1b159c5d285928ce31fdc1f7826717460a4413488470f1a0ca443488230a7e134463086710b2d1e361f782670f8e1f2c3c6853f00a2134475ac0970b2e3a7c0684ca38a82328a756c04b1d693a363a980df10dd086630082189d13043c0b74e85879a3caa73ec213034d39d612d827c9ccb096c699c3e71a65391e29e8e1f84b6164a301c6030fed37b6320836c9b57081c1454d8187c22e226bdc2671a6531661288c589af30f441fe4d7387da099c7564d6f899216526b6c0430025356602384b7193d355e1d983048d03111c15c43a5874a1a026aac3ef17112dd61e5856716ea15da6a5cebf0af134f61dc830498b30f4c62c4d3b866e01d262cc59918b134e62cc84009a6714f42c94d318cee3bc2690c3ed00a2034265cc0ff196e15f40a64cb781fe06ca658c249174532ae28f8566994f03fc0a64c9f9e860c1262ec4c9098e249a20ec40f0839250e28c851b1285180e301875298b312c477d48678a7e2e9c5c4460381be3164286886710de167c1488ba304d219d41f782671046211c0478c610c06172c62e4c6183d6082441b853f1d79317e2598c5b808e0542433c867008e21c413383ef18b6018c02585950d1e172c068809110d9219e433886f10e2316c1f782670b2a1a24345868f1d4e18042e58c5f05260a2c2ce826910e6211c1e6849b011e07dc29f8edb0af1317e13381eb18be167443983cd09363bc42bc8837041e1e04423808f0a7e073262fc3ef04ce0a445d182691046211c0478c5d81a201444344c5b898e21a262cc2490a19315e1258ba296ff09cc5bf4c5584ce164c629ce9f019d30d6268859497eb1a245f3cea71de12eae5d5888697b706e4116814c8807100c1454baf879614642bb4bad8a7e3a425d5c4d1105d2ea67708576974f159c5d2c5b30d152e8e135829097430dfc7294345868a0f0a5cfc2bd06e12e762a1859297370fac5c4c2610a7e164a5bfc05d1f4d2de602e817296eb16cc33e4a5b89422262320c6410d1d261e33e85b30ad526165e88d0b0196324220ec41d0971256e1a984c283c7022c29c81e292b3043c0b6494d88761daa473c46702151eae22d84310f550e3e19f838e91bf113c15c430988760c223f5c7df062e1faa463c4310ed52306218845509da02dc3b5407b80f603f245fc35105691e9e22a84eb06161e9a455c4390ed51a1e2308f808c17067c305462788760ab2305c43901f9125616f8494840306340f1407b8c4e01ea055c0ab058e3992055c0ab1c3e231c10080ab1c3e37b408f80611b562f6c16982be872f13dc169848484032dd40558e1f1bda0494095811f1b0239f46d58431027e116c3b585d70baa17cc32d84f7090a0604169815b0c1502ae1cb8ded0252048c6c08dab0d0e2f6c0308b75029e348409f827b0156391c181820105d623b40fb81fd11be239c3c0c2691d3502ae1cb80ab1f8a22aa343c3970f0237b401181591a4209ec33986871e1611047328e4705960afa455cd21186a02d43a447a79f060b0a318c2ad1de612121cbce7d072e3604318811b1b5518c66f680ab0abe3a247be8e470f020b6427b834d16ea015c0308bda872f1e046f680ab0abe3a247be8e4705b213dc7fa865b0baa3a343188f35003e03f461a819903fa0e5a3c0c7811cfa115422c860a8f03048c6d5846708c2182a3b5c017027e03ea343cded09de3a1445b8e8c8ccf009c0df810c8c6302ac217842d1c8e3df474445cf859211cc281432d808e0c0a055c0ab0cce3602072c26b1d3502de2ea865b090902ae73a832d0156018407b814f1bda2dd409f86311cca0b44690829f0b9e1be464f80e5016e054c61a46319fc23c2c6f68e8509de39f428182db11f50cb65ed8e75065a0fd4690432d865a0c34187860b8ed63992196ce751bda0cb473e8f0b1cca0b4415f88aa865b39d46f682db09ee0cb43188eb71faa182a303c30d1971173e73a8e6506c20b4447c40e58d0e1e02055c0e5193e39d43d38e471cea0b5c0728c9f040201845ed8d2101960fd405542019c8e03dc6f68b75029e0c0c09f82eb0f0503967238e751bda23045ba806117b6348416b83f5129a387c13d80b912b2173c30380e5019222fc1008c34917f007c21d88bf033a18842d780fc840314cc7868199037a08024acc01f087618742ea88bf055e03f461a833b03323d8a4a6ce471cea0b5c4a6811f1b5525366f68057118f04ac73e48c19bda007c21d8e75027e03ec2ed861f1182) (q (ReplayFast.packedGroup 6 0x37c44249c780c2021a48ac1610622245445149bf93a62ba203dc439034601ea177c34f0a6908be0618a3f079626fc4fa862d15da0c3417789c714ca088411782d305a22c1c57e8f7d1f8a2c640dc8a0f03461c8439a42ef938e0ebc1e082ff05de272c1198221018e053402449c7937e031c06280ef00260a8457689f5061a1b524dfc2ef00c2272a177c03905dd0d3616c834c93770584230830f1ae926de1f780ce93633a9413f49ad8d7e1a4c07186de8c0f0b4c30349a987de355474f8f2e9347231c3d5ca85030116fe0ad8fc70d0d13a67e78f9a83b7007c21d87ab129906a601185be810f06a4078873503b6031406380870246046c27482a1002513a62748ad714c22ba41758019027e10ec07d82cb0f573bdc15644e987820edc1d783bd09ee1c3c3d584e9069a188422c85af118e354a3d5cad114ae116405bc8c7086202da387c2d305b22b42043c1a901e21cd44dd81db0246047c08d89c7136e26b400f842f05b203140638013054226fc22c83970cb618742ea82af01fa3cd419d8199010e268a1a0c0790681197654f8a4883531c3c18381db13520884119814b035219747f083c1076e0ebc1de89bf027e354a387c1a9046626a40ed82ef045205b438787ab13c626844d88017027e273c46385d70bb616ec30f89df09d23e024efc447056e0b94544862d13d9273e4f88159150126c6526815913bd26862478fa28f5708a4119816d0d6a06a41e080c5075e031c39a83011e12004a39ac0c5018e0a7c009470f835226fc316cfaf059106a60ed8233018a08a4063862d035205b438789b113420c340ac871300251c3e11981a90c5a08844d4814b03b60bbc114823302da1cd406280c71f5e004c210870f09c6278a39ac0c5018e0b2c3d58faf0026108439a8fa113c61bcc389813f1e891eae52b89e914f204fc397c30d02b2235a0d4c62d044208cc4d4814b03b60bbc0d483070e5e273c3d582d313a70b2c56b47ab818a031c3d58012939f031406380130e6a1eae06183cb0df204fc5144735844208bc16982d10d02298457d834f06a204fc5868a0b0372068c37a472f85de10f47c784f909150c1e1198229060d06a615d80c5044208bc06389b1135a1cd475580130e5e271c55382d113863f147be81a91346274c0dc8ab903461c82397c4670056031c06182d30e5e1eaa39ac735196626ea39ac4670056031c06182cb0bd2273c7de89c709ee3fd4397c6591d6e3e44085462d844208cc4d4814b03b60bbc1e083b704520ebc14f8411083e0c0425e84e50e6a26ec4d889ad059600ac233801f0bd2273c7de84fb138e3fd432d86590c3a175475b86231e7618b40858e7702ee0c5c14883ff0e5d1cd611082331352052c1e083af053e0c040ed865d0e6a04fc52b49a9818e03144fd83c1075e0c0407780131e12076c0618abd13760b2c4d44abd818e0314077801313f63f2c0928a33044208a41458abd04f61b0a784c2a1137e3f2c5684ab9957226fa566c5b9007906a621e84f903512ae618589ce956b052c25f4aa7818626a61e589a8954704fc46a430782de0c1a54fc27b15992a4e1108229051526d678484ba8d4b3ce401e46a3879628ea327c02b0c9d101627d84711e1d0cf62478f4883b72a9c55189b503b6158c54941db936a2a9c55180c501860cf404f81db153d0cf64da8a1d156a0dd406283af077a031c54b840514060d6419e80ad0d4a1a8c0094405818a0ebc1de8083080a020255aca1d154e2a8c4da80c5018e0a7c0098557156a1a4c0568a031f4a15745584a9f8aae2ad2528c1d90a8d26d654f8aa7154626d41778233018a08840638fc1002603bc07884130842052c5288a73002e10c422d8fdd15723f94242865b0baa03f415c8351069e280c0d18ab09fcb104c16982b915360d3c7828ab10aa22ad255ccaa71546120c0618ab89fbb26d41e083af152e0c0416c834d09ca12f27e0c9b507820ebc7e04fcb85d61b3a7e0c29f05422a5c54d83010e6b0bac39a4fbf83461ae2553cfaf05de10f45534faf818a031c7d74f8f846608a406380c308d211bc0b7805e9f0710542604aa7954e122a55cc3cb145d2a9e27f8ab8951300bc01e4a858baa17c24fcc3e30c6d278e4f1815d02b22a224f1c3c1076e0ebc1de89e30c33056c4fc4307818e030c02f42ef844208cc0a883c1075e186455389b505de0c14528814505da2a12177c9b5154e0f0406283af018e03bc4fd8013060e2a5c17786ce9f0329e40ac89e88c3318641e080c5075e031c7c18141028626b407789fb00260c1c4dd82a1137e3e0439ac2cb0e693e0e110823302a2197256dc25904fd2a1606280c70df61bf4009465d818a031c35886b30025186606280c71396186400980ef14ca04fc110823302a21ac230cc2210466054430c8a851396031c061829f05422b6c576801908ce00ac32e8a65027e10ec07d8f830ba5197632e8129160d3e0e75b8f9502163e444fa465d950a0a84576829f15b610bc32e861f09d11976233865d072d186606280c701e2004c30c89cb1f06046c5324f83827e1aca30ccf830c313e3605b862c9f070ebc1e0829f060e050437e8f8185da0ba44dd46198c32050c3594619823626b2256c3d7049e1862253c4a7095a109a7bdc11108f93d8e2b88493078512ae14f82a305fd129625584a5084d3d2e292852b084d) (ReplayFast.packedGroup 6 0x3bc2338ca9f1dc219c2458c1891f09074e11c81d302d91dd63ba88b0a05b112408148cf9ee2040c22482fe8eeb233c3ba4941a05a41344a05055801e028a0afc15f1a61414e30b8a4ca0a33afc33c4ba5974a15a2827c09720450a3e104828e9ff709847fd501d84de40722bac49d0ae9413613a904c874308fc2bc415f84863a740af83a11711143e23b850e9e5f3cbc2e48f5d8c023d727c2c131048216b27aec53f1e8915d628d85749e8b06240f78f449d57105c7c245fd84ce17f46994a5784de043c13383ef14ae3aac0f046858d0a123c7ae421384a2084a826d02d03fe1e92825c25104713e562448f94a09307bc0e642f587aa0f0c17a835c9edb043c1378f6c834b06240d24ed7821e09bc777451184b63b5a19cc3390a21411e1308ffb0a8602547af50458ade065c11c50438836108426c50419d463a740d3503f8476409a6d5c2691b553fee1f38ffa82bf06240af503d80f2222a81dc0ef01e204b2497c4c7125d40e604a9022a06f09b481ac2490521057e29f815ea04f096c8135033895e1612818c611205f3a74699502d83f607f43e04f3384d2081c146450b8a163ccc2a3502b84da27c2779c26f021e081c81585cb0d1e29846308539098a3bca815c20704ce0fbc4db80cd0096022c814c959045a295a813c1fb04fd40961038292a04709842a18f5f149926d622289b4a043064c11c501f898a0ac280ecea31d3a078c11681a6a0373b8469950198886053a710c25504fd069e1338e20815b0624344868b0bf618042d981a7039a02b42b34ad784be2b5a80bc40b0a61405621f8530a0273f942d3501184d627c2807c25b1dc938962a48e24a01b0fbc13380cca017093c296900987ae16324dbc267136d35be6b78860a00f091c7a9500587360db2801c129036d233e04a808f119d4006262804b02e13ffe07980f102dd2d566db8d3f028a2d52629cc6104ce0fbc6294ffd822205c27fdc5430b2d3fe620a84ba9fe7027400941c584c20fbc53081c5019931562b78c549fe314fc428499b90a226a44004387870e266a7f7c64106d53f9e11e8280817717242e280ba83c70fbc1338ea31d3a078a57dc18d15f53e861f483791f413af61f58ebc9fcb0f64257858c8bfb1a3c2e589fa82bf097474e85fd02be18227eec4c904ca3ac454f416384ca13240b14fd984da036274cc26d1d31162e1f4858a9f97169c77d41ab845a06ac0a6465384ba194a7e0c419083e13627dec24d0a5612d42c34eab8a72022c75545018b3612c42804fa58a7e38927d1c12d09fe0a4a7d0c32f0b153db61338f6c9f3f06340ef4cbf997e2e340b08cd89f2b121c2134f9188d6151a73bc3e904ce293404b8e769f1f099469941cf8c02073a7b6c13302da3bbc02584c51eda26da7c0c26d1d353db674f8c609e8b023c0e64f2f87de3cba79dc3cd05da15e279cc25503e609fa790c0950a86073a784c22d03713c0611f85769dd715345254edb847a205a2c8c3eb1109057e0af85909d9303fc0a74ec18966053a65cc24f19710a562578294986b0fac61a4ead8b4a337a57ecafd0d213aae5308e779d3e03320f1ca6103c60332341c25b0d0538866308ead136d355e1d38d569c2708940d84a0f8ae204dc11c46838cee1a0c10bca0f15f9072e2898a9682bf085c0af81ca9aeb03140c78ec096eb14641c38b749adf07fc0fa87b28caf08b410f82330cad1dd63f380970ee93566116821f036532de06b8ec9014522c63d98969012222c2653c3cd10f5195e76c8657047131560c88238973b103c7754b1984723b6409b8426936326c47974b0d8012028a583ca491d892bf62db827e819f3a8c12c80ce95f709c411c4aed81fe278c0d84ae983fe09fa56bc09707d20332568c24d01fe2f6a55ec3b905fd19c624d8670957304cc0a64aad89aa135c21346a385a61a8a4ddc02313752a9e1e98d588f4f0b4c3d3439788b20e5a02bc2d900ad2a7e1328d6e8e1f10e4387434184860d022bdc38d0af52a6e1f78c54952f093465b47cf803e1f3a544c3891fcd2a060118f94831703b40c54a6187de2982526c2611499189e00f862691cf00ac473438f803a0e3a0f3c02903cd29e61368fa694e738842a885590aae384a3e3c24b0f8d29961f786770d063a8c74e85b7019e31840ae852894c3099c2c94a57821e3db2526c3e7173928fe1f3825b0a7a3b6c1064a0f87de3a8c74e80cd0386164a4e2c3e107ed08360ff820c938727144e183c28b17162c0664a0b844e086c0a649fb87d2024406649f582f619e24f8c59b1e0127b61f8859f07fd27a61fb8f210b252566137895893cf03641e549e3845a087465349df82e600c400949db847e2eba17cc227043612cc0a84213896e0a520e8c2f305f20f0a0e7c1d10426073a184c61d0baa0c224dfc01f08760aba4c7c38d07160e0c4c74737888a3e7a387c1a301f91c360cc84c28d4700ac3d3462d9fb2042a183c62d060d197602384b8860f0c1c11780c3010e3eac38783cb146e197418689c713b5197606280c70e6e1ce40094307860e08bc06180871f5626fc3514647803e10ec07d4307845e0c1c21e8faf09150c1e11784f909fe021c7d58123060e197454d8aad14e62a5c4f3802b0596191a32ec307046608a40b780c50442031c4f1829102561974385870d0025274e0708746939f116421783969397)))) (q (q (ReplayFast.packedGroup 6 0x6f408485e30be6060c13d8a3883cf049408d8129158a2a0c16381e7037a07042a48b1283cf2a94562856f044608ac11b828b147a09ec0f38ee3162614f44a941e7954a2a0c11a822b02de2c2c0ad81e6846f2a0c5758467005608ac11881e1215211c45858aa5158a088c115828b147a09ec2b6815b0ce613942d18b1483cf2a94562822304560a2c51e827b122103a609481e701d20b1c57540e983ce04a42878eb7024a2b1408d8a83154a03a4511802b11ce3e6c3438155037a1edc7c38b0a81d315c40138667037e1a1c22980e912262c2a0f3c50f1d6e049408d822b046213a411b81df03ce116c1618a1f071e289c0e08f9b021228840ad8fe114490e3e7828a210056239c34381551f0e2892161c45b0ae2009c333846302161a1c5638acb02aa3d420f3c11b046208ac092823703be143c311856f143628048598a7d0052079c1618a8f0a9e11c453b42378236049428784e9046e196c30e872d08a6116c1c790b28e5b046c092850f09d23adc3968a2d021a1edc75b8fcf02191ede0de850f0c4604943db8acb058e2b042a18f4e8f6f143c75b8125044608ac7aa828b148e09ec7898a13016a1eda516c72d0236143c3118a0114fa0b0c58790b514592c3e53e8a7786162a2a516c11b024a42ba500c11b024a29dc78290ac871f08c4115811b024a3c140f082a10ae215bc0778b0f084e29ec2268a8d071e2802396d0b11e0a42c408d81250a1e13a475b85710e5a00ac7c98a2d02b63d445784a2d9dfe088c115828b145a09ec48e4f93846a15bc115815502de04242388f928e5b046c092850f09d203bc85b8a7d004a279477f822304560a2c516827b07961cb402c8ff2a16f3bfc111822b051628b413d90b70f6d42c608d8125058e3bfc85890aca16f02d4500cf13140142c6015855915e928b651c802b14593bfe560802b14ed2a561fe854c89d33adc2748a748c372a542ac8ab689d32a542ac8ab71e0a13a454e450f824a04a42b6861b0a1e2a9454a855f156611342ac8ab70ac62a847be8a991dfe10bc19d82af06a60074502464589d62aba287c659024a046c094822b046208dc5628a830a1e2bac85885390c8a07040f08a231e262834562822304560a2c51e827b016a1ea2858c1290236049432c82370a1e2bac58990b1216b11c485450b1950617a458550a98ade1512853c40b0a893d4623884e2961f15c42b780ef053e113c213450f8252143c4e7cf051625143e094811b024a0a8456285710ade08ac11880ef0a7207842878427089a1554587491382aa138a287ca83038208d4115847302de2c2c0ad8912846f15c41df8237076a0eb407789cf05423d44227850f21513d462b890a714ee2afc22d8fd31fea2b1c2728f50a14f0a842b883bf0ade08dc1da83ad01de429c287842708e642c42ac8ae2a1633f4c2ac8b22a14f112422690a708b6157c54650a78c9a157c58d49cfa14e42c485990b5139e2b4c27b8ff4939f15bc4e785591fb62b8a85acac1139e2afa859c45908b629f2858c5710ade03bc14f844f084e11c485450af94ee42b62ac8a8ea15342a4855c5630aae2b2a854d0a915862b2c7be8ac98aa22b22854c55f21522c0e2ac8b02a1533df42ac8b26a14f429c5608af11fa6157c2b18ad315e63df457350a7a14e2b1c2af8b1f139e2b7c7be85631601429e22c84ed1fa6121421690a70bd229ea853c5e914ee2a342b18f7d14fd424e1259092a14b00ac31650a3828203ea850c02302b218b25a8c14116a1427e0a08647150b2a140c2462d88b618b2846c25b0792423284ec4b30a09426e06b83ca9c4307d47104e3b87e209b406b45df9c7638cc16b8e5482ff00ac0ad86870bbe05fa71dc2d1059638ea7a7c4671e9d42660cf814101f13bde00f8ef6a12f011c0a74ef79dee041a84ac08f04be171a849c59d0b1142460c49038a11f05f47f3508d847e27144f4864b0ca23a9c2db8f010aaa09fa845c66f1e014226125859b052912a60fd9056892b12a424a50878b4e084a842c3dd06f60fda841c26701a1420629e8370a0f309944f44607804a181a82ec0dd20f1416612f90588b230f842c84ca78792329a61ac26518691c3e00d870e8673065c19c504584660c1c24b822102a1277e7ff89de9957096c6554f2384c224426eec0c52089368e35780df0d29299612b8a649b0f0f8479183f6976f0e2c82e4bb39b0e2ecc5e9815b176d361e6d18ddd1b0d41fe1228576a0fb1a0c742507b8dae1464377507984b227ea83bc24f0b1941d61f08e1ea0e3089410d81b28b8703bc838434b866e170a0c8c19106952bee0618afaa0e712c4805446182b61182838c0f3029941be24b83069eff11147bf84c088c31184339506d88820ae2835c2090b49363663c8e150392363243bc3c7078a21da834c53f109d06ae12681aaa0cf093c7a5858c93d30f844f4506587b20bfa2e1c18f0b853e0e2058f828a4f0f241e3887e8697149c19a434586960d1258cc24d16312f6e1268bda93a7274c83287f513a7038c4e9506581be1d42831c23d047e206a7b3c38b1ecd171e1f185c7019933260ae81591991368e0ae81591b4537760b08ddca0c33a9c7424b5b96b605146a2505f87160e143de505d86f61e1231bc3e304b218da82dc38b0ad1069e74e8ea3026609bc0d3505987d2025c068505784b6185c6995005a00a) (q (ReplayFast.packedGroup 6 0x1c147978ca08dbb10642118545049232c414882690db91bbe20f841105460a7c2558301008e12ea0f3c3f50822108c0f346dd871e045e20c8117001a017c1a082a11d2239ac6528bdf122a36ba34acee11d0902160428b2886833abc3a286e31dfe3f04255849709f62cd420f84190022138c5d1824701022fcc37786dd1e3e0d0434a4bf38822108c2988bf29dff1b3c36a83150d913abe77f86af1d5d3bfe3a286e3083e10645bf84e29d7f021c7638223046a03a40a54eaf8e8a28d43714ea583ce06c2331c2470cc531c60a08a8498a310bc00f86308e8b1b5418d86c88e7f0174628470784b2423a382c7050e8a1c1c24f873e8d5f31c4357438f8a7e0e3a700c0e90299368e22f811f1fd130de82e8ea515b5308e793827e980b038c34a4be797ce192a5f9c29f054a1b5e1ea835c86830d0436b458784a212c42c34b3587b23bfa1ebc3d70b3612c47574a498b3612b24f1cebf15b51aee10482928d67096c35946638406198a0dac2470369162e29e858a8d6708ec81890268b07278c54b41b5831a080c0da433f810a292459a833f0022020c36b86950d66368c37180e30d8609b483d858305211ace14f8c23083e10441e983d1098230dc17485190e7d0cfe59a841f08220a7c36b86950d660cfc05a80791c021aec10486c301c61b8c1e983d10dde130436784a11c912cd634a8b351b461b8c81b80e30d852cd61e9907a8b070f64208800d1e2a09442c1824f0d66012435d8079180a30dc0a28b3494930a7c67e801101061b5c19f8bf28e4709946c34085810a3b1c3918a489e5f1a5436e80910d5d1c8e06183ff1b450216042833b00220a7c572833f01062852042c0e9044608c40088f2f010a1c8c04181b89e5f0a7c074822304620a941ae8f2f03663cde36482a115f20a7c57282cf02562c52797c011010102160748a71002206640d1808514292ca615182a516522cac1e14f1f848e1aea77fc2a3053e3c7a638c6c301ba1a52332c3d30ada0a8c15280c30cc91cf661a8ee113b51c16638873d09421c12638c49b093a1bf2624cac318912d660c4904e897b12f46e54b0f84be3cba1fac3f50d911a9e2b685a28bbf1394245448d9b9e350c0a28b5888bf09ac79b43f588be0fd416b848c87eb117c16b82a1161e0a7c0958df50bbe117c20c841119de0fd405c86a70d3e19d42454b0f85a2117a2efc45f05a20a7c2ef82a108be12346de812b1bea09ec67745df85ae117a246c2a1053e0b4416d8e2888bf0a8414f8f551dfe048c7a78f931b222c3c2ef84e51dfe13f427f8c711c6e0c2c246845e9f9f092c1239014961f3d5414f8b0f1dfd3e4e1658f549f230504323466587e20f0a22fc45f0cc9368e6d186e29eab0a8414f8e271f2236640918f549f230a8414f8e271f22380c0958f549f233e4c1508f911b9607ac1508d67020a04b4150829f1c4e10ec00f8e5509ca13f427f8e511c9e056c0a087ab21453e4e150829f1c4e106420882d9091639327c8c2a1053e389c0948f5585b239327a7c2cb1b7d3c2609f8b729dff0b4c1658e3498e30b2c71c46e98dd21bbc20f84110d9e12e424d80aa98a309cc06c44ab87a212aa51ac6c914670a845198c51146a0b2c51b4c5185420b2c51c4a35963e28cc15182a5146a0fe41fd83c2946b0a846284a3385420a7c51a8cfd19de28cc1688af519e1314616b82cb19fd1996015815b0cca1a1a593c2a1053e2c9c67782d319e52c9e16582d91a012c7e150829f19fa0b2c6844b0f8832104424540ed849a03fc7848eca81d703ac07685ac8a5305ec2944b039d3a30d257ac3fb07f23b1a39dc5190e752b9e27685be897b377c1b48c708947102c20a84bc880f2a0420384a2959707040ad8108858b3adc31182c502192b26218848483b70bac0ed4ac7887204fc3d5876a950b10e40cf827b150a03e24c2c985152b2a5468582d319fd2b0e5618c4706c6341a561c36106be314255fc435214526164c28abf05b632240658bcc957f321c0658bca930b0b441698984952b0b6c1688d00951b0f3c1fe4a7785260a2c12585a094a310c41cb42af803e0aba523c3d3212528b65918559158d289e1da83ad1529113e2278b14944b0e2c071908c88eb15c411a822b09b2137c23a816c944311d427149d793aa15444eb47418e8213bc5544a1f804a0c347fb4a1ba136292a23cc56f08f22942509cb150aa22caa4c4c4d109922622504caeb05962b62500c2db05a22baa49ecb230aa22c7a489c4ed004616fa322c4f70c8907762b7847903ba153a488c56f1f991cae2b7872a8f6f1544546472d8ae2138a395c4770a89199e2398aea8a1f131c494438f8a7a1caa11bc223045615b414585a283bf15bc7c840e98236049411b80e9046208ac0ef854883cf0d4c29740e983ce03a409282c7071e199c396850f0ab22b02287c2cf0a1d1cb657a82cf15c5199e7be86671596157c59346678ab22b22287cae30ab22afa274c9d30eba200406e8860889f2b3c2ac8b2c846f0b1c11b42c3a1560b0a11bc1e701d2049408d822b046208dc0f08f13071e113c231c2d305b22b4a227c235044608c422782b71efa06d40818c5f05a6088c11881b5045607845608a9d14fa2bd45048af30382068427b893c871f0e3c16d8ae6871f0b54161cb03158508de85982d315822a7453e90a908e22bc4276815b0a92) (ReplayFast.packedGroup 6 0x76c4e841af89ee03a452c81af027e26f408f8a7b01d2296421882ab214201844f542ab858e118a0d7c235044603a40d7814b09ee0aac56f811f14f6018448989ea855713ec26f811f14f603a452c843102aa3f845698463214906be27b81af08c63f841554433823e05b2155c47b15be03a452c8a7b02b6244c1a089eb00c226f20d7c235045623ec27d811f15be29ec0b7815b11a9007609581dd01d208d41df8223075a053417f801d14b22b6456e84f7086a05040d788f505da26f408f82aa835f06bc2058ad90592118a0d7cad901d2296456e8141086a13dc2b7856d0866118c0d78ae10a62066407c85d70be6061413a85cf0b4510ce0068ad901d2296456e8141086a13dc1d683bf05fe08d4111814d0ae215bc47a88fb05da140c4de8f490557018453d90a113d506be231872b0aa22b8a00ec3ad077e0bfc09580e90892007422881af001a0aac27980e90ae215bc17482d91306113c399850314da109c238855114dd0aae00680e9046a088c0a685710ade298c0a082e909ea23d448086fb0596140c3338426835f00341d683bf05fe03a411a8223029a15c42b78453084e06bc531814105d21bea0d7c2d905d21cca00ec12b08920eb41df82ff01d208d4111814d035e007422b845b05b20ba447a814114de11e452741af81d208d4111814d0256298c0a082e909ea23d448082cb0a063f84575401d85b213cc219844f05d203a42b684850c62196c00e861d13fe0aac0d7833b0985113e2798433003e05047c6444981d215b45338b0909ee007c21d82d90892113c7fa865b0c3a175415780fd06761c32227c45708b602ac23c8a868893003458480e90ae215bc2288b1b0892114c22d842701e22a1a224c0e914ce10ec00f8ff50cb618742ea82af0a3e03f220cc143135d104620884d1098e24da208c92d0992264a167c9890a1e249a166c0e914d2050458b428d803e18742ea82af0a4203f20eec1dd08322c520eec2cf160a0b340ee847915220a3457c8449164a0b3c58282d501d229c4218841088930b3c58290b505990b3e1468af905a60b3a211c15b11b50b3e0ee82cf08f22a440748a7108620a3457c90a908e22c94208c64f15750b3e5968abb059e11ac2248ae4859f0a3457c847f059e113c572428d8822108c1468b050e562cb4235c47f089f3df4509442388462b9455d844981d229c41da822b03b6276403089e71495108e572841905b22c5220cc12b03b910467858b14851b1cac164846d05190b362ab8b2c851b2cb42ab8b1483bb0a340ee8123055b15bc115823103c211ac2a241df81d215bc111856d04620ab20eec28d03ba03a4111856f0ada08c40ef82ad887e3a9480a41df83be2cb4567855516550a3656781dd051a03a4538856d0332067c0ce8b2b12b62852146cb1503ba113c7828af908b203a45388431157615b41468f7d15ca007c16780fd0bb6175430f865b055e0ab4242864d06760b94272873716390a3658a8acf0abe2caa0eec28d152211ec5828af9059a106456781dd082110661da822b14350b3600680f10ae215bc16a82cd162a2b942378441084d0a365828acf051a3c14208428d959e2aec5828105044608ac146823515f2106485a8b2502de056c168891d04f6292a20ccb05159e10462ad8b2c87eb26344a18946871f07e461b4379845a087c0d84341827e268a19fc00d008a004a151d05f05450cf6006844906790c8619082ed05d22d8a190cb7305d638da151c97b12fa0de43e042a18fda037c3a4429f986a3a7c78c41e786d233fa053c23b03f209fa042c27316f1004611f8536801b1b2420c84110022122c59387450dc6003433283f507261d143718011001a168c04283f10d5d021637483cf0822108c0428ec70a62079c118822301d23cdc0d840118d92004437180a70d862c7a053c0110dc600342d28b3506421b3a008c0110d920fd41fd8341001a0a8c14f8a330d5e030c5bf8af50456088c11a80e91f4e01840a583010daa029c18a82a10dfa2abc09f89d085430c54268871080230d04283812b024604a40088a3305421ce2008c4110022108c34f838f074e0f3c2978083067e06dc34d8e22871f1064008842307fe0fc42a280a10daa24540f2838e8d3f0034332c6650d5d1a6e34d800d03fe07f438d469b801a1a7c0fd869a8dd3003406186af14691b0e0068c050d8514160258504883f09a420f46dd87c22a7a2d8c26b1ddd15ae7478dad02b637ca282ccc9197d12e61248daa895707f42b5441f84060802152c51920fd0a861a082a11a120c2c694400d801a1d14371422f8b6215e2053c0e9076a0eb41a082a105460a94534830b1aa500361a0841f08220a841fa800d0b3e16741fd83f9014e12ec2558705045e3b1c5778b1706161d02053c24907ea00341fc83fb0b3a167c20f84111d7e011c25c811715ea08a4053828a822f08d470040a787ea00341fc859f0b3a0fec75f8047014e081c1c740a78832108c2a286e8801b00440068249206e0a44134809f0db9003605383d3079e1044211852f06820a841e8841f053e003426080490a0a1c147338b771d0e3924745830b05d61cec3a140a796520e3c00886ef0cca029c20c84230a8a315c08b4b298dde092c799491586820a84748830b1cd51bbe3778341052604ac28346ef883e104400883ff07e2028437784b90dba))) (q (ReplayFast.packedGroup 6 0x1a9c27f82ad05fe0a82156c00d0ae215bc2208123090e0ab482a8426855700341da822b01ae15bc0ee8003051a088c14585710d4e0aac2208123055a121c21387170d321c94378871901ba39da155c1dd0456000c111828b0d4e0a3400684ff075a0efc17f856f0ae20a867ca871d0e3e0c54390428d8456088c145856f0ada066480a86a7001a066414685710ade121c2448427052f003c040428d81d20a3452a8a6d034227fa146ca11033e068c50341b1887a05fe27f84ba81cf000c14b80e701d208c411181b1154a2b141158a3d051609ec41a40e7852e03a409680e715b22a945628a3d04f608ac111828b01d2298c11a83bf075a05fc03089c902960c0409f82eb11d905fe51e83b50456279c23d805281cf2a945628a3d04f608ac111828b01d2298c11880e71d7206cc46e828d028205fa14bcac5044608ac1458aa5147a09ec0748a63033a28340cc83b504560a3403089f301b202040358a23015e032c3b4428d954a28f413d80e914c608d411189c9029604fc299877f015e288a0c2c8b3093a22d20bfcfab16110526150881681f303a45294003829207740958003023e03e40748a7514a62abc21886a3058e2a720a4c12b00062a9207ccaa501f2007416d82d915422a643958f7d1e7d03e655280e914a629d422d856f1fc22a7407c8f9b1d6e19647ed8ac9156e13c42a88aa902922aca07cc56f037a3b8c29f8ab680a7118c504401d954a0b4c54e4003825607742b8856d003a039c02984471f5632cc25d82e509ca13ec07c811f077e0ed41d683bb0006272407e82db13861cac7be89d6800703a41df83b5075a0eec0bf800314c60b6c1698a5f0556354a001c017027e0614541815b0b7e06040018acd0be1061609f8017118e175c2dd804082ff2c2c16d82d316022bc43958f7d127903f64e482d3138103e6095801d00a63eac0ee857101ce15b422384bb09f6047c07e8235045605bc07c40fd81d22c2c53489d10f9a2a2a07cc3b501d20efc1d683bb01f2293c2f482c71aa503e607c8a831392056c55140f9918226cc0ad882280a7007407c80fd023e014a07ec3b50456036400680e70ae20efc2b783b504560eb402e806100b20c1407e80d7056e1be446a88f71fe6102c26888e509c623e42a785431645014e07c812b003a0a34073823504560f2c029815502de05b4262804b1fc205fc0a08b0915de2a1c21884f7214905fe629889c80a704ac00e828d01f2039c0c2817f052e014c0ac82bf11aa05045774053950629f427b8025061a014a14bc2c9085611cc28182cd059e2a2a0bfc9f313ca10640bf418587960efc1d68061060a03f447a8a4105da26aa0bfc3cb13e627944fb89ef086213dc0a0802b0c5a227414f88f681f30774095801d051a039c11a822b055e047c0c283fd02fe0a5c5848aeb028210d407c816d0e5e27ca14bc1dd02560074073828d055e047c0c283fd02fe08d4115843101f205b414b8159100e05041698aee852f0b4c4f740f99efa15c41df83ad00c20c1407e82b7056a102c1a880f90bae17cc39681551fc6060207cc76b01f227540d189a482ff08d4115856d0a0605bc2d1827502fe0a5c166417f96122bac585814109ea05fa1feca8305a629f20c2c28d055e11141df83b5075a15b41fe8a2704ea081c2d084e5030a17c42ea84491e2602942118fd900c20c12224c3ad076a0ff454a844501ce0efc11580d708920c1415b82a108521dd43b589a688930ed411580d7075a0ff454a80e700c22614150889e888b05045008afe88470eb41dd844a855f0a3407382350456047c1578b091506050427a8fe10a062c2c0b7842288572c2427a8141150608d411589f302da05642e788da855f047c15782db14fe1cac7be87b7151d0abe146811f01ce08d411582af02da10667f082cd8a06191420c88db12620b340a0830f13ed10661df83b5075a0eec0ac8618855f08d41158fe10a0605bc14bc0610c8a0efc1d6830501fa240446d815b162e0bb44e8428d81ce03a41df83b5075a0eec53182971aa60a3416d8a5f05571cac7be8a6f0aa229b2146c3bb077e03a41da83ad14c60a5c6a98a6708562ffc11a822b023e293c85089e11fc20a3428182cd02de056c494429781d20b4c533842b072e19643118a1f13c20a3403080fc851b03a453383bf075a018418289af05da23d207ec0e901fa106453340fd828204fc4e640e781d208d4111814b1f56045a00ec12b01ce2b6400e8235044603a40a5813d14c610ec00f811f150603ec2e98eb7051a03f4575428d8c460b2c7f5806113e503f603089f3150211944e7401d8256039c56c80e914c600740ee83bf075a15b407e82cb15d60a3414b82ab00c22724180813f05d6203a155cb0b13e60c3c0ae8826852f13ec342428d846a08ac0d7cfe108f605ba07ec12b01ce2b6411583b5147a279c0748a6303b601844e440e7803a07740748235077e088c1d6856d035e039c27d80fd06022ad207ec06108e9039e16c80e705560ed411580fd1485039e073845505b213dc074834d135e03a41da822b145603f603089e681cf115416c842f09ee15c41da822b0ada076c6288ac905ca196c32c85d50c8e04f42608445089201844f38a45003e175407e861d055e039c14b856d051a14544c584cd0b551126217801f0baa03f430e82af0a3e2752155c0e914d2) (q (ReplayFast.packedGroup 6 0x12dc18c86ca8b7f41bc2e1428d840a0a322d5c0f101e6070c2b5d04302dd14561f880d6852f03cc07a80ef0dd608fc34981ff052e096c36c8d3320ae0e0c29e868b0d1e16cc2e5856720ba144c28a86ab0d722dfc35a81770d6209347658a97037208140308f131e590a5e375869304ea26b414b86de8acb18447518e9d0a65156611f81fb13c63bc22aac0e10792153c252cef9210911e61bd85c688eb11e45a28475094a2cea2a7c3c91e01152e1c58f408a6726dc8008c6089571a4c35589a90d79083635886930d6a05dc10686111d3a30d436844a7870a0eb2242c3e307160eee1e483f681770e0c05d43af81e203cc1398484852f0e2c84641c984b63b4c81341c383861bcc385817d0e29070e0e186f702f61c0a0e1c17702f21cc20bfc3af041205fa0d9c1b303860eec63541c38392070c6c141b39b76070c63a417f81de05fc10d83af01ea06cc28984a704da094c14b847f0d560fbc29f85930d1616cc2b281f70d25129e0bf82690d79124621282690836151c078853f1d2615ac14384fd20750f061e4907e875f05fc13686ab02fe0ebc13586b4875f0ebc0bf826b04d209b412983c1084a106c2a384210016138c02f84910e4e1ca426880510a7a2f72248c0c103123e1437f83b70e010f0638b87210e4a0ede26880511ae50ebe1f7817f04d2094c34483af0e2e14fc2cb84d10e410ebe0bf826904a61af42ff868907de14fc2cb8f4509a21a821c4c51b0de105fe001817e852f082481d417f82fe092c14b820905150a5e0bf800b01e603d41258239010e012484483af060e125c2c6841b1d7605fc00580f301ea092c11c808700921ac407783070a96092c14583af092e163404383c1076e106c030829720ca3df44f382c901de0c1c2a580c3001e081c04f84ab130a1a5a0bfc17f07121244144812b092e142425386e489231ac41c4817f01e603d411c820901de152c20984250a620a5c061800f0a66081c04f84ab0921152e5148141145d12ae255814113fa02a450c44ab940602a450e43898d620a2c12386eb20760e2420d841309150e2681d847f0cea1ae436f86c50a2a0e241e4907f0cfa16cc2558692828b152c0a281431a99152e5a9814116b914ce0778ab114d60504358448580ba05b20bfc3071db2091c242817f0512003c1038f570d721454299453785b218c2299c413084a14c461e86930836003c21280a90d7a028c36c854b194514be6ad8db7027e2d7a0bfc2930842104c007842501de14bc81d817f202a020470e8d5b1f7e3052297d03b05261084209842502fe405400780ef010214bc29186b88a5f03bc05a8699033a06846bf4523982a30cc0cf8c00890b091c209800f084a121421080f101e61094077903b0526148c80a81b100c2335c6738cb5198e347c0b68b93033e0564384448585123d5c29880ef0909148e2108293036210940778b4519ce32d423c90150dea067c68f452188f21ac228ac51b0dd5143e07980f50492170c8378238898312dc12885c289530f4464f44a78dd61274358446b8a8611aa05dc3e9012202ea252c141167912562aa8cec89231a6428d86a8890b3ca435c447988ea32d409f8cd688eb05140a18ca888d70624824428d821e3c6a08bc3f3022e1fac3eb4117863e0c943e940e981d208d408b814b09f60a32231c26d1d19115e15e8ba088ab04ec24a445181220df42e3444b84e6017406944238942108a224c23b095111160bb867888570df41fb442787ba0eb2211c23f1a960a02066c13301990cf60998f07019b05b476a833d029500361f8800d01ad02ee06e82590176033220cc25b13d10ff628d81fb21150efe0488fa08387070c0df8d88877731d40e08c62876b008c34343ad878a0fda1c7c0dd071d0c261e883fe8603117456542cd892200cc171400d801a3aa2161c00d16310abe0069066855b00347f942a1801a195a146c00d13bd08de0068aac845f0034252422b801a129a111c00d1e95077e0068d6c82a700340a941dd801a3d620b5c00d1e9103f6006852281cf00342134013801a004a029c05317a60c34728405386160c3c5e5401d87920f84117400383be00740b5800301ce0a8423d83b50456014c84d80fd01d228e45158a43142e10c401487a681fb05ac11140538446244423d861b01fa0ab407483bf076a0eb41dd8a2d09da014c32d81dd1aa60c2c43441dd8baa018446089b91e6a26941468f97137903f615683b50456279c30d8a43076a08ac4f384ed00a603f451c405381d22b2402940fd876a08ac4f386590c463eec4ee405394aa1564537401d82d6077400180e7054211fc23d80531efa007411b84e501d20abc161806101fa0b4c5608a5d15e604fc54242c38446140c7d58062844715c4510416b83ba000c15080e7046e139423d8223045605ac145854d07e605540748b7f079628c451c8a2b0682181c4d5806113b905ae006847f08f6014c11b80f10ae215bc161816b0a06111c0888426858711ec157822b08fe014c7be801d046e139411a817309f60b4c0748ac114ba2bcc6388aee855f0b4c51c42ad88ae115459142ab960619da150c1df01ce000c2b78fcd05850a36035830883bf039c23f800301d204b2073c0e7000607740748223045608c4145828d0366077c513428d801a077400180e7051a08ac111828b0ae20efc2b783ad0556) (ReplayFast.packedGroup 6 0x3c077800b052e15b407a81c7009208a40dc85ab195228bc66f8ed90afe093c66d808117d2068c3928a3f0d3108a61e98413084a16647bb8d39095e0a541d9858505de0bfa0e3c297038e021c07a856d01de06e476c85ab19be2cf42c08520838f166407a80ef0016337c65e8389027e05045a48d23095e0122079c541000903a60e380e901ea05fc35f40e9838e1afc07880f301de05fc124814d04523e8c0bf82490452000c287828701d20554210841b0256138c28341c784ea159413a862301ea1ac41d786b502ee0ebc35a84210836109436884e30a8a1b64268853d1bdd03e607c817f057103e612d86bf01ea04f4129841b082603c400784250a1e3a6c124828b040e3d5c29883890a8e281455980f914ea2adc0d181c70e2d0ae612d86be83b70fc47bb410d82ee04c412b8c3509a23ac2085c13102c5040629f800481f714f400240b793b619dc74e8e6480af2ea46bd403d82022ae201cc507091e142200bc53d1a660e0c5d24005821634640028cfb05b200e466580171a0e33740858d1908b2001467d811b1976113c055811f19d6157c6958d2f0afa00f432d8a50807b18742ea8627137e191c172833b027a3dfa00bc0170073337401c8d070216346422d800519f610bc1cb84f70cb20d3405b8b46807300f465d8cdd0216346422d800519f63f8469384ed1fa6196475b83b5069a2d1a002c0051a32015c0028d19025200f465d4005800a3ae4695855f000a3ae469580391976237c1a880fa807333ac08f803881f715746874039807a332a002c00519b900be20582b6802f11ec66540058216346400b8f7d1a56001465d81250c99005e0858005197604940ed8d18800b005c5cb810b000a332c68c802f0baa196c23d8a511a0d00be4638038802f043465d80051996042c68c8bf1003600bc05584f3157e175432d810b1a32047c67582b908b22b2416a8016805f043465d810b1a3210c42238fab168e00bc09f80fb05ca0ada15fcabf02821eaa15cc47b1a0d043608d810b1a32332c7ea85e70c520b1c08641db8ac6343a086c61b1a0d042e08581291975042e01e80578246332a01ec00519b9005e6878f7d0abe34aa002c0051a0e3c2c68c84f7002e2e5c7f08d2702b601841a08b46802f0014683801719f63c2c68c84f702b23f541a085e3168e17cc7d58181028202aa00bc03d172e005c0ed8038802f001468382d9002d00f60028d0700ae005e7858d18800b005c00282cb19f5001600b810b08ce00ac033844105720b9419d82d11a1e3df47e28d2b17e2006c38785d30bae3adc2dd8a81021a2e5c0308b47027e00f4002807b02563cf2085c01705a6346205bceb700c23f545cb401788ce0afc5cb80171a3202dc01c4017857e2e5c00b803980c22d1a00bc5e91a4e119c01580f7007204fc2ef80170ba63adc08581551342053c47d84fd1a5d005e00b8469157e22ac0558d2b09f23aea2efc467016e346423481db19f611042ef40b789ee02da1dac11b19ba332c03083b5172d19362af8cea8ac7158c67546458792146c3378ef08aeb07f428d89870ae90cf606281df2089065613781330ada09440ca81df018a40820cac2510ada09bc0999045032a0cf231bc3e721010e3e11d838e8c630f84723461f83de4242195c2490655186e1698a1e8c330fbc84142a1844e0a82166c2f7059902b60f880ac83a709bc0e9460381c218da2bac2410ae917fe1328ebc84bf097c7a242a1846a0a822dfc26913e115ae61183f68923094425b8c5a87131ac41c480f58bfe03d21c4c3890d6212442b582490ac915ae2b280e9801e1ad45d1826b01d2181a248c3890d6208a407880f3043615ac35a43898d620e2424886030d7d03d612885bf01e9180e0bd86e489231ac424885ff84a218622e7c0471d81124614b86b107121afa07ac0f301ea06e428243898492170c24b83070b9e0e2427f80f301ea000c11c828720750e2612485c30b9e12c42598497206e0a4437585ff04d21af435d86eb082610942988d55071212422ffc6891d4e1b2c1e6857904861aec35c45cf8492186c1144565852e1afa282c56d209513762b28ada898326dc0ae8c608957410c69481b9043612ac114817e895706e42d142298842104c07980ef029619742e140fb802e1a9407d41c3847a1ac20dcc61b0d7e137428284ab0452086c30d856d0842003c07a80ef0016187c2e783af04e2180c0e183f10982170c171857d041606e404183471519173e30d86228a0b187c0f5821b0c3614142e785c28a0b1ac411e90570db1137626e861b0d7e108420d83af09b61ad42ed86e502f6336226ec421083603c426c84dd02e2012c37286d11d421aaa270c5050bfd1376005805f0842106c26c84e0899701840a544ab8996337c0788ccd0842106c25583af09b634a40ad86308957132c210841b001612ac26e805f09c112ae265826f0955132e30d84cb075e188a265c6bf0842106c26e86e50d6a1b440bd84cb1be118c638a84c70e25188e35f86ab01ba1a4a30fc41b0826188a30dc61b0836104c30f82870c47122c81d461f8ada143e287817e8c37092c1488c5704d2109420d85470842136c2ed8bad0d79186625885c28c0f09ac28745ff97162e540ad8b8c85df093c17741e984de07a22edc6b509921b92270c6e50d6a1aac27086d08b9f1afc37286d1052e))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc3f9445181be14f43c08549014a1fcc04a81f7041231f210ac215078e11441f0838b10be16141fb8f4100ba19244228e9d0a1a0ac2228c3c708a21cfc1ed844b0c260df41fb86491d3a14f41588005098a190c1434451878e184c1be84511e821fcc22390110fe2108440240fb8a9203ea08cc05d206e04647f44613862e220a2c2c85f0fea11461338450842b0f1c10a838b0b0a40ac309458587160f841fb86491d3a16142fe8f8f0fdd16161f083f70c923a742c24215842a15241e3838b07c23d041fb86491d3a03ec48b8c3512c9184e42f829b104108561e383e107160fdc324864b1d3a3a9c10a885f1f1e208210ac7810c6a3e3c10a429b8a7a41e214bc26308a109fe11f825b07c2423414b827f0c263a74753829b20e91b3611e880e8d9704e435746c982fe1412363c3e104b6129a362c4d71ff91b0e1378f4c8d830e2c4e246bf80b6004a35ec23d0fd91ae68208d308d5f012403141ad835a1d5229ac6af10e9113675a8e9b107106b606f87f8829b037c3f741278b36092c2c384b107ae053422681ad0a6a049a351c0df0d451ade24f8a5a807300e428446b584ca22c2358c22713e11abe18f887c8d5b0c5c41340399f0600e2355cea70d532224778883a8d4f15dc352c2430fe117a67b488b6884f131c4514385870a1e4a162c2610bd1048627f8120805300a4162410b82f2042a1bbc377084d0ae613882b8890b037c242446b84c211aa053c0e3014d14161288504851b09bc1464537885e14da162c467058911ae04a846a88a3037c228407b803601ea279c4f3213d163612884b10b191a7e1e4869e8d430f2435046a3862e1fea350c23f0ad514d675585348d3f08fc253c38b094d1a6e1928317110d1a6618b87568d2f0e2c6c34693862e216a342c863063e216a33ec3df1145199612b86648ccf08f412d8ae88ccb05dc7f3428383ea36041418445847a1112189c23f0625197626489788cb729cc738450189921c8a1acc3d505660d62093c2490962049c280445f978e056c5d84127824e05320eec1dd0295046609982491ec2117c27d81190299195e21e90188cab0e9c7c5415182a2140c09b8f5086f303fc1bc8eca8c6b20c4778881c8bbb102c31a44e3818a177201cc5070072138a327c3a9157919361268aec8c7f36044b1463b863e2262114c3d9045118be1c288808c530f244324627878a2172311c20b05fe33b230ec20b05fe3392249c4930c3700d417142ff8c3a0bfc30d461d85fe07fc0fd879a8c371ea40fe8938842f096c32482170ca1029e12d80a68c2f096c1328f228a0b12c476a419383261412303cf891b7117de0fb88668bd314fc7af8d808bcf03fc765814f0afa35620f1c1e30c910e1e7b383870fcd07a60c6811503d1177e0ff81fb0f4513b67b384ec8137026c44845db847620f204dc31f1105001e04d81bb000d174e1e388788b873d9c1c88de08b5714fc4a945958a7e25aa2c2c2151055073e0e7868a8b03185c5cd42ad855a213a2bfc53f11d10eee12283e107751436262850c8acb03fc74b45639d3a085661a8882800f0854003455d842a1952204c2150811154e29f89648657012c0458f2c82430cac09085b08a9f04a42844547820225a2290c1fd0c89143e0f989b0806309c415c80311f4d13b61c88d1089830f444f644ab89a21442253c1ff0ad50a1612d823d186a05dc14243bb975e3be4253427f8c22192433b827f077615842a741c584ce03047518e9d038a1822252c18d040a295a247c23f17120a0c71041018a920402223c203200d036614c80d88537154c2bb421585361b6c1bd821488372f9c1fb433d84be180419e43139d0a05dc8284215842a1b6a14ec62f06250a6602c8012842b0a6c20d86c10532085419f863d0d160a72210c3c9094a3bc2209c4b71d9a0d5419643738a7a123a14ec3c707921b3437690890dce14f476f86d285370a74370421585360854209429d853a1b1c36d86ad04ce108214ec447053a38ec04586db06e618f43458b7f1f1e1ada247c1fd0acd0cf63458a60853b0f9c36d429b853a0a6414d83e70679111e22386c0889f0b7c07344478d8e096c21086da886318fc189442587a23d6a210c37f082503ce0de80f28837096c20940f38a9203ca209c29d053214f469983e71fdd0ed62cf90348197032c1894373853a0a6429e8372875f08fc56d438987120cfa19ec5f706790e2631e868b1af50cf631d833c869b3a8c74e84c0867f0e6c1cc833d8a7a0daa17fc1f503ee07c43ce42ef87a6163215cc3f1055f088c06b42ad87922fd46c0429784b608fc84683c904fe156c2b08ba920e90a561b1835f18ed0a1e02e8170846f31dc63e835f18f1065641b875300f221aa005c00b032908be005833c801b002c006422b80160cfa114c00b055d088e00582ac841b002c11b41df80161cd20e3c00b045d070e005822a8373002c111417f8016077a0a9c00b02a503f600580fc81cf002c07340138016004a07cc0df212903d60138f9c81e30e9c06b40ef87b240ca074c2651d65003e1a38392801703c407780e9001605fc124813d0b860e245188cdf0a1e181c143812d09fe176c255400b81d203e400586bf0aca1b7c07a81c30d2607fc13f86111d3a003c0e1869303fe09fc3088e9d07c2165410684c51ffd003e07a8d81041a09bc35e400b8d7e) (q (ReplayFast.packedGroup 6 0x185626389cb1191074e36581d282c7058c47f83191209058e25a824b1b56143c26f882d02f22aac42886530d121ad40b140ad815a164a0b1c16312910cbe1bf8b9e854725ec3e0897d05460cbc21540f3896a092c6d580f28c270e0c1fe45eb935221422c4c1fd1275151e25a8533849636aa287c4c9125d12d625a88608a0f095406e850e896b225440b875d02fa3b6c442825b1dca1a442db81ff1ce9123e1278fca88470c141708012817707fc05d43fd8a7a2e9c7c743b592ce257422b8968874b184474e8c3511090b0e161887a8743096c82942c385862252173c4df041d03ce42880f30a8d0b0e18c8884841f13240bd8df082c70c644a5415f83e2057a02bc51b0486015a003c0690c2a1d742cf8401000e27b41e78392800f1d54003875d00d218542cf8163076a09a43a38549014a0f2c161853d194a0c5404b87ae82c71d7430a800700d2058c2cf86bb041e1d820b1d0111d1a09a40b187d505ce1db21a6c3d30b3a0ffa195c3e707d61f6a173c7d30f1e0edc3d6420f8e8e099c3ad901b041d01a6034875085571a5469942479e760b9c1d2420f879a3a14778877c80d301a43aa41ab826205dc79540698eba18540d5820f18b201a412382ab0f960b0e18a87da85570fc4546837504b60f3411f853d1a660ff43448ea70af215dc24b851305860c54155879e85871e84155c0ff0aca2b4450581350019091e3e883150fc101a63ae86150356083c03482470c261f8c39e87da848f096c69986891d4e276c3ec83150f91083e62c8761079a08fc12d820f0e9604cc3ad8d330d123a9c2bc8ef1092e15943a6420f84b631643b083cd047e1d6c69986890d1e3a9c2e585790aee3bc424b85130e9a160c102874f0e8e1d5c0289058839719dc74e8630835718543ae800702c62dfc3a5816303b61d5c3b0874905563a120b1c757062a0f2a0a3c1f50ca61a442db868d0bda1a2c300853f13ea084410781630656073201cc587018612c42b68fbd035614942b282270586121c28440078c2a1d740038039028e167c65841c58e9e150c3ad41478b3e40dc81a82690d461d943b7876709a214fc6948f87000900e6003875d0c2a1d5401c8b7f0e8e00e425a859f1746091c10f826b0ec21d341e686b8807300ec35181470b3e19d40958038828f076c3b380f30ee5013629e875a8077081c33a40078eba1854003803b009a1d42034cc590ec101365bf874718b21d841f78f6d091e1d3a01dc7550ea21d7430a800718b200ec3b08747009a00c4027c74f01e61d6a026c06300b20ae43ab804d0e9d00ee62c8761079a0fbc2478559047e1d2c3a6874f14ca08140c681cb0aed001e3ae86150076001a026c3eb091d00ee3aa87510e922dfc01d8761079a12841d086770e8e3a8c74e86930a66043c3a7403b87a600ec026824f0b123bec2958525041a071c2438506809b1d34359875a807708f45bf85990ec20f3474287470d0615643a784a50e99001e00387b90f061e3c14287d2800f1a9c00383cd00761e2c3bd823f0942096c2bc86771d3a34cc309403b8e92108c74286771d3a30d43dd40078e961d2412284a10262108c34e87690182098c74286770cfe3a8c74e81c5069a18242f5900d136e34cc0a38069009e013401d80068d4f1d7430a86a703b61f143c48799050a1f82353c7470d471d2c34dc29f0ead1a4e11e907c88470f34211466795fa387a204cad70992102225ac59d18ad05a609981691bba05fa01ec251096a00f20c9c13304de064a321c7af03ea1eea318cc350ead18563aa875f06321d5a211c17704ae108a309c7e716fe1e52307ce770f69174e1f7848e8b0b15043224535812a0244456452787920e82276c37d07c209842a1842b073627a2226c1ad023214d2215ca4d012a161210ac37d042910661c5841a835b04640d680e30832174c293887704b610ac83986cd03fe2bf4318442b81c61acc41c4419835a038c08c864310f106b620c81ad023213b4215885910fe09b43c08849149a1a24753844c885710ac276d02b10b110ae1be887f042a20e20d6c419023206b42fe87f88833046443c44098b961a3c7fd438787ba10aa192c2051f3d0c5e0bd8818851b093457d420187e613b208cc11901c60f1c32182008317062c20442018402046414680e3078e183c07183c70cce038c2bf8bb708310a363098119062e0e2c07183c7083214e4146882a862f038c1e383170c1e038c33289028403184c08c80e3078e18541008643078e0c9407183f320e60e1c834841884031854309811901c60f1c32183c704020f1c1c5825b01c627146c38649098a3a743498ed710551a4e36e88908403038c1f9907309620e1c20c853901fe08143268a0b1e62080230ac1190d260f1c07186428c1f185430786c08d27096c1f080e30d3e224a309c11901c60f1c32186131079190e1be853d0831184e07183c704761b1a078cf3101e1074e13481d314ed16162a18dec8a431a9c28d87f08233046434d4325864a224210ac53d0a41046634981190429143630f87f28233143430986a300ba046422585850c6b2c343574585a0220f1c3c081d7098a0ac434483170d55075e2258085050e087c0eb8f528a1b0f1c309850d205609b431a8e9b0b0918d633b8e9d1f1e1ab22c2c3c7062e1aa2286c0df0fde3e3c3448ea708a21fc4778861f100a) (ReplayFast.packedGroup 6 0xe1208cc78b0232247a155c417202d0a9609285ce81d303a40c9429b879205aa141d02d02590a063e287bd054a1dfa117c4d10cb9089e29e85aa841f30d410740e981d23e04109c85b0636215a107c6dd110d071e41d831f108103a6074819390760c6c41b418f86f60a6a074c0e9031e1ab4412418f83261d2c071827507e605d441483c50d8e08f4403820f031d064e3a580e3032506b6499831f125504de1bd875a822f09d40ff864281d303a409b844d022d052629e8594826f04dc13a83f301d2169c25682130292074a074c1ad01d2083c09b40e9835a04dc257900b07c205243a4875702ee04c414184d101d20a043a7414987c2038c0a483c510260a14440414981c6095c2538697047a13444084137826e052422683e10ec208fc0e34149826e089c02381490ec21d7c1f08a9f0d123a9c29384971d91052609b825701c60f840a4869f0c75089e0e99063044e038c117413784ea0fcc2d282ab026e06b60d682af8d321d5209bc24d0966427462f8509026e3e62155c2af035a095c3aa87610e920aac3ad42af855e05dc40d8a250e910abe831822f01c61d24026813105061d3c3ab85ff0503012c069422f87c2095c14086111d3a30d40a4422782ee0c5a10cc09d0695083e25880471d91074e3ab831f0ebd071e3af86710ea906961e286c6832705a4418418f87b212dc2474175849e14b480984ac82d74214817864882d30f2413f41498eae1a7c444412787e62a241ca8d1081fb304c0ce81a11a9205d46f540f78a36159c335866d0c723a9c80240f384c63482078c4cd099e1572066c3031e3a0acc22740699e2e017a005c069001605240058069096e011c76480690016124409a8137044e08b402384b7029e03341288ed507b2084c76680f70b4e25041968d57060a0ee446f80fd08260d3c24380db02a2263c111820b08ad0336034800b0426169c01ec25118be04d402384b71daa00e602f8062801701a4128856d001600f406180390266021402e827318aa03346ba817e807300f400580690072049c81b40db80ea0a6406d403980d2002c01e80f1007203c441684df10c2083c44a40f180d2002c01e80f701e6169c0788513066a071a078c4b101fe282c839858d01e22b42079c0f30b4d00f6005803d0d7600f40058069024f08240b4818f024d05a61048cb9044e3a6a01ec80101ee00f427485ea824f05fc2f3403d801601a408987810079044e2b6822f1d8903ce25880f30ac900f6274803c81e704dc1139073096203fc102864d1ab23cc40dc8113064900f610c88008017002c01e9011058500f6005803d058620fc2cd80690b0e0f5c07b850b0112074c07b806907ae40f4428853f01e6305a01ec069001609446d5400b80d2049c07b800b076a214401e84e90a8e20fa01ec50502660944042805d04e613540b68169007a05aa005c1271282002c10585a710a2064c2748622832701a409980851dd23b8c7d2400b80d2002c02d822f0326004a093c86100d2049c25880f704a220fc44783e7070614f419a8cab0a2640244454127824e26044b8831912ed049e2d3889505ce20b207bc069024e12c400380471d92049c03480070b9e12c40238d5704a2317c09a82271d9a03dc2898ed521121f043ee8797209a1e941f584d10476069428887b3055e13a20d2c23b0a7e06942fc8e1e876b1b241178192824f049c0038069029312dc023814f024a1dda093c069210e0b0a079c6b1024d01a60798069211221843ae80f30292093c0348fe50a260cd612d888f0a7a0e0c69981ff174d0a8e7f285250a5612bc10684550a06121c1144219905a0a7c4424069902e052407980690b361aea0e3c9550a7e09846b7854912fa0f9c1c19039012a293400b82a3030e1a2c23f852d20160cd4300863d09f6071c7908371020a0aec23e406990c2001c03483b51ade0ed410c844b00ba18d21dac1ff096a0862034c06910c10e96133853d077d01a603483a509d2266a1d2c069074a13a441681ff08450e9603483a502ee08f40ff8678848315446a7416380c2355a0a4c0f309ba40ac0b1889f076a23ac4719089000e052458741638a1e03cc26e90890496166c815883f04c2001c1208ba30a7e20b409881631001151e58788008a1f0ed442844dd907e0ed442881891ade1d7481c888e88af3fc470a43b581e616fc1da845709d212d602e844b12b2027409c801288af115c430446b86063dc423a44579db60ed4087894108ae0a1c26285910a21115e1da89410847043c76d84dd10010ed64a0821910c1097e115842281a709c423580d284333b6c4168817111e05dc82b41ef9ee20c0a079c0f31129058e0c480c10432097a079c4b502c63e040b184b501ca03cc0a484b502c608240f7875d10a207dc29f882d02f213243038dba83df12d43c081638c2a12d40f7824b1ea607ac39f844b07b6022c0b18549072a0b1c7f883b504c2164c3488605039a06244a5894f08ae25120b1c1ef089601740b1846b813a08ac03141ef896a11ac3c388e30a1e14cc475818903de411c485446b8a8e137c287846b121e24ec0bc853f0a9237ba235c75d0a1e15247f885911bde163c0bc868b126a2464300846a83a707bc2c4416382c6185402e844b0c6a058c30a805d018612d4125856d03a51856079875d0a8e20fc30a880104ce31844288f5d0d15))) (q (ReplayFast.packedGroup 6 0x94402385cf054a3b341968c5f00c6355c17c8f7d11be0d541a4822d053204a406d8a890082027429e82ff1c2908a63598784842f1e54359878a8407082c17f853d1c49078e10181e3114904662a1811883e30f5412f41ed87ca0cba0a8c3e70855048627c812080a3066402840419daa054201fc041000200fa0f4c4c5043e3a220f1c203084d073e0e78b5b02862d420e7cd771e12376a01ec03d0d6620aa07ec0fd1b6d06e60c481ed204506b60f8818905890696526883283170dec0f8858482eb05dc2244137826e05a622682ae826f0664028811300220fcc274805d02d2034c2a481b9072a2a2409b8e7882d30044089868501c6074a09bc22701c6071208cc1cf1499044e0cc8112822b19bc83f411381ca014207ccdab10a503061938c5c811b125c18381d0803b0d0c0e84011803a066400883f3011a044c22385a5088e3bac583408d81f61d6c02dc199002200742268133008e3b2a00ec01d00b6113409b405b803a0464127401d80b6007409b405b81f20fcc143808d018200741f1815707ee192474e805a81f3046400e8746818342240ba408d803a023407c81190332004413f83e307ee192c75380c1050203e41f183f70c92099c831856b042e07ac80e874e81f30f241e287e48183023400e815702321d1c1f183f70c923a74751900d136e2984630808b0a72107c18781e2811b0a1c0cc8297002100761c5808d01f2030484689a903320044422826f1016066400e801081f302344d480f9011a17f40608287033200441f98115031605d40b4418b878a26a4252884c822b26a413383e313f2361c253804b098a418c11e8455095e20240b88115045103e606083f301f205d443240f9811a099c0608287033200444328627095e171c6c389e90116131429c8455108a07a4114408d811a030408c908d0fe90236060811901f20fcc0ba88bd035a023207cc1a50fea023612d83e10d7a129a00ec3c907c60fdc3248e9d14c214ec3258ea701f2091483f801d0a2e126404640c187161e040cc801104d60a6c15183e307920fdc3248e9d14c231843258ea701f214ec4258809099a09141e08517011b3a7475180c104ce41048068c6114c204bc046845d01d6062c30442a38f020a6c1e481190a961fca14dc78105360a1c84489a910a90a6e1439089023206b41c58f410585093e226831707c20fdc22686491d3a1d1c02dcd7b0eb500de09c805b05c2011401b42019d2a1362093c3a91a7904660938199002201740cc8011018604641f987810a9a3b1410085a5049e1b2c361411981f604620dcc05d0372169214bc24f054508060cc801100ba0664008828704e60fcc10085a5049e3f942958525041a05cc36282a0850f049c1f982010b4d046608c82018332039400841e38c923a7431f83c50631046619a81990022046402e81b902d305a40f1885e8373093c2578fe50a561494106845502e2140c23781b8830f0174139847b050e05b47748ee708e60a8208cc20111060f7c18f897f04b60462028c3ad007a03a4008805113a6061c3c0874f04c70edc3ab41878e8e014622889d2802300443c0805082af0f243b0405180a200441d6803d01d2061c14b82630c1e0f240ab42978ece1de412e829a830f061c2a480a507e629242cd83911ece0a5c2e18c971cf20ddc1b486491caa3a747818da702b60ac214bc3bb0ee1061e1df874682af1d3c04b847880a30eb400880e90bfa1e0427687f2802300f41d6829700a203a43a380110ec2061c1f9815702ea0c5e1e38754830f055c1e2875882af095c0b54011847e0f24060825707ba0dec2aa90850d42004430185130c9607ac0bb81570b5a061c54b874880a300f414b80e90ed20eb413183170f8a0f241bd89f900a21eea18bc3f3070e1ef40ba83170f710e1e1e2816a852f0e1c1d6803d01d2113420483d704ae113c14b89fb07923a8c3088665103603fc2e7444f88120f5c12b83dd0d3e2012204c37d089a093c7f2852d0812095c2278091052e0e6c2c5444f8812095c0d2816a88131024211c26313f6172c3478f8e881322ec1e2818e870f0eb401e80e904020e1c20487470ebe05ec1bd80110ec110263e1831f0f750e1e1eb8387052e0f2444c831f11110e1e0d683870ca216dc401852910090f5e31482970fe90efe3af84090e9d0eee73b87b084030fcc2d38200875b03a41d683b58ffe037c3ad43ad81d200f43ff8385853e220a19ac44d0eb5080625682008633212c3178f4085871e0445a427f8ec61de41dd87708407134426488ca83c709fc44941ad879220120d2c3c50ff905a61e48892829b200c18f87fa82331fa434f899e81c34224226403d903a03a401e82e70e96053422690890fde03844188269031a080c0f1848481c326a440f403d81d22084070882107e613a401e811902d21e6208cc3190fdd00f61f984e90232208401e84af2016096c16181a50eca1e4c1e28d870c060c3c3c841a5895e402c4038829047a069208cc3f3023216a427488210e9606b418cc3e304b21a7c41841ad914e07fc676867d0d3e095410288a0823306b408c80e1889a1e543b2878f01c2096418bc3c702d506b61f984e9035a011c25b8ec8835b0fcc0ba81ac85cf20bc18f8826835b208416182e7035a0f8c1d686510b6e201c383882e85cf229418f88a280230f2400842c38716) (q (ReplayFast.packedGroup 6 0x2022068c74907de099c40a8091070635ec345868f0c7a172c31b80d1061a20420b5c25902d64172101c40b1ff10806787820083d3203c24e887e83cf206435b887c83af024404a88b283a713d427784f71cf5004602384b30605002e008800a800f004400341cb802235ba0e4c011111d071e0088800835b00443ae41a7802223c20d2c011102d066e008886e8327004443d418f8022222a0c5c011132d061e0088884830b2e7477641698bea116469b4165862a221a0afc323063a21d20abc86301ba200a0a6c86501ba20120a3c5c90c7a18da09bc56f0ae2039a089c01110a10406008889681f7004444a40e9802220b2071c011105a214444b815f107d0386297814102862d2a06fc01110c1036e56181e7000903061278ca6814f004441f405b834e184202bc18511350146028865b14e6385c2ad8e8080a3144c3198a731ce6158470c403d82f6051a012cff1002300f400880e300b500460128213002204dc0c9401180a2015c02e8169014e004406982ac814f0174135857307e6168453b8ba3043e10ca02bc03d00b608541da4051807a014406f805701d2036a02bc051042a20ac75a85630ced01463a581cb0315010611781c8804b00940208011112501060128041211205a2020c0a7004900a61b9866b0cda3a742fd8e7d0b25009601e802502d21d840208137108600a40c7889280532224449803d02260102012c685049600a409b80510896022c012883d035a36ac427402580a201740c3824b1ea605541f980e100ae152429e839517aa394c6ef80250256047c7398da508b60304339405780a2015c0b44051826e00f41258f5303d605946d583b501f61d3c5ac8746805314cc0288029112214cc028802909be03a441586dd0d121324080884f0a9241a440a8b210d69040613681d702d100a607480290c3e044c42540518a6600f41da803d00a2059409880fb807a037c286403d826e00f407d8011107903ee0e3803d951200f2070c37d005100f601e80bf820203ec427403d817e03841f08169007a053402b819b100905360ab841b0ec102fe0b4803d017e422407080570299038607080bf817e074c44140e19de600f202dc0290eb500f601e81e900b60694074819b106100f601e81e901c2016c17341e980b61d2a01ec05b0079072649284c71241016e02d80110392074e18d886c8393069407481c900b6074c07081e883a7016c0e483e1034a03a4053823b03f2144426881d283d3066c44441d38022220a053c01110bd026e0fe861280b7029c04d81c9034a03a430f837d00b614041e48113111214cc42540a783920694074820f0d2216dc05386848393069407481cb039206940f481d283970f24121851b039615da0f4d02b0ec1075e12584b70516049484b41c9834a03a43a883e104761d5c26881c8834b075c3f781d700a21fc40d2819b03d106960eb80510fe207a41f081d7034a1fd411d81f90a2213443fd41a583ae06940a641e98e8e075e0eb882b00220b9a0ebc38508461a6a0d2c80501c21d1a0cdc3c907c210620b5c5cb0d1e34ca0b2c74d01be1fc209ac53d20d10106020876082631d1c3a782630e95044e18f805a81f312dc196405b802200a40748887042a00a4074801100b62264431861f049603e202dc3dd03f208ec07184ab105d015e02e80d28053074c008c0110052015c089805b0bfa1fc2089c0df01b70fcc27481130fe1015e0b4802901d207a409b805d02aa00441be84e507ba1cfc22580d3034a20ec1d383b3011620cc34588cf0a86180431e85b3004207b41b881f70bee3c8421c82c10c5a416a014c011042a00a2020c0df100900a60148011008205a406d80e10bfa13b402b880481b7010405fc6b3042500a6008804106fa0f740b480bf01c220c40fe853d1f1e09941fe801720f21a2c346851d073618f42f6833f06da2224128830d06160af440d8f7302620e5c0b280290cb102fe02080bf0d66219205fc011017e17f435987f4817f0664008816909da00f405f813501b61acc42240bf84ca05ac1ce826500220df40fe86131f1e1a243458f850b8a066c05f41358d66202a01ec03d1041036e13883d9095e011c2488d57060a08b409a83b90446036c2098088831f187c02bc05d01a62152020c16900824224444831b10e5010600880e30425004602080110e9a0104210818f02d2015c844815700820dec0b590851e82099c32482030ef23a7480f81d6831f0104210816900ae42240ab8041031e1e6202bc04100221d3402b8041042e0dec3b4853d04ce2a6c4f48389061a1eea10bc0410d65080e21087b483d3017413981330b9e05d608d816c80af01040b4805700ba034c02740578082015c10b817504521dfa02bc04102d2011c25980631aae0be414c80d7013a013a020c04100ad062e028874c80af04dc3a6404182d2010484481570406097c13f826b07ba0dec75a818b00ae14f432286770ece07ac74e8f5303d2163a13fc16900ba034c0c5874e84bf080c75a86771d3a3e3c3a54251808e12cc1528776840701040b490890ec1010602089d3033205a41f985a5049e1d240ba874b00ba034c101424f8966153c2e74041833205a425783d913a601043a4824f0e96017439f83b301a6233c2a4853d05fe082c01080ab028236ea127c1690332274c020874902eb05d43a84041895e) (ReplayFast.packedGroup 6 0x2dfc0538b7f001604045bf805d025a034c003844b011603dc0e4412d96fe112c04580a701be044c0dc81c882232dfc00584b5007a0b1c088906b02560e540128549025d04462d281cb004a3892086c371073e0dba085c3e70a7a0e0c3c6410381d2061c08680d0819b0e3401e40bf8686193a056c261015900a60fe83830a7a0f9c0144095812a309c1658c1a812b0b4c16c8c18807b00f405f87f6807b0254439819b007a076c4384095812a215c06687f704da040c74d883682071d4c04a8857033603343fb8e3b011603dc43640cd819202fe1e5886d0bfa1d4a04ac19b012a211c05f83cb07e209c47d380d700b2088a05fc86d0ea615cc76180bd87ce14f40ff81f2812b1d4c0cd80bf07962dfc41183f1037a042c2b98ec3033614fc5ba886b151a0dd443683fd149a187c0a880950742144c344868b106e0e6c0bb8ea70b8a20342bc80ff092e2f6c03b80bc817f066c2b98ec30ba61fdc5bf88230ea63ce43088e9d186a21a2058c2a3108102061f6818680f7037c0898187047e1602037c23f048a069a028c00b020100de01b804f9fd204cc1248da3024a132a01bc28f0b3e09ac7468b7f03c200dc09d80a500a20f2c0278329188601bc27a84f7189a06c4625406f8796257c4d488c280a30b1c147859f04d600dc10f828b00a204ac1fc81e10a9204e411a823300de018c357811f02e23b9c1528f471f5101be095822d16fe1afc05285491a760d44152405183c22dfc052854904d600dc10f828b027208b40aa8275023e04ac00982c71a76014454a8135050e03341aa833900da02c400382b3054211f40b389850e8d01b673982d31ca5014605285490796013c00283291882310c6258c4708ca00ac27b8672806f00dc02883cf051e167c1358e8d16fe0784052806d06960cdc69d821d032e0a2c08f816f1dce14c433d406d83c200dc1358e8d051e167c13a84bf00da2dfc05280070a921afc0b68173024611ec77382b7025a0a1c12582290646075c2ca406d8d7e05d201bc0e500da00dc009406d83c22dfc052828f0a92014419d859f04d63a340aa80c500ca34ec19b821d0462065c1458433035e01b403783cb01020fe405f86d705ea3dc4095813501560334081807b01520abc5998201187501ee088807b055e2ccc100c4f5158d044674082d31cd1040e6b882d31af9033664d82d3191902fe1558061019902067e483590a6101be0368549000a0204030846a80db26d47e486d707f20742028c3cf051e167c1358e8d16fe078403680370a92004c062807f00de040c10189b500a20d5c1fc800305920d1c16f81b1017d01464da82030a920d447b282b302de122c08f8050820700dc135801300fe07841478549079e167c746800309c60a24081806102da05cc08881231dce3ba4100853106a20142081c30306a212a2040c53d0afd01b6040826b03c2018c35f806d01ca2dfc7868007010e3a34147859f097e09d400181af04721524144810302de048c08d829106a20852148c549054a04b61e5832905223132081c6251dce22dc081812c8103012400480e501010ac623a80d0852331146218c3f09e6312a147c26b05260a4410f81e108660a3c10e8b7f0d7e0ac40528d3a85630e4c20042af981a0b4c608424b84960b641698c7e855b024404a88ae845308a429a8960851f1004135828f01120a4410f81af03c215241498b7f06a204d400283cb02560a1a05fc0bf07960a9609a82868537103c85341e1852e07841358207051619d414d42a38a36147c4ce429b843e17447444297a04a081c087800b03c21e04135828b1fd2087c7448471052e04b47db8102852f13f42d042959bc6139c6f2428d87a6002a0f0c20703c109be0708b5483c309bc7a9821d021e0782143c28705a60b2c72142879c620b6472e42818fbe13243c8427f9a2a3c2c682422f845e1fe2132c7fb01ba216a059cc4f1a1a02cc67440b984ca02e40578c9284cb38440588c7a84c71a04254425f8b460c2212ccd991b4a0da46324257852a382a128cf7d1d99093e1af83611935092e64482cb190108ee1e5832302ad08be06e8858845314d404788c4842f0a64796421586aa0142109c3ab1e8507b643181ed112108464468519113107b63af816b83da05ac4014079908201e444641ed81f607b413885150422022c12d83831a66190431b41ed90a6096c04a853d1a661a2c438863d03da221a108c887057a21c20f9c25b0ccd03de0fe80f6835705040684195807a0c740c3412f9cd639e416a8e82807b066c0ca812f034a00f4423412f832a21a4001819b04e23e9c02581a502f6403c1f5869103563f742db812f042219e40688753051a07e441b4195833601c442b410b83e6211a01ec257007901c65bf84e509be0854241821304da3a6c53c80590096118c71d81a507e2030c0308f13059e065414c833b079e01c4001810b196e04f41248a0f05160b8c092814f05e613dc33087cf1b89065626184df059e0fd40ca8c38842b2dfc27284df034a13241098549042a04d46f7817901a108562a48b7f09be09b4124828b025604d473f410b821621a2109ca7900b20ae2107c53d0aa5042e61a868d0bda042c06841a596fe209c18e882281ef0f9c29e838301ed034640881a501a21fb41f88b7f100e30d4345863d0e92203440a853d03da022c04a80d704e2)))) (q (q (ReplayFast.packedGroup 6 0x3ec36b806b1e5a055c52381fd133e234c1338016816303ec02a82e10606193c05886d70ebe3c2c095812300c2004c0358f2d01c6055c7da8185029202aa071cd03110e04ec44840b18ae602c41088d1e816303ec02a82e102561d7c058800d81f606dc0209071001a055a005c025091210f4220800b02be038c32a857304bd038e01e800b087a11040af8443212e195421f847f1af20dd409580410eae03442ba883a819f13d427380de808341c474d400b808200f421f800b148e2222020c03d0082002e005818a808300f40b68441087a10fc02085bd019d010602084890b46110421e843f0912102c07c82ef0436087c77382c9007a038c09580e502fa05ec46b40e5807a037c14084e703fe36da071c12302dd010601e816d088210f421f8489081621944b780f905de0c0c477821b043e3b9c164804100c205ca020c03d124201040bc80df9b8a09446e840cf9322195418440b1811201e40588c328193334c1308cd081831e341cc8114815b07ec56d85590c220e6406740a790be03743ff4097812e264424f8908813700f41324097893a126c47e408190fa2664250890680f70fc46bc827101ae0e4c04e81f080df079c068849f03d1016e11e80d080a308148014043845e0a5c1324029805233cc1288d0080530a541398cee804b0094021805b031a00a40e3818709d2014414f81eb14ae03a202dc0a7005201ea028c0430052071c0c3800b02020144068802501be0a7c1d7805b01d1010e01280df0016040411f8113030e00a40e383ed0a0e06b2014c18700ba03a461a86910b6e009406f800b0202010c053903f005206b2021c18700ba03a461a86891d4e002c080802501be08fc5d7818f00860144068824d043203fc0dc4043830e01740748c350d123a9c0ca80fb004a037c0058101047e01440688baf031e01bc07f85cf194e15dc2bc8513092e3b24568804300fe004a037c025045a01740058101032a03ec02880d10182038a028c025001604040288113027a037c03784e900ba061c08180e9009630d4069868920c2064a037c02501be01bc02e80e9050a061a037c02500de029c028811301be071c0408177094a03a2040c02500163ab2037c06f00f701ec0e3406f804a002c08080df04b60144089813d00ba03a4081818702ee06b40258c3503f2034c037819280f7009406f81c9071e06b2028c051004a037c11e807b038e06b4040850680f7009406f81f5004a037c02e80e902ee09540de807a804b026c089802503ee06b2012c025038e09b404d8051035a3a6c05640258136044c1f780c90312029c5c4868f0b96009407280e90392152404b811920b205641048dba81930fbc064809b02260394074825d004a2e243458601039a04e40d640e581ca01740e340e5835a0324072809b045103de17080388053146c12181c901ee02a401441e18a36184a04dc00b03c204043c080e90392029c28d809b035904e6089808f038d04c614381cb1bb100ee160875706560abc0d6875b000e04e484481310f320edc01d87b4826314f42cf840106ea19d40f5813904ce001c260878d0a361d3433181308583001c15781ad09821d1a157c2af0ead0af681280a4855f00f43af42a986160c345de42a5888611045a640ad804a061c08980a70a360fac12180ac85470a8c127826117990a8e5e5827317a109f61288b8e84af09046a2825704c2350a12bc2c90482351423684771a8e155c6a7424184ae351c14a82731a82350c7be8f050482353212bcf0b1a8609446a08fc51efa2fdc6a68ca9025634fc0db80b503421d3211bcd0b058e09cc67f416199fa0a5412882a31a35051e187830b028e18620aec161046e05740ac8c68846f2e040ad8b8682c3318c63981611705069e11b81a71c060da470a41a786c2095a037c06f0d121a4475385b71d0a09f40d342a39e163422131c2631edd0a862008d7907620f447b784a90afa0d6c34041f387ce14f40f9403d863a00f214bc31500790a5616c803c85230aa401e4289870200f2143c37f007909ce169803c84c30b4401e4251859600f2127c2db00790876240803c83c708740f1424b89fa17a20b4c47f02d1091e7bb800a80e301c40ca41a5834a06520edc1db00150916146907683330f3412340fd833203f211cc17902fa248a11ac2d7007908ce420858311e508c66d984ef1c1107be09e81ef04dd08b600585a48453044c0e380a7004a0cf2111c4bd06c20d7c63a421d849e32441b48e7281b7036c6244215828210d40ac81810be217bc32f8eb7080d080663784bd06c637520f1cc891c9a0d8c72e41d383a60a5427584f11bd1077605a80af17c9028e0518fad0141074635f817082cb24dc0b5892481f303e40b2815f82be00f20e5c483007906e60bf81dc82cb059407cc00b154e094407c41b1806a018a0b2c00b18b2059443e40959efa0d4c01e82c7012905960058c5902ca00f20d7c4f509de386a0cdc1e3012210420bac00900bd05b6191803c82cf13d4174887c82a30cdc1ae413b857a00f209cc59f051d04be26b84871ef504b60688111891a04445a7814116dd044609f81431ad5021613780d080db0744659405d810a2dfc02e82970a92009401e82c7072a04ac036408596fe017414b819501f61524012827305160a4c10f80851fc213f401e839500db15ec036405d8222) (q (ReplayFast.packedGroup 6 0xa5c12d853d1c3e375c08387f9021639ac344868b0a2615247d981d503b23a9c31e80ef064a0cfc290814c836b1254002416b82d607fc0e5825b002d03f60d5818f031a071c1c9402f805e0b22070c007001e074c1028f11056e0ad41a7840f081601bc11281570a8a02ac0a481b5040e210429180fd016a038406842259a2609cc6814205801e01bc07441b1819e057e64582511905028e19b839280e70f0c03980a0801f125c183800f051e07240c58003014201cc0af83c28143028c14c80a081b33dac789809d84e2027406c400f801e001a0ccc199052a094472d41999c5e09cc720404f9b8209cc6de400f858e000c14781c9092e003c1838393032a13fc0d684fb196606c4102804f01ae01640af8225068e34ec009404f80c208bc053814d0332013c11d80a916620944597404f853e02a4175804e83330c1c001834705ba00d4009834b04ae066414fc2eb050b31fc1398c80833302bc04880930d4a0bac131827306ce0d9456a819884c737d47148e2d1b7a049408f8d5d1b1e04fc5734257879a08ec04886a50af219fc30682f104a20a545b6423b966e094459c420581aa010a0c0c5e10bc617542f986470302333a0d8c2c70051013e60d82731831003e147815f092e0c1c0e48003001e013a0afc2cd03623c92027c26304ae0a3c65980290316013c25f81930afa057c0bfc23b000d057e0f4805907260544009404f81f2013c10285a2809f03e42d1826304ae0a3c0e4818b0006092402782a101f210740bc85451e1e013c1248cb30052001c1c9817f00c605d40dc812509720a140af829f04e605240eb8c8c854305e47878411196600a424b8307000e0e4c0bf8063007205d401a81b9068a04941428dfd1c7e157c725417f892e0c1c1668fb102fd0576048815d104e00f4417429f89d613dc6e2428f99660a3c27f8291858e04b2147ccb302f2098c164812c847708ec117428584a20a540ee8e0484d72dac1398b7084c713fc0bc80fa84bf0a24029412d84d604b2126c25f049905f60be826285030a0471484371cb50a06217842d1c5d06fe6c681bf038232520a7c4f709ea39b2071c14f01c509ae1278261046a38a2133c14f056109560c480c71da1061e12a8261030d098e678825119fd097e13082351b79097612e824f04e6394212ece6f04c2396212bc1790591095670182511bed09366e582511b7d04b60968e2704e638d2096c251052a393203dc14f0259009603d8024849716f4012407980f20092051c0a30049090e150802480ab0154012423d84c6009201bc037004908ce1478024842f085c012422d9ede0092109c213004908a6212802484470d3401240318062009210fc2b90049086e1778024843335e4012421189520092106c309004908265468024840b38ec0124201948e00920fece8d004907ee3e3802483f3316401241f59f4e00920f8cf75004907a6796802483cf19d401241cf9eb600920e6cefd004907261fc8024838f0f3c01241ad8b3200920d5c3f1004906562cf802483271674012418f880200920c6c3ff0049062e1fd802483130f440124187846a37d20c2c26f022505f6130823519dd05ee11b8261049e34020bcc4a301f217720bbccd709e2335200ec01d0d0105ce3ad813b0ead05be01e875682db0834281415f9902390c1b48e2882730c2c06f40cb84ce0fa42cb868b0d1a18f42da836b021a0e8c06541199c1e09cc701411580023bb2089c14f01a1041e13d8e0c817336d40958dd8816702e4059410384460802080c0610606124a07fc0ff046a098471540ff9c6e094472740fb8002122a074c0e9052a094472b40e99c7a09cc71540e59dee3e42071c1cf01a102c62d7860a80fb007c08340798cd2168c177821b1d9d0036135828b0cd23b3a005c5d90b8201f2000c443087a10fc244840b0016003443e800105d2094417582910592373c6b58e6316de04ac09180611a06381c6ce8bcf04f6182c0ac8fdf0bad000600584890ebe04ac091800b0912003443e8443087e10f4220807901620a5c21480e500c2038c00082931c92372467e8d6503fa09ec0a0823281cb110421e80e51b860bb45ab40e58cae110c220843d01ca0bb41528141120d03966b18b67027e241a000c06101c600047158bc519ea370c6ca8467005618aa071cce11bea36c46c58bb908ce00ac020c15912da03743394001800233046c28d3504f605040cf823300822102000c06101c6333c6778cad171e119c0ac81a900020afa071c06101f602d405780e318da3ee460540e384f6038c0c185f10bde175475b88e721323572071c15502b2092c22f40b19c8a371c71782ed0256048c5b48cf91bfe365c030827b08ce00ac6a88bc880f3102c164400d8882122400580fb087a0154170830305ca110c21f840b212e01e416480b101c6094409580610ebe003442080210356374c0cf8db281c71224220844300160b9421e830301f6425c03c840b087e0b24058805505c204ac030875f001a210407180e504ae36c40cf8dc681cb050401040e3920e07f46fa830d177102c60588cad199e33bc0a08907061a01845c740b184a232bc668812300c2330c10a8b9080f310f422084890016110c21f840b016201e4164808999ea09446814079860603ec02a82e10c9e11fc095806100261d7c006884101c6022403c852281c7) (ReplayFast.packedGroup 6 0x26419d8f7d015202d41398e69191a382c09280a11ae2068c00d870f00ca002a04cc2731855015672e8b1316220334739805504a2390c6598681003a01a60e4802680ab39741288e43019a39cc02a8fd71861015602a8c9b0152001202ac0cd1ce6094472180ab1bce13d47cb8c31000a379c05580b51c32047c0928da91afa050400d82bf02b22f6403081128087009c01dc393001b0034163817b00aa00ec15a81c7039e001c021805500760ad40c78cb3056e0b1c0068195006e3b9c12e81d3175500ee01d80cd013100ee11482e5058e003402a803b00c23eac03480b31c9e33fc6e5814f0172046408f812501e102e605a80af017102ce034800d058e00ec03082a300aa3eac0c78229016603740ca82731bb2053c186888680d300ec02a8fab058e0034157850302e601a2059c2731a1501a6262822919fe1d5c3ad853d01961d1a01dc2c7001a084413582370166046c08f811900d20abc01d84b302e6372c6b3827b027e1dfa034c00d058e018c059811f023208f411b8229016a02bc05c80bb006e01a41398c9081770b1c114800d046e02cc08f8119016a02bc06e80b9984a3dac64340b380c608f40c78229058e003405980b90176065401b84df00d20974208819b03c609cc64340bb817202cc0068237058e08a406e80a70a7a394a05cc0b3001a08f411b82c704d608440c782af007605bc27d84b304ba11f40e181910506082c0de80b8816708440068237058e09ac0c784050a9209740de80b302de02e60b980b8816708a411e80630a9202cc01b820700d23ed2059c549037a0b1c006818f0422101412e823704d608a405984e501ba02e6163800d1b32372c726815b08b604241a085e31ace17cc092818304f60462059c00d046e08a40ab80a709de04c2029d0291ea2014a03bc1ff03ee2542029d02914420792006c00d020e19a2006c0770eb60a1c03b80550246019c00680fd02e23c2c5d980530f2101de02a812300ce003407e817101d602e403b82291e1602cc144825f1766228c05d8920816701540918067001a03f40b880cd176620aa006c05500ce08a405c8f6b024641b4157811502560794059800d082200dc0e880a700fe033430e400d80aa048c08a8067045202e47b5812b03ca0abc78582890206096406484ef02b606fc006891a8193048c0f282af1e16036c14481a70206096413d84ef037e255a05cc105017203ac02a806701fa03240858f0b01de1d2a07ec061031e13fc10840eb832a063a064c05502462ecc033822909c2032404c40b9820a0154836806701fe0ec47e483b30452062409182af0256051c182806102523aec20b80eb017213845d980c98512029a05cc05520da019c07f83b11f9204ac0a383b303120c1402381291d76105c0758061055e04140858f0b019a032405c40eb83f63f3c1458e1320290326157816501d603f205cc2af1e1611fc05c80c9016a303a0a3c05520da019c07f83b11f9204ac17e8147031d03ae0758238828f3aec2be820306f20aaa085c05500ce048c836803702e201840c78211048613fc0f84105820a041e27e818e820b11a402a906d00ce03fc1d88ebb1f9103fe02a821900cd03f607588d881e703e48058f7081e32f2c6e58d67042a366203ac197014a152403a8eb9067103be41580eb84be209a071c0c5066e3ea204cc2870eb501560c7809900aa038c030822d001e0c8443e80eb049a13d407f40eb9e160a42071c099052203ac78580e281d70a4402a80fb013203ac082804b00aa11b4234824d02e22ecc029893109de39441288e388133015404c40eb81d603bc11a824f04c2364c7858d8e81df048c23d812c81d703ac077829501e211ec6d040f19e1603aa077c0eb08f63642075c055025a03bc0758d9081df04b402a825101d63662071cbc104a22f2a02ac2910426063c27f8055000e03341098055031e065427e8f0b02fa03bc09480e281df01841268123025605c45d9818704f6247c14b892081d711bc07d4099819a0aba048ccf719de0c445c740278132009c04881fd04d2152409a80ea8133063c013809103fa09a42a48201069e0d4c01d82c7026a00140548c2b04a23082048c091110603f4013803b01221ffc1498233105630d434785cb01e6023c103884e8123009c14981eb007608cc07e80990122233445181e10d7622a2048c0270076024404c8293040e03ba075c0fd004e0af416380ea81df03f401382bd058e152410780eb991a09cc07e8027057a0a4c0958c9a8133063c09d80fd004e0af401d8293058e026464780a9185a0d4471982950256397a013c0ef01fa009c07580a7013103ae01380fd0132099406e80ea804f009c3a840ef804e03f43fa40eb831e0dd4048853d028e032a06ec0a70276099204cc027058e071c0c6818f02c234241a782731a5a346c0918ccd0056119c04c8115025606d204cc123199a019c2728cdf08c219cc694815909f2058c5cc402781fa0b1c0138d0904e6346c04c81ff025633b204cc75702760c341858c530ee5009e0e3818d07b6063c07e82c706ea037412d81730eae1d6c6eb8af7020e14f4732827b04f239ac344868b0a923ecc0ec80eb0c7a16cc0de8c8f1b3e0dac2b480271ef20ccc198821d0bc2179407881bb0196026206ec275038e06341ed818f01fa0b1c1ba80dd03fe029c132816b0276))) (q (ReplayFast.packedGroup 6 0x366a026c94d118e38a2020c011055e032408280b6802b071c11582f71f6100460088019001e03a409680070016139401483930676013c06280150192034c08f8125004210d40188e2905d20392018c2951b1e116c0118215052e010200cc12d004e0e4a008c00b0022034c04382e5025a0e4c034804f038e0cec27280270006018c0ca822b066e0f0c16f82cd01d2140c00c835300fe036414080ad00a6047c0928021042a03946c74019825a0e4c013801100c6071c0438069000608ac19b83c3059a140c0ca8029009e002c0a884d3021600c413d812d0726071c00880630456054428980ab004e021c0348003066e0f0c1668503018603a4027837509ca0324092802100360ff415f4011802204b41c98069009e071c1ba800b00c2009c0148247039a065400a82e1002600640a8851301a21d44026876104f609dc060401980c207341708013004e0654181805f00220b94027812d09ca0d4c03f8199015a40b405e80a902aa043c56380191ab9005609683930006002c083809700c207341708013060613ec00882e500be013c0ca802909ca0314064811f024a0054055809500fe054c0cc80ad020602f405480cd02aa024c5638263003335a40b480190a6d0056272801501a204fc6ae8d6902d214da04bc9c7025a07240e38007001e140c080834700e6025a069cbcd052a2efa056c2ff0416032202fcb6d052a2d8201ac85f0bb61ffc44980ad1079002e01d800d00d2017c1a1834f06a2077c0058001090e019c0958129026e0bd40f381b70b9e01b400b813b01a603440f780d705fe008405e803481af06dc0f7819d033e051429140d383ce24fc47085df03dd014602880d28017035c02f82bb006a02f400b8549027604d4005875a81af09cc01d800d00be077c1a181c700d2005c185830d13e62f5c1e180d397fa018a02fc05f002d031605780b781ae040a02fc2bb0086039c03080c501a6017c128830b04e638fa02fc0e700c200ec02f80bd016e034c021819509fe04ac0948303000e061405a82ff00fe09441858c1e81cf034c048405f8086065409d8035019a017a069c13b0576010c061c03b001a071c034819509fa13ec001804f005203a406680c3016e002419b8f630786040417181e90022036405580d10282008409280c9016a09ec3df409184a20c2c1868bc680bf0aec01484fd002e0944048403580760aec0308027006a017c062c02909fe04a4133405f8076009c0ca80cd0276005a01ac03b004e065400b813b019a00ec00681c700d2271c00183430786009c0288017027609cc01a4051801e019c2498502806b00ec00681c700d2271c0018343078600d40098351069e009c03082bb0566023416f801700be01d4185805080eb152403a812f01cd01460628155037a043c06984fd00a204a45f78ed708ea238409581a119d1034e15d84e5044a33545a18cc502863f1c7cd40c59a4a13f468b40bd8356027205bc0a1042d02a607b81cc814f04e40534097815200a2043c0c50456021a040c0970101016e15685cc802f034c44080b700b602f41ba801710b622240f382330a3207ac41383fd110502de02d80ed111202dc44140ed81a6220202dc28d002e06341ed80bd06ea016c0f389f1040207ac12982690a26083c3c6405b8eae034c0fc81db04ca03b40ff805b03e6220a076c8b912e60e944ba40d3802e009a05ec18f002f04740ca8883002e02dc42d40179102065405e88830eae099429e805d058e034c007885b04b607fc00b847f0a06046402a40d3832a02f408e88830eae099442d805d035608241c1853d07ce096c0ff80d3104e1e3406881e10a260044023883b06a203b205ec1ad021202f43f0811b132902f6084823f110602f43ab411d835a222208dc0bd047e222208cceab1fb5045e1878bba821738c414a8e5c81a704f4441810b022e034c02c821e822f399434885b700ba045c2228826821706ac43a80d100ba091c4138889062607fc3ab4109832a216a083ce5f052a38ca054c103015202aa06bc0d700d60282082c2c7019202bc014408f83ae25ac04788d08207040c14240b3800e02d405940d7815602d4014409d84e2027406b4103852a094464440ff849204a40958403001e0a4a07ec061049203f477a81330242052c08e8d5f0b6103f61248175025206e2053c0a7176903c666082511985037e6688251199d029e18780de8063089c01880a70a7a1efa077c40d081600dc26d40a78a7a029a075cd6304a235aa027c04f04a20a546e640c98192094414a8e0481b733841288ce2819b029c3ad40cb96ca09cc5b040c99bf209cc6fa40bf8b7600fa05dc06720da02fc7d440b981720d4405d82c701d102ee05c83510176032464180af025637ea064cf0b0176094464580af0256381a05cc0b9019230bc78580671852094460e40c9852a09cc60e802f185102e605c80bb1a26089414a802f19e902ee7858067011102e605480b919323c2c033815e81730a541398c83005e322a059c007015e02cc05d8be28167001c01780b9052a3c2c05940bb84e60944059806717c102e65f080af17d502ce0ee8bec815702ac1398295183102ae61382511835026660582511819019602a80cd1ca638c40028fc5185602d40958e0a80ab0154005829504e638c2005c055019a002c1398e5280170e4c002805506a2) (q (ReplayFast.packedGroup 6 0x1404e80f9051a15b40308049001207a2002c00f0252002c07d800102f2000c07c846f08a6001c00282670022037c07880610092006401681a8800b003c005800301f600040bc81fb02fd000e007812b0016003c0008003000a010c008808101fe168a008c0050016000400380df09ea0a5c43e40058016003c07d800102f2001c0444003801a002c00780fb000205e420a82af000e00a4001800505262a4c0c580ff0026018c30d83c300e6028c03780110172020c05940138002003c00280ff001a0a4c0c58a930006002c07d817908de19a415780070052018403786af002200b401980af00e62e1463389bb193900466fd82511c0d0016005802a800300a4005800f000203ec20a8669000e00441818063000a04ac0098015055e00f400b823104a236c42778dfc8027088c00984ba802f00a4132809d00ed0056007800b002204ac014820d00c6001c18180fb002a080c0c981ec802b03e42d180139dba09b407e40058022003c00580fb08de19a408a800701be03c4002812b0252036c0e0801504a23e6c6568b3f19ee04fc2778012802b001c007800b002204ac06d8129022a001407d846f01e2037c334847f195e09fc5a0813f09de0c04009c15b03010046006800b001e03ec003801b1f5e000c0148189008a004c05183c305ee11bc07880610032008c33484e10256037c00a801105ca114c08a82af01b6009400b806b0362069401e81e500b5006e00a800d0022000c022800b001e062417280fb08de001c014801b003a01840098faf01460f0c17b80250076008419d8353004e094421d801f00fa039473186210162381a013c00d0022003c00580fb08de007403081150052011400980a3000e0b9400a801b1f5e000c0c483c305ee0094035802103ca011c0138e2b1b1e017c5df402780520354007800b01f611bc3348171022a0abc003809101ba016c4418223190632142a0815d00ad0096012825117f2301c60e805f16f500966048c2917f6017c5be401d8256003a00dc00f001603ec2378669022a0abc0038029025601840098171014e026403581e501aa06cc441815d115d0056007800b055e001c00a80df016a04ac6d982511b6100560068003008a0624007800b01f611bc2298669055e001c014812b00c2004c7d780a307860bdc00a801901e2138406d8023002e033c2778d1c802f07fc3394015816a006c0d78886802304a4007c007001d00260148009018e027c03980590066018a005c007001e010c27f800b002204a403d401180760cec005804309fe13f427280070022048c0308017052e029c00a843501ca2efc10a8d8e802b2f3c1878e60802304a402184ff000e0034120801100c2044c0758143022209445a6401189fa0bec00b4007803a00540088007004e0adc14d802f00a9007600e8011004e32cc15b8ee703a5005600e800d002222fc013802900860ad4017818b056e05241a181df000602f41e1801501de088c25c80e10066012200ec011001a009c0148043056a32cc0c583430a06000c0ef80510785004600680110052000c1de801d024e028c1154011801a0e4c0148003011a095416380270026038c03180110a06074c1578031006e00940ba4031855e003400a8025804a15240a48054802300a40018255001a004c07180630096062404383c305be0b741a882b3011a3df4163802706ea1314008805d006e0054123800b002e05b403a83391fda14e47e8808b006203346688d03168200d40a1864d01a10046031804b005208340ba8025098a137c2a481950016005c30b8011038a0cac14e859280530034034803a804f00a4836803909fe009a01cc0290072019c09485ce80731104014800d20da121c09b834300d2019c12a80391e1600a4068800b025201840884039807e018a018c3e508620432014d06d001a03ec7e18fc5054e01a41a1834f006200dc001802900ce095401c803f81c6004a01cc115055e00e4095812900e2009474c8777108205240328005007e09bc05a80d7180500fe483813b121900c6033800d01f601a41a1800300520d3c2378255005603e4125821b048a03cc03c8221017600e4095802505fe0212015c5a3008500a6046817880370aa408b8e08803309f45c84015802a0abc04d8156802b003c1c9806900060d0c00a806d044a07b427a8176802b28dc1398a3a802304d402a400f803200c40508009003603240928015001e03a400882af009e00a427a816710fa0bb406580610092282c0fa802b014900c600d80c90032005400780e90022013c014810309ea059c43e82ed006201840654031855e07a4047802b840e055a00dc011055e03140144015806209440188273025a01040928031009a047c008804f0032000c0e483931b2600ac029801b002a1784473868702aa137c71f4015810e0b9402785b90baa2afc074801516ca04fc01f4053825a010408f8d93024a00c4026808705ca013c00c800303920e4c055809501b20d1c0cc81030872014c2f085d50ed62d9403082f7178603a402fc4f50429014e0188041023e364c00882af1f3603d40de854900a9013612882731ac100c602081250062357414a8d68806304b41c980190392000c0438031002a017c172804f027e013405f85d680630104092811f05ca0044157804f005203a4181806109ea034c01082150062) (ReplayFast.packedGroup 1 0x1638003051a15b4006800b001e03ec000841500523ebc002800700c6186c14c80a30785001e01480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24035 : (runProg 6 (evenMask 217) (s24035,get4 s24035 0) p24035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h68 h72 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24035 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5068 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1434 u20 20),Z6184,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7210,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3575,(R Z7696 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R Z1630 u64 64),Z6426,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u60 Z2642 60),Z7356,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3878,Z7840,Z3878,Z3878⟩⟩,⟨⟨(R u84 Z922 84),Z5477,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1972 u104 104),Z6640,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2888 u88 88),(R Z7455 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4346 u107 107)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5743,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2251,Z7055,Z2251,Z2251⟩,⟨Z3199,Z7559,Z3199,Z3199⟩,(R (R Z4956 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5104 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1487 93),Z6260,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z7255,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,Z7730,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u107 107),Z5223,(R (R (R Z560 u67 67) u76 76) u107 107),(R (R (R Z560 u67 67) u76 76) u107 107)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6468 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2754,(R Z7391 u64 64),Z2754,Z2754⟩,(R (R Z4090 u76 76) u103 103)⟩,⟨⟨(R u84 Z1024 84),(R Z5534 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z2041 40),Z6693,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2965,(R Z7481 u80 80),Z2965,Z2965⟩,(R Z4438 u103 103)⟩,⟨⟨Z1323,Z6030,Z1323,Z1323⟩,⟨(R u45 Z2305 45),Z7085,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7612,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩,(R (R Z4983 u76 76) u103 103)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5123 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1505 29),(R Z6332 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R Z7294 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3722,Z7756,Z3722,Z3722⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5271 u100 100) u107 107),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1783,Z6500,Z1783,Z1783⟩,⟨Z2785,(R Z7413 u80 80),Z2785,Z2785⟩,(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z1108,Z5603,Z1108,Z1108⟩,⟨Z2159,(R Z6937 u80 80),Z2159,Z2159⟩,⟨(R u60 Z3009 60),(R Z7502 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4636 u103 103)⟩,⟨⟨Z1369,Z6068,Z1369,Z1369⟩,⟨(R u109 Z2326 109),Z7130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7646 u88 88),Z3417,Z3417⟩,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z5143 u14 14) u78 78),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6378,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2588 49),Z7315,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3821,Z7787,Z3821,Z3821⟩⟩,⟨⟨Z787,(R Z5437 u107 107),Z787,Z787⟩,⟨(R u109 Z1906 109),Z6560,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7434 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z1167,(R Z5674 u107 107),Z1167,Z1167⟩,⟨Z2198,Z6992,Z2198,Z2198⟩,⟨(R u60 Z3068 60),Z7525,(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R (R (R Z4919 u14 14) u76 76) u78 78)⟩,⟨⟨Z1408,Z6116,Z1408,Z1408⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7178,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,(R (R Z7672 u64 64) u88 88),Z3500,Z3500⟩,(R (R Z5034 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5090 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1450 84),Z6200,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2505 49),Z7218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1645,Z6434,Z1645,Z1645⟩,⟨(R u84 Z2667 84),Z7364,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3882,Z7846,Z3882,Z3882⟩⟩,⟨⟨(R Z958 u20 20),(R Z5486 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1976 u104 104),Z6656,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7460 u64 64) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,Z4370⟩,⟨⟨(R u29 Z1255 29),(R (R Z5764 u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2259 60),(R Z7068 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,(R Z7576 u88 88),Z3207,Z3207⟩,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5108 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1491 93),(R Z6294 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,Z7260,Z2522,Z2522⟩,⟨Z3649,Z7735,Z3649,Z3649⟩⟩,⟨⟨Z566,(R Z5239 u103 103),Z566,Z566⟩,⟨Z1725,(R Z6476 u88 88),Z1725,Z1725⟩,⟨Z2768,(R (R Z7399 u80 80) u88 88),Z2768,Z2768⟩,(R Z4114 u76 76)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5547 u100 100),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z6706 u64 64),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2989,(R (R Z7485 u64 64) u80 80),Z2989,Z2989⟩,(R Z4490 u107 107)⟩,⟨⟨Z1337,(R Z6042 u80 80),Z1337,Z1337⟩,⟨(R u109 Z2314 109),Z7091,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3316 u124 124),Z7621,(R Z3316 u124 124),(R Z3316 u124 124)⟩,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z5129 u14 14) u78 78),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R Z7300 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,(R Z7762 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z724,(R Z5287 u103 103),Z724,Z724⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6524,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u63 Z2796 63),(R Z7419 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨Z1131,Z5620,Z1131,Z1131⟩,⟨Z2170,(R (R Z6945 u64 64) u80 80),Z2170,Z2170⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7507 u88 88),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,(R (R (R Z4906 u14 14) u76 76) u78 78)⟩,⟨⟨Z1380,Z6080,Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z7134,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R (R Z7651 u64 64) u88 88),Z3463,Z3463⟩,(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1580 93),Z6388,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z7328,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3854,Z7794,Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5448 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1936 40),Z6578,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2844,(R Z7440 u80 80),Z2844,Z2844⟩,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z1192,(R Z5693 u107 107),Z1192,Z1192⟩,⟨Z2209,Z6998,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),Z7533,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4926 u76 76)⟩,⟨⟨Z1412,Z6130,Z1412,Z1412⟩,⟨(R u45 Z2395 45),(R (R Z7190 u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,(R Z7678 u88 88),Z3506,Z3506⟩,(R (R Z5043 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1470 29),Z6224,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),(R Z7232 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,Z7714,Z3614,Z3614⟩⟩,⟨⟨Z519,(R (R (R Z5179 u14 14) u78 78) u107 107),Z519,Z519⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6448 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),Z7377,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3886,(R Z7851 u64 64),Z3886,Z3886⟩⟩,⟨⟨(R u84 Z969 84),Z5521,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1996,Z6666,Z1996,Z1996⟩,⟨Z2942,(R (R Z7473 u64 64) u80 80),Z2942,Z2942⟩,Z4388⟩,⟨⟨(R u93 Z1287 93),(R Z5794 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z7073 u80 80),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7590,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z4971 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5113 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),(R (R Z6304 u80 80) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2526 49),Z7281,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7739,Z3689,Z3689⟩⟩,⟨⟨Z572,Z5253,Z572,Z572⟩,⟨Z1737,(R Z6482 u88 88),Z1737,Z1737⟩,⟨Z2775,(R Z7404 u80 80),Z2775,Z2775⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z5562 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2095 45),Z6908,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2994 u124 124),(R Z7489 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4538⟩,⟨⟨Z1354,Z6050,Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z7097,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,(R Z7633 u88 88),Z3331,Z3331⟩,(R Z4995 u76 76)⟩⟩,⟨⟨⟨Z320,(R (R Z5133 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1535 93),(R Z6354 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2574,(R Z7305 u80 80),Z2574,Z2574⟩,⟨Z3764,Z7778,Z3764,Z3764⟩⟩,⟨⟨Z750,(R Z5299 u107 107),Z750,Z750⟩,⟨(R u40 Z1823 40),Z6534,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2807 63),(R (R Z7425 u80 80) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z1145 u88 88),(R Z5655 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2177,Z6952,Z2177,Z2177⟩,⟨(R u60 Z3054 60),(R (R Z7511 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R (R (R Z4910 u14 14) u76 76) u78 78)⟩,⟨⟨Z1385,Z6088,Z1385,Z1385⟩,⟨(R u109 Z2357 109),Z7152,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3472,(R Z7656 u88 88),Z3472,Z3472⟩,(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R (R Z5153 u14 14) u78 78) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1591 93),(R Z6400 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z7336 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3861,Z7820,Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,Z6588,Z1949,Z1949⟩,⟨(R u40 Z2852 40),(R Z7446 u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4202⟩,⟨⟨(R Z1197 u88 88),Z5720,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2214,Z7016,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7537,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4930 u76 76)⟩,⟨⟨(R u60 Z1417 60),Z6146,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2412 109),(R Z7200 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3546,(R (R Z7684 u64 64) u88 88),Z3546,Z3546⟩,(R (R Z5060 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5098 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6238,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2513 113),Z7248,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7721,Z3620,Z3620⟩⟩,⟨⟨Z533,(R (R Z5188 u14 14) u78 78),Z533,Z533⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6456 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2743,Z7383,Z2743,Z2743⟩,(R Z4070 u76 76)⟩,⟨⟨(R u84 Z1017 84),Z5527,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z2033 40),Z6678,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u60 Z2958 60),(R Z7477 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4426⟩,⟨⟨Z1307,(R Z5833 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2297 45),(R (R Z7081 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3304,Z7598,Z3304,Z3304⟩,(R Z4977 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5118 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1499 93),(R Z6316 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7287,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3716,Z7750,Z3716,Z3716⟩⟩,⟨⟨Z584,(R Z5260 u103 103),Z584,Z584⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z6490 u64 64) u88 88),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2781,(R Z7408 u80 80),Z2781,Z2781⟩,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z5587,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),Z6923,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z7494,Z2999,Z2999⟩,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z1358,Z6060,Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z7118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R Z7639 u88 88),Z3373,Z3373⟩,(R Z5003 u76 76)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R (R Z5139 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1556 29),Z6364,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z7310,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3793,Z7783,Z3793,Z3793⟩⟩,⟨⟨(R Z774 u80 80),(R Z5425 u107 107),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u40 Z1830 40),Z6548,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7430 u80 80) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R (R Z4166 u14 14) u78 78) u107 107)⟩,⟨⟨Z1154,(R (R Z5664 u100 100) u103 103),Z1154,Z1154⟩,⟨Z2184,(R Z6973 u88 88),Z2184,Z2184⟩,⟨(R u60 Z3061 60),Z7516,(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R (R (R Z4914 u14 14) u76 76) u78 78)⟩,⟨⟨Z1395,(R Z6100 u64 64),Z1395,Z1395⟩,⟨(R u109 Z2363 109),Z7161,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,(R Z7667 u88 88),Z3493,Z3493⟩,(R (R Z5029 u76 76) u103 103)⟩⟩,⟨⟨⟨Z475,(R (R (R Z5159 u14 14) u78 78) u107 107),Z475,Z475⟩,⟨Z1620,Z6410,Z1620,Z1620⟩,⟨(R u113 Z2616 113),Z7346,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3874,(R Z7832 u64 64),Z3874,Z3874⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5467 u100 100) u107 107),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1967,(R Z6600 u64 64),Z1967,Z1967⟩,⟨Z2867,(R Z7450 u80 80),Z2867,Z2867⟩,(R Z4330 u100 100)⟩,⟨⟨Z1205,(R Z5728 u103 103),Z1205,Z1205⟩,⟨Z2246,Z7039,Z2246,Z2246⟩,⟨(R (R Z3182 u61 61) u64 64),Z7552,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩,(R Z4935 u76 76)⟩,⟨⟨Z1425,Z6154,Z1425,Z1425⟩,⟨Z2467,Z7205,Z2467,Z2467⟩,⟨Z3563,Z7691,Z3563,Z3563⟩,(R (R Z5064 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5069 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1440,(R Z6186 u88 88),Z1440,Z1440⟩,⟨(R (R Z2487 u80 80) u104 104),Z7213,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3578,Z7698,Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R Z1631 u64 64),Z6428,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u60 Z2645 60),Z7357,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3879,(R Z7842 u64 64),Z3879,Z3879⟩⟩,⟨⟨(R Z934 u66 66),(R (R Z5482 u103 103) u107 107),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1973 u104 104),Z6648,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7456 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4354⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z5757 u100 100),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u60 Z2252 60),(R Z7056 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3204,(R Z7567 u88 88),Z3204,Z3204⟩,(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1488 93),Z6272,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R Z7256 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R Z7731 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z562 u67 67) u76 76) u107 107),(R Z5227 u103 103),(R (R (R Z562 u67 67) u76 76) u107 107),(R (R (R Z562 u67 67) u76 76) u107 107)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6470 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2757,Z7395,Z2757,Z2757⟩,(R Z4094 u76 76)⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z5536 u107 107),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u40 Z2042 40),Z6696,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2978,(R (R Z7482 u64 64) u80 80),Z2978,Z2978⟩,Z4444⟩,⟨⟨Z1327,Z6034,Z1327,Z1327⟩,⟨(R u45 Z2306 45),Z7086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7614,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩,(R (R Z4985 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z5125 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1507 29),(R Z6336 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),(R (R Z7295 u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,Z7757,Z3735,Z3735⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5273 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1788,Z6508,Z1788,Z1788⟩,⟨Z2786,(R Z7414 u80 80),Z2786,Z2786⟩,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z1111,(R Z5610 u100 100),Z1111,Z1111⟩,⟨Z2164,(R Z6940 u80 80),Z2164,Z2164⟩,⟨(R u63 Z3018 63),(R Z7503 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R Z4644 u103 103)⟩,⟨⟨Z1370,Z6074,Z1370,Z1370⟩,⟨(R u109 Z2328 109),Z7131,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R Z7647 u88 88),Z3427,Z3427⟩,(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z5144 u14 14) u78 78),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1567 29),Z6380,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),(R Z7320 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3823,Z7788,Z3823,Z3823⟩⟩,⟨⟨Z796,Z5438,Z796,Z796⟩,⟨(R Z1920 u103 103),Z6564,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7435 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z1172,(R Z5680 u103 103),Z1172,Z1172⟩,⟨Z2199,Z6994,Z2199,Z2199⟩,⟨(R u60 Z3072 60),Z7526,(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4922 u76 76)⟩,⟨⟨Z1409,Z6118,Z1409,Z1409⟩,⟨(R u45 Z2386 45),Z7179,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R Z7673 u88 88),Z3501,Z3501⟩,(R (R Z5036 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5091 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6210,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2506 113),(R Z7228 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7703,Z3591,Z3591⟩⟩,⟨⟨Z512,(R (R Z5173 u14 14) u78 78),Z512,Z512⟩,⟨(R (R Z1653 u80 80) u88 88),Z6436,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7365,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3883,(R Z7847 u64 64),Z3883,Z3883⟩⟩,⟨⟨(R Z959 u20 20),(R Z5494 u107 107),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1983 40),Z6660,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2921 113),(R Z7468 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4378⟩,⟨⟨Z1278,(R (R Z5766 u100 100) u103 103),Z1278,Z1278⟩,⟨(R u60 Z2261 60),(R Z7069 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3208,Z7578,Z3208,Z3208⟩,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1492 93),(R Z6296 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),Z7263,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3651,Z7736,Z3651,Z3651⟩⟩,⟨⟨Z568,(R Z5248 u100 100),Z568,Z568⟩,⟨Z1733,(R Z6477 u88 88),Z1733,Z1733⟩,⟨Z2771,(R Z7400 u80 80),Z2771,Z2771⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5559 u103 103),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u40 (R Z2054 u8 8) 40),(R Z6708 u64 64),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z2990,(R Z7486 u80 80),Z2990,Z2990⟩,(R Z4492 u107 107)⟩,⟨⟨Z1342,(R Z6044 u80 80),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z7092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z7625,Z3318,Z3318⟩,(R (R Z4992 u76 76) u100 100)⟩⟩,⟨⟨⟨Z300,(R (R (R Z5130 u14 14) u78 78) u103 103),Z300,Z300⟩,⟨(R u93 Z1530 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),(R Z7301 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7763,Z3759,Z3759⟩⟩,⟨⟨Z729,(R Z5288 u103 103),Z729,Z729⟩,⟨(R u40 Z1819 40),Z6528,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2797,(R Z7421 u80 80),Z2797,Z2797⟩,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),(R Z5627 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2174,Z6948,Z2174,Z2174⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7508 u88 88),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩,(R (R (R Z4907 u14 14) u76 76) u78 78)⟩,⟨⟨Z1382,Z6082,Z1382,Z1382⟩,⟨(R u45 Z2335 45),Z7138,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R Z7653 u88 88),Z3465,Z3465⟩,(R (R (R Z5015 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1581 93),Z6390,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R Z7332 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3858,(R Z7796 u64 64),Z3858,Z3858⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5449,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1937 40),Z6580,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u40 Z2846 40),(R Z7442 u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1193,(R Z5694 u107 107),Z1193,Z1193⟩,⟨Z2210,Z7002,Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),Z7534,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R (R Z4927 u76 76) u100 100)⟩,⟨⟨Z1413,Z6132,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7192 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3531,(R Z7679 u88 88),Z3531,Z3531⟩,(R Z5047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5095 u14 14) u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u29 Z1473 29),Z6228,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R Z7233 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,Z7715,Z3615,Z3615⟩⟩,⟨⟨Z521,(R (R (R Z5181 u14 14) u78 78) u107 107),Z521,Z521⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6450 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),Z7379,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R (R Z4050 u14 14) u76 76) u78 78),(R Z7852 u64 64),(R (R (R Z4050 u14 14) u76 76) u78 78),(R (R (R Z4050 u14 14) u76 76) u78 78)⟩⟩,⟨⟨(R u84 Z971 84),(R Z5522 u100 100),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2003,Z6668,Z2003,Z2003⟩,⟨Z2946,(R Z7474 u80 80),Z2946,Z2946⟩,(R Z4390 u103 103)⟩,⟨⟨(R u93 Z1292 93),(R (R Z5824 u103 103) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R Z7077 u80 80),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7591,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5115 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1496 93),(R Z6310 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z7284,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,(R Z7740 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z575,Z5254,Z575,Z575⟩,⟨Z1755,(R Z6484 u88 88),Z1755,Z1755⟩,⟨Z2776,(R Z7405 u80 80),Z2776,Z2776⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),Z5568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2096 45),Z6915,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2995 u124 124),Z7490,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4554 u100 100)⟩,⟨⟨Z1355,Z6052,Z1355,Z1355⟩,⟨(R u109 Z2319 109),Z7100,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R Z7634 u88 88),Z3333,Z3333⟩,(R Z4997 u76 76)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z5134 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1553,(R Z6356 u88 88),Z1553,Z1553⟩,⟨Z2575,Z7307,Z2575,Z2575⟩,⟨Z3765,Z7780,Z3765,Z3765⟩⟩,⟨⟨(R Z771 u80 80),Z5308,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u40 Z1824 40),Z6536,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2810,(R (R Z7427 u80 80) u88 88),Z2810,Z2810⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z1147 u88 88),(R Z5657 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2178,Z6956,Z2178,Z2178⟩,⟨(R u60 Z3055 60),Z7512,(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R (R (R (R Z4911 u14 14) u76 76) u78 78) u100 100)⟩,⟨⟨Z1388,Z6090,Z1388,Z1388⟩,⟨(R u109 Z2358 109),Z7154,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R Z7657 u88 88),Z3488,Z3488⟩,(R (R Z5021 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1593 93),(R Z6402 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),(R Z7339 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3866,Z7821,Z3866,Z3866⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5460,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z6592,Z1956,Z1956⟩,⟨Z2853,(R Z7447 u80 80),Z2853,Z2853⟩,Z4314⟩,⟨⟨(R Z1198 u88 88),(R Z5725 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z7017,Z2215,Z2215⟩,⟨Z3158,(R Z7538 u64 64),Z3158,Z3158⟩,(R (R Z4931 u76 76) u107 107)⟩,⟨⟨Z1419,Z6148,Z1419,Z1419⟩,⟨Z2435,(R (R Z7201 u64 64) u80 80),Z2435,Z2435⟩,⟨Z3547,(R Z7685 u88 88),Z3547,Z3547⟩,(R (R Z5061 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5100 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1484 93),Z6244,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z7251,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,Z7723,Z3632,Z3632⟩⟩,⟨⟨Z536,Z5210,Z536,Z536⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6458 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2748,Z7386,Z2748,Z2748⟩,(R Z4072 u76 76)⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z5528,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u40 Z2035 40),Z6680,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u60 Z2959 60),(R (R Z7478 u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4428⟩,⟨⟨Z1317,(R Z5838 u107 107),Z1317,Z1317⟩,⟨(R u45 Z2298 45),Z7082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3305,Z7599,Z3305,Z3305⟩,(R Z4979 u76 76)⟩⟩,⟨⟨⟨Z266,(R (R (R Z5119 u14 14) u78 78) u103 103),Z266,Z266⟩,⟨(R u29 Z1501 29),(R Z6326 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z7290,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3718,(R Z7753 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z588,Z5261,Z588,Z588⟩,⟨Z1765,(R (R Z6492 u64 64) u88 88),Z1765,Z1765⟩,⟨Z2782,(R Z7409 u80 80),Z2782,Z2782⟩,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,(R Z6932 u80 80),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7495,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,Z4596⟩,⟨⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z7119,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z7641 u88 88),Z3375,Z3375⟩,(R (R Z5004 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u72 Z329 72),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6366,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),Z7311,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3794,Z7784,Z3794,Z3794⟩⟩,⟨⟨Z776,Z5427,Z776,Z776⟩,⟨(R u40 Z1835 40),Z6550,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2835 u127 127),(R (R Z7431 u80 80) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R (R Z4167 u14 14) u78 78) u107 107)⟩,⟨⟨Z1155,(R (R Z5666 u100 100) u107 107),Z1155,Z1155⟩,⟨Z2185,(R Z6975 u88 88),Z2185,Z2185⟩,⟨(R u60 Z3062 60),Z7517,(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R (R (R (R Z4915 u14 14) u76 76) u78 78) u107 107)⟩,⟨⟨Z1396,(R Z6110 u80 80),Z1396,Z1396⟩,⟨Z2382,Z7165,Z2382,Z2382⟩,⟨Z3495,(R Z7668 u88 88),Z3495,Z3495⟩,(R (R (R Z5030 u76 76) u103 103) u107 107)⟩⟩,⟨⟨⟨Z483,(R (R Z5160 u14 14) u78 78),Z483,Z483⟩,⟨Z1623,Z6412,Z1623,Z1623⟩,⟨(R u113 Z2617 113),Z7349,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3875,Z7833,Z3875,Z3875⟩⟩,⟨⟨(R Z906 u20 20),(R Z5469 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,⟨Z2868,(R Z7451 u80 80),Z2868,Z2868⟩,Z4334⟩,⟨⟨Z1210,Z5733,Z1210,Z1210⟩,⟨(R u60 Z2248 60),Z7043,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3183 u61 61),Z7554,(R Z3183 u61 61),(R Z3183 u61 61)⟩,(R Z4952 u76 76)⟩,⟨⟨(R u60 Z1426 60),Z6156,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2473,Z7206,Z2473,Z2473⟩,⟨Z3564,Z7692,Z3564,Z3564⟩,(R (R (R Z5065 u14 14) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5071 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1441 84),(R Z6188 u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2491 49),(R Z7214 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3579,Z7699,Z3579,Z3579⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R (R Z5167 u14 14) u78 78) u103 103),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R Z1632 u64 64),Z6430,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2651 u20 20),Z7360,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3880,Z7844,Z3880,Z3880⟩⟩,⟨⟨Z936,(R Z5483 u103 103),Z936,Z936⟩,⟨(R Z1974 u104 104),(R Z6652 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7457 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4356⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z5762 u100 100) u103 103) u107 107),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u60 Z2254 60),Z7063,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,(R Z7568 u88 88),Z3205,Z3205⟩,(R (R Z4960 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5106 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1489 93),Z6280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),Z7258,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R Z7732 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u107 107),Z5231,(R (R (R Z563 u67 67) u76 76) u107 107),(R (R (R Z563 u67 67) u76 76) u107 107)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6472 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2762,(R Z7397 u64 64),Z2762,Z2762⟩,(R Z4096 u76 76)⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5538,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u40 Z2044 40),(R Z6700 u64 64),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2979,(R Z7483 u80 80),Z2979,Z2979⟩,(R Z4446 u107 107)⟩,⟨⟨Z1329,Z6036,Z1329,Z1329⟩,⟨(R (R u45 Z2312 45) u61 61),Z7088,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7616,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (R Z5127 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1509 29),(R Z6340 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),(R Z7297 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z7760,Z3739,Z3739⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5279 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z6512,Z1789,Z1789⟩,⟨Z2787,(R Z7417 u80 80),Z2787,Z2787⟩,(R (R (R Z4150 u14 14) u78 78) u100 100)⟩,⟨⟨Z1114,(R Z5612 u100 100),Z1114,Z1114⟩,⟨Z2165,(R Z6941 u80 80),Z2165,Z2165⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z7505 u88 88),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,Z4716⟩,⟨⟨Z1376,Z6076,Z1376,Z1376⟩,⟨(R u45 Z2330 45),Z7132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7648 u88 88),Z3434,Z3434⟩,(R Z5010 u76 76)⟩⟩,⟨⟨⟨Z406,(R (R Z5146 u14 14) u78 78),Z406,Z406⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6382,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2590 49),Z7325,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3825,Z7789,Z3825,Z3825⟩⟩,⟨⟨(R Z802 u8 8),(R Z5444 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1924,(R Z6568 u64 64),Z1924,Z1924⟩,⟨Z2840,(R Z7437 u80 80),Z2840,Z2840⟩,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z1174,(R (R Z5681 u103 103) u107 107),Z1174,Z1174⟩,⟨Z2204,Z6995,Z2204,Z2204⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7530 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4923 u76 76)⟩,⟨⟨Z1410,Z6120,Z1410,Z1410⟩,⟨(R u45 Z2393 45),Z7182,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3503,(R Z7674 u88 88),Z3503,Z3503⟩,(R Z5040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1468 29),Z6212,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R Z7229 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,(R Z7704 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z513,(R (R Z5174 u14 14) u78 78),Z513,Z513⟩,⟨(R Z1654 u88 88),Z6440,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2682 49),Z7368,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3884,(R Z7848 u64 64),Z3884,Z3884⟩⟩,⟨⟨(R Z960 u20 20),(R Z5495 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1984 40),Z6662,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2927 113),(R Z7470 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4380⟩,⟨⟨(R u93 Z1281 93),(R Z5772 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2262 60),(R (R Z7070 u80 80) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3209,Z7581,Z3209,Z3209⟩,(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5110 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1493 93),(R Z6300 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R Z7264 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,Z7737,Z3675,Z3675⟩⟩,⟨⟨Z569,Z5249,Z569,Z569⟩,⟨Z1735,(R Z6478 u88 88),Z1735,Z1735⟩,⟨Z2772,(R Z7401 u80 80),Z2772,Z2772⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5560 u103 103) u107 107),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z6712 u64 64),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2991,(R (R Z7487 u64 64) u80 80),Z2991,Z2991⟩,(R Z4516 u100 100)⟩,⟨⟨Z1348,Z6046,Z1348,Z1348⟩,⟨(R u109 Z2316 109),Z7093,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7630,Z3323,Z3323⟩,(R Z4993 u76 76)⟩⟩,⟨⟨⟨Z314,(R (R Z5131 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1531 93),Z6350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R Z7302 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3762,Z7776,Z3762,Z3762⟩⟩,⟨⟨Z747,(R Z5290 u103 103),Z747,Z747⟩,⟨Z1820,(R Z6530 u64 64),Z1820,Z1820⟩,⟨(R u63 Z2801 63),(R (R Z7422 u64 64) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),(R Z5628 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2175,Z6949,Z2175,Z2175⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7509 u88 88),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,(R (R (R Z4908 u14 14) u76 76) u78 78)⟩,⟨⟨Z1383,Z6084,Z1383,Z1383⟩,⟨(R u45 Z2337 45),Z7139,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3469,(R Z7654 u88 88),Z3469,Z3469⟩,(R (R Z5016 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1582 93),Z6392,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R Z7333 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3859,Z7818,Z3859,Z3859⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5455,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1940 40),Z6582,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2847,(R (R Z7443 u64 64) u80 80),Z2847,Z2847⟩,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5709 u100 100) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,Z7003,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7535,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4928 u76 76)⟩,⟨⟨Z1414,Z6134,Z1414,Z1414⟩,⟨(R u45 Z2397 45),(R Z7196 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,(R Z7680 u88 88),Z3540,Z3540⟩,(R (R Z5058 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1475 29),(R Z6232 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2511 113),Z7243,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,Z7716,Z3618,Z3618⟩⟩,⟨⟨Z522,(R (R Z5183 u14 14) u78 78),Z522,Z522⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2731,Z7381,Z2731,Z2731⟩,(R (R (R Z4052 u14 14) u76 76) u78 78)⟩,⟨⟨Z980,(R Z5524 u103 103),Z980,Z980⟩,⟨(R u40 Z2031 40),(R Z6672 u64 64),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2956,(R Z7475 u80 80),Z2956,Z2956⟩,Z4406⟩,⟨⟨(R u93 Z1293 93),(R (R Z5826 u103 103) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z7078 u80 80),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7592,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R Z4973 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5116 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1497 93),(R Z6312 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),Z7285,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3696,Z7748,Z3696,Z3696⟩⟩,⟨⟨Z577,Z5256,Z577,Z577⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6486 u88 88),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2778,(R Z7406 u80 80),Z2778,Z2778⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z5572 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),(R Z6916 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),Z7491,(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4556 u100 100)⟩,⟨⟨Z1356,(R Z6054 u88 88),Z1356,Z1356⟩,⟨(R u109 Z2320 109),(R Z7109 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R Z7636 u88 88),Z3335,Z3335⟩,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5136 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1554 29),Z6360,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z7308 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3767,(R Z7781 u64 64),Z3767,Z3767⟩⟩,⟨⟨(R Z772 u80 80),(R Z5421 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1826,Z6545,Z1826,Z1826⟩,⟨Z2817,(R (R Z7428 u80 80) u88 88),Z2817,Z2817⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z1148,Z5658,Z1148,Z1148⟩,⟨Z2182,(R Z6971 u88 88),Z2182,Z2182⟩,⟨(R u60 Z3056 60),Z7513,(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R (R (R Z4912 u14 14) u76 76) u78 78)⟩,⟨⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u109 Z2360 109),Z7156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7658 u88 88),Z3489,Z3489⟩,(R (R Z5023 u76 76) u107 107)⟩⟩,⟨⟨⟨Z455,(R (R (R Z5157 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨Z1606,(R Z6404 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z7341 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3868,Z7825,Z3868,Z3868⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,Z6596,Z1957,Z1957⟩,⟨(R u40 Z2856 40),(R Z7448 u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩,Z4318⟩,⟨⟨(R Z1199 u88 88),(R (R Z5726 u103 103) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2242,Z7029,Z2242,Z2242⟩,⟨(R (R Z3180 u61 61) u64 64),Z7546,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,(R Z4932 u76 76)⟩,⟨⟨(R u60 Z1420 60),Z6150,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u40 Z2453 40),Z7202,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3548,Z7688,Z3548,Z3548⟩,(R (R Z5062 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5102 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1485 93),(R Z6246 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z7252,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7724,Z3633,Z3633⟩⟩,⟨⟨Z550,(R Z5212 u100 100),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6460 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2749,Z7388,Z2749,Z2749⟩,(R Z4077 u76 76)⟩,⟨⟨(R u84 Z1019 84),(R Z5532 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z2036 40),(R Z6688 u64 64),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u60 Z2961 60),(R Z7479 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4430 u100 100)⟩,⟨⟨Z1321,Z5848,Z1321,Z1321⟩,⟨(R u45 Z2301 45),(R Z7083 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3306,Z7600,Z3306,Z3306⟩,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5121 u14 14) u78 78) u107 107),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1502 29),(R Z6328 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),(R Z7291 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,Z7754,Z3719,Z3719⟩⟩,⟨⟨(R Z589 u4 4),Z5266,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1770,Z6494,Z1770,Z1770⟩,⟨Z2783,(R (R Z7410 u64 64) u80 80),Z2783,Z2783⟩,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z1095,Z5594,Z1095,Z1095⟩,⟨Z2151,(R (R Z6934 u80 80) u88 88),Z2151,Z2151⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7498,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,Z4608⟩,⟨⟨Z1360,Z6064,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z7124,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7643 u88 88),Z3385,Z3385⟩,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z5141 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1564 29),Z6368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),Z7313,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3799,Z7785,Z3799,Z3799⟩⟩,⟨⟨Z783,Z5432,Z783,Z783⟩,⟨Z1871,Z6552,Z1871,Z1871⟩,⟨(R Z2836 u103 103),(R (R Z7432 u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R (R Z4168 u14 14) u78 78) u107 107)⟩,⟨⟨Z1158,(R Z5667 u100 100),Z1158,Z1158⟩,⟨Z2187,(R Z6979 u88 88),Z2187,Z2187⟩,⟨(R u60 Z3066 60),Z7522,(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R (R (R Z4916 u14 14) u76 76) u78 78)⟩,⟨⟨Z1406,(R Z6112 u80 80),Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z7168,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R Z7669 u88 88),Z3496,Z3496⟩,(R (R Z5031 u76 76) u103 103)⟩⟩,⟨⟨⟨(R Z484 u14 14),(R (R Z5161 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1628 u64 64),Z6416,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2626,Z7351,Z2626,Z2626⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩,⟨⟨(R Z907 u20 20),(R Z5473 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨Z2871,(R (R Z7452 u64 64) u80 80),Z2871,Z2871⟩,Z4336⟩,⟨⟨Z1216,(R Z5738 u107 107),Z1216,Z1216⟩,⟨Z2249,Z7044,Z2249,Z2249⟩,⟨Z3195,Z7555,Z3195,Z3195⟩,(R Z4953 u76 76)⟩,⟨⟨(R u60 Z1429 60),Z6178,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7208,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3572,Z7693,Z3572,Z3572⟩,(R (R Z5066 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5088 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1444 84),Z6192,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2495 49),Z7217,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3582,Z7700,Z3582,Z3582⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R (R Z5168 u14 14) u78 78) u103 103),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1639,Z6432,Z1639,Z1639⟩,⟨(R u84 Z2661 84),Z7363,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3881,(R Z7845 u64 64),Z3881,Z3881⟩⟩,⟨⟨(R Z957 u20 20),(R Z5484 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1975,Z6654,Z1975,Z1975⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7459 u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4364⟩,⟨⟨Z1254,(R (R Z5763 u100 100) u103 103),Z1254,Z1254⟩,⟨(R u60 Z2258 60),Z7064,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3206,(R Z7571 u88 88),Z3206,Z3206⟩,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1490 93),Z6288,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),Z7259,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,Z7734,Z3645,Z3645⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z5233,(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨Z1712,(R Z6474 u88 88),Z1712,Z1712⟩,⟨Z2763,(R Z7398 u80 80),Z2763,Z2763⟩,(R Z4104 u76 76)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5543 u100 100) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z2047 40),Z6704,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2982,(R Z7484 u80 80),Z2982,Z2982⟩,(R Z4482 u103 103)⟩,⟨⟨Z1330,Z6040,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z7089,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7617 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1527 93),(R Z6344 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R Z7298 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,Z7761,Z3756,Z3756⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5286 u103 103) u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z6520,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u63 Z2795 63),(R Z7418 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R (R Z4151 u14 14) u78 78) u100 100)⟩,⟨⟨Z1119,(R Z5615 u100 100),Z1119,Z1119⟩,⟨Z2166,(R Z6944 u80 80),Z2166,Z2166⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7506 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R (R (R Z4904 u14 14) u76 76) u78 78)⟩,⟨⟨Z1378,Z6078,Z1378,Z1378⟩,⟨(R u45 Z2331 45),Z7133,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R Z7649 u88 88),Z3460,Z3460⟩,(R (R (R Z5013 u76 76) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6384,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2591 49),Z7327,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3830,(R Z7790 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1928 40),Z6576,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2843 40),(R Z7439 u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1190,(R Z5682 u103 103),Z1190,Z1190⟩,⟨Z2207,Z6996,Z2207,Z2207⟩,⟨(R (R u60 Z3075 60) u64 64),Z7532,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R Z4925 u76 76)⟩,⟨⟨Z1411,(R Z6122 u88 88),Z1411,Z1411⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7188 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3505,(R Z7676 u88 88),Z3505,Z3505⟩,(R (R Z5042 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5093 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1469 29),Z6214,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),(R Z7231 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7712,Z3613,Z3613⟩⟩,⟨⟨Z518,(R (R (R Z5178 u14 14) u78 78) u107 107),Z518,Z518⟩,⟨(R Z1655 u80 80),Z6444,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2708 113),(R Z7369 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3885,Z7849,Z3885,Z3885⟩⟩,⟨⟨(R u84 Z967 84),Z5516,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1987 40),Z6664,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2933 113),(R Z7472 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4382 u100 100)⟩,⟨⟨(R u93 Z1286 93),(R (R Z5774 u100 100) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7072 u80 80),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7588,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5111 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),(R (R Z6302 u80 80) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),Z7278,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3684,Z7738,Z3684,Z3684⟩⟩,⟨⟨Z571,(R Z5250 u103 103),Z571,Z571⟩,⟨Z1736,(R Z6480 u88 88),Z1736,Z1736⟩,⟨Z2774,(R Z7402 u80 80),Z2774,Z2774⟩,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z5561 u103 103),Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z6907,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),(R (R Z7488 u64 64) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4536⟩,⟨⟨Z1349,Z6048,Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R Z7094 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R Z7632 u64 64),Z3328,Z3328⟩,(R (R Z4994 u76 76) u103 103)⟩⟩,⟨⟨⟨Z317,(R (R (R Z5132 u14 14) u78 78) u107 107),Z317,Z317⟩,⟨(R u93 Z1533 93),Z6352,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R Z7303 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3763,Z7777,Z3763,Z3763⟩⟩,⟨⟨Z748,(R Z5298 u107 107),Z748,Z748⟩,⟨Z1821,(R Z6532 u64 64),Z1821,Z1821⟩,⟨(R u63 Z2804 63),(R (R Z7424 u80 80) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z5638 u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2176,Z6950,Z2176,Z2176⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7510 u88 88),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩,(R (R (R Z4909 u14 14) u76 76) u78 78)⟩,⟨⟨Z1384,Z6086,Z1384,Z1384⟩,⟨(R u109 Z2356 109),Z7140,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3470,(R Z7655 u88 88),Z3470,Z3470⟩,(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1590 93),Z6396,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R Z7334 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3860,Z7819,Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨(R u40 Z2850 40),(R Z7444 u80 80),(R u40 Z2850 40),(R u40 Z2850 40)⟩,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),(R Z5717 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2213,Z7004,Z2213,Z2213⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4929 u76 76) u103 103)⟩,⟨⟨Z1416,Z6136,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7198 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3545,(R Z7683 u88 88),Z3545,Z3545⟩,(R (R Z5059 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5097 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1477 29),(R Z6236 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,Z7720,Z3619,Z3619⟩⟩,⟨⟨Z531,(R (R Z5185 u14 14) u78 78),Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6454 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R Z7382 u64 64),Z2734,Z2734⟩,(R Z4054 u76 76)⟩,⟨⟨(R Z988 u67 67),(R Z5526 u107 107),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u40 Z2032 40),Z6676,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u60 Z2957 60),(R Z7476 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩,Z4422⟩,⟨⟨(R u93 Z1299 93),(R Z5830 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7080 u80 80),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7594,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,(R Z4974 u76 76)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5117 u14 14) u78 78) u100 100),Z244,Z244⟩,⟨(R u93 Z1498 93),(R Z6314 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),(R Z7286 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3710,Z7749,Z3710,Z3710⟩⟩,⟨⟨Z578,(R Z5258 u100 100),Z578,Z578⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6488 u88 88),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2780,(R Z7407 u80 80),Z2780,Z2780⟩,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z5573 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z6922,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),Z7492,(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4558 u100 100) u103 103)⟩,⟨⟨Z1357,Z6058,Z1357,Z1357⟩,⟨(R u109 Z2321 109),(R Z7111 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R Z7638 u88 88),Z3339,Z3339⟩,(R (R Z5002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (R (R Z5138 u14 14) u78 78) u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1555 29),Z6362,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z7309,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3771,Z7782,Z3771,Z3771⟩⟩,⟨⟨(R Z773 u80 80),(R Z5423 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u40 Z1829 40),Z6546,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2820,(R (R Z7429 u80 80) u88 88),Z2820,Z2820⟩,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1151,Z5659,Z1151,Z1151⟩,⟨Z2183,(R Z6972 u88 88),Z2183,Z2183⟩,⟨(R u60 Z3060 60),Z7515,(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R (R (R (R Z4913 u14 14) u76 76) u78 78) u103 103)⟩,⟨⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R u109 Z2361 109),Z7159,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R (R Z7659 u64 64) u88 88),Z3491,Z3491⟩,(R Z5025 u76 76)⟩⟩,⟨⟨⟨Z459,(R (R Z5158 u14 14) u78 78),Z459,Z459⟩,⟨Z1614,Z6408,Z1614,Z1614⟩,⟨(R u113 Z2615 113),Z7344,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3873,Z7830,Z3873,Z3873⟩⟩,⟨⟨Z883,(R (R Z5465 u100 100) u103 103),Z883,Z883⟩,⟨Z1960,(R Z6597 u64 64),Z1960,Z1960⟩,⟨(R u40 Z2859 40),(R Z7449 u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩,Z4326⟩,⟨⟨Z1203,(R Z5727 u103 103),Z1203,Z1203⟩,⟨Z2243,(R Z7030 u64 64),Z2243,Z2243⟩,⟨(R (R Z3181 u61 61) u64 64),Z7547,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩,(R Z4933 u76 76)⟩,⟨⟨(R u60 Z1423 60),Z6152,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2458 u64 64),(R Z7203 u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3559,Z7690,Z3559,Z3559⟩,(R (R (R Z5063 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5103 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1486 93),Z6252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z7253,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7725,Z3639,Z3639⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z5217,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6466 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z7390,Z2750,Z2750⟩,(R Z4080 u76 76)⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z5533,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u40 Z2038 40),Z6692,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u60 Z2962 60),(R Z7480 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4434⟩,⟨⟨Z1322,(R Z5858 u107 107),Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z7084,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3310,(R Z7604 u64 64),Z3310,Z3310⟩,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5122 u14 14) u78 78),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1504 29),(R Z6330 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2550 113),(R Z7293 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3721,Z7755,Z3721,Z3721⟩⟩,⟨⟨(R Z591 u4 4),(R (R Z5269 u100 100) u103 103),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1773,Z6496,Z1773,Z1773⟩,⟨Z2784,(R (R Z7411 u80 80) u88 88),Z2784,Z2784⟩,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z5602 u107 107),Z1107,Z1107⟩,⟨Z2156,(R Z6936 u80 80),Z2156,Z2156⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7501 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,Z4616⟩,⟨⟨Z1368,Z6066,Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z7128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,(R Z7645 u88 88),Z3390,Z3390⟩,(R (R Z5006 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),(R (R (R Z5142 u14 14) u78 78) u107 107),(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u29 Z1565 29),Z6376,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z7314,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3811,(R Z7786 u64 64),Z3811,Z3811⟩⟩,⟨⟨Z784,Z5434,Z784,Z784⟩,⟨(R u109 Z1905 109),Z6556,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z1161,(R Z5668 u100 100),Z1161,Z1161⟩,⟨Z2197,Z6987,Z2197,Z2197⟩,⟨(R u60 Z3067 60),Z7524,(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R (R (R Z4917 u14 14) u76 76) u78 78)⟩,⟨⟨Z1407,Z6114,Z1407,Z1407⟩,⟨(R u45 Z2384 45),(R Z7172 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3498,(R Z7671 u88 88),Z3498,Z3498⟩,(R (R Z5032 u76 76) u103 103)⟩⟩,⟨⟨⟨Z495,(R (R Z5163 u14 14) u78 78),Z495,Z495⟩,⟨(R Z1629 u64 64),Z6424,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2628,Z7353,Z2628,Z2628⟩,⟨Z3877,Z7838,Z3877,Z3877⟩⟩,⟨⟨(R u84 Z920 84),Z5476,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1971 u104 104),Z6636,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2877,(R Z7454 u80 80),Z2877,Z2877⟩,(R Z4338 u103 103)⟩,⟨⟨(R Z1223 u20 20),(R Z5739 u107 107),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u60 Z2250 60),Z7054,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3197,Z7558,Z3197,Z3197⟩,(R Z4955 u76 76)⟩,⟨⟨(R u60 Z1432 60),Z6180,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7209,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3574,Z7694,Z3574,Z3574⟩,(R (R (R Z5067 u14 14) u78 78) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24035 ok24035)
