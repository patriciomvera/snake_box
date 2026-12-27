import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8560081973902582349860) (lf 57349)) (node (lf 57727649128457) (lf 774698303698042896) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 9298122878036193493036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 140753058881640) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3424633) (lf 1153030369411907652) (lf 110510650499205)) (node (lf 8781442908838841073806) (lf 117653515862044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 117659824472116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 8707800026287440527368) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14027202705) (lf 963877533244899358) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 819741997224230942) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 14227767374) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 13422362659) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 810743593928343592) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 13154607172) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 134151559610406) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7674638259462424887334) (lf 1335443)) (node (lf 11068316686594672508964) (lf 6715425569931664982032) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734475) (lf 774698305241579536) (lf 1153055658985029712) (lf 13758734475)) (node (lf 11215908654132681310224) (lf 963865983540641820) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027432133) (lf 1135007169977630774) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598604) (lf 107761669537806) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5704687637) (lf 1597480) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418983) (lf 7527055295275178770462) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443482325) (lf 130852286586990) (lf 16443482325) (lf 16443482325)) (node (lf 1007731) (lf 101165136543766) (lf 1007731) (lf 1007731))) (node (node (lf 1400995) (lf 117660831105102) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 12214255656) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 2097307) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3440987) (lf 7305739412282139934768) (lf 1613957)) (node (lf 26941189349391) (lf 105562780467216) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 117659421818926) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 8707601867903835865096) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 89620801110044) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 1135007169977434140) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 9298077853035035983936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1153011674090078222) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 878307492533633076) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 819741998834958366) (lf 4362543159) (lf 4362543159)) (node (lf 16577650899) (lf 792718756098211854) (lf 16577650899) (lf 16577650899)) (node (lf 17248936159) (lf 6789194535126662774806) (lf 17248936159) (lf 17248936159))) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564847) (lf 1135023662652096552) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 1071947981182058534) (lf 1827031) (lf 1827031)) (node (lf 3506477) (lf 129755660517446) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 97318524510375) (lf 774706000279355420) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 105565196386356) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 7231952413996934955016) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898505) (lf 117653516083228) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 13690830876) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632502259728) (lf 116561655005256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852433461) (lf 9003074035555431710734) (lf 7852433461) (lf 7852433461))) (node (node (lf 153933104447496) (lf 107215269249088) (lf 153933104447496) (lf 153933104447496)) (node (lf 105565532897460) (lf 112160789856286) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034138824) (lf 936833944576983060) (lf 15034138824) (lf 15034138824)) (node (lf 3326211) (lf 107763145932836) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 918813493921284112) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922736) (lf 100067101294636) (lf 140750441922736) (lf 140750441922736)) (node (lf 843877) (lf 1098979474550980664) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 134156257230956) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7305739405685070168100) (lf 1106053)) (node (lf 3154485291) (lf 900799095143464976) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 6715425586424339398702) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 6124958618387998687240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3219847) (lf 1153035866970128452) (lf 109960357789828)) (node (lf 1450033) (lf 783720896249823260) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 7896071254737473241142) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13429788191944845590572) (lf 9003074032256896827400) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 954849988058611742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 16912449614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 1153022669609173012) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613777399822) (lf 1135017070347386952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 95662746484776) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 13959299099) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7674674288259443916838) (lf 1409359877)) (node (lf 11879686315) (lf 810727102998806544) (lf 11879686315) (lf 11879686315)) (node (lf 1035945575462789314) (lf 109962840309806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758734469) (lf 918813493921603600) (lf 1153055660595642472) (lf 13758734469)) (node (lf 106114751766673) (lf 900818886352863260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738501) (lf 8265105215404137693238) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 129751902421006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966046916740) (lf 11544059948) (lf 98966046916740) (lf 98966046916740)) (node (lf 135801968320663) (lf 95668115193886) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 792718755695558664) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050138345532) (lf 127553416003606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608610) (lf 1597518) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 12885426216) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 882795697320525860) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 135252279214136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8781478938181588418608) (lf 1105927)) (node (lf 61026184060943) (lf 9298059812248247402512) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101424440460528091144) (lf 138550143057966) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 7305658325498614562824) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 107214061027356) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579237) (lf 963875879145439260) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 12885540928) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 8560036925811680657422) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 12080144436) (lf 118209782145159) (lf 118209782145159)) (node (lf 466999) (lf 864777995108745246) (lf 466999) (lf 466999)) (node (lf 14967038103) (lf 1044920335231418382) (lf 14967038103) (lf 14967038103)) (node (lf 140753999085758) (lf 7674674279463350894614) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 1135030259721961512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 828759098861748272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178801) (lf 17181491270) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 8707755016679445807160) (lf 13355835527)) (node (lf 97318524477583) (lf 918821190502694940) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 109963242962996) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8707691939896383438856) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1225023080250851336) (lf 1335324) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 639004) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 123158724870216) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576181) (lf 101165002326036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 12886417588) (lf 1008893184392675358) (lf 12886417588) (lf 12886417588)) (node (lf 761931) (lf 747682760361295894) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128487) (lf 1134986279256293392) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1098986071620747332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 17181818990) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 9002839860469435924516) (lf 1597573)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 98967723868206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 81372987424776) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171595) (lf 3441021) (lf 8560226107782356140102) (lf 1171595)) (node (lf 35737416622121) (lf 963864884028997660) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082885) (lf 918834384776822838) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944442740780) (lf 81373390077966) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 1134993975837786142) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 123159664394326) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 1153035863748902932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 963882476215304259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 900818886352863272) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 15570264168) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 129754184122416) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8560172046994641551398) (lf 4630683653)) (node (lf 15906218155) (lf 7084369458605781860368) (lf 15906218155) (lf 15906218155)) (node (lf 1035945575395639430) (lf 9298077843139431333934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845))) (node (node (lf 112161729937546) (lf 954842291477438480) (lf 112161729937546) (lf 112161729937546)) (node (lf 864788446912544912) (lf 12080021532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028331806791) (lf 138550679928886) (lf 61028331806791) (lf 61028331806791)) (node (lf 61029808201775) (lf 6125057700878335901710) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 116560313360516) (lf 95668451000366) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 1153060609204256988) (lf 17181098006) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 13422362664) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1098968479434702884) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8560172052492199690288) (lf 4764803079)) (node (lf 61027123585063) (lf 9664315408) (lf 61027123585063) (lf 61027123585063)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1153012773199069192) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 107215269134364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 109956397858844) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 8265105220901695832128) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 963870381587324982) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639465) (lf 105563719991326) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 698140415546802196) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 8560226081394077073430) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875298439) (lf 16912769148) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187618913452080) (lf 95669054717996) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556818512) (lf 936845489918836784) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 134154378182736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3482023) (lf 9002947957855609290808) (lf 1122313)) (node (lf 96218744414351) (lf 1008893184392282140) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012041) (lf 7896125296833490157620) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956873) (lf 89620801191966) (lf 9731956873) (lf 9731956873)) (node (lf 1098977826827436180) (lf 1135023662652096540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159329734800) (lf 13690847308) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664330421) (lf 127553281785876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 1135012667535679552) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 116558836432926) (lf 499739) (lf 499739)) (node (lf 680011) (lf 1044920335768289302) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 17181212708) (lf 3211529) (lf 3211529))) (node (node (lf 31339370061861) (lf 6641539514444890226704) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 9298059827641410191404) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 936857584546742342) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 6494001601647080685604) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8707908128071660404772) (lf 1597575)) (node (lf 1417261) (lf 7084333429808762830864) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 7231799291609604079624) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3383707) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 26941055115281) (lf 810743593928343580) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758980293) (lf 9298077847537477845046) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590605) (lf 90169483231246) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946329093) (lf 107215269134376) (lf 1946329093) (lf 1946329093)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416787) (lf 90170356359204) (lf 16443416787) (lf 16443416787)) (node (lf 7852597305) (lf 1153055654958497812) (lf 7852597305) (lf 7852597305))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 864791188308672552) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 16375570548) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 17181311024) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1153035864956862502) (lf 11074084997)) (node (lf 15906218149) (lf 7379562399781945344016) (lf 15906218149) (lf 15906218149)) (node (lf 40136939708425) (lf 11677581358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 6125057697579801018376) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 100060793061404) (lf 3691421747) (lf 3691421747)) (node (lf 61029271330887) (lf 7822338327135587500096) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648378493358686254) (lf 7305649321597894688782) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 10403037198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104597410012) (lf 8560027923010472411158) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1026915284114751620) (lf 1135023665269669972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 123151745400872) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 882796796832153638) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 135253084520516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 1153049059767681072) (lf 4764917767)) (node (lf 91277957880799342247591950) (lf 117657408552976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012103) (lf 7527136372163099492404) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 7674638242969750470664) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 13086867484) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740181) (lf 112155421147164) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 112163608428616) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415221) (lf 7674674275065304383502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825393685) (lf 12214362166) (lf 3825393685) (lf 3825393685)) (node (lf 4362543145) (lf 918821190637289502) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 792718756500865044) (lf 15101255881) (lf 15101255881)) (node (lf 141304157438144) (lf 1153049058022850582) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1035927981061849222) (lf 783705503086903312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 98967589650476) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305041) (lf 882806692436803640) (lf 15101305041) (lf 15101305041)) (node (lf 3473719) (lf 130857453863016) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899086345) (lf 3277175) (lf 1153055657374416952) (lf 4899086345)) (node (lf 131404458746023) (lf 98959536488476) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996939) (lf 12080234548) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 7674737322161552801800) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 89620801503262) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 16912449564) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 117661435084876) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 17181081620) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072873654468628) (lf 109956397858883) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 516123) (lf 138549069316126) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 114360350015526) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 711647911196475408) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943860034904130) (lf 11543363628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 140750776918086) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 8707610890496253411364) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8707655926492527198244) (lf 90117)) (node (lf 57728185999369) (lf 810727101253877776) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 123156845821996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1099009161364930670) (lf 1990851) (lf 1990851))) (node (node (lf 79174032212100) (lf 3449251) (lf 8560226106682844512324) (lf 79174032212100)) (node (lf 8781505959783715651726) (lf 123151745089564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1153035862943596552) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114910844559497) (lf 1008895937332641822) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633159703) (lf 864777994169024542) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 14362001486) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 7305739396888977145876) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551816850382935736334) (lf 13422362691) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 819750793317302312) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 13154345028) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 135251071254566) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3244369) (lf 8560081975002093977638) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 7084360451406527102992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 7822284274044454305838) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021445) (lf 864770297789153296) (lf 1153056758496673872) (lf 11611021445)) (node (lf 106114751783085) (lf 1008901980485435420) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 8265096208204882935862) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413930598572) (lf 108861181181966) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 878300894926897196) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 7822203200455068467230) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803989) (lf 10402988040) (lf 14832803989) (lf 14832803989)) (node (lf 1007723) (lf 107762206408726) (lf 1007723) (lf 1007723))) (node (node (lf 1466531) (lf 123158389325902) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 954868679756480552) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 747687708499165220) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 129754720993336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 7674674293757002055728) (lf 11074183301)) (node (lf 34637904994343) (lf 9298023783451228373008) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120437257) (lf 9298122879135705120814) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1153011673687425032) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 86865915133980) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 918839882200645660) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 954868679756595264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 6494001589552452780046) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 918841538447507508) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 8264961087021922041886) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 882790748645785614) (lf 14430134423) (lf 14430134423)) (node (lf 17248936127) (lf 7674638250666331865110) (lf 17248936127) (lf 17248936127))) (node (node (lf 88859811120685952419553314) (lf 14362894422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564831) (lf 1008923970718318632) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 1098969578946330662) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 130855172161606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 97318524510351) (lf 810734797835190300) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 900818886755680308) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 7305739390291907379208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398543) (lf 117660831105052) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973625493) (lf 1135019264605519900) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 9298113886230101524552) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329169461) (lf 82473304375316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 153935386165268) (lf 954868679756505152) (lf 153935386165268) (lf 153935386165268)) (node (lf 105565532897460) (lf 9298077834343338311710) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034122440) (lf 1071941933398343700) (lf 15034122440) (lf 15034122440)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 79170071920656) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441873584) (lf 9297978762848117375020) (lf 140750441873584) (lf 140750441873584)) (node (lf 876645) (lf 891820488761327684) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 135255768875116) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 8560118002699601379364) (lf 1138821)) (node (lf 3154468875) (lf 79170072018960) (lf 3154468875) (lf 3154468875)) (node (lf 117111747289221) (lf 7379508373079091216430) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 6493893499862860808200) (lf 1876069) (lf 1876069))) (node (node (lf 109960827576454) (lf 3375485) (lf 8707908145663846449220) (lf 109960827576454)) (node (lf 26941189365801) (lf 810742494416699420) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249124497688531386436) (lf 8265006136212335362102) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429720636300764741676) (lf 1153051256106614792) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 10603749406) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 963857187447570462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 9002893894868871446548) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014031999119) (lf 112155421147203) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 1008901980485435432) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 13959913552) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 108863462883376) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 130304007577771) (lf 7822230214356251344912) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 918829986730311726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 108860778528776) (lf 15906676901) (lf 15906676901))) (node (node (lf 94567664795780) (lf 89619861979152) (lf 1153056760107286632) (lf 94567664795780)) (node (lf 864788446912544912) (lf 918833285130780700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15906480325) (lf 117659958689846) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 130851414065166) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116558232961156) (lf 11543273516) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 828747552714588168) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719085) (lf 129752439291926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 138546787237955) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 109956397858856) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232471756) (lf 891802896575283236) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326245) (lf 17181376568) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 9076626843361478115376) (lf 1006706695)) (node (lf 25841409253391) (lf 918813494055895056) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 7084369478396991160372) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 98966985670684) (lf 96217938927759) (lf 96217938927759)) (node (lf 29140480991253) (lf 1008911876090232860) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 7896161332227578953792) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 8781397854696597929998) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 1135006073083625524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 7822284265248361283614) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650887) (lf 1071941932995690510) (lf 16577650887) (lf 16577650887)) (node (lf 140753998954686) (lf 8560117995003019984918) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 16912449576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 828759096714264624) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 127557308317776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 8560226100085774745656) (lf 11208417415)) (node (lf 131403519221927) (lf 86866653331484) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638077641) (lf 9298059832039456702516) (lf 15638077641) (lf 15638077641)) (node (lf 15638249672) (lf 8781478916191355863048) (lf 15638249672) (lf 15638249672))) (node (node (lf 1225023082331250702) (lf 548892) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 828761849185206420) (lf 138546787237916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085524113) (lf 138551887888456) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706483601589) (lf 107762072190996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 516157) (lf 10603839518) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 792718756635082774) (lf 1007709) (lf 1007709)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 711647908646338576) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1107993270875504708) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 135256305746036) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 7305793448880598712356) (lf 1138823)) (node (lf 11745452171) (lf 9297933711458680799248) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 7527091332868290822190) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 6789068426640514777096) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3473789) (lf 1153035867104346182) (lf 1400971)) (node (lf 26941189333009) (lf 1008900880973791260) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323595) (lf 7896125297933001785398) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 82472901722126) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 1135014319085289502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200348022960848916) (lf 138552827412566) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913385) (lf 8707908119275567382548) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552459926) (lf 1008918479804039244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 954862082686615592) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 15838961772) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 130853695766576) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 8560181054193896308774) (lf 4630814725)) (node (lf 11879686309) (lf 7527091316375616405520) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 954858784151945262) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 130851011411976) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112161729888388) (lf 963877532305375248) (lf 112161729888388) (lf 112161729888388)) (node (lf 105564995960976) (lf 1135006070465789980) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523106831) (lf 900825483825446976) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493627318350) (lf 6493992582353198022670) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1237015) (lf 107214061289518) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 810734799580200990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 140747891343368) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468897004) (lf 6125057705276382412822) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 125906229502117) (lf 14228414548) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1135017065582231592) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 129755526299716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7674737344151785357360) (lf 2617368583)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399367) (lf 8264961099116549947444) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 6789194527430081380360) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 112155286855708) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 954873077803057180) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 117660629778496) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566579) (lf 7674638246268285353998) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870386419851398) (lf 963877534855512118) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825639465) (lf 900806792127774750) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 10403086356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050817) (lf 8707800033984021921814) (lf 17249050817) (lf 17249050817))) (node (node (lf 819750800901554310) (lf 16912449603) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691389105) (lf 7084360466799689891884) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556802128) (lf 1044931880975925296) (lf 193520556802128) (lf 193520556802128)) (node (lf 3359031) (lf 135253889826896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1140924423) (lf 3539315) (lf 8707908139066776682552) (lf 1140924423)) (node (lf 131403384971431) (lf 10603446300) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 112162266251316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 8560172030501967134728) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879456911) (lf 878301993499017246) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296204436) (lf 14362001436) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159329702032) (lf 1135019264605536332) (lf 123159329702032) (lf 123159329702032)) (node (lf 134705544077493) (lf 129752305074196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 1135014321366990912) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 8265105202209998159902) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1071941933532561430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 96768163708966) (lf 3227913) (lf 3227913))) (node (node (lf 26940786647049) (lf 6715326490739862650896) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 6789149506826970382372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1153049058962374692) (lf 1204363)) (node (lf 59926403964965) (lf 783705505234534416) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821735768226848834) (lf 100067235512366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 7305586267904576503816) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 13086515228) (lf 9003056057440805912656) (lf 13624500363)) (node (lf 35737416605713) (lf 819750793317302300) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480331) (lf 954863182198456374) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590573) (lf 91268994875406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3557007381) (lf 13086867496) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 94568603549726) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916693) (lf 96767426125872) (lf 14295916693) (lf 14295916693)) (node (lf 206716105818168) (lf 90170020102166) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 319523) (lf 116553870327875) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 900819985864507432) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 16509747227) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 8707908129171172032550) (lf 13221568645)) (node (lf 1062946280693907620) (lf 7527136352371890192400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729796874311) (lf 8265096203806836424750) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 6493992579054663139336) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789811215) (lf 13087408144) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282405043) (lf 963870381587218460) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 7896125303430559924288) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 8560027918612425900046) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 11677491246) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9297969747952281223198) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419007622332438) (lf 9530466318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001711) (lf 7305658333195195957270) (lf 17249001711) (lf 17249001711))) (node (node (lf 1026919682161262724) (lf 1135023662652096579) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292319) (lf 639016) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 17181474884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 9003074054247129382960) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 123154966773776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490512009) (lf 864790089736650804) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 8560081958509419560968) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 116559171977244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 954875276826345500) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292552) (lf 954873077803106376) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389566565) (lf 8707691943194918322190) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825393673) (lf 1135007172595253302) (lf 3825393673) (lf 3825393673)) (node (lf 532537) (lf 7822338308443889827870) (lf 532537) (lf 532537)) (node (lf 15101239497) (lf 828747553519894548) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 810727101253779472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624272048) (lf 9297969755648862617644) (lf 106115624272048) (lf 106115624272048)) (node (lf 17248821469) (lf 891813891691561016) (lf 17248821469) (lf 17248821469)) (node (lf 3522871) (lf 135255500439656) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899282953) (lf 3309943) (lf 1153056756886061112) (lf 4899282953)) (node (lf 131403384938639) (lf 105557411561500) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302214667) (lf 1135006070466002996) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 8560181037701221892104) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559503) (lf 86866653634590) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772698647) (lf 774706000279437342) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718232147) (lf 9298122895628379537484) (lf 7718232147) (lf 7718232147)) (node (lf 1103514964915290292) (lf 6789140490831622602772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606868) (lf 109964249645128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007679) (lf 1008900880973791272) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 11812429872) (lf 1827027) (lf 1827027)) (node (lf 3522827) (lf 127554489745446) (lf 3522827) (lf 3522827))) (node (node (lf 57727112224777) (lf 7822131135164449013776) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 1135001672419491884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1044949473161969744) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 1153012775078117412) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 1153018272636338212) (lf 286725)) (node (lf 89464347826477860678582280) (lf 819734300642836496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1108016360619688046) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3539321) (lf 8707800059272789360708) (lf 900799099506311300)) (node (lf 8781505959783715618958) (lf 327708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 138550545711156) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 8707908112678497615880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845489248256136) (lf 1008893184392585246) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93694038668630720082395158) (lf 900806791724859422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 1135024762163740750) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 8560117993903508357140) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960965571011592206) (lf 13423370312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 864786790262095912) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 13288824902) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 17181229094) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 1153018272770555942) (lf 7158066364012550996100)) (node (lf 11068532865974057410602) (lf 7379508356586416799760) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 96766150443016) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758505093) (lf 878307490117713936) (lf 9003074085033454960744) (lf 13758505093)) (node (lf 97318524526737) (lf 11677319196) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906513101) (lf 116560447045686) (lf 15906513101) (lf 15906513101)) (node (lf 1067481769849749676) (lf 114358739402766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 878307491996762156) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 738675560167014408) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 108861718052886) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1335374) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 963875879145439272) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 792723704772952100) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 130854232637496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 8560118009296671146032) (lf 13221666949)) (node (lf 26941189316623) (lf 7822320286348798918672) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 6494001586253917896712) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 107212987154460) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 105558351282204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644899552838074382) (lf 963875879145553984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111830139851395719213236274) (lf 7305658328797149446158) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532423) (lf 954862087988478004) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 100066161770526) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 891797947900542990) (lf 14967038151) (lf 14967038151)) (node (lf 16577847519) (lf 1153018271696814102) (lf 16577847519) (lf 16577847519))) (node (node (lf 88859811084653856798556166) (lf 1135024762163740739) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 14362001448) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1107976778201088038) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 134153707094086) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 7674737348549831868472) (lf 10134610055)) (node (lf 131403519221931) (lf 819741997224149020) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012101) (lf 7822320306140008218676) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 7674674271766769500168) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398537) (lf 123158389325852) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 116553870327836) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 117661166649416) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676543674628493180980) (lf 90169885884436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 153935386165256) (lf 954870336271843392) (lf 153935386165256) (lf 153935386165256)) (node (lf 12416630964) (lf 954849988058923038) (lf 12416630964) (lf 12416630964)) (node (lf 778333) (lf 10403102742) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 31339370061863) (lf 954842291477118992) (lf 31339370061863) (lf 31339370061863)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 936856485035114564) (lf 942181) (lf 942181)) (node (lf 3522875) (lf 17181802604) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 8707691955289546227748) (lf 1204357)) (node (lf 11745468587) (lf 9664004112) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 7527082325669036064814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 6789041405042750504968) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960827576452) (lf 3391869) (lf 1153049061109858372) (lf 109960827576452)) (node (lf 35737416622125) (lf 819749693805658140) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504266) (lf 105565330604086) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788191944845393964) (lf 1153055654153191432) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161191059) (lf 13087522846) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1008893184392364062) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 123159530176596) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 8707800032884510294036) (lf 16577650871) (lf 16577650871))) (node (node (lf 122606218043535) (lf 954875276826345539) (lf 122606218043535) (lf 122606218043535)) (node (lf 104465551409306) (lf 11677319208) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321741) (lf 13959651408) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 114361021104176) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 8781478932684030279718) (lf 4630585349)) (node (lf 11611234469) (lf 98965710602256) (lf 11611234469) (lf 11611234469)) (node (lf 1035937878814244998) (lf 7822338317239982850094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845))) (node (node (lf 112159850840196) (lf 79170072240144) (lf 1153056760912593012) (lf 112159850840196)) (node (lf 105564995961004) (lf 98961281417244) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906611405) (lf 123157516910646) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 116560313360530) (lf 13087637548) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651925158) (lf 6715425577628246376478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719069) (lf 130851950936086) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414891845003001860) (lf 138551552344142) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 954873077803057192) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 7305793455477668479024) (lf 1543577607)) (node (lf 61026049810471) (lf 112159850332176) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512069) (lf 7527091336166825705524) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 107214463729692) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286629) (lf 12885426204) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 6789194530728616263694) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 878307492667850806) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 7896071241543333707806) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 1107970730014720014) (lf 14430036119) (lf 14430036119)) (node (lf 140753462083774) (lf 7674728322658879438870) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702576) (lf 6715398563727063498796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 882802294390292528) (lf 193520556818524) (lf 193520556818524)) (node (lf 3244337) (lf 129756331606096) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8707800052675719594040) (lf 13355901063)) (node (lf 131404458762415) (lf 954849988058529820) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399305) (lf 918833285265195060) (lf 14027399305) (lf 14027399305)) (node (lf 15638233288) (lf 1153022668803866632) (lf 15638233288) (lf 15638233288))) (node (node (lf 10035389090457605750792) (lf 1597468) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098979476296319140) (lf 1008922871206674460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159329734856) (lf 954875276826361932) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461525) (lf 108861583835156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 499763) (lf 1134993975838097438) (lf 499763) (lf 499763)) (node (lf 778323) (lf 882790749182656534) (lf 778323) (lf 778323)) (node (lf 3383707) (lf 134151425392676) (lf 3383707) (lf 3383707))) (node (node (lf 57728185999399) (lf 6346391609265000529936) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 140750642249755) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 17181868148) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 8560172045895129923620) (lf 1204359)) (node (lf 15772016811) (lf 6641611572038928285712) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 819750794927980590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 82472499068936) (lf 7315693637) (lf 7315693637))) (node (node (lf 1663115) (lf 3506557) (lf 1153049061244076102) (lf 1663115)) (node (lf 35737416622097) (lf 11543085084) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432139) (lf 8265060179407863906358) (lf 14027432139) (lf 14027432139)) (node (lf 139104127639725) (lf 6051207674188580175886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 95668450738216) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 7527046288075924013086) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879316) (lf 138553498501216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913337) (lf 1153049057888632852) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552459918) (lf 13690830915) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 12080021544) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 15973179502) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 134152230699056) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3424599) (lf 8560226090190170095654) (lf 1122437)) (node (lf 130304007577765) (lf 819734302253563920) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 963865983540903982) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 135249057988616) (lf 1892455) (lf 1892455))) (node (node (lf 112161729937540) (lf 1008895936393117712) (lf 112161729937540) (lf 112161729937540)) (node (lf 105564995944592) (lf 864791188308672540) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028331806735) (lf 109964048269376) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318318) (lf 6789140487533087719438) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3691241495) (lf 1008901984982138926) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 7822230222052832739358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 698139315632504846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140754468896988) (lf 6493992586751244533782) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 125906229436549) (lf 14227767363) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 1008918473160097832) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 792724804284579878) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 130855037943876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 8560181059691454447664) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 116557896908816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 100067638165556) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 7231916385199915925512) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 112163272884252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 13422362652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 123158187999296) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679253) (lf 8560081961807954444302) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551422750854) (lf 1008906383028650038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466997) (lf 109961766567966) (lf 466997) (lf 466997)) (node (lf 15101255893) (lf 738675560972320788) (lf 15101255893) (lf 15101255893)) (node (lf 17248821441) (lf 1153035863883120662) (lf 17248821441) (lf 17248821441))) (node (node (lf 1035927981531652258) (lf 16913031292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197744825) (lf 7527082324569524437036) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 1071953478740197424) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 17181573200) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2751537159) (lf 3277173) (lf 8781695115361749106744) (lf 2751537159)) (node (lf 131403384971407) (lf 1134993975837704220) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 954862082686828596) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 14026940559) (lf 878307491057238046) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 1135024762163740700) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 8265096220299510841420) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513980628) (lf 134150351650836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269899) (lf 918844280247222339) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 117658348077086) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1098963531296833558) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 101166210285606) (lf 3260681) (lf 3260681))) (node (node (lf 57727649128485) (lf 7084261372214724771856) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1071965573368102982) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 6789194543922755797030) (lf 1335435)) (node (lf 59926672416805) (lf 95667175669776) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 9297978763947629002798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 7674521149379438624776) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021451) (lf 107212047613968) (lf 1153049061915164752) (lf 11611021451)) (node (lf 35737416572945) (lf 864786790262095900) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301381) (lf 1008906378532208694) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 96766553096206) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704491029) (lf 123158389325864) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 9297933719155262193694) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 107762542403652) (lf 134704470319301) (lf 134704470319301)) (node (lf 206716105719864) (lf 91269531746326) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1351843) (lf 116561319460942) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 100060793061416) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 16510050422) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1153049059096592422) (lf 1220741)) (node (lf 1433647) (lf 864770298527350800) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 116559910174766) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863553039) (lf 1134986279256612880) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 1008906378532012060) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 8265060184905422045248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 8781388847497343172622) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 13087653934) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 7084369466302363254814) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248573974) (lf 738675560569667598) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001695) (lf 7674593214670058078230) (lf 17249001695) (lf 17249001695))) (node (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 1008922871206674472) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 936839992360697894) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 114362497499206) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 138548129792016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147913) (lf 7896071253637961613364) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 8707655911099364409352) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 116553870237724) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 963882476215304220) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553310987325458780586000) (lf 963880277192065096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566549) (lf 8781478919489890746382) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825377289) (lf 1135014320695902262) (lf 3825377289) (lf 3825377289)) (node (lf 466985) (lf 7896125284738862252062) (lf 466985) (lf 466985)) (node (lf 15034138836) (lf 882790749048438804) (lf 15034138836) (lf 15034138836)) (node (lf 3195139) (lf 96768029491236) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663461) (lf 819734300642738192) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231119024) (lf 7527091331768779194412) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 1044936279022436408) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 17181769832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 7674737355146901635140) (lf 79791760605864921497911300)) (node (lf 7010555477762724118670) (lf 5234819100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 116560312827956) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 1153030365385375752) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456905) (lf 107212987547678) (lf 11879456905) (lf 11879456905)) (node (lf 65424767508519) (lf 783713199668396062) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151123) (lf 123158993305676) (lf 5839151123) (lf 5839151123)) (node (lf 1135041811574325428) (lf 7231916391796985692180) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1279072875734867994) (lf 954873077803057219) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 417835) (lf 11543085096) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 12349300792) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 129753513033766) (lf 3244303) (lf 3244303))) (node (node (lf 31339370061833) (lf 86871082516496) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1071971070926241872) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7231952429390097743908) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 864770297587630096) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 138550008840236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 78074452492296) (lf 1597603) (lf 1597603))) (node (node (lf 900799099506311300) (lf 3187075) (lf 9002947964452679057476) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 138546786926620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1153049057083326472) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 86866653413406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 15033172046) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 9002839851673342902292) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 1135017065582231619) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 900815587817930792) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 13288562758) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3408153) (lf 101166881374256) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3375445) (lf 7305739406784581795878) (lf 1089541)) (node (lf 97318390292645) (lf 7527082309176361648144) (lf 97318390292645) (lf 97318390292645)) (node (lf 127007083520135) (lf 105564793733166) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 101164197019656) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734481) (lf 900827137522073616) (lf 1153051262549065832) (lf 13758734481)) (node (lf 106114751783057) (lf 1135002771930857500) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 9298113876334496874550) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 127552879132686) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136283269) (lf 954870334929666092) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 8264925058224903012382) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 747682759421771784) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050675216444) (lf 114359276273686) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078370853) (lf 639043) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1008911876090232872) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 828752501791981604) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 134152767569976) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8707691961886615994416) (lf 13221798021)) (node (lf 61026184060967) (lf 109960827043856) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 9298167915131978907694) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 107213926793244) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 954868679756480540) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1008911876090347584) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7674593210272011567118) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 1008905283517022260) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 7527136360068471586846) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 936833944174329870) (lf 16577716439) (lf 16577716439)) (node (lf 140753999085790) (lf 7305739397988488773654) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 15033172008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 828759092217905179) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 135253218738246) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 8560181064089500958776) (lf 11208351879)) (node (lf 105015240155303) (lf 864777994168942620) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490495625) (lf 7896107282434980642868) (lf 13490495625) (lf 13490495625)) (node (lf 15638249700) (lf 8560117987306438590472) (lf 15638249700) (lf 15638249700))) (node (node (lf 1225005488064806920) (lf 286748) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702591025301) (lf 117653516173340) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 9298122893429356281928) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 96766955749396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 153935386148872) (lf 963877535526600768) (lf 153935386148872) (lf 153935386148872)) (node (lf 12886417590) (lf 963857187447881758) (lf 12886417590) (lf 12886417590)) (node (lf 761939) (lf 738675561106538518) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 9663905808) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 7896071249239915102252) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1071964473856475204) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8781478931584518651940) (lf 1335429)) (node (lf 11611234443) (lf 774698305979777040) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 7896017207143898185774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 8559928836122088685576) (lf 7852597349) (lf 7852597349))) (node (node (lf 9814001136677396004875) (lf 3416479) (lf 1153051260133146692) (lf 9814001136677396004875)) (node (lf 26941189365777) (lf 918828887084204060) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124504285802504260) (lf 109963377180726) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824868412175078228012) (lf 1153056753664835592) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 10603528222) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 9002947938064399990804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 855771350710796430) (lf 954875284275494988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 864790088797028392) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 15570526312) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 127555160834096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 1153022670817132582) (lf 2483200005)) (node (lf 130303739125925) (lf 9297969740255699828752) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 112161863598126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 127552476479496) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648376964) (lf 107212048023568) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 97318457409680) (lf 963869282075574300) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076637231) (lf 17181032462) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 954862087049461892) (lf 1135001672419401772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 7084360459103108497438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653533) (lf 135249997512726) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 963880277192015912) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 114362363281476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 7674728336952530599984) (lf 2617319431)) (node (lf 34637770711055) (lf 954842291477528592) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8707610875103090622472) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 107214597963804) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 1135012667535654940) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 116561118134336) (lf 44535523123217) (lf 44535523123217)) (node (lf 1108019665060905138) (lf 7231916388498450808846) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963870386419851410) (lf 954863182198366262) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 16577650839) (lf 140747891392526) (lf 16577650839) (lf 16577650839)) (node (lf 135255903944894) (lf 8560172038198548529174) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 127005338427527) (lf 16912449571) (lf 127005338427527) (lf 127005338427527)) (node (lf 1441187619047669808) (lf 8264925065921484406828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 891809493645049904) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 130855843250256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3309935) (lf 8781587028970692018232) (lf 13356032135)) (node (lf 131403519221903) (lf 963857187447488540) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 7305793433487435923464) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023082331250696) (lf 138546787147804) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1098979476296319124) (lf 14227767324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912656949392) (lf 963882476215320652) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461493) (lf 114359142055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221195) (lf 13087801408) (lf 221195) (lf 221195)) (node (lf 499755) (lf 8265096195010743402526) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 891797948437413910) (lf 1007711) (lf 1007711)) (node (lf 3178761) (lf 135250937036836) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 6420178585559972954128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 109962706092076) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 140750642700356) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 17181884534) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 8560181053094384680996) (lf 1335431)) (node (lf 8633859947400709554314) (lf 6715398548333900709904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 6124994647185017716744) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3539325) (lf 9003074066341757288518) (lf 11476787339)) (node (lf 35737416605737) (lf 1135001672419213340) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 112162400469046) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 6789077437138304417806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704425491) (lf 107214061027368) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 774706002561171486) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916741) (lf 85221681618958) (lf 14295916741) (lf 14295916741)) (node (lf 7986815033) (lf 9003074038853966594068) (lf 7986815033) (lf 7986815033))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 1135006070465789992) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 16375832692) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 135251742343216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 8781587019075087368230) (lf 10000343173)) (node (lf 15906250925) (lf 100065222246416) (lf 15906250925) (lf 15906250925)) (node (lf 57729259987013) (lf 1008901980485697582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 17180983304) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 918834384642424860) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 918839882334961728) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503516619794991923246) (lf 7231862345302922264590) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838725143) (lf 1008913530592428078) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 698140415144149006) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140754468831452) (lf 7305649325995941199894) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 810742502000967812) (lf 14228676692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 13690830888) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 134153572876356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 8560226095687728234544) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 9298113855443775946768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614601) (lf 9297978767246163886132) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 7305703361494888349704) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 5235040284) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 1135017065582231580) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 138551351017536) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415253) (lf 8781442890692871716878) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675913) (lf 1008913531129298998) (lf 1543675913) (lf 1543675913)) (node (lf 4362543145) (lf 9298059819944828796958) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 747682760227078164) (lf 14430150857) (lf 14430150857)) (node (lf 141304224555201) (lf 8707908120375079010326) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1035923583015338118) (lf 711647907975233552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744817) (lf 810742496161595436) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 1098975076504469552) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 129757942218856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 1153049060304551992) (lf 2751602697)) (node (lf 105015105872015) (lf 94560953106460) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1153029265873731592) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 918821190502998046) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772796967) (lf 15033171996) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 116561923440716) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 135249863294996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279055281468424212) (lf 109962102161480) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 516139) (lf 123155906297886) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 11007123492) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 7526983229984559317008) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 963864884029276204) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1098987171132375110) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8560036937906308562980) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 7231916401692590342182) (lf 1597579)) (node (lf 59927477723173) (lf 9297942718657935556624) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8559964864919107715080) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758505099) (lf 878288798419763216) (lf 9003074071839315427408) (lf 13758505099)) (node (lf 11215841098488869093392) (lf 918829986595848220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323589) (lf 12214452278) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 101164599672846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704425477) (lf 1335336) (lf 5704425477) (lf 5704425477)) (node (lf 100617327796375) (lf 7084333437505344225310) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804037) (lf 114359612170320) (lf 14832804037) (lf 14832804037)) (node (lf 1024123) (lf 96767089967126) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 1008906378532012072) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 16509788278) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 114361557975096) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3391835) (lf 7231952435987167510576) (lf 1351813)) (node (lf 26941189349415) (lf 7822284257551779889168) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259986953) (lf 9298113871936450363438) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 8560027915313891016712) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 12214255644) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 112163071557696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407344877742) (lf 9076536752677232869390) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 1135014320159031342) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 7527091324072197799966) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430134471) (lf 747682759824424974) (lf 14430134471) (lf 14430134471)) (node (lf 17249001663) (lf 1153012774138593302) (lf 17249001663) (lf 17249001663))) (node (node (lf 1368103) (lf 14362632278) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 14227767336) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 86864103194652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 8265006135112823734324) (lf 14027399365) (lf 14027399365)) (node (lf 7047274537) (lf 1153018270757289992) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175854089) (lf 116561319460892) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 1008918473160097820) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396576851988690042896) (lf 13422411848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 1153035863346249742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683465875464) (lf 918841539252813888) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115288719541) (lf 8265060166213724373022) (lf 106115288719541) (lf 106115288719541)) (node (lf 14363033800) (lf 891797948303196180) (lf 14363033800) (lf 14363033800)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 864770297587531792) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 8264961094718503436332) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 1071957876786708536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 130857722298476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 8560181070686570725444) (lf 110510650499207)) (node (lf 8781505959783715651750) (lf 116553870016540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 954849988058832926) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508503) (lf 810734797835272222) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 138552156323916) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 954873085252239432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 1135001672419213352) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 12349038648) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 130853024677926) (lf 3408145) (lf 3408145))) (node (node (lf 57728186064937) (lf 9297870661063897497616) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 117659287601196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 140751448268880) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 7305703376888051138596) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c2d08414a3ff0edc1f047e586fe1fd43f247d791061f5a8fec23b041e02b28fdc091015947e60ba80aca3ef140436751f58122034a8f9c2d9025147c60d0820f0049473602891cca3df0ecc1ed51ed847a1afa8f5c0170c1147a6323841f87d2107a8f3c3e900b6108243ac86d10e9479615d838ca3c7160c36751e1833e195430451df81b21dba8eec1110a8614228edc65500c2075a8ecd1d9145e1b7451551d98dbe1b8452b51d780fa1e963d291d591121dc23e6c8770f99474e28b8586a3a3198c0e2888781b22172412c84710491f2644387c8a39f469c40f51cd87d2107c8e5c07d10032004443876ea393005400d80d2a38f083413e51c5841a1afa8e1c511112220ae441882aa3830fbc233803b082546fe7e987131fa146f630486cb0b0d10c6313872b0d4212ac21851bb8c92199a8dcc045025546de2688d02a36b0d6c8d9c349191946c61d383c8a35f212c2e651ad874e0f2a8d5c393079546a6380888191221c6c3b2c76511010ff61f383fc88370fa420d51a7910e20028d2d1a5234e3dec0ee8f66a34f07d40f48f5aa34b3d747c781e31ee506ae0cc81aa8ebf1fe43af91a390be198a8cec05f0109281e1ad8a06a337055c77444ad82ae3cba218c7410c4e1cac35086a3014e08dc05482390936028425682310862161c36485190de910c63a1873b0e8205cc21885f70c06181401286672336018402e86f6a337160c8cd806b00de154c23986bf039646728cdd1a32336469403286f6a34b160c1c483350aa646728cdc0692335468e23980690def09f435f443187121bd437b852908620baa8d0c6490cc946760b88d8b1b02363c6b2844119ca2d5409d8c8e88631d0c218835f0eb215542ad808b233a467e6a98d2302ae35928cec17302e20c640a68065233709f48cd443182e21cec8ce84310d7a035c8cdcd8b1af635e469c80e3048a2872218d19d02e605c4333919f0c12005c041814b233611cc2ab8430a33f05cc0b8801907e2020c0a58473233546760cf86550c1200640ec519b8116362c6ce8d7b1a4635946bc80e5060628da8ccc2db0719465e1f3861108820ff2364c6c90b0d0b3e1678613005e06b28cac6f10e69464e084812aa32311dc2c68488816b17141e1874c816302c400580b4a30346042e6518f8b821c343a5518d8e920c6c142518b82da0eb409a8186a31305b41d780bf0311455e1d39156a30f1bb43738608a30b0e7c3428728a307173c8c0c3cd22ff214442987f0832705c40c9517b876e16f43aa874b0ca2168c39b8671026115a62de917a891f083415182828917122c2b4848ea2fb162c2e4517b8eaa45e61db874ca2ef14e4882879aa2eb16a439b41318e6a1cdc36386270c1104b6096800d026102360ce80390c5e0b940dd408b811a00240455173808a103a3aec0070ebe1d728b8c677090145be04a8495015d45ae036916aa2db0a8c1ed478991061e228b5c3f10aa2195c218516987821d3a8b3c6250cd1459630981aaa2c7067c8b1513b87e244ea8b1c31903b114ae1de87488a3b14742958586a2c3193c0ec515f833e193c0eb515d8c42199a8adc2c30719456615d832ca2af0e541e65155803605328a9c10902a145462299132a29f0fbc0ce80470049453627f858690d3221c434514b9a96161a8a4d14510bd451e318804708211ff642387fca28b22243d251438d8e1c428a0c2c706c544fe22a913d8c9a44ca89dc54d08a610ba89cc10b07191eae02182e9025d1d8e3b187aaa26f099c130838ca26b0fc4215513387e210b2898c65b04fd44a61f89128a24743fc6a0476b8f42173c3b588548f2f448c3cb512f8ece1e72896c62b0d4944ae0ed86550cb21d3a894c65b0859449e0cf81daa24b043c0a5512391322122890c657223f0fc4218511da20e173a88dc3f10cb610c288cc4ff0a5d445e3a98cbea22b33f43aa8cbea22733f43a88cfe902f226440b486790ee219a888c6c70de9443e2d18736a21b22243fc510b8cb60762884c86710ee1fea418c8991061206e3c6884a8ecf1d9c40d47bd911e1ef2883c88d109520e64298838a20b1d9441a51038ffa211c3d451018fa2220c3c750ff82e205d406950fd8dbe0e6c39350fb8ce21a8a87cc20d04fd19b632586648cd719ac2f5866ca1ef1da444a50f580ee3892879c88d21cb0e6487250f18342068c1c650ef8f5a221c3fb50ed948e0a6c5f750eb88fe161a874c69f0e71430e38f90c2a1cf0194069476d8eda1f4c18350e58e3e167436f8726a1c70e9486250e1a1960f2a86fc7670f0203aa86ec7eb0f1b223c3c650dba1960f220cac0cf0329436608881928f9f223c3e750d787e60fd42c350d585720b52869c4f90a29434627c8538a19f0aec8664ad7872a0e4c56b50cd841a0e320bdc16b0b3a05ea865c88d0fd543263b688310a71431e12d837d060d431615c8306a187167439350c18c42199285fc62d0825215e3d180d9910e1eb206bc0d7002603623f9c76b0fe51d6e3ad88570bd11f1643887c48f8722643e150bd8212009285dc17103292236447888ca1731fa485bc8990f2d1e7e429879e8f270e9c1c9816b051a0f343f8817d0ed31da43c950b581d61dfe3c6888f0efd0f462d885ce879f0f441b583cea16705ac2c8839302f542c60b685b30752061a2e9c47d095d17462e985650ba142be1a083a5079d) (ReplayFast.packedGroup 6 0x6523fac71f21f91c9e38f8726883b0fa420e47298e3e1ca2047c7f5011d1f6e3fa87da8f431fd43d047958fea1e523c1c7f50f051f9e4298850800f1f9c00347798fce1de2403c847100d20564388814901f21c440747b990e21ee23c0c8710f011f4644187d08ef7223c3bd4761911e1d82408c88f10211f7e44c87de8fa722643e9483d90da21e2411c87710451b1643986c48bd3216c2f44573908215ca3f0c8430ae51f7e41e85728ef720fc2b9437f8fc20dfa3b0c7df06fd023e3bd808e800f1d8400352398e56189c91c530d8c8e016c259841ea617194c21452b580aa4ad2932c05b24c90cce1f88332a4470fc491141db833e076a8edc19f23b547761fa91dca3d3016c8f4517187e645c28c4c5b923110b3e0fc82cea2e70fbc8b9516d876645b289dc06d2275044e0b98112842f068410b41d7833e075a0eac19f03a912061f98480837b06740de41bb833a06ea0dcc19d0371074e0cf81d2881f0fbc207441587de1052217c3f1085d0b160d182c48a130fd428441b7833a06da0c8c1710321065e0b88196831f05c40c750c38742430a208c3ef082110361f7840c8aa3195c2a8526380d6498a193c1a1064d4a6e033929aa31f0ef48c7514787de451a874c5a921d14c2602a805b1d614c1e2508410a60b0e1c1c1832c8857017c1f8845b08554c0e07e80828857153421553018186009297fc4512265211607b808284f315cc1bf827910894bf607b808aa3a307a48e852fb80c64be63299132a5ef116c1f8854b06654bd633886a0a51b18a494652f38566433415a50cf8b7e15823f1c3b9219d09e642987e283b301840cf91db0caa09cc13c81d8a5e30b1c09752ef80c249ca3dbc7e70f6d4a860f692a083b30764976c30d071947460cd824723a14bae4438662a5d300ec2339232906b15cc41a8538a5cf020c972c00b01a94b8e91e8662a5c31d7440152df86360d9a96ec19f063619640ea52db833e07640eb830d226d49ce0cf9272a443195c9104829911e20a296cd0dd078d4b5e32c831b2285446e036911aa5ab01bc88d43ff87ce0ffa0e3c19b038d4a860cd863d25414b4e3088662864f19d419352d186320d9a92dc19b256a094c92d52cf8ca249ba902c06b033e0ca4902510b833e442a91dc19b24754b362b98835906a220c420510b8632442a965c63d24b94b26034911ea58f1844962c6370cc549ce32c9272a41b48343bc522d80da48b228dc51b0b0d15461f8806d0aa210ba216c64d07e2018c21648898cde1ada432c88910c921ae43b886a8f5b1eb414f52c38036036a960c0370111497e311925ea57f16f42ef525f8a4e497a3eec8990fba0dfa95ec5f50ccd49760cd81e724b94aee33786888623066c17a831106be072411e82aaa4f3192c93c52b98d7e17f438852b78c3e49da95ac63f0976107a959c5fd0d7d4ac617d9264a55f0fc4326845d08594ab60cf910aa2c3067c8b052ab8c4246ea209c3ef08251df620f80c181821df440252a98bda1afa953c38704f94a96238866aa4f349e438847c9806a02223d6c7c90f594a8e1d883daa5430bec0e3528d87de0104946529f8a9e0c740a7529d84c60e32345c2d907190c5e337868a86230c4418b924ca45b19341f8845924594a6e134915ea53317e42fd8024a52f0c3c1c65295847a0352949d15501a54a461f48303246a4994922d245100d4a3e1f8861f0082113c946c4ab08214a2e25484990b0d4a262a78150a50f17043a6432784c608ac04b821686430c84193838ca50b19343334859911221642f4487b8c860fa491a8533100e1c0c423887aa507187c33352818c96199a93fc19f03b1487e326844f243d49f6232866aa4f7024407980d4a4f317bc33352778ce21a9293ac3c1071949ce18d81d8a4e30f9c01683fea4df19c435f525f87de497a936c61f24cd49ae91b86a0a3ab1e343cc47f9a3aa1fe2934c64d07e21164216525f808a497a933c64f0ccd49960cd8647038d498e3279162a4c30f0c2e2874aa4bf1194209525d848a071292dc807248a071292cc03d2325495e42e8662a4ab0f0c929c5c50325494600480190c5a1494209524f8a4e04aa431c7790fce218c331524d84520e32925d10d1005492600480150a520b9c09752478e2219442b45245908e1ed2921c57d095d490611b84ab015d48fe2a485430b0d48f68d3885ca477091c0e252398d4648de2fe86f4a25301bc89451c18c5a14948e050bf87de42fa913c303244d48d6321853308411dde4238776a467017c04443338cae018c217433186620e041995231806a03c490442cf83320b3a917c6f5057e1aaa913c19b244d1df643b877ca45b1534217522b801a00240a5522980120532913c63d00ae071a214c3f108514896238808aa44701a4216510b80de442a910c54b0851487e3118664a43b0ef43a54153806a020c00980ae829f054c00a814ea437486c90e8f6703ee3e8290ec1fb04063d7a90dce2f1c4e07e471046fd833a00fc0db46f9821204a2355c6fd0bde1be2353c6ab0bda1a9a90cc46d0bbd224e38f8599230a1a1411288930f7f21c43df52178412096a90ac0910155484e18b83110719076e1dd83bf03b548463028024a41f04240a6520d8fce218a905c09101a1482604880aea1b305c486c8586a40f067c902c65903b5123e1d9848ea407024406a520187de)) (q (ReplayFast.packedGroup 6 0x18c40238414a79302548b853c78c7610fc01593c58c26218a9e1c227278319e410b52c58c264b128b2c54d089a45929dfc0470825218e431807ca77b124424e93bb8a8a14fc2c3511b8a9a446a9dcc44b11054ede30893aca76b149c8b953b38c62117c44152e38c6e12c497153b18c3a0ff40d58483043248229d7c62308c2220a993c045264d220e0208882a75b0ffc1fe85930fc313e424688150fc14eae32793a0a477190491d53a98c4a4e8e17181ba85a30b449d153a789064e9630e83fca72719349c953a38c3606b29d0c6250ccd4e7e23e867ca73b0aec197539b8c82071296dc06f25b54e66320804f01c2094c9cbc07d23be07129cac46b0cd54e4e22a9222a7231934334538f80d64dba9c6c31506cd4e2e96d85eb037606e416b8227226e0e3418981d2a713196c0eb5387844e0e329c2c06101114e0e21d8662a6fb1ebc8a2937ca70310d492e475f8ebe0ff29bfc05d01e20244984537d86aa06b29bdc62f03754de631281b8a6ef196c97f53758ffe1d8c0d653738c7a4d3a9b8d1a310a14dbe327862526db49fc0eb81bb0fc606e29b5c63103754da6081808aa6cf11b404553658c6206e29b1c23303714d8602f8082a6bf00e40db51a3a28a468a9aec03b01114d6e0308082a6b345140d6535780c64aba9aac48309dd4d4e01d8469010d4d3e01986130cc6217c886914507fa06ac241821924614bc601983ff035a142c97848878c7a221a99ec63d03de071299bc7d5060d4c7e3ac83d50e9d3cce06c930924ca006c79953138c8e016c12384b123e54c26323805b01b24a540e2530784f6449e32a9126a6030424980920ea46709ec8c64e998c76217c42e910d234e465c265841e8a37148c28d415382a63a627fac2311dcb19d475a4ec187620f7275fc5cd0ef6212a75ec4df1042207c88691a72465030602a92b50492030275dc2bb05d52e6e16191f68d730854304415382a62e6c7b2934f0d7211c4259805508664bbc7b78643083e200c88680611ece1c4c7b684671ec2184443c93372626171c2ae850b0a520ffc0188ee48d734d3c02a8f650966054c5cd84711ebe01842198f670c761c5c20f8f6f1ee2201432c873b10d63dac35c823d03ad3ae631092668a5b14b420a4eb78bea1a8275ac093042d3ac60f2885a82a73fd47588b9b02a6116c75c930908b63ae42198eb308e23aec2338eb70c8e07a4969885d234e03640e382f5084218448718ebd1d821c0475a8ebf06ce1cec8ff52cb876a0f827facf5b173611c47fa4fff8c9249ba7facb9b08663fd47b28fff24ba07a47b34fff82a63d727facb9b1fea2e6c2388153173610cc99e845b202e4c7c7ff92cb110d492630f91ba82a7054c74c4ec18e2e3b0475f4153973611c40a943118b8e15720a9d34f1eb63d9c07e8b9b08663d9498688030966015440487b708ce3d8432393071ebe054c01b8083249235dc7b687131ede3dc41ec831082a73d948868ee50062465c241848502a54d462429196a60f07b4983534f9736116c7b1534da656137a7fac45b1fe94cf622d933c82a73da411b815286230d9c1888368a6970ef41c653498fc60d9a9a3c237055d4d161ec82b4a6871e34859534180be483a187c30f02a14a8602b92a0a67f194c88f525d80a6497299ec4672025221e4439316a5c74b8c20f4ec18e763b02983c349260d4a468d39290a6770f0c994c5c521754c8e2d084aea52321749694f3385ea05425cdcf331735433e09281129e6701843e44e958c320ffa5cdc66b17352ebe09c842097372e6c8678e9525222ebc2b0932916a92ebe09b8ce497373d948679291264a3cdc79991a517364c8c5d74f3781fa022a799cf3709663cca5d7cbaf026e2c125cdcbaf02722e6a99cc24503894a463359290a66f038c7ae5291a64a4a447b252cb8c7a191c80b4f3985760bb279ac1ff1eb93cce79980531e6e3ce479a81e925954cd604a80aca6670184043533194520d3c51e51d1a3a2402c7f981e91ff94cbe9258420832317140c8532d80c24642995c8230ff54b86970841ea65316fc0c853278a5a42fa992c06322694c8e1dd818ea64336ac2c3523387fa178420f50cf80be48cc006814d02a20eec86790baa63f405c7fa81e91ffd4c7642f92d2910f221c96953118c7612cc988531ba5a61844018885f221a0ffa98cc63b083d4c5e02982450c7a071298ac653085d4c4e31d9311883e4c3e8e784e0a60f47a4981d24524c94b2e323824523e747cc8f452b18c521042948cf6708763d8a92ed30d0c8e09148f9525b877648d62df90baa3e720243db81c4a3a3474480081e51fed47460f681ff1fe14646135918d8caa075a8c2c5c70ac145ee17a814ea2cb196c217512b8b22173287ec3bd2319438e31e91d0913318fc92d487b80b221ea449c39f112510c63388430911f067c895488387de4c1a43cc0352605211602e884490ef012c9654873809e4972438c05b252121b61f4923490b7016c9584853821647ca428c19922c9211e38f9184908745ec2b44841899246420c1c16d030506260b68188835306640d441af833206ba0d6c199035905f60b5817c82ff05ac0bf417782d605da0bcc16b02f10fe61f383f887f70f9c1fd440187ce100241fc33921c5061e0b68186830b05b40c241c983360722210c3e9084107160cd81c48387066c0e14195877e) (q (ReplayFast.packedGroup 6 0x35aaa0c5850af205d405880ab008212baa9fc1e100f954f6035831903a554ee0f084470c7a4f12a9cd2992265530603494c0aa6f002406d5535a6560ff2a99c60d03de198aa98c06701b5531e69694c71bc954be6e88dfd247636f2a96c59d07421ca2a95cdd10962373aa94d0b90795549e6e9843f1b9d2c165d58b87017e2c12a92d521096a12cc6fa538980de4e22a91c3850afe1d32a90c5850afe15e42c18d47229612c46a2551f9a9207a469f531188764c42a8ecd7b0402363aa8dcd7b1b1e07a46bc551982e6493a3e5c7cb053d545e39d81308f5b091c3d6923aaa2b194c93755138be217cc01254dda9ba3602a88c43b0882378aa87cde30962379aa5ec039297954366d182451a79540e1c583852a05542e32194ecaa131fe41fd5507a45a35a2a82c1fd1bb919a6325874e88ab1154334550384fe5302a80cd8108723612a7fc38507b553f650e8a4129f70a3450854f98c7e4732a7bc043037934b66968445088e3792696cd2f088234b2898c38b070a05d40b880db2262488a89dc04b009a44ec69b54f5a2a2378a8e5d1cb29d953ce6ae815729ca35b2a78cde31b524f1e02893c6a9df016c87140c1897603023bec0550ef94b5e2a592d6a9db014421054eb8ce24782a74c1e31b49127e314849ea9cf17d435254e582e605c42a6814ca9c718443098dcd008e3692908c17302ea180c90854e18c52117c24fc49f08214a660b9817525314f7630f93dca9bf05cc0b8814ca9bb361421b8d8ea9b701443068201087e536631d8862a2a3194c8a854d78bba13b2a6ac3fd29a71fe403e54d182ea05c413d80da8f9745143e554cf900e21ba6eccd6d1bb2533618c922aa99705cc0b8815d02ae369c6b38319029553262d99482a98f01f4a62d20d25a5530ea618249048a3702a61c5850afe15e42c18d3f048e452aa60c17502e2036aa5ec17302ea52f237bc38b070a1bda9cbc17502e2036c87f823d01ba4e5aa5fd1df00f952f60dc819d0be20092a5dc3a9079552e6a5c81dd03e6349aa5ccda303ce3492a5bd4b703ea07a46d154b79b5a07746df54b583ea4dc2a59c137030946562d39194a963196c03793d2a95f0e9418283cb295b1f5c3f654ab8cee161aa54c1a1033e09f2a53c591281d529609f81450049528e2a984ff0ac506f617481bca9430fbc1f984aea93f1634a30549d8dd21bbc304549b853201dc07754998776170c0a38192a92f17dc2f586faa92b164484154938ece20daa48c3bb0286063aa47c591291b420c40d85cca91713442d885912106522640d85cea90f02ec2688189290b1e5c2e847838ba203ac3c18854a9070624848c7970b99420e1ce817c9cff420c73f8439212144761c8828d29054066720901903de3fe20dec62f03790a162e0874a85030a141c18280908f163488e8846a9070824112540188ee5002982d30504fd52061e0874ca8ff168c2de87510bbd51ae2d1946aa8fb19640ea547b8b1e1fd2a3cc3b70ea60f82a3bc209051e224aa3ac06703a55156a2a8890a8e70edc3a983dea8e31d4c39a546f8b8245e2a36c62b037150ce08a9432a8bf1d5ca2f546b8eae1cda365c6cb0a1151a644090c2a8cf502c95fc755257d1f1e3e3825aa8cb1d843ea83048f8f1e7c3e354638b32211aa30c4770919517e39a87370c4e1beca2ec5fd0d49516e294855ea8b316f43a754578cfe1ce2a2ac82b0a29514e44b9420a887168c2de8751077a1cdc3a5874d0d2a510aa28c0a3013a0092a27c2bb05dd51363148412a1b7436c39354038b2a1c6ca018726a89711dc24354498ea21cd23e8c2b907370e6c3e854478fae1e6aa22c65503a9510e3288130a8830784811543f8396032413e543d8f2a20ba442c7f3110950ee4468726a87318ac0dd47d185aa1f444488726a86f1cac11d54358546505aa19c6d105dd50c623b84c0a85f019c01253f38bde4fca3ecc7c50fb150b62ca87f4a25f44bc260540d877e5032a15c657085150a61549408a84f22343fa542585e20e1c11d54238b2a1b7439354218dba430a959c5690aaa0edc2de874b248f491c32892b2a83f0edc1ef541d89ee1deaa0dc82b0a215066153941787660f8228cc5190b0d505620c853ca82704e418353ffa7fe1222a08c12302fd503e08d817ea81b032c91a540b8eaa0edc08083e0a8130edca03c75507c150160658282a8071d94448415fa7ea057aa00c48d27ff20543c853fd961e19845aa53fb807202229fcc39b0fea046c44a876902fd4fde2408586a7eb1e343c353f38bfa1a8279dc3b106be0f6a724c06d2269386e3c0879c9c2f3cec70d805b00b2385a70dcf3b1c92015c70d4f3b809a013c0288f3aa7e300e40dc50bd80ca42f29f7c64703894c1e08582c4a587019c98347ab8a521eaa0aac065258605529f6c5c303254fae31e804f267a071c15c83ab04b61f141bf53e98c7a4f9e3098662a7cb16f43a552f980d24be274ac50f1d294f8e3bb8861270548ce0339232a7c3184c015863d00961dc43b7914501b221440d68877267a071c15c83970496093c3ee87bb044947b68f681c4a7bf17dc95953dd88d619929edd24b23d14efe31893bea7b31ed4219877700f94ea602193a8a5e3187497853d78b8642ea9eac62523754f4e318804726d94f460eb87e324fd458e0359162a79f010c31782e903754f36020840ea797) (ReplayFast.packedGroup 6 0x35c410c80a31a3245144288d769a3334640b981710ee2200c03e80df1b0a18ec210853121fe053469a81571a6d34660ba817100a2013c0258dbb1a8a09ec0684723807e00f40208d7102e202c406e87230ee201f4028804f009a357c6dd8d6f02ba53346ed47239ae2364c8a287231aba36a430981ad0d4a0b4c3138de88e4744346c981991abe3a546fb86270d49066630883e71ae205a4028863b00fa47343b78777234e218421095750e421c8c68c81990eb51ade6b88d9302ea373c02886b71a3601f43b8910d228a348474c80b3008200f4a718dcd1ab20ffc74a850b1bae48e4aac4e99890612942558dd1232e3732690cd711b26086411c88511b49346e0ba956a8d6f01446c9817501ba1adc013802d015a12ac6e646b781ba35c46c981750d6e02b46b580ab090612ac6e88219047237348cb8da50ffe345e3b188508d6f037431d8d1b1ae205a4020803f29c637346d286b70162086442887a30f52469c3fe841f08420ff423b85b509964eda35bc0411b9a18ec6b88d93094a374474c92d2818301c46c980c101ba1adc6e78dd500a234840138d169a4337540ba80ad1ad612aca95847319bd345e31d8d1b1ae2364c0b48041007e538c6e68da525c6374425280b1043221443d187a9234e1ff420f8421097212dc9db46b781ba364c2c2857f0af2160c06f80e50d6e345c8a58dfd1ad6002487f4d178c7635c46c98d17037a47e40588027008200fc10c8da90c264dc268bc63b00a235c40b48171005a4b1c308885f10ba44348d383fd083e108424184b9096e47e49db800923ea345a35bcd711b2637d46f884a51ad655340588027007e378c10c8dab258e452442840c19ae205cc0b886b7033e543c0608d211bea18dc9e292c70c22217c430910d0eee0ffc03e850b009201346b7814b0632376c0ae92591abd4f166b88d9302e605d46f183ef00820094ab78049278934866b88d9302d205d4028863b239a01f43b8876f0eee44348a291a710c21084a788d212aee55d46f3957109562144abcc219016555d62da863b0c224e0caba83fcaaef34842da863b1ae205a4020803f1bce36bc30893a5270655d623b93aca9e335c46c984bb09624b1c9e39575008200fca785575837a05d4a9380ad016603d4ab9c2391ec906f625284ab1bc903060cf8d711b2605cc0ba8001004e000c016802b005255c4ab780c12a4e019c01283ef29e2357411c81bd016637a4252860f25c63792ab7c5850afe15e42c18175264255bc6f1557182ea379cab78daeaa4f05d46a1956f1a79543e35b8d711b2605d46e78dd50c76543ca93956b804e55c2a87cdcf033e019ca8791cd2a5655a607a90feaa1f05cc0ba8027005a00941f78dcc8d6f35c46c9838b070a05d413f9569009e18f435b8dcf1baa22646a0950f2ad64734ab8c02d005637346d2956f895655b611c80b2aad705c4a9580f501ad543e0278009004e4e5a35bd5691b2a18f40278d711b2605d4123923b21c61eb43d887b50bc6184410c886b0eee1adc03e802701661294255950f1bc955a66b88d931b764f1c6db8da2aa2f545c2bf83850712160c367872b0e95559e30883fcaacb191c43955639a7a4ad46d75527aa4e373c6a08dd31baa18dcaadc4bb23995556225849eaa0b374c2228dcca973094c6a04ddd9b7e37049638db89b5b194c35f4d719b2635c4619955b1b6e36b46e981fb1b4936b610081f31b5937266ee8203040237226eed5051ba530ce6198db7807e5552619cc3324da52e46da8da503c234a26b9cd7703c235e26b8d5191b2535b66b88d6d1bb935c66958d711a61349e6b98d311a4e07b46954d259b6e349469381df1a555466619857f070a5464a5e95618c3e4924aafd2810e9d553e41184deaa3300fcaa754b7808a54626bad4b71aea34c2aaec70d066952f6a5e8d22aab730cc69155518caa49ba939cd7d0406363a6b9cd7324e536de6db81f703d6368a6dbcdb703c2369aa5ecd7703f6363a6eecddd03f6369a6b6c2031ad952dea5b8dbf03c236b2a5bc1ef03f6368a939cddd03de36da6bacd2703c634926b9c20303d636fa6b8c1f9040634926b6cd3103ee36b2619cd71186649b46bc4c33986635f40f281df1ad935c66198d7d1b1e07e40ff8d6d9aee53a46bd4d6b894a47e26b3c0f121fd30ce1c583850af2160c939955b296e0174030806300be09f46b48d6b1a6e35bc0f481dd048a35c46b39249275202346b995511aa235d429784bb1ada143c61954b7aab649cc01a8089253252f423894b722c6359c6b581f51ae152f611c94bcaab753a4939817302e2359402f814b063235dc9529366a9d300e4aa75273806a49ca9c8c61f272149ce93994e910f1544e0b981752a2555662bc86a70d4a189c39a555782e605d42ff8601004953a6aab80612aaa4894a74555780c2555403f866b29d335dc9b3cd7903c6363a939d55524e6018495294b6a4e755549b38089010603c49398471296d49ce94c8133071605cc2bf83850b0605d40cf927303ae009414183f10aa6054c6bd81f52492363aa5bd4b71ba653a46da55558c5608e40dc551faa3e3502aa9c6510d7d5546234866aa6cf03fc9b3554f846a51b2aa6c041094247e2aa5c38b02ea02b4058803f0475552621c841eaa8f03fc01a8086aa8b05cc0ba819f00de00928ebc61d0066475c0d5554384de)))) (q (q (ReplayFast.packedGroup 6 0x369430e849f87fa440c0d5446188c2127a68dc4832af11ade35b8d7a90e71dc43b79145234e107c2f0863f035636ba35bc0c110e61ada43bc4b129f121ce32792831b251ade43b86b7001e00446c980c10c3e35c44398009008236e46dd8439004e3704a81863f1a7e037caad48778d6e003c0088d930182187c6b88d1b10ee3484439c6710c92182469688729a6f191c8f94d2d8ce2003c00885792a2d34860df80270012540c68e8d451a8e4c4c6a54d1d809e06fc06f807d0ede03648d3923b2a5e4c346fa48778c3e129423588769a37010430f8433170e129443bd3dd0bea1a940518876970f2e1c21c84431be12e1e6f1843d1bc921de25284ee90e71a8405486a28d6f1adc0604723824204744ed46b7801249a231cc64d0c3e1152060c0711b260304219928d2a0a363c21f8447088a34b40de8de30c72002401e94f28c730fc46b88d9302ea55146b580b31b7203d410c82390c7a350c6d488730056215c42842a1833a00fc01240c18182363a0ccc4b3239903066c9817501820a8431c8027005a00ac0de819901663474ab94639854203046c986390d6e1c8c5c386b707e2105caa2804129ea3792391c0c10c720fc46b887232a8a010401e803f1a6d1c8e06082a10c721adc6b88d9302e605d4391914f1a3a3d946fe8dd11b7a184c68d47239b721c8c0278dcd1a86037c43b807c9a3b18a49dc48779b9a530c69046b79b2606f46b8816902ea0024024806f00d202cc8fc887704720374aaa8da900fa34746dc93e11a8518e615080c11ae2364c1c5838502ea0fdc35b863900120124034827d10ee1294a8a8d6b0166037410c823900fa475c6d2950d1a4121de6e888771b7918e635b82a10182364c31c8b879a9a36f40278b869a9b0e2c1c295152ad209f25c3c63d170d21de6a380df297e21da5c3cd711b260e2c1c29515272e09f231cc6b70c220fdc15080c11ae20e2c1c2827f0c7236d46e88dd508a644c4a5c8b868c731c8ca6186390096348469ac0df00f934863b7877701b2218499e8ddc8c7334fc31c8d1b809e438a391c071016e43fc31c80dd01ea18dc6de804f298d1ade15080c107e201bcaa2803d0d6e03746bd80df0e4643fc69a47239a360fc4aa2803f00de18446b880df0c721c8c31b885f263645146a64d1b80de53448a88dd11a33037c6a346b781820fc4aa2803f007a01bc30882a11ae2354435b8d61258e45446b146b79ae2030430882a10d6e1dc4886914507fe01bc1f89545007e18446a646b787e2551401e803f0c22354432d806f00fa012c35b94d10e474b1c31c46b7809644ec6a346398b0a15fc2bc8583229655a46fe42a1818235c439186b70012010401e803f1a32346c6bd8d2129a234dc3088d51258e4b4c6d78d630c7205747028ddf0636481c11e8d550ff61ffc3e68763054206b41e291409aab4b1c74a92d71c053546004885f10c244348a2877707fe01f40268d4d29ca35426a6cd59299534de0b88da91aba184c6f386370cc6217c8a282cf02ae3762690c0090082346c01f803d07e235c46c98d371b5235746a18613009601f43b88777228a21840d6866305a618e431b8de91bd634846f34d378012346c01f803d098e0fc40388d711b2634dc8cb8483020a02c410c8d4d0ee21ddc8a2886110a24b1c9698d550c723a546ab4d4d80fa012c69c4d3782e21ffc886877910be01f4969804b009a18e469b8d4d065248aa6acc1210359355e6d78db31b62348633886c70c4e478268cc6b70012346468dc0dd01ca03848914d198d6e002439180c11ae2346403e804f009a53946b44d198d6e00fc01e8041001e1c8c0608d710eee218468c8d1b009e54ea68dc77710c21dc488683f11ae2364c6dc8ddd1aae19c43298e9525a6370c31c86271b8a1b1c3044d199b52368c308863d0cc51ade39180c107e235c46c9817302ea551435b84830956348468c8d1b00fa1dc43b7910d01b23a648cb8da91b72067443b802500d2549a68dc17302ea01240278025033a368a68cc7230d6e348406083f12a8a35c468d8d189a43364c0ba80dd01ca02ac69091031d31346e6c984ab090635c43b88777221a21848cb93e91b711ade06083f12a8a1c8c6b88175016647e410c80dd0d6e21443d487771a3301f40278d788d6f47e406e8d9302ea02cc11c83f12a8a35c46d28da3009e18f403e876f0eee03644308877267a4b4c35b47238182364c016802b0332113494646b7aa4e08f4a6041999b6e36a2060cd93018219c435b8199004e00b401580290e46345e2558d808e4705d405982391b5235543148527082906666b88d9302ea1c8c68c819901ba02b46b580ab1ab2086411c87ff1a2e3d920cccd190e4635c46c98d1b00a201f43b8910d033235662419567037906666b8805100fa1dc48a2910d1b2605d40598219047221440cc8f6529c236a268dcd711b2605d46f884a51ad603d40598d45043208e40258dab00fa1e944284d198e4635c40728d190ee201f40288d849a3303946b88d930b0a15fc2bc858302ea44348a28d191b02465c24180b3043208e44288199264134660728d711b2616142bf85790b0605d431484ab082a02cc2928219047221449908db100a218ec30793e300f91c8e6c986711ae20024020803d007e346c3918483014a346488695671bc606f46d480e5278d346e01f803d0012) (ReplayFast.packedGroup 6 0x36be264949e9b5716dca594da98732503a6d2c1fb278d0c3e087830e8e43010492046c580a64ce20b7c7210d89023e0b7808e9b470e746a04d178742345a4bbc06312ed35be01993a49ad7016c9f74d6980623a526b3c06d22c9358e0f493169ac30fc4910486d80b221b26afc3b52469222625d863f049222220cac171032914b6316852c9abb0fc4aa24d57808e4d926aac59b25b205f26a8c3cb21ba05f26a6c5910732173440d94a69a930e842ce878d111a05fca1990c29a8f165408e83a102fd35162de921c9a87165c8414d418b3605f269fc759016934f62d7912a9a6f0d6c1e74d2d875a0d2409a81830f3a1e6c3e287d7218d34868bb81869a3f16dc09b81869a3b0aa41f04d1b84fe0a0c048942e9a330e54a114d178b3a05f25c3c69f22e92c162dc874b0e8e0e8c356912f0311286e6148cb5052a291a17bc37d074a0f1c17b8254894f125c25385868617189ca75430986160dd418446b58cde1ad20edc1db032525ee027933c92ef115caa3491ba21a4514978452d808a14b2216c4690859245e019861d07fd23e602f9152915722ac47c820103de3b0a47cced503ce3b22455ce091c1607a470742a182e605d415048738c4e49aa3d6c2d303591dce02d92e28def4434ab346b7a4a244ca2f0d2eb0389127e03280da88c3187424f44558c3a00cc48b40c18bc20304031845b006a54e2060c0c11a46118422a8d93006a1adc37b928d0ee636146c587ad0966359c69c47ad82e605d44bb897b00491dcea888df1086e379237bc6b708c211546b88d9307160e140b8806100ba09f437b8df11a8a2c1494695108def017469c8d7108aa118435b838500c20e2c02e827d02e22c146c9843708764a346f246b7806a1adc6c9446190e6363a22ac8731ae205cc0ba84330bc2119c236803508aa374c6f98dfb08c21bdc6df819f004a359c6a484b312351bde230925d1ace3522230c06100ba36fc92e8d4888ab35c422a8a1b1b2605d411c80aa88ab10cc6b88d93071615fc1c2858302ea286c05580ad0432120c34b86f708aa0124030805d00be118413e95530aa6054c309849f1bc637946dc925d1a8511560ba80ad090602ac10c81732532115401287ad0c22127c45d90ff0ee51eb645d90ff0f59115687f84549133016c69b449f8066127a37bcda51b9a00cc6904455833e0e140b894a90dee115449888ab11f2530c05c8d4088ab5494a9084551be237f402d8898943701fc0b981751242247c01249179d2a0b4c9ba49158c8e016c06c91ec90e7030433584711a4511866b888731b2605d4055823908c121ce2c2857f0af2160c6e08de71bfa37d49c0914a88c3530c1c5838504fe11843b987ad037a1e8c06c923b2a5e038c69f47ad9bca038c6a147739eca038c69e46b781fe35aa2f0c0c11a4506f6019861d035505a60b98175122a245c01240c19b2605a40de843301824a345c3446182e2035c50d95252a4212ec6f840c19b261adc0b481bd01821184a8044559b7a34fc25a8dc0882f01a487f41bd82d210cc6c99391018105a66c980c10c3e06f40b4864d08a906f60de816982d236120decd7b0d6e03046b88d9307e2551494787ad037a43fc06e88731b020fc4aa2817502e600940ce8417005a01f43b88773221a1f349cb94c10bc208f41fe84830166086414f4417882e36e2439c04f009a541a0dec3f10d6e55140de804f009634fa0dec38507e21adcaa2838b04fa35ec0ba81730f5a00940ce95570182364c947864d1ae21afc0de441782ea368c20b8d1b23ad1eb60608d93251e0fc435b95451af635c41c58385009201a413e87ad1b6e06f23d6c64d24dd06f668c87ad037a3794a97802d297d1eb60ba8daf1bce00ac8eb807d04321dc4059910d274d06f60ba81bd043202cc241841724761ec43da88230eee137c03e84b5005a350a20bcda31b7200aca6993a4837b1eb46d191d71b7105a66c980c102d200ac01681bd1b52119494641bd9b261adc0b4802d02ea08e468b80b282d3014435b80c11ae2364c0ba81bd02d211842528d6b01ea02cc06e8219047201f43b791a72ac6475c6a192b51bcd05a60de8051082e35ec35b8d711b2634746db81691a3201f43b791a72ac621cca909525256a37f2439c0511ae201f43b8910d1b2605d48e688730c7e0864059848309564e946f341699b2636dc0cf8d7102e605d40b8806723ea009406e83ef02d234b48e6863f1b2905a60288d7100fa1dbc8d38771221a05a46fe8d1f1bca3d9431f93a50c3a4734210847709724eb2696c4b11b293476028838b070a05c413f8d1d01ae037403e876f01b234b268ecd47082e34648e695212a4a34746de41bd9af6364c060861f1ae219c43248d4d0d421a8c24184a50956086411c80a71aa2364c25584a50c9219c40288d710d7e08f40de827b1a32475c6f28d430966282a68cc0e51a3106f66c984ab094a120c0288d711aaa03946de81bd27de43bc9d24d5580a201f48eb876f1b7203649f74d5180a23d946d480e500fa1dc43b7910d01b20ff42f091cd09661afc69e823d04f64fbc6d14d4d818219246c9867100a21adc30f8d7107160e146a680dd00fa1dbc06c86bf047a4fbc6a8926704f9354613d8d789a9b05d4056869f0155352e00c91ea9a8f18fc3238dc09a5b365491d8d789a4335c46c98175015a02ac24182190472)) (q (ReplayFast.packedGroup 6 0x379c17f83db19a90bfe17f868d2b2e4b741af83d9288a1d2275cd5711ca11a3617f868d06be565a346c68d05fe03741598d2787b23e1462281c119591a3617f8de701ba2e9c1ec868d1a4b4ca490185c500ca064a17fd5971a4a0bfc5e382bb033e03741ef8d27065e196439d81d7003201848ae82ed1d72486a8aec2bb0366089c11a8df50cfa0e32693c2bb00d60ca48af91910e9e15fc1c682272b26486a5b4d2731a450bfe69281bf28fa51d40e9806b1a4e0bfc0ea864f1d9252e45b48e0704063a9a749c077068a389a17fd517173e530c74982ff1d59349ea908d2581ba569cac282bb065a1c2c19594d122ba349c6925585ab4e0aec19581332b0a34545c59517161a0ebc0c187991a922a0aad5c6672376192c3a455a7978e5614ad38cacab530e840bd94538f2a514aad3c347297156962848586ab47345c3bf80e6ab4356840fb81eb1eb5568671181df1c41567eacf81ed03d638baacfcf7b0406388aac2c0dd02e2561415d832b29a2457615d832d0e160e3411382ed178e457490d5585978e32b4ac28c4482bf0e840af817aab0b0704ac2559d85ba0e32acdc2bd071956663e9878aa5cf0174973559781ba0acaa68c05f29a2020aacac1f91eb5564e9ad94d183625342ac8cde719a9563e02f81509a4f349c0d98666ab1b01ac8c8558ba88a51f43a45589850609f432a958780c249faac2c3471ee9449e0309126ab0700dc1794de7878a379aac0c35b1f0d55161e09544aaff01dc5e3557da1ea2f1aabdc3bf219955e60998196aaef051c1975575826a0c1aab9c00903a555c672181e31d0d379e6fb8de6aadf0e941a083caaab704d478f531782f6430c08a9316a9a300dc1754de79bce5344aad556b8eb23e62aadc3671bce5344aad556984d60cb2ab1c0771c4d556e9b295598eb23eaa447c5c50786223aaabc38705e1379e3ac80dd1bcd431e2e280b524c2064c85d86ad0dfe04cc05b90c6aa9b0e5439351ed811638da348c70d0e9d1a3606e91ec8bc71a442f1868caa4f549c57b554986de0f1a33ec5850cf9551635e86bb26c554ee86b8130aa731bc41785533a3aa3a62a97c3c10d7a09fca95c6591bf9549e1c98cad19fa0e946aa552585623e1aa90c5c5111d52e606e94b8aa2f2e2c05c8b0caa230ea474c550f834a0bcaa86c1a31345541e1e085c51a7e09bc85d55058e5243dc68b55038f1a345aa80cd7b0fc553ee108838c84ab05b485b87c304aa1f72947c395251e0f32a7cc05d010d53d63f583cca9e71bfc93054f1878602dc99450dfa1be1e72a59cbcf1ba62a8a5efd4b317bd53962678419097d538e15b87dca9a70ebc0c454d18fc61d646d054cd82e60af48665387819e4e1aa65c75924c1500e36e9402a98f0d2474f54c39d3e51d47ba54c1a1ee430aa5fc7bf0f2152e606b8b691d3d52ce6e98abca9532a8c0e08a82a93f06c48fd5487a17602448a5546180d6075aa19d0bb012e452aa17c6f505dd453e8a7838ca81f1bd417953ef8da21c6a9f4c3a906b654a468f53e3a17206226f8c5990d0a37c29f0c01f01a54f761d383a9164d4f1ea528192a78b19c411d53b988fe452a447c88f00ce4ca29dbd0b72312341a9d6c5eb25514e9e09c8162a74b0e3410886bea52701949495397870e0e2c35c5391870e0bb29c3c0cd00494e0e0c990d902a132a66548137168537ce3e387591be54e0615f86cea6e30bb4177804303714d961a08caca5d727344e4860893470af4012490787821aec35e936504de09ac85d8907071235f46bc8d391b3a0cb417e92ea920f1f8c9b189a312ae2474483833f01763a7a9b2c3c11bee1aec35e8d7b1f0e1f8c9b18957067e24729b1d0cd21e20afc304533d87824ca23e3ce0919050c068c483af0f8d095612a830103054ce685b8188a64336dc17853178da20bc26fac70b1be94c4613f926b05054c3623e847f042d4bc61e0870b0e0e1ae687886b907194bae64e80bb16854b8e1d483a516854b6e14a829b179d4b5e01f9378a53302dc9948b68a4730e9c91c528f8fd6223468c526b80ce49fa934d0dd079d49660e082931ee53e067bd8f830e263e02920c2931d3948e61d28c18a443007c06a521d857e0e32903caed1a8233d28f9c5ef0bd61c428f6c0d716d23aba8f5c38d21e20844304517781ae3a745b4cb69186e02ec5934b69817202f45b45165aa52462a8a8c20f01a9453e107914b832642ec03280d4a29342e41e3514185ae4e1a89dc041082944c600d8150a25f0a7414a8b8a9c13382466a512b894a3f52891d55324c143fe2788fd4a1df01740c84ed59c4a3dcc764c06103a538263ac83371c123a541e787eb0f1a300c6e98af69d87025c10b4e99817616e40c44e958536300a704cdf71c12379a707d2612aa602d2704c3671b421f8a702c23b1c070b5c1c64dfd8b8a0f0c3a74dfb8d7a18226fbc29d178d37d638386089be70d6c7d54df1899651826f5c211273d37a63f983ca9bcf0acc7cc4de3816e42ea6efc0b9026a060a6eec6bb273d376e1dd838c9bb300fc9b14dd7827616dc0c34dd58b0212ba6e9c59d2105373e1ab83ce8daf1b5c42c4dcd80ee05926e2c2b705dd1dce21d87729b87038c9884dc18c7a54ca6dfc5b1290d36f632d92da9b7710ec9714db98c764e0a443c441110d36d61da8d1c8f5b186c3d64db3852a53ea6d8c0512a91) (q (ReplayFast.packedGroup 6 0x510602e8082a7eb170c0cb5367856e0aec3ee83ab191515c62da8817106213042b88538a5b74b6c9b2c35b2a49327664e815f01ba0ac4a8e512f81ba057c1588be9225e560299cd0cb07994c5e0049214a40f432c86151f9857655da87ac4851add2e2e03b8b8aa18f0ed485d50018b4a12ba759c11d2b513a4e1ae81649c17170c0a38196993b51cc64e4d77873a350c9034c9d8da2348464e8d149a43057c6014c9d95ee53046e94c47a97e088261bc1f9204530667058ecd03ee3aca586ce471c7207e4726425597922dec5418b0d0e3e0e7c10482551ba52f7e6238c19164e52cc61b83ad2a652d0e6578bdf168632743c583af0b724ce212ac2550f153336acf8e271eea07bc7d04b9f973e2f3e147829316f52e7e5c58299179d1a3e2e290d68cd3192433440eb817a03aa2f3d0dd0795178e38082e189f2070e2db8d2082bf178c11b85e305120b8419b8b9f02be1c9410c82c7200208f41b382f50fc615e46c9873905ce1bc437782e51aa635dc30b802f035e1e8c3d380d910ce3a4c1e787eb0f1a3334241868f0bce19bc6ca826b237635e49b381c2999b03748fc8ccd006a43d45414e939d262b2a800d3650bc53fc69fa81669f2b165ca904ccd8726565c2cb92068bc7178c1708b9f199a19fc06093489bef37dc66a4ccd8bc608341708b9f02be2ed41dc83668bc7178c5cf90c71af60b841b382bb077a08c41c64aed806e4d82344cff11595178e5cf90c705c20cdc0af8ccd0bc643a439c8f950b12169c1e787eb0fda1e343c4959715062bb403b8e2502ce158c233850f1f11178e5cf90c705c20d9c17a8f9102be1c9410c82c701ba0b9c37486ef05ca3b9c7ae802f0c2e06bc3d187a701b2219c7c88f5d0c2e08ec10882190bc61a2424185e70cde47f47c98011006a47847128f7303c2013c0e34ccd85c22e7c0af80dd174e2b2c03b8e251fe21ce42d38ccd023a530c01a93171dcd3fc617386f11dce3a4e08e8ccc9c7738ec80094411cb538ee71d81ef03f63fc2483d3612986018419a42e182be2e7cac994d11afa1c9410c82c72ae23a4c2418b8721d21a7c3778fa30782433416f82e11ebe3ba430b802f035e1e9c433868f0cde3e943a0873b120d3a4e7499593173e5344ab88d7d0fc60a24a9355978726548490355939d264d965cf9596a2bb4d948ae555f8b2e0e4ca90c11d02fd54060f18f749d272e7c06e95212abe564c74987e32a0235f469181fd06b62e9a749c0dd2a42557cac98b9f1d264d946fb8f869d272e9c7498c8aab270834a61959180ba018413e558589e23e32ab8cb9f19a9557e1e09520aab70e1c16f823aaa77498405a85c50ca254eaa90cb9f2a3b431ca8dcf8729a30d6c8aec35d174d431e8978ba7052630926efcd0d15ee0d242cb816727ea05e25cfc15f173e349e3a99434976b381411d857905ca1ce25cfc15f0ea6349c5c594d106be2e7c1d5833702be46545c38bbd176a164c8ff828907a62a0c08e81790f1642dc3e187d31bbe431c5864d27a9a20d7c8ae83d307b2562ca68915d06be349a8aec15f0ea645741f055179cbe40940f090049c7738ec0f18e44aa0b0474869515da9a20f548ae8f98a9a351cc0af53638022008c0955329876a0f7a98bc0150255482e377869b0e65458e00981d2a2bb0a4c6224de7874235026e4c1fd0402079c8154bb9a1de1e6a0afcde702be0edc66a417b874205ea0afcde702be3352346ce8703ea390a0afcdc922ba057c06e868d0caa073c8fa848e8d1b057c1518dc901ba1a341af915d041a345493f9311003201849058bb923765514a8e8d229b93057c8ae82a3262d34c68b1926b031d34a66e48d311a5207fc695531782e20834a9787e327a249ac03581909cf310dc73c515da2ba057c151815f041a09f487c80dd0d761af48fa8019178e4c5c0d991a5250608ea98bd0f92376546c9b1520b8012004c0d9823b0d3a02b25dccb0d173e2a0c5dc83ad1d32540c3cc51a99ca2397c0f48e86a2bb1a340af820d054605c4a9790cd1c0a0b5c94191a5178d1a368b6815e85ff0aec195415f9bce0bfc346815f19aa3b560df835f1d92074ca3a806b2a4246a48ae8ed51d3a01dca8b51f180f20592877c78902c9057e0af95909787017c877495787424c5a2bdc3a10b3a5412117c22f0719057e34682ff02be255c1af8bc3188a45742bd805d1d3a545c05c925916852f0e02f8065178543d603b8d2292af0d7c87a80dd2416530c4ab91a9971630645938077026a38522bdc57b22ba2e7caad8b0ca1eb0374915814b0106006c0688bc3988a255e2bd915d2a2e3a720afc15f123b17140c6457b852643d20c6c19300ca42ea0afc0dd29a206340b8895729f60bfc346835f123a0cdc68a81330af624d45c58aa3234a01dc0af8115023a0bc461d86f30dd64aac304864b1bf915ee0c6895702e20bfc346835f123a0cdc68a80dd265243c41c68bc3001a15ea5e1c20f23e2529408482f10da245747b98e251eba07845cf8a83178646a4861532981ba530a2bdc1510b8650ca0c6c95702e20bfc346835f123a06c4171838d23e20634089857b032506360c69328a29f3dcc74e82531f2506360c680dd12ae05c48a749578d1a0d7c06e82bd12ae5346901818e92af03740a889378b86521a48ec93712ae496448e54c3806a020aa5cd1bb2abd45761498bc68d1b) (ReplayFast.packedGroup 6 0x56d47cc483f874a20faadac3c30b8a037499d818d2b6a480aafac31d06c909660e082590fb20c223e3c00b0f8d57ce005800901a557c6a80958eabdf00e404155ed8036005406851bda1ae46f2954c649255157ae0ef8f64abd3352c00f80d09c1705c470555e78b825202aeed5dd19a91b3636682c4a88f0eb4a2355e5a6121e8aaf1c7d904b14f1e2e193c6ab6704d4ad9436186c23eaaaf0c1ef2049577e08e8ef8abbb0d3c64142d5871e0b52aedc7e91aed4ee61ca8728847f08fc182457d8afa4ee2aecc12121a50e5e10483970ec155d615c833b2ae952b6abc94ad061143ce1cc90f2907f0ce441f510187324404a0855d7817234e2aeac01d002e0342ae9c7010e35574634a869b1be954ee1e1817121e254eaae7c11b02c5573600d801501a9572e19d8306aa771cdc34a953aab9316942c384990a5d571ea8187eaa95f0ae4a5755c589e63f52a57c339295d570e00d80ac87371b8c2ca8121073557061a685e71b5156fe23b84cb098144060919100ab7b04b408e8ee8ab7756d47cc55b9826e058aadbc0bb1b5556d605a826f2675504e33f87369c1743c4a094691877a1a42165c3bb1c1508861658220ab670eb43e990b7060a060c0df80b704f932be657878ea1e743cc3f595b1869e0f2a9e0c27527814fe631593f8ab5f0b041c655ad841a08ecad4c03f2b4f18940dd559783f641129fcc03903750dde14c95a284bb16749fc425984ba0ddc12c483faafa20faac9c59d1b515606327926aaafb52b41e354118732165ca085579874a0f2aabbc0370251375e1d68dd6aa4b1e340bf536b808e4daaa23c13b0b6e0c1ca238186aa3b0ecc15183dca203440416a5501801a005404152f18b3a0e6a5f4c23b04ab00fc9bd418f803a003c056415faa023e82049c09304aa0ee415d818f02be0374a8e835f17d20ad46bd838d042654942d492f10e7202ac6db803d05e14bc61dc82bb1af60e3410990f10dd21bbca9380ab25e21ae46fd8009039a0a046fe91f4aa4b03740af80b0a62f00fc01e82ea9bbf0384712425584aa057c5f480dd06ce4c5a12ac15f2aee063c12a80dd016252fc2d48ddf2a4a1cd26efc18f0de2377aabbd473031d088e1c882229bf71aec6fd40e781ce32b26efcddf195955c6004812a95272a4c39c556ba3262e2aab1c28304fe019c8fa5533802600240574ddf95ee55fc686811d1bbd549e00f80110155382637885a70e7137ce01a9332831f024c704815f2676063c5f48d3f04de55aa0c7ce09012637cc0af80dd04aa063c94e952587b255f294ed33b077e54941f0418f877e063a6f9cd15058e037494e8df3253a3352a92c26f0169546e2798f9ea53b024c70483bf02e20f6ca8d82bb253a4ceaa8dc0931c120efc1ed81710b8a4cec0ca819304c609bc1c68dfd057a4a220c7d4c3019e017c0c754c1971600e41754e099a2a0374a608e092982057c5f480dd056a546aa90c4331add5306a60835f2a3b057c06e8bc706ba52fcab154c1995a057c12a80e6a62f457415a8f86a533037405852598bee199a073d57f01cd3b960f68e509d2b0e941e340e796ee341c1d681350176039a70dc6250c420bca5f4ce951dca2fa25b9c139026a2dca073c0e71c36060a8bbc5fd0bea1c428a6c7890f353b9614c8ba69dab06840cf827e973f17043a74b8b85d6311c0dc4b7b8bea1a8a541c143027a00923ddc2250d1301ac13e42af875a3a62155c03d007e0bca12acbc70532300a112c28304fa195493f409382be08945cf80dd04aa0d7c15582af057635ec1de838d016252fc77280930b52389439c821701562dec5c58a8305ca1bc437786890bea00243c9866703ae165c8d28bbc855f057c1128b9f01ba09541af82ab058e1eec71294c3178645da12ac22506ce09540af80dd0ea60edc15783e0993b16948a64bdf801602125a1ce2f1c46078c710425582be037412a82b102be2e7c06e92db19391f1e00480d48f7703743e387ba84ab057c5cf83b71daa037494c94bf24b24cec7038bdf168601dc1d58254a4b34c5c93d4ed5876e08940af8b9f01ba52fc7128b8b195a3b5492c8bc6a783025c9e04a8380ee2a0aa5fd4c3006a004c0554b7b80ee2deaa09c5a922ea1a4ca9d5371816e55e29b3cbc301094d963c69082a5b71714897c3c3290d376e38094129aff141c2c34d7787220f32690c79b195f1e240b14c9d81ba45da623c2eb0c5e0bba602c3bb06592f3e15d8dda979342dc6d54a9385da18ac9b847c1873e508a3ddc07717911da6986838c844b057c06e822515262a8c1478c0528e62f3a1bfc037025508965e78c9d02be05ac6578d211aee35fc1ce82090f76311c15b912f0e7219fc11287c10f7e1da4841856b26ce0e9c1bf512f81ba16a40584d7f995e44ba6bbc295051e2fa2690ccaf02be037496d8c24995f2f3c3a9815f188a2f3c64e91950e661cd433f85a918060e7414782091aee52fc1124c05a6ca2b2a5e7caf702d632740af8c45179e3484602839d0412311c3dd82b7057635fc6574d2182be31145e78c9d1a420824a6082bb188d52ce032814a9aff0eac1a48d7f0fb91eee1ce878b0f7605dca598220988f0e7417682ef034a0454623550f86ba01dc0b354e384120882a60c209073a057c5e7816b0e3e374c3c587910f7e08840d28cad05da0eaca714c47988e05daa59c1152a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x46c53f4a799726047453c56db80c24b02b6cc04b01c2111c03e56d78cc22c3ab66c1f52d995b568a396d3814e355ab68c4d3099a33c2b67d6cf1f1e07e47c356cf83ea07c47d056cdad9607e482156cba0d607c482b53db886a4f6c87a446988d2188c8d056c98c2607d46dc4ce9978e198467456c780660ffab3fc5a32cfd52c60238d5d29615b1629880dd1e6543861d090e12a5948360f7863d01ca4832b61c1ef009e17823fcc7f92d295b0602a84b326315afe17a853111f120d623b859310694e8e02193a2ad7b00b49a846d790ca1b5c34356578a4e595ab5dc80108395ae6308844524e15ade3898fe2a41b198c9069694a6074c0c8f356b5807e08ccb59c0f324115ac631e804f10ba2ebe06c91a7175e4992b57c54d1c9154d624286152a6a138ab56c21d03555aae02981e9048a1782b06c0612c195aa63ca8de6ad4f17649dd530785ba4c1ab52c435090a185420f800107f95a8e5088a0d052e2902b50c3d90559178631e85e09eb72d0c0fd81ef1eb5092e1d4838f05720f1c12587e8ad3f04746578f94a3070ea42d99182ac170ee4b05569d81761344af6569b903634f2b4cc5bf076a064ab4bc02d0c2a0ffa12ac2e504a94e9686693a4aa7f00aca9f5695809e079c03e569384664b5a8f3c64723cd533e95a94cf11115a4631f875aad1f3d7c7ba81e11c4d06be01981aead1b503435f50dda1ba05eab45cbfd0d0a33dab44d689148e134c526568989b2135c66c568783fa07dc801568580c2075a500c079140155c600a9570ad072ec403c8a0ca91352240bc53c7876a4f1ab40c135075a4242b3fc7570e6959f60bd91d5030d59ee3ab83e0aa9b2204aa65679879659de8bf85d0aceb19342145673a9322772b38c59113cd4e7e349939eacdf1a643768738ab630e3cad8566d8ea6463aa2ad42d0dc65152b35c06722bd59a62cd81789b8701546e1488783d2221a5f6c39317d937ce07e8df29bbb08546ee47ad805e1eb2a53c399294d517e0158f64a7d707bc9f553b18b46517a799c0651e653b5601993b09a373b5468d4ebd886a3af2980c065260135561ce8d549aa30e4c6a8566783ea077481a564f8a9a593ab32c39f0e4d598e0ff81fd03e238fa5f6c39d17d9598600980090165597e72c81e1204159763119638acb7149c80056598c5a1052b2bc52505dd595605c942ea1ef43dca3156538752347a375c06b241d1b3e15f86eb0d9d46ae1d491aaa9a702e4a695651889a1582b27c06d085d588e009800901551e5e3cb85ce831316cc3c5878d216e212c0c480e30b9d44ee255913a9bbf377cb118e0701ca3a92b15d62b0a5d59361c082ecac9717448bf83ceac930afc8fb5647821a04aab22c1dd03e6392a589c19d1625527ea4f823aac8711cc1f784050c11025e04b838cac830e1c15d931097db0e845f6563f801a0af40928b8aa19f140c867563d80f60592b1dce251f1e07bc7b94521857e14825e7c171179d408e6a4884a9b93372481156398082104ab0ec39302f92c4e0d0823a95f72c4c57d829d2c392bee57d89eaac6f19fc06056359cb207ac81052378c4e48dc35456338c42189417656318c46104ab17d0b91aed58b608e816295b716442c6858b15b54816a4e87389b93372490281e903fe391a902cdc91c9a07947334659875e42420edc659240a076ab15d14705e558a62d9876b03094c5e98b80b297932f244245627814a0092867c2bd219d58961d78b84a5bb4b74b0c8366ac47377c06f80e31c5958867e58fd10e323e7ab0fc58f0b221634571561d93da0a5c58945218dd647da0afc15f1ebd146629085188aa337f41e185510325586e2c785910b162bc2616cd19185958661de874eac2f1c7c3bd56158c52103289dc6292275584e01b82f0868f0d1c1ac8343160158461c98391072a2a5ab07c0632c1b00e404347978f2e061a6efce9d1bbe3e32848c5b32122061a9f1c3a927c5582e6fa874ea6970aec9a54ff78b5e1732586cff72c1a582c0f181fb161958367fb820303da2c32b05ce3d03de3fca7fbcff72c16077c0fb8b0cac1740ac0f08e669fef402c7fb81eb1c7d58262a78192a047582480e902304063912b04d6091cb607b4729560983de07ac82256078bee14228fec6250c4247f411d803d2aad0bfe032806705fd2bee14d8afaac0b44349384cc18b1e16346605603a16e462a4d1d0f113460e32b00c063020957fe12482451efd57f686583ceabf317dc2f586f4a7df0cdc9f75339872a4ce4aa649ef93de57e4afdc295053a2bf24f7c9ef13ea0a444f555f9963e0a4c58155f79a320e5487055ed8b660ea4abfc5cf0f2e0622a41c091006a02ba589cb0316260a644fa542f875e53221a3cb03068e2cf258ec3a722ae35dc58e54138b660ea4a4152f185de1b1c623cc47285d4b2e3f385d0a263004c898424b875e05b41254e0b8786382a68ec3b71a39095e145820904ad35c62bc94131ae144061d883e09bef169c8c3873497731b8488047dd826e348468f434b8dbe4bc2125d0b70fa61f740c1824b0609039e04992cb01ce37dc5e38cd516ee320c683838f06960ea48a48e9881cf0edc1f092cb17720a240734ca9871a0c3413e4bb9a596463ca0f83372afe2ddc6838d11017636ac09b8bb896e72dcc65455e986920592adad5d52bd21822a59d5ed29654b2eada92cb1bee) (ReplayFast.packedGroup 6 0xe327f6c9c3139a16444764c37a6ca212a453d1d1114e07c40fa81dd2055229e45381df186d39be2fc85ff0c0617c4ada83e507e23fa47e488af1d5d1d261db8748925b24b44e189cd11da26a42c885b1291923f61f288fd096239662598eaa9c9b39640f88e649a4f01448eb49c387ca15a2499c43b088e39ba47ec3e507e23ef475184b51f8522be25d88fd126602e445749b79eca5914b2f49a1a8b61cd24cec1f303ba07d472648bfa59a434208bc1171fd922ce7f98ffd03ce38f2453d01d03c6411244fc3930af65b9445f88a7206e156444f93e91165265e8a49652924f406c0f48ffa91bf3edca53474181965bda1f2c741139a0f94b7183e50e8223b446f89cd124e029c4b7d72512c316442e6884b0f1a05f41ce892c924f0f943a0973111bf5c244e647418e8223b2468c9a1133a23f44b0835b026e24023a0c3e50e8217e42f888d1130a1994b7848d1921a008c00c855b0ab24d8c4db814d13860474b7d43e592de349c00883f307de007c1f280ab016613a499143e587ca25bc69389cd125a27541f789970b525d047dd88df1309231e46388d121561c5483b48d18e261c6483d48c7a0f242b438b90a88e831a3c2ff85f90022007cb4696f487cb25bca938d270e8244ac2ed89cd0eb2169c2d485d110961e3446888c711da368c1f290b2918f231c493811d2165265e2e8884b0f1a23b46d1899691a323444928da312bd44ae008801f21ae02ccba09739130925bea938d270bfe17c433f86a32e6a1a3c89587410ea2435c4e680c1051223b44b79183121944ae69385ff0be244ac35257358bfe17c4b9a86a4a5134a240c95527aa4e1d4c4eac8ed0af62752a93cd272a4e17fc2fc973eae8300441f983ef003e12bc27380aaae7f506435f57318bfe17e4b98573d874e0f32693d6e10bfe17e435f89cd11da16442bd85d113aa212c3c6817d0726349c4b748cd8bfe17c43528e091199471e8e381d922d9436e1f983ef07ea146c28c90daae770474b3457398bf217c41f883ef0cca5372b9bc2a3238d5cd62d486a2ae6749148f357318d7e5cbe065933aae5b1644b90572baca642e4a5d5729826e3cc24e3c137138d254eb7883f107de3ebc7de84371f9524061c9969e91e724044a9813711e5460e2c8839323055c9e1f788df1f7524fe4d69189119323242bd893ead9b15ec4e34e71887e39c27f8cf95023a3fc2b65c4330ac5250e8bf83ca924713242e7468f82e21a3a489d6cd2d9523364a189231b462332462c9131189509ea13884aae4b16c42d988fcae4702f4adf57218b965c7e40d94a687c70ef42e2819324c20c741f1571d86be0f7a489c57b12255c6e1db838cae335044a1e85148603082405f8300ae2f13c47e857158ea60f8ab89c20d25d95c463a99194ae1f432ca5d4ec186be3b02b86c5c10aa55b7635f8dfca513008c00c831d25114b862e28586a35b0fbc1fa86f121b7169c29749bd9f3a389c21f8fa0931f10e4717497f872a436a472c2bb06be0bba46ac3952add0cae15d835f07620caa287c4c9108d045e08b88d52dba143c4bf88df87e23f248d684371fb92356011801102563be208bc023002204ac08b8ef9113704744db44798a1e26da1f2c11d131d045eb8689bd0b52168c0118011025616241f7889b11be239446a87330cfe3be4287811f022e0f9484484c911b10f961f783f1210210cc1f284c708d611b42e8908d1cee212c31d80511022121c23b847925c126f61f78fbb0046004409589bd2e1e237a4dec023002204ac2bd89bd2e1f143c77c570d9b42435a471c8e3026e2312b85ce3703c23e12b47d5bf102e1e2aad0d5a12d1d5c2645d84d11351522608e9488ae0f04cc0ab8197016e03a2b81c0d5267540de2d183f307ea5c0a765c0d3091d3b1e76584bb09623b1a765d03709663b2ab81c1712e054f5e1da93d6a38f0ecc8e353e180324f82b56c6172d595c1610e81bcae0716fc2c35701897626a2480c13502722402b7fc5c10b0d5bf62d983ad0f2d5bee09b8ee2adf316a44ea49ad935a15ec46c532fa65e559a7f0c6dd1fc15bde1df90baadeb168405656ed8af623b2b72c3f12dda5b946c284352dc15b96b7596e4ade7176c2c356e5adca5b82b76c3ef2dd915eeb7983ef07e23eb42bd91ad1f6210fc71484332de95bce2bd91ad08665bcc21c84371c5e5bd600c801101115bce2bd91ad08660fc400c80111f7e11140448e2aade30fc41f796f11f5a10ec7d856f1886a11047df56e587e20fbc7dd84351f9146b621985f90be2199273cc4451cf143de87b8da28af746b4b72857b2dc35b846c596eb1fa95bbe1538f3aadd30aec1af8d48a35b15ec68b8fb78f1a212c2e849b1a59622522bdc9850af646b41f78fb72dd226c4b76cfbb1b025bae2ed85d721ad5ba68d6855b2dcb17fc2fc85f10c064baa7dbc7250be2180c28586f51f6d52863c7882b0a253ede1f786dd1f6d46b62ce950310963accb72499386b646b22bdc985098e16742bd8eb32942264cb7296e7aa06212ab72c5cd2dca16c42ab899ca943131c2ad96e7131d264e4d889930b4a5282b72d6e50b995b9e2d094a0adcb16c42d789a0adc726a426489968af712142bd56e18bba3684b6fc5d50bb2435aa50d4a10cfe15eab6ec3ef1f75100628784008ff3184422287f924e14bb618992eca9cf17aca734a7f8242)) (q (ReplayFast.packedGroup 6 0x39be07a92089cd34d2c3884dfb808244ec20a862d0e7137de3398df5812a1202008c011217935e6008960a9aa700449e34d1b802247aa5cfc01124092e3e008950c934700444d14a83802237da53fc0112ba129e60088a8293ab00446fd49cd80224e1a4e3c0112a891ae600886b8938700449cb49a9802237d24c4c0111a35261600894ea861700441854973802252924b7c0112939259e008945092cb0044a21496180224c024afc01123c125760089186908700444214131802204c2304c0110c110096008802492a7110c87a494d87d25a424a0c63d009e07dc4a08349038d250630981f700564df249fc2372d6524f621d930f2d8124b62598cde924b03e4a7c492180c64bfa0ccc0e103312466021936e921b1654a2a48fd8076103a47ac109006e246a479c03d1da923b66428bd90d0a31ca471c61f0d452366327958691a3013ca9f48cf8b623532466c63b27cd22be0728da4914b1854019821d29690f4626883d083130ea41c9859102fa1e340c494f4913f0d34b95489d823a05e244dc3b7173d21ee1c382ea9027004404f96268efb3c848cd8e268e7b0d541ad8b8e8d1f29fc53c4665852e2fca150c0110541000e3be80032399181e016950900f917e600692288be35b4466c44d389a6132466f457bac7615ec71781e71ef515ee10081e91c450fce1ac83e5853a0f3a08bc29b1aed034e3f9801f872655ba00cc82b1025004600889cd2dc215ec00889cd022e22bc00c801f098e0f942ad855913aa40dc06983f28af700444e68117115e229444f889c87cb261426789a8802300444764023875236fa008c11700460044457857b0b22212c3c6908307ca24944b994a7128246b470481150d3e59a44af43e590aa1fcc00885c707260f941ad94bb1219008eb8485d08023226c008859121661e3442585cd0b6226a2008c5c70046004409588af022e15ec00f8965023a354c2ae85c121ae5be405645e5a686212a23cc20d054a0a0a1f2c8af07ca02d434785a70eb10fd61df940487e3170c3a043ef8b7a1d1a08bc11707ea27341f796ed2dc22624263947e87df0fd44e685f9022e17c433283f107de254ca6e96de87eb17e408b85f10cca171c1fa96cb0ac222bc1f883ef2e4e53743ac85c121b50fd608b898487e723f446888d8822f045c1f988af139a0fd43ac846d086611e4b7180a70b5223b4347896e88f30f941f88fcf1f7a11e407b97011d4911e61f78faf0bf217c43338fcb0c22362c1f88fbd07ca3f3c00c80111f1a11e4a77872b0e5e24847bc8fd121ae1c4c0fa936d0e7a3dba23cc3e507e23f3c7de8f8d1f9a03c4a678ea487eb0fcc1f283f11fd23f24236892d1fa90fce08b83f307ea11e47d585e5119d11e6457802300220fbc39e87590c0e3e6c6be90d70b4e1cb40958fa708f23ba2303c8af0eb21cf400c88cd06b60d244a6870d12ce15742d391ad0d1e435c90788f5026e35922f2c5f90be2006400886672b3e486c0eb81b926da0a9469443f5822e0fcc21983f505ea0f941f8802300320fbc6fe83bd0e9e17040a6939d0c0e23347cd8f9d1c4e3c84436887b0aba200c2f2850b2c092336457835b06aa2502303c0230032053471a85ff1f510fd61f983e5004600641fa8e351f5237f40a585ff82b63cba1fac3e5004600641fa8dfd02950fd61f985ff07ca37f41fa88f31e4211ac38b8f2887eb0fc41fa970c8bff045c1f985ff0c0d23160ad8faa8c0f38b4793860382b63e7a2ffc9cd07ca5b8c6fe80a72e4a2584476411789d651fc2ac855b0be2180c37a85ff0b7a045a2ffd6eb004600640b8814d2dda23144e38d6487e70fc41f785f90be2199c23984e709d60fcc00c8011119e368471b8fdd03f608040f78f711f324e2c7c243f3915e2734263836707ca1d641de85d110961e341f985750b4e1d3c386855c87e722bc1b383bd127a1d642fc85f10cce0da415d82c707ca008c00c83f30e9e15fc2e0814d0aba0cd49e888cc87e722bc4e6836706d2181c2ff85f90be20fcc96f873d063a1c348de855d1af2363c6b28d23235a238c0f781152166246249ec3e5078639a2496c4b11351233e21980dd07ca0fc41f78fe91f763f2471b802d00a201f443b87771faa218423592c71fb9232605b90a8915f3fb44e189cd11920f9445785ad0b66403446248af919222bc3a988c5115e1d4c49e89c3139a173c42490b7076e23241f29681125a02dc73785c10e9e1c344ae857b119d24b649683e5091e24fa737d6291b565b3447148af925a347445749ad8a663e2a49ec8af125a270c4e680a72dc523261da892d115e0aa41ed83e51cd122ee2e2900c915f22ec457933b07ca22bc0b88dfd1192006491048c9925a0f942fc8019041a42b4190927e915f24b41f28019003e3b2c4e188c9139a0f9449e88af1cde40344d688c49cdf1cf473748af8bf217fc30185f12b6a0f941f88fc71d5a22bc7f348c9938627341f286ff21f245243a48753118a23244d6c9ad075e36fa801c3b12005452637f83e51bf944ae1af9158a1f31bfc1f28dfd07ca24b49f0848ea15b0ecc15190f8a1573e0c7f382531d5942a6aff914ea0f704d4b7e507986be51ca806c75322f1400e1af939c9cd317149448dfc9cbb3974801900d03fa390272ece5d1cd207cc8234e5dad0e07c472e502b9d7207840fd903c9ffb5c2c7b84ff3861e) (q (ReplayFast.packedGroup 6 0x71cb5f91e6a3bf039488dc8d123be453a884c0f5016121a631b80e5088e21dc4318fc7009a446c79746d7840638d2359c7191f510016242866f0c6e110430883e709621accb5293511ade0fe4401800500623dbc36b8ef7279e3faa359c4b10cde1fdc43486b285bf4cb47f38fa903f23dbc01c94e91fc6119c2368fb91fa6121438c8feb279e4dec16f8ef7298200c410c935122120c5aa6ac15d29a7436c77b54cf812a12548b848818b1e1b7c44087f4a95f1044209849d893a12448e9549d85ca4deaa07c00d001205429c2c03927094e9e2ee846b0ac1459e3249166a70705cc4b35253ad36529a913c3a92b61244e4898f64a4430ee4106827d0396259c0b995ae9fdb0f043a542c387720e1c1618282913f17147f645e3875a178a2f8c38f113d134e26985f0913b165c44e51ad82e255ea200c03108010c5e30683169cf3110473c514f809e453a895c3b12255437e23896da9eb710ecb604e9b8b5259ba0d7c61d035d37de1c98d4093870e0c4e14deb893637da6edc6971bd535c622b92fa920f00d44834d3b831a4e0a654c3b919510bde1b682f697930e04b20483f871e20fa589c38f295d29f61a48dda937f0d249d349b98b6a53922a8c5c50aa126ce1d6957492d319ac319495b8b8245a498d9208926b1704904874a802f005c49a49558b222a124a3c3b71285005e4878589002e251c4a5c3b70b82250a4a3cbc512522eea4a1c7532442403249ac59114f60ea46df8a7c926313445dd41178752045a494c4d101762f242e84011a4a6004499d490f8b1e2f2a481c9430b9923c61d4962483471d448d641a18342068cb8d48c18b661732459c13b1e611cfe30e90f8831f015c91d8fe7244e3f620b4d4d5123d03460ee81f5207902b645981dd03e6391a055c8b7002f06840558017077e068c0b8838c802f23a400b81690312242200bc01712d502ae00b896b12720e9c055818f002e0374056893901a2240c46040d181ba57540d081a3017234e474e8eaf01a20e320b4c18f0bf618142f9860125d502ae06e949c802f005c0b480dd003b003c00e80aa82d30ecc1518b12802f0edc3a990f101ba1cfcaea800f002e35c40b495d711e103ae26880ea916b24c4484474387323502056c00f003a0a2449494cf01591cfe0b88f5a831f03743a8818e81a3243c3a183d70512067c00b801d07821cfc1de80d11212252c4b4893512aa22d485580b90686024c69d8e9b128e0c0c125494b916e252c26889a4929722dc49c95090172437a481c393079a1fa43f590b70f1a05f42b28591120624d4a6988b4921f17ec2f9819f033a03f448f86671685236e1c9859b02fd232e1ec8f848043003c01088db0aaa04ac48788cb0aaa252c2f986050dea3bd2487c8e9121e26cc46d490f91b615544dc833711d2243c4ad49b98be6003c0108605033a04aca07495b8bce26e2487c3a9074a243caa2895a9367155475989b291b723a446d89be927b12cc49e49bf86b60e4c4df972b121157462df8192ab97165436e954cab830e541a7970f0fe9567e8838ff6a19716c48c0439ba1960dd41cd555d8b66462a903d2070795236e0b888da8bc704ec2f145e78726179aaa2c3bb033e068c0a3955caa7f16c42e65457a8ae0302a94c5b32a4f163c2e64945826a5a7a46dc3c321e1232e46588db128954361e58885910a1c72494c96b125222daa84c5b329a553d628b928aa8b717ec2f986669297252c36f945aa9df07a471f54eb88821d7aa6ec8b31ca6078480e54d58bf617cc0cf819d0cce4692589c1a103462c4cb1b838ca99f1a7c5894f5b876a43c246dc11b11b530160cf80170042068c0a68c0502a12d0e7ad8b431ef607847b34929853624a2498c931116d432ea1690cb2b61232e08e8121119552d62db81372399063e007801d01562e1c0c754a587325702a4ec017003a5c0a498c0b9017624c28bfd17f079d523669c90f09297252c37089b8a8b71b744a254558572572a295c9a90a5547de38685c123ee27548b454518c9a4b22a21ca47280b13642668a50a7c313445fc49858b1e2be2141c283130a09f29e8d38704494f1e2688b6aa73f296c9cbc4c914a14e1e009800901594df6657817a864f0ed42df818d2d32357c0b8946b0eae59ec1ef83271fe5431609d833d0e020eb4862536faa52061a9b2c59b1aa14d8e38f85950ef54d662df8ecaa6875a3c6a044c38b6a133c20c84c2a63708549cf52ff874e4bfa987c13721214c0614a80eaa5ff5cbc60d52cda1724622944c35b297548a614691b0a2231884888522182621d2a008c0c30021482638487050c1145fe8bf85cca30f5a6486d8d5ea1a7434c8c38d1ea40b0d6cb4f51eb8b7a1d541db874aa3c317043a351d188da38da8e6c3a91a4334840c351cb86b646f61ca972aa35b16f42d1874b02621d328cdc39306b6179e2f38f948247165c091971885c304dc170518790561e6a8c1c02b01ca10f48e548018c8e53b44009694a29f079c91d51498876136c8e79318a1f300b4221804f29a9436e048803d00211aa614d9269210504c632887370ce204c2185c30b0ce21b9c3544d59805e44348a28d592d8d435e01786632636217c09093589a6b012c69a50bd80d244d2854cfd31d5a038471a50378b1617327f6c3c321b13e9e1ca942321962352765c5a109d2177a3cbc5b30f2d) (ReplayFast.packedGroup 6 0x6ec8a083d31dee10b471a8467176110b60ab8367062a3cba185d0a910c5074e31e86371f063f9c037919081ab44a47c1400383a63dbc185846700063ab402e80470111025e06a818b012d0c2e0e98f6f00063ab493e8fdb1dee367471a80290616118c7e3842d0866111c9df91471fa6147c24893bb217910b67c18e351fb6128c225842d0ca63f9a251ce351f063f6c7e9920d0c1a3f8c11c8d5688c738d41858f8324fa3f6c1008ef7005210fc2318fd3262648347f3860f0c1a3fac7f184311fdd118e0e993b31edd10b6027804721c618347f184ab047239ba185d27d1fb63bdc01481d31ede10b47f1830b1f8e536c07293b31fa50c2e93e8fdb08c63f9c0018ead1dee196c225830b1fa5118e00192331d59112e2259222885b000c756842d1fce117613d9550885b49f47ed81d31ede011c77b842d06170804014844701ca21dc0ab8fc71e5e05748858fa883a7000c756927d1fb63bdc01780f90c2607d47c181d31c6a18d47f1862908ba217c8a288510f5a08647f58041095644ec737830b1fa621a47f3445d9c6a3f6c0fa846308ba3f1a231c0f91f063f6c0fa865b08c6128c32d827b24dd18d671a80f91f063f6c0fa802f2d5a451442f845d1f8e196c23193e70c6e48cc7f344638866488a22ec43f1199074e07c8f831fb607d401d81d3228a217c22e8fc70c765b249f38fd30866249222ec06726ed074e0fa88512d5a08647f184ab2461000e93e8fdb00063dbc30981f503a6117471a845108c63f1c7e98f5b247a36e2251d2c51fcd074e0018f6f01f23e0c93e8fdb1dee00bc0e9823d04923f9c8ed8e3508bb037c93e8fdb00063dbc77b80f91f06055c6d28f2f1ace3f1a0e9c1d31c6a037c5d781f52d5a08743e5429fa2523f1a0e9c03b01f23e0c0fa928d1fc65ab410e87a70f9a0a7c06e9332800702dc93e8fdb1dee18c40018001005238d40e98631008e367403094b11b6e4db47e38fe30caa3f9c25d8889094621bc21988072631000e318804724fa3f6c6ce80031c6a117403094b126da3f1c32a80551fce12ec2518433263220144358db711123f8a251d6d52c1911760018e350c6202dc93e8fdb03a73e0c1228d630f6a201c0e98fc71eb63f4c231888283a749f47ed8f8303d20a24490865305022e32001c631008e49f47ed8ef71b3a037c100815d02ae3ea479780031f06358c3da87772db25a547e98433087e52bc7e385451c91000e18c910b00d6074c93f8fc7047a18d432a843f000612ec7f3442da9c23f4a0ccc43d033110ae2a68f2e843f055c77b4087a3763f9a042c0f91f2e0104079821f1c6a01740428433010d021602e80f91f2e03cc02081e30c7a184c331885d26fe3f1c2288084843f03e47cb80f301221c847f181e30c2602dc6cd8d9f0056111c6e096c310be217411e914501b221440d6821f04364fac3b98fc700d2480a0c7c7191fd503e62518e35031e3ab407880f91f72128c71a86c51f8e00ec22880630109063e2518e350d8a3f1c07c8fb9085a3f6c31c8fd308a207741228d6301c61ec43e6928d053e08747f140f9894638d44528ead08563f4c07c818e8857229475684a31c6a1b147e381dd08563f9c97c843308ba4dcc7ed442b914a3ab42518e3503ba190421580f1269e48947ed442b8d8a3f1c2518e3500c610cc220913d1fb5063e4528ead0066128c71a86c51f8e07749c98d711fb63b5442887a301b2063c2158f2e9dab086410e8fe3094a520a452c4a31c6a1b147e380630c723f4c44392af1fb518e62518e350d8a25dc7e344a38d8a3f1c01586391f7222947ed8ed508863f4c9c984a31d593b564528fdb0c723ee430e802b009e1b147e381dd09463ab49c98fd301ca477c87c91d71fce120c2428219256e3f8a251c0df0945229631c8fb90c3a013c3628fc70c7a11144528ed521c63f8c11e95151fcd18e6015804f0d8a3f1c0ee86391fb6184c31e91092476358c7f38ead25f210cc225920d1fa5442601587af01b2451492b96ad08662ebe9468fe28c731b1490f8fc6894709143628fc703ba187425196ad037a3f8c10c8baf1daa3f6c95b86391fce3f4c221911a9dab077431e844512f6036492b46398d8a18e47e34baf8906129487c8fd2894709140278d9d0f461ea406c87772476071469a8fe70c6a10cc2218fd3299e10a49dd96a7094613b2362cbaf1daa1b1471a843d08723f4c9d78fb88d8b3b545d786c51f7210d498446c59daa10cc5d7864703ba00ec8e0925f1fd63bdc3d687a301b21b14756805d01113b565d791091c6a3b54984cfd301fe4892884d30922123f4a984c02b175e191c02d81dd262603947f388d10c921dc43b7914501b25ab40e28fe3047a49ba884c02b175e07749d78fb90c3a4c243b787a30fee34d40d58d6f1d5a08642419108a613191c02d80d9038a1b1411e8ead01ea024406b930900ca49525d7cfdb0c264dec9a98e35005648345d78fd2a6a74dec76a9352a6f73f6c21d93539fa63f6c5d78433087e10dc71a8fb901fe00d4250938701092ebe323805b03ba4d4c71a925701b255944bd8ead047a03d404880d500ca2ebc79752578c26495a9a9c6130c8e077492b925d81b24dfc6b18eac9dab077492e8ead1daa3f6c3098db926fe217276ac1dd24ba3ab402e803526fe03c43d187f71daa4d4c7dc48f58c8e016c47a87af1006)))) (q (q (ReplayFast.packedGroup 6 0x22fa021c1c51f0607ac02780851f7200b402187f70ffe469c3bc807d02b603740b78f2f245a3f1c8f385311e65010e185800f1ede07147c181eb009e02147dc802d1b3a216c6b592651e5e08f417a815510121de40ae807d1dee037402181090f563fac30c92710a1604bc16e809702df003c7b781c51f0607ac02780712152118c2359166812f019404b94b282ab07147c181eb24ca0bd46b5823d10b63cbc8f391e90a6205bc7f18fff215637f40aa416f8b6a02147dc802d1b36367c30a969707fa13e441a400f838a3e0c0f5804f010a3ee40168d9b1b3e187418b815d1dee003c3b8876f221a451406c91a71ade245c0de81ad05a2164c10c82c9059a10bc7e9816f27263f1c6b5926523ce47a410482f909f216d423b827882df3fac3108219010a3ee46b78483122e469c06c81c51f0603e47cb861d03360f9c6cd8d9f1d5a118c93b8fe304361a040809533227e3f1c3238d6b23ce1d6c12784f90fca05ba231cf831fce42ac9cd442f810a3ee46b78483038a3e0c07c8f97005a254c7f1803d256e24fc7f393991d59003e0e28f83009e02147dc831702ba3bdc0f58337005a01c40ad807d1e5e0374084922d1f8e10bc85494d5001e301448d85311006479a217c0851f721874235842f035a0b441638feb218214a4a4b442f8f521ff49aa8d6e862f021418b8fb887a7177406e84f2862f10e4185cfc7245a17fa0e2c30b1c6a071477b815d02ae3ea49318f2e861700d40308471011108769968fe6838b10bc10e8f2f038a3dbc9d4815b1f51071610e8f2f272a3f4c3278d9d02b63ea40e281f31f2e4a6c756831703aa0c4c1868fef249a5a820e2c1c5272a3f4c10e8f2f009a02147dc8443005a14c41858ead253648cc7cb8fe701ca21dc96a8fc6861702147dc8443005a193c070807d0ee244344a992831fc508760e285310c9e01ac10e911f1f8d08766ce806b12323dbc9318fa90c9e51841858109010a3ee49ca8fd3088600b4038819f00a25354854803d00fa246c3b841c5a72a02147dc81c527523dbc7e9821d2cd6457c9c48ead009201847e384b31c6a10e420e8803221a254c1e9421d843a10be86f8e34843b07149d48f6f0c9e367410e8ead24d609c4976421d810a3ee47e9844324c63cbc02680710c3a00cc05b80e1062e3e5c08281f31a6a475c3b88219043a44347f183fd1416120c25a92b71fcd0c5e07080851f72110c1358fe7096a0c5c1e9d26d1fc50c5e242934d21e9071633581c508b23f1a0e2d0df1c6a3ea432781c528c217fa0e2d0df1c6a01442198fa9010a3ee46ce830b038a019c94d923312323e5c7f38f6f0c7e10848c188031fa644348a280f511e507167d490df1c6a0c2c219846b03890c2e6ce81f703fa3dbc7cb804326f2569c13382dd219907167568e3500a202147dc802d1fa642a425996bb00f90216001830b038a02142338e34810b000c042830ba4be3f6a0e9c4b309bd02160e98fd3010a118c7b74085810a3e0c1858fc70c7607ec01581991d5a019c21788af1f2d074e22f81c4810b07140e98405062e000c04293a31edd0216042877710c207bc31e81c508664f9a0e9c1ef038a000c293844d08be4f2c7e38fd307a63dba042c1c5086601c40e98f6f11a2117c7e980852151074e18b81d300050c5e0018fa9062e25047cb8f6f046653dc0c743178006128c185831689473ea47c189411ede4f3c0c7431788c63f1c7d483171fce18ec10181c51ede00ac9198ead0332117c7e94463800618c49d18fa90bfe000c225c0450a4e464a18bc201062d10be00180451b3a10bc10181fb1f524e2c7b7442f885e46447f3442f86163f1c18bc051038a000c293845f1fa636ec306913b1fc50c2e22681c4853f08048c88f96838b000c0e28f6f0a4e4efa0e2c3171c6a0c2c7c181c5087e0a7a0e2c30b1f06067c0e28003264e3fac022852722e6104ca268bad0bd617b42b185a10dba1b845d98b9f17210c2e22583171c6a000c0228d9d0a4e45cc20985eb061610fc2238fc71fa64ef4217430b80060c5c2168e35009e18f401581c500064c9c7f5860f1fa60214185444b8006011400a924e885b149c250917287a718f401583d2862f000cb6d8f83011603e407e8f96838b000c0e28fa903a63dbc0fd81e31c6a5b6c7c141d38c624e8a0e2c20303f207b471a8f6f005f4e147c1400380063ea493e8fdb031e000c7d48ef72382057471a400380063e5c93e8fdb005e011e31d81d31f8d00be77b802f1f06000c7cb83171c6a055c7f78f2f07b24b42017c041008e3dbc93e8fdb03c6071418b8e350c263bdc0178feb23461eb2017d27d1fb6078c77b802f0c5a149420a8413094211347e98fc707a702140cc8eac862f000c7cb84671e6d07160238f6f00063e5c93e8fdb038a38d401d842c838b10cc93e8fdb009e10fc2238fc71fa601040018f971b3a071410c8883094204042f593cd2a6645bc28f93bb085d0716aaa8fe324fa3f6c0f18ef7005e06fc6ce88510f461e9c06c8867038a08f41e98fe721560c5c22584830bd610421e9c6530d7e10a42f68545295d011e0018f9724fa3f6c77b804707a610cc2168e35087e3f1cb5784ac885b10cc044936900c63f4c21d8fc687a7011c0018f9724fa3f6c1e981ef1c6a119c97e808926d23ab40318fd3125a3f1a1e9c0031f2e011c31881b91b3a) (q (ReplayFast.packedGroup 6 0x8747c14097805e0354a748f6f02de3f9c9968f83012e003c7ed80851f72021c01781b71fd6115477b845b1f8e3d6c47a8ead01ee4954aa141b78ce202147dc80870c4e3fbc39590fb0d420864241846082df02147dc94e91ede021c017800f1fb6184431b866310ba469c9a78ead256a0552057c46d005d021e0438fe3015e38d40438fe302de3e0c0078fdb00c206dc7b781f510f23e5a0dbc0871b6e3f8a0b7c00f1fb607bc0f181e91c6a3dbca748f96810f003c7ed80871f2e08040f481ff1c6a3e0c7d48005805e36740ec8fe7000a055622d8fc6800b00bc00280d588da3f4a002c00f1fb602140028fb8810f00bc0428fb9001e3f6c30880871f0607bc0f181ed1c6a3dbc7d48039011a116c23688451fd63f1c7e98ead090a3d6c401910d04661bf420082e31ded021e01780851f72003c7ed80871ede07ec71a932d08b611b47f38fc7000a3f4a043c02f01aa3674043803f271503560078fdb1f520b7c36b4087801e3f6c6ce80130012018471a82031f5208cc0db81b905ae17ac2f6913703aa085c9764043810a3ee40078fdb0c225ad449f8f6f007a435c77b402f8086003c7ed802f1c6a02147dc8087221a5ae42858fef0bba158a021cfef005e38d40428fb9001e3f6c0168087221a559c7e993511fc602bc24196b90c22010c7f386370cc621843bb96d91d5a024406a8f6f007e55b206ad145010a3ee40078fdb0c2206b43708feb0e560552057c00f02de3f6a021c0851f7200bc71a802d010e44340078fdb1fa64d447f180431f8e5ae43088d9d25f210c475690a91fd6012c52387191ad21b840828fa91dee31a402382e310c636f45a14043801e3f6c0428fb9005e38d4043910d2d72142c31d80d51f2e010c7c181ef015e4b4a06ac00f1fb602147dc802f1c6a00b4043910d2ace120cb5c850b0c2208040578db91fa6535c7f740af8c7621748d394ed0a62157a021c00f1fb602147dc802f1c6a00b4043910d2ace120cb5c850b00863ea438c8feb1fde02bc7f196bd1fa6177408084f4815f1cac4394043805e38d4028800f1fb602147dc802d010e443430880af1fce010c7e98dbb26a206f2021c0af1fce003c7ed863b010a3ee40178e35005a021c886956709065ae42858043020208dc27a94e7056a1a9ca99927f06be4ec2021cfe30cde003c7ed802f1c6a02147dc8087221a5ae430883e7176226040fd88591ede1b5402140af805e38d4028800f1fb602147dc802d010e4434ab384831b3a1954919919104d60754756801300120c3418980d5263220243bc81c51fa6040492680ae838b02147dc802d001e3f6c9a896d9037b3f8c0b7c1fb1b6e3dba06ac00f1fb602147dc802f1c6a00b4ab3848309663f4c08084ee810f00bc71a800f1fb602147dc8d9d0f5e200c0438f9701aa080c0f781fb0cbe3ea47c18f6f22523f1c6d881bd1fce0a7c0b78013288a4f0c97641bd9b3a4ad42588ead1fa609a407d806725ca4e2a0ccc04f009a3e0c8858f2e81ab03547f7416f801e3f6c11e826b12f63e0a023c00f008e3f6a06ac85f0ee202147dc800f1fb61844331863b0c6e3f1c7f380851f7200bc71a802d001e3f6c97c8ead00965b6403e83d31fa5021e42f88030ee202147dc802f1c6a00b40078fdb0c2208049638d351fce3ab497c8fc700a218ec6dc84211fa614c40978560805f02147dc800f1fb618440438f8301aa3f1c31d802f02de200c42f8db9258e3f4c7f392331fde3ab42ee8055084214c42b0416f810a3ee40438f8300c24b0477b8031005e003c7ed861110ca44348a283ff1ad2142c7f5816f1f5202346ac8f6e82df01840428fb9001e3f6c3088d9d059e3dbc7f780390c5e06e49b682190caa57e47f387250e564aec7f14155a21a45146b78917037a120c2858219246d00be0438f83001e3f6c0178f6f03ea37cc7cb402f810e00ba06ac0d5010f003c7ed808703d23cdc7cb412f8bba3fba043c12f1ede021c7e3800f1fb602147dc960f12ee03f40788fd31f2e221c7564087810a3ee40078fdb0c7a1844331885d234e036402d8d6b26324dfc92e8ead1f2e02f4043412f801e3f6c31e80851f72078c98e80f91f2e02147dc8033001e3f6c0f1910d228a559c4288483043203f40584097810a3ee40078fdb03c618f4948408781fa2822007c00f254a38d2007c0851f72003c221812e801f07147c180851f7200b40078f6f01f207847cb93951fa6021c7f393991d5a03cc04b92851f8e12c444c93db047a4d1c7f14097838a3e0c32081e1010a3ee430e802d03360f9c30f86211fc63fac4a984850cde1fdc3fd87ff0eb6219c3b186870db206b2043c1c51f06003c7b793951fa607840428fb90c9249248dd8fe30cd617b44a984590fee24547e3400f810e3cbc0078fa92752087a043c1c51f06025c0aa8f6f0c4a5a4c7cb914f010d05560e28f83245a3f1c323800f1f5202147dc802d01f218740f08f9724ca4e5417a8fd306ca06641638ead035a024407980652bc9025e9168fc7038a3e0c0428fb90f5e1ed48868777100e47a404b8f6f1ade2344265812fa72a3f4a04bc7af221a003c7d480851f724ea477b8d69008709547f5400f838a3e0c0428fb9005a366c6cf800f1ede0c5c02187af0f6a4434403815d02b63bdc7978109245a1eac7e38feb23ce47a430c85b507fa49c423b85930a1a) (ReplayFast.packedGroup 6 0x5b4251837b1a3d15162a289ae8bc31b742ca85108a8b15142cb88e08a57156c2ac8799106614ac2b28529135e16542f0452b8ab6156429585b90b6e267a295c8330f3205b429489af0a5617864e2918b12a215ce1de81a28a8b0f9c1f68513023a2382295c3e707da0fac38f86dd283615ca294c3ed07d204dc29b451f8a3e02f405c8b6a8a3f30e405d8b288a1b08b470144df8da2599225cc1c5032d12de70486f1264107ae83b8e8703d640f21cdc34f073512b605d9485030912ae6d4959928a9128e1f583ed0ef5118ea16890d112a15b43f39036807b00f4ae1812a88bb16fc10d8192825f00cc09744579f6e351a218c7591fa90c961db85a9064910be72f81eb204910ae215811b02422b4a215caa9023a3192200c0f129850f4e0fa81ac803b00749104385803a4e0a192c01d12850c7e00e8946862f00744a5430b803a24d217cc01d12b5004600e801085bf007486d42dd803a47da168c01d0a550b3e00e92088263007409841a3803a068a166c01d230d0b2600e8812853f00746bc4279803a354a127c01d173d08e600e9642843f0074541421d803a29fa10dc01d14f1076600e89d4838b00744e641bd803a26a20dbc01d12e5068600e896e833f00744b3419d803a25920ccc01d12c1063e00e895c82df00744214169803a1822012c01d0049055611781b8825f245c30e937481f311dc4dc40eb83e6394206ac1e71c8502be0f281f11c71007600e81688157167c2af409781ee4cea010d019004240ec0f08e84804307ec0f18e4e803b247c00e8097015e008204bc01d0156247a00ec0fd0039008601083d721e1008601085f30c0a17ec30080d525d6025c48f40d5934a25ac144891f01d603541d4933b1211035647485910726432a010c91f0042035207ad2cd22ad03ae00e819f033a03dc07540978ea2199c04b40eba8b62d0a06ac5fb0be6199c3ac8096815f067c0ce945b1ae9025e0cf819d012d02ae2fd85f3033a067c3338084812f3dc4043cfdd03c63e12042d02b1d723fec0f7901a809b163c1e8401d8156274400e83a111d10076055804d13920074010c02112d5007630085fb0be618140d08171070a007415195b5116a5232026c04d12d602ac4e888b7051223a400e82a31272345c3c8878101d62692026c0ab13a2163c45b8289009a0f343f887e707a22692026c3c50b8e0e9c1d489392a0e2422023c5a90e71010ea22947d0e8d00be192831f0719003e925886c800b003c7ed80851f7200142228e3508823f4c21b8fc700c610ccaa34005810a3ee40078fdb000a38d4016804d1f2e025c7e980431f5200bc3b8910d2ace5af42418fe31fde08dc353872b031d00be007802f010a001404b84731c6a010c7d48fb91fb6056c797854d005a021c7e996d91d5a057460294d28087003c0178085000a025c2398fd3009a3e5c7dc8e35005a021c7ed8047033202bc42f8861221a1ddcab396bd00fa120c7f18043215102be0078085009a3e5c0238fb9010e4b4c7ed4097809a3e5c0428fb9000a38d401680871b3a025c7e38051015e01f406e8fef01aa03e47d440d5800a38d404b8fc7001e3f6c31d80f50fee469ca768531005e0354272855d02ba1c6477b85291fd503e61ec934506d24d2415940f5801e3f6c0028e35010a3ee40169567090603560028e35012e3f1c0288087010a3ee401680af00fa037409784f0815f003c7ed80971f8e18ec0428fb9010e531204bc453005d013604b8f83010e001471a80851f7200b402688610eee34d47568067005e003c0578fd308e6039432d80d4815f021c0028e35010a3ee4016804d10c21ddc69a8ead001e3f6c42f910d2ace120c8a280af2e0a3dbc07a803f23f502be7f184c7012e3e0c04380051c6a02147dc802d009a21843bb8d351d5a003c7ed885f221a559cb5c885d234e00bc6cd8d9f08ba3f9c31b80af0b2636c4a7684b9096e1f82026c0971f06021c0078fdb010a3ee49638fe70caa0a240028e35005e1844331863b1f8e114c0378fd301ca03e4082800f1fb602147dc802f08a63f4c0028e35010e00b4026807d0ee244348cb911f0ab24e7a07cc06f0caa09ec9618091223e526406d40d580fa0136026842b223d025e0428fb9000a38d4016802f001e3f6c308920d1fa6025c057c4531f8d025e0028e35009e003c7ed863d010a3ee40168087012e217443096b101b2469c3bb8f2f1ac653b403e96c51d59025e07c8f6f000a38d40428fb9005a003c7ed8611241a3f4c6e08fe3012e037c756803f047212947374097801e3f6c0028e35010a3ee40168611241a3f4c7f785dd0ff2200428585310ab9001601780d5015e3f8c04b8f97000a3e0c07c8f6f0072003c7ed80851f72221c75680f104724852057c00f1fb600147c1863d012e3e5c043802f010a3ee430886632d56217c42e8ead221a01749bf80f101223f1c22b8fd326a2000494a85e0800b00bc0078fdb000a18ec0aa4005800a021c01780851f72003c7ed86110cc61d7c42e8483234e02bc7e984851fc6116c7e38f5b1d5a4d3c91882391edd00160078fdb010a3ee401880331dee3dbc9e78db71fd63f8c00286b2812f021c0428fb9001e3f6c30880971fc602bc7e9848502de198ca75885d004e00c401980d91dee3dbc07e823326be2bb41718f2f1f524a849ad8f8282df003c7ed863d0c6e))) (q (ReplayFast.packedGroup 6 0x23ac2518591134e16c41ad83068007000c4b643e98f16345a00cc0d310a9000e00189d3094623ac2c883ed07d61c7c0b58ebf0b62269a001c8eb094616440b583ed07d6000c3d8831f0b5a3afa001c0030ea623ac251859102d600641f683e907d63afc2c987cb1bf1000e25185b10006174442588291336128c28988ea800716b419280030a2214ac47b45118b5a0c9425185b10b5e1d4c4c5862f0ebd0f9e386900280071ed43e688eb0946164434383730b661734425878d02fe04541f383e90a22360c6c385250a96366438980028f9b128c475859100320f9c1f486871b06361c3e5c44d0ac51ed647584a30b221a1c00c83e707d2360cb288d868f63169c1f3875328e214946f747318b4e063c3984513823a144a3d7d11f22d61eb603481908f57180485d47a98b4e1cd23d3c3bd0e0e1d3a3d0c50527011d1e6fe84ff0b8a1d1c0c8477b82360d5486a47798eb2039a3bbc5c3036e065a3b9c38f2add1d8e167830b23c20f046d641318e7604c2008c3c30021144e1f383ed0b16144a3afc4c9133d1d6e2e084ff078606dc6fe81970e8f154c2ab92f88e43213c2e8450f8b62143a36cc349074a240a317c62f24a91b5e1e1870d23f11a1e1f683eb02da16cc75f46398b820c92317c54f24c1186699d8601818e030c01245ff818e5242183c3ed07d61734183884906e60dc43ef45fb8b1e567c3fa459387ce0fb41f58def1bda3afa2a8c6d121d10c1e1f683eb12060de41bd8ebe85ef0bdc183431f8b4e0c7a29ac5c5064914ae00c8905099223ea251c0191395121e0999254889307041844019890e25b4295859f00320fb41f483eb0b7a15a40b791eb0eaa1ab437f85df098e11240b685350b72128c25e88e1138a20642ce96168a6b1d542cf85bd0bbe11240b7801913561c7c4cf88d70b3a1802224c0191382131c8f586ff0ad21ab422484a387da0fa41f585b5097a524c29a4449a3d61bfc47d84a307da0fa4b4c81330a7620dc4078979098e1124a0588ac8a57128c2af80198aa2164c4758019023a155429545e185523cea00cc555003214ae47f85550aa20fa48f58755231e153c2a5894f026a3c9200cc8eb0a56166c1f383ed0a2620bc3ca8551003223ac6a38d430bc250a449745e182de154200cc8eb0a56166c00c8555090e0f9c1f688b1023a144c41787951a8e186445e452b91d600642a8855507ce0fb429588a91162165c08e8513105e1e546a38d43117a22843ab8b868b275a642a791ea8a5723ac2aa85510b7614ac765898d0b2e0f9c1f6811d0a2620bc3ca8d4702de2662244c5a1257d00662aa86390c5e164c00c898d0892203441485fb11a500662c9862f0aa215541f383eb0032112440688110912122c2cc867f28d626ea00cc62f003217fc41685fb0bc223ba2ffc5930c5e203c22445938c5e18e42aa84a307ce0fac4ba897d0b2600644c385e10bfe20b200cc5930aa20f9c1f683eb28d659fc33f86d1003118be25186390d0e18bc4ba46878c721354267898a8c7315544da88eb0c7223ac2fd89d3105e1e5447585510eae2e1c6a1892a8bf7165c1f383ed0bf517861f383ed0bc118be26589788bff20542444551890e25b2295c4870bfd14461f383e90d0d121e2888487132914a699d92f90aa1144636b84a307ce0fa436c89d30a5615544e085291216495499d813300ca14444ac813d0c5e22e40618e49004a102c7d6462f8b7a037431789a68db30f9ca3f875109423eea36bc4a313051b56a4984c48c5f1b5445c862f13811b5626788b88d8b1bc4874462f8b6a0f0c317465f808242fa317c3ed07d20fac224880b102e20c425f93710a6d184621491350bd600242084487890e51fc2638610890f23ac24389c113a614a4485835b04ba43dc4a4892b0c5e256409c85108c5f05c43f1893b074e4d92288c3ed07d21c0446a862f0a7511261f383e900f21122243c55511d6197c4da4019890e006428846b387260d3496c8da88d0f360c6c3921f1b211a061e081a28c5f20e43f8452b8a56274a251c62f0946131c27289950c2318444754671827220fa337c6e10245197e1f383ed0c7b165c08e94a12abd18be317947f13a518be2ad84a30a5714ac4da44a38c5e25b425183e707da0fa40b791eb0dfe18f495f855b0b1223742ac88c311c25a64099853b106223bc36e88270a211906a1e8f948c7b18f48f586ff09464afc2ad85a10ab2197c099925511fe23dc32096a9105d197e1f683e90cbe19044c689af0a7620cc3c68de68cbf0fb41f48827105e20c43ca853b1bce2642320c59d07ce0fb436e85108c7b47ac37f816f09460f9c1f683e912225a6495f855b026616244dd8559138a14ec08e88331052144a31cc59d07ce0fb4a1086dd238518de41888268c6b1564193462f92da1d541f383e908be114c840461982de228a308c3e707d637dc2cd93fe803b0a9400e45298b6e594c3cd91050a5118261ad8605872a52ea300c16d07da0fac2db877b106614a22ffc75512d917ce1ad95f68a8b1b7499c452b87ce0fb436e859523863462251c55b0ab214ac41485450be6128a2fdc11d0a2517ce2db852910761e840d183a31a3d128e2ac855b0a5620a42a285b70a5220ec3d09653094616242fd89bb12c616642f9898c8bf716240b683ed07d64d8c2c98971133217ce27292be894716dc294883b0f42) (q (ReplayFast.packedGroup 6 0x24d649a859112720f44425878d294e24d42c8893907a2212c3c688550fe60e4c00f94991f2a313a49cc8990aae24e449a94991276326c49fcfb7282124ee1a78591074a354249cc9351132155c1c98c750ba2212c3c68f94926b22642ab8ae915622bbc2c583d110aa1fcc3b99499157d246e1d294a491332264b38891b1472288c4ef8a3d099a16c4b90491b9132510c44c9671123616cc1d485cf10aa1fccad896710b660ea44ed839312060d64501491b9132246c46f8899123627c42e888550fe6007ca4c8a20923759c44ed89d713c60e3c1a785b112060e94b3948999236226426884d919662d4c0c48ad09133245427f8899126a16cc49c85910b9e212c3c68da9126a16cc48a84ff113224e42c885cf10961e3462d8dbf06d605f249cc5b30b8e2b1405d8dbf0ba20ebc1d68849153a2ad485b85c10d221c340c284f30d7a04cc75292230aa5226649a83a9031217446df885511322ab249ac91b125f29cc46f8b38925b162c577492b8b1e164456749258b22162c5634921886e3f2248fc0b91841246e2e384f31232246a474c54b11d1246ea4c88dc886324642e384f308612466268940519bd245e4f783ce922b171c2b14911825a1c8c77c490d9f7a3f2c21b843f1f5e00ec716418f831e1ce2485c90b121a10dc4c7490d9f7e1114715490b9f5a3ec421f8e28921305cc6bf48ff81420092391c72313ca046c51548af920a23cc2e688491096215485b888d0fe622bc47f83430c0a294c8c48a1e920b16cc2d889f891ff28648c48a3c91f7083493a48f7a1220ea41d78a1891eb399481481e7208523ce51a8a31142e27cc05f941291df0d9cb2648eb8b6655fa474cdfd25f20642470c74f071a19548e248dd916a0d8c7cf48d7938e2622469c51f1d49234633b88cd813212021b0d18f06c222d61ad83491169230eaa9874c917f1c5c7e548bd829205040124361a31e0d8245cc5c7114a22c245bd233115922d61aa8c4a91631d6487f48af93f627d468c89fe88c7294c5148463149d22b615d83348d2f1a7434b81689153163c2c58a56900320040f545158dba1452452c4d109ae33c2451ce7f1cf239c483e44b9877e12e2231c12108c5228600d850727ed22663f995b09113170c1df90bb032604fc0e2487b89a2135c65b430583820c1243cd44528fa226a43bd47914e921ceab095ac90df4e5c526480b8b6213248be40eb81d63fea3f0c8630efe50d443785c710c629640038b870fc213c4405486f800e218c2e3953b0b4e1572436c87b286e0bca434c5ef28b9218e3bf8753000d20d60ec95629017296440580d71dbd1f863f08d10904f46dc688477f8efe001c52c886319a621a45ba83a9104e42dc3f48af3072621b441a83cc90db1d445c3486990c6001c3bf87511c15219e1ad8865a4d2557a431c77f000e29646698cf91a06132c5798df70f221e0498086811881217e1ba8bb88a27144c13e485b89a2174242cc2c1249908863de838f074e08241108396907f0e4c1c78aae8eff29643bf8d1114b246dc41f48518d361a540b4484596e63c82421c6e102420b5241fc68719a520d641a8bfe8eff1dfc669483985720cf45dc48358536334a419d38723e920be2d88d02905b0bfc8a847cb8b661f2a407c5b11989202e4078b25017a2d9a400c2031dc91c86ad08801199903b607687810e411dae2d9876b2a11200631294b88bd317dc2fe96dc800f001c68942f785ee060c37f879d216e0fbc3e287e90d5a202a17bc3a9068204d40c1879d0f3642dc3e287d70fd20bda074c08b1619001e00380e914b22ffc2f487eb0f1a374c57945e9853634da003c0e90bd229643bf8801105a29641ca83cd0fd21fac85b878d000e29bc74c8ae6900329643bf882f074a32ac106817126962004579482f872a0f343f5950315e520b61d48b74904f340c74c8b748eff0a745e245e981d21dfc62085e914b11dfe3fe875d878616fca4345e9852a340c07a8b74800f1674b0e40038006001a244c0030bd1088e001875c81d3334c3fe877f15e6088c07484e5091103a63aa882714b233945ba80791a0602ec267943517fe03a46e948278b4216fc3aa85df09ca2964672807923d920661d9820d252e45b2111c7fd10321d5452c8b75101e088a40cc5bf076a521a3bfca5915e61ff43bf882716ea15a4356881919f1209e0b88d5f2d32033c67c83b321ee20044038bfe90330e8468185b901764d0a3bfca5915e631043fe85690eaa47ac3bf83b716ea02e406b95531a9e19e48bb91e510011dfe6af969900ca0ed40b891eb0ad219443aa80b123fe0f7c18e9143061e57d48a9914105e103a63bf80e8902742d468b480f817202ec61a480d8bba3eea405d54904b5201ea6687e302a11b662d886d88ffb34443fe8d129003097464047ff90961f7e3c687de8ffb2bcc52c8d032dce01323fcc4030ac11f9690e8e688fc3135c67c47df9902529c57940ef81de092407447cd868245923e5c5b116cd1ed6a8191ae8f630aec6a447af957636a4628475f8b1e509ca94475b877611740489234847f1e643cd87610fae08fa0d2c67f0e560692343c35b2c95144e08785128b270da4198452b86b6240a289c06b02a114463289553274a0aec8bb44a385760d7c811422381ae3aba0d2c2f1034a088a1f6c65125710fae32b87ae860f0b3c3ad40038006) (ReplayFast.packedGroup 6 0x171c2798dde92b30b2cab9877691a751ec46f8a868f8f2e043b58afe802f164400b8a5e8a473b6482180df1cc909e601185c707b20f5c27989191f3e234c06b87c70b8606340418e2d04f2158c291815d1ddd234e2e3802309e624649eb88d292a72a9c3fa8a9892a311b42b1494f85f64c0a0a5d22b270e052a49dc5ed037523d600d800d2b9a1dda35ac8f52c6a07f435a414bab86052a400d02520b2078c80241ed8a3e3aba0afc15f100207b4aca48019ece077c7bd41eb83d6200473681ef205d24867b2892103f2077c81a4921a0d6078c814491f82b6384213cc3b50b8605c40c98279013248fa48bcfcb1f3e07b47bc48ff950a2efc22b8bca91ef17ac75b48b983ee3d92457c173227121ee03b8e3b133a53bc71c46b583ca392a336c1e51ca113d65c6876b161d13662c7858d1861114e65b8c5b0e862b12218d64725150bf623b80bf160906a64908fdc80470bf452084f508a6008c26c8b87086236842e081a9290113d617e8a4108a60bf431780d708d23aba26cc4530b8e0bf443d90fe88a70bf452084d908a60bf401185c70eb224ec704887b10d6155c27a8d8a89b30bf452085c108a6083411e82fd004614c42e38759127621ec27884d90866362c4358fcd269619b44e386b48cdb06cc3778367007a0bca26cc5c705fa136427987590b82114c01193cd1b163ebc43588af138e45a4336854b1f963ef421b8cb4915f06cc3778968903740dc40d8d4688a70bf452085c70b821d6417e802308a613fc3788e090b4e43a443d855709ea362c416cdeb0b0d114e2e3875905fa008c29888af090643a4377895101ae11a441680050ac6114c36b8ea488a710cc236845308be11ac7038ea31d423a9c0288643005a4cba457c2fd10f61744424884b216e1e344a888af2a12308c54e973b183d22be5a58a672e762d1a36bc4d1199111a6234891f1691136626c8cb488d302ec05e8b1e85fb0bf445795e70dae22bc17e80231b4222e44a981a9938e120c10682190c1606cc34e823b015202847b884331b420b1c298826d04d6268c7c284251f92479c401910d228a35bc0d48fbb010e11a47fe48b991720bf645780230b8e1d6449d85c7004622bc3ac86d709e221bc6c582fd10d7170434a869b138e0b3c8b442fd8dae23dc4829671004622bc43785cf10aa1fcc425878d0b8e13c43ac85c1047a14c47048fcd0ac610cc17e86b5a2d23f3c2a7854b1e4e3ef402c863f0842201443586b485fb0f041068d8b243a4d2c0ec873b03660bf400248f7804622bc44481b1078208340b8921d24aa171c99d87590a9e37f40ec826f0d3608ea2bbc5771ba90bf6106823b051209acb0e83cf1ef20bf44ee48f393c627648c489d6915f1b5cb3888f311ee2e1c4a98557231e18bc45748f78dae59c42e380230eb223cc34f8e0912a224142e688550fe643a4377882d0dd217042d4894f05761a441de88f712be11f4a7d89090b0602a447f8d5d00d6154a47bc2bb066a0cb4099833711ee245a4a7d671120a173442490b7129d254e2e394432b8923ce36b885f0b8e008c36b96710eb217044a984ff1c12169c2ab869509ea5a246c585d10b0e212442a90b70fe61204107809926964cec47989052316007c4eb495380461b5c2e385c109e221bc6c585d1109242dc4a88687129e0aec3868691077a53ec9d288e1141a19247bc81e91f95253e4829671129e23cc8c589fb2336275a4a8c5c1225d253e1d283a7142d252e915919291731b5c42fc5c709e221bc7ea482d8e76217a36bc6d7004620b43628557086120b636b8023105a22e43788e090d2a1a6c2e082cf22d21e840ec482d8b8e20b406b88a509e2234a4a4c295053a2e32416d33b0f8e47ea36bc94b105a1b5c0c48023129e4f1c2e8884b111a24ec4a4494f905a1b5c0c4894f10961e346fb90b3023a2d6a4a7c18916c2135c2e8494b8dae062441695fb0726252c49f88671645252e41686d703121fc43f393c70ba125265b88d1916f120b636b882d0b220f4442589478f1a58724a1c343193d20b6a4c86d7072620b4ab78c9e927306dc92a482d8dae1fac3c683931f2a340236bcae90dae2bbc2c5969d14e51b5e41680230dae0efc99d94cd0152071236bcae90b62008c49c8aef206e21543f983cf066e0d0c36b8abe905b2ba456d969d14e62ba456d83d1004605c442a87f3105a0efc106921d0b8e134499d88b10d0e0a24a978851293d20b60118939079e0cdc4a18bcf077620b4165494386862afa49dd0e90dde1ba44a04939852a2a9244cc5a9049d217e6ed82ce8047008c42f8a40897f16c423b84c9097d217e49c802310be16c444c893b1286212c3c6941114a9250e2d8903714a924ee1c7967113ca0d3c81b890310960dd43e788429133008c516485f93c6293c51494110f1a1fac998885f2b61008e44c85571276008c4a389490b22250a4a4c0231599251e6618ac50247162ca08878d10961734370856d024524ee63080239132008c2688ae91276155c268834f128e1e343f595b106ea2ee46804947a822340249fc2952e7924ee011893589a231e2011c899126a008c49d85570b22062449f8943ae3e0f4249fc93f16c924ee2c8818907262ccc1e8884b0f1a155c7ca8b348047008c1c7834f2cee24ea4a0c1d905f124eea5d8a7280472ab40118a62926b24d449cc5571131)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333a41ac5b10b1a248c3fac849102e53c436147c7a366058a34ec1b70325185e1c89228861b02dc3614303860621bc1818023148253f43434303914a008c186830308ab309c1478bea861b021c181c5c705625612043cdb305362f4202bce1b0ccd008e011808700ae50d20cac02929b5015e0ca8023010e0a8c8f7835f07660834a66805706061a740ba80c10cfe02a4ab18ddd0476009439d86bd05ca06cc3d08d4a8607083441993d080af008c04383b3032a0a8c8f7835f041a015c2e38171060654bc8d68e0509e221bc16d861725061f1c00287131f95065622a81950046021c1d982a300ae171c2e0870d10e60c341c48d7b1b1e241c50682011a450c362ab830c88c7051c386874688ab008c22a8086832b008c3a98057032a008c0438463054647bc1af88a90e451a761d982a323de0d7c1068e050c2e1a744e3889a832b008c04382a308c647bc1af820d00ae171c2e18889032a0c0ca97803524fe13c443789611419118e02b80230ea622a423185b10b9a212c44687f48f8f0c0cb8b4677a8ea20d2336c7c70af510be48b83d911a507b621781fd0cd9021e04381ed00ae008c2e083b70e9a0a1433b8da1193a217a043c1ed00ae008c41e808690a70ec4b8e483d8b82463c0214087922a36845068911010e0edc8ff914107bd021e7b88ffd08e2021a40cc1fb20091c8e51b968113f9078e0f18f6483db1c8c9c480570046171c2e0875310f21a44386865528c2528c80185570d5607b2391c8710e46214c2ab883c8e47008c3a9805711521c8c97393d7120a173442490b71031234e7e58f7903d23e32391c87110a620f42e08023076e015c3a988a90af619a433392830c4a1884a438723120a50942e681151092212c85b878d02f223ca429c02310e20edc2e083d910a61c84238815f8466057a438c0571419214e335808b199920f6335808b0af520d6165916312b113d62e088790d221c3432a946103ae13d435f9003001224ea40cca51143a46244fe47f5945a1fd452e472380ae155c0f6c723025a07b23d9c9d90236285227ac4f50d7d07b68ec8ef480af008c02b943503d91e8e10081e720791e5e10081f320351cbe7418f5502ae3c42381c40708e51b0e2d8943083db07b449b802283c7599c0f146c19c0a0f72322c7132141078e81081e320ad13d610893c4882f171ca5181330f2d07b6011805727ae07b2142d553050906ae2e0873b0aa504a6397869527ed015e01181ab07660a8c10685c10ea6015c20b870d1e7621cc27a8583071215e40b980c11af6363c483867f0152348c11d8be902520394100936b0a5e23fa27ac02303560a8c20b85c700ae1704348870d0d7a3cec1d9916d10e6526417a820d0a6223ec8ad830d19524bb434b84332be62fa442991f50aae5644212857b1f024c0c3478eec882f015c2e0802303560ecc151820d060613d40ba858302e635ecab180a90e760094ac88d2301be34e420b80650aa513d615183b322da0c0c10684551c0a487434e883488ab0d948b643038152222202bc0230b8206ac1d982a3041a171c27888a507ae015c38691e522da123ca4c830d1032001497691f500d210cc79388731ef256447de857b10e1015e01181ab05460f5c47d88a50b8e13c4106823d0a6245b422a848f239213d47938617000a226c13d8f7900ae0c0c32281c90f6620f438186c10d860b1416d8fd08c2f0ecc39d8709262113d60329124891f0a8c24791c71bbd11568b688fb0ea617041d982a3041a064ca97888909ea3814701868b05b62f2401a8d311eca3bbc7e8896112ce14a4335928d114611547d744f58546257a1ebc0c10cfe552a186d16d05460834909881919524bb4a5192f9215909e605e8b068357008c49b83d7004613d41d883db1e764f5c0d584c704f217043a986910e1a1e8c2379389061a0c6432a85530c2e1afa3e3d5ef23491e8e48787c70ba2441c46944f580464f5c0d583d7098e09e43a9887908de243c27a46178b0653ea237c46d08d615ea1ebc1ab04f2008c4b283d707b2185c2e0870d0d2211bc8c8932d0caa00240a486bf273a17b423587a288df1c342e0872106620524237461787b221e430b49658356171c278802307ae131c4b280d702e2170c8a58099193a131c3a988fe92cb0f649eb80170ba217043a98849109642dc44688d30f8e2594386869112c65634801496583ca1dac5838b01017a531a4b1c70d22551e8e0dd921a88df11bcaf7815e8c2f11b42358ccc83cb2bf4aae8b828357008c49b80230356079430b93d709a21e8a45cc57524851e8e28f92411871185e01193d707b2147c1ae8e9e83cb185c6ef8f8d006a4d6c7bc81e51f3e0f546c581dd03d23d947e586250a1a06ea30bc3d91f3e185c3d185c10d22226c764870912c64e8448b47a3a65a259230bce2d046622e20d5c931004609e42988ea50356377c7c684332986018403184711ef23ef47e597331ac506ae21983d91f3e06ac7cf84330a620d243a9855708b611c47de9621260657e4b428f78835708642988e2d046608dca2f8f651f9a185c0d587a3234e056c793854d0a9e3ef4a85800492d317043484967a792155c2d5923e92cb245c9ea89639ef257ac7cf49619c5a3e340f38f7884f3008c13c893781ae0ed449b495f876a52644aec36507b5256e5e58a851bce2eda13cc08b04f2) (ReplayFast.packedGroup 6 0x51dc5b64187830e25ec00c81e504860aa42e8884b111a2de4a318b1a84870ed42e193d7031a49ea0f2c4d9030e090c4bd80190b8e17041db81e502e24f5c06181930aae16ac2a7923f22e2226a20bca7308ae2dc20f2c3b70ba20f84587887908de105c0f244d9803252640c38f3b125d092660894a71549061e0c3824904a5105e238896084a716344c0424992f6061c2c685b30b9e212c446870d12d200644d48952830f25ec00c8187055216cc2c685cf109242dc8c4825317f1061e2c683af11d6090c4bd8019030e105c7c6824909b1105e0c3858d0b66173c0c08879117d061e2c683af11d6061c4b480b71f1a041412291db1ef1094e425888d28c634220c3c5b30b1a173c42490b7075e061c099870d20064624425888d0302094c20b84f5117f11bc4d5467ba00631e233bcb33294e29aa26cc0b709b23e3220bd46328f62f5a129caeb11be31ea121c2431325094633d84808487174442488170032171c1db85c1122a19ac12184630cee13b49eb8529032610bc05b80c30a9e06dc6fe890d0d5a1b0c5d542438cd60064128873b04860f640028253117e3e7a121c2510cd617444bd801904a6105c43c81e58b1a10bc7bc8f8d161e0794121824511d5079642490b703c926ae42490b7161e46245dd44178e7619ac2e8884b111a16344d48953082e10bc7bc8f8d161e090c12294c8882f17042c684f52712105c4cf49a9876e0d7c4b1939d0caa5182129c5c709d909462e8884b0f1a00642e3896910f226a44d582a909da16347e78f7904a60944475898a935726a42e3801912d221e427689a49353171c00c896910f219ac2e88849216e0794276842e934f05d498b44d9848a13624d2cf8d1f9e091c7bc499f8ba2266e425878d131526667128ee702ae3c7a4a9c58d12a6237c6084995962e368c53549938b8e13b47ea4991957e368c5f04417875e105a4c7c3552b9d26364f38da31421262e58d8da314e5261e63c88df15d119ee33d838c930716c422a4981ad02306a4bec7531a3925ee00c89238b821d4c1db874b0e0a0c5c2bc91790ca20c7c142926f0bda19e439986fb071a0b6ca3949198ea60aa4428971527de1cca2f2c1590bc9210e1ad88428e7f078439f41558c56055222ac58d1245021e22a80dd010d1b0e26486c291d32464a21486f8a9a23a23bdc3990ef5184e452886e87a7184c1e949798762479222ec3bb08b91f8601187e08803017420043d781ba0f5a125c339049525de1c9920692eb0ea49b749738692574a4b8c3a707522c82438c3a707522ca2269c3a525fd006600c887109a525662c7895892df2594944496d96d625aeb408c9e92cf0e442954965872a0e4c5714959872a14aa49dc5b112430e4c2954871924221c449d8c2b15b20d6c1d385e70aae33b249dc8710b6230bc570893986b60e9c49bc5910726240a490c01910e213245748c3906b60e9c2f385571a01245e08d967c920b02fca64487180321d8665f84c919910936126876082c30e4c8598159297500660b0890510e200641d4883507262a7a482c87102c21a1c1488bb682c305844388019075220d41c98aa482c30064438858d2bda02fc2d98160803300645b08019120a2ca2488c3a7107b20f45bc490590e2006448289078b622daa482c58d0b9e21543f984bd161d23fe1078211090123ce8c58c86915306cc11d487190e2309a444c73b24160b3a438c01910e232dc5a39485231121c600c858d0e8e21c42e7487394ce36a45974871909242dc5a887f5a31233223a3c5b10b662d2226cc1051f9e449c7bc43039b4636a45e94019860600643fa87471862136461585b10b9e212c42a888d0fe62354609846318591d1e18180190fea0e9c41e8cfe86071fd400c830318720e9c3a38aeb107b0e5441ac35b2cf11d1e1c9830dacee264a181c58d0b62248c4248817061a21543f983030e8e007c60d4747954e235454d43038b1a16c449188550fe60c0a25ec2911b9d0c0e1d3835b07960e541c98af885b30e9c1468d76803300643fa8c39074e0d6c2e88ae910aa0e4c6f44161874e0d6c481839315d100660b085b10fea0c0c61782d90032118c56d430386062a7c1ad85910726237c4818c0d074a20f46094303874e0064231883d15c22b6ca528c72803317445708019192d0586181858d0b62248c4248817061a21543f9884b0f1a1fd40b084bd0e8e2a6c54483912add1d1e6d1801f179912f60b0858d0b621fd416cc3a70d0e0d6c146890307262a520b0c58d0b62248c4248817061a21543f9884b0f1a1fd416c8161116a12f41c98da92af2302225eca9b0ee62a620b0c0dd0b1a16c44918849102e0c3442a87f3109a1e2442588110f1a171c0b08aa5003e557c60b42d98fea16c42c6883482c313fc0b885a72dfe54ec10c888f08ee0f0c2e18e090de219fc339869b0252155ca2582cf041e13b41fb8dfd0e8e1e841c6852f0d5a3ffc09982d9260e045425e81611eca248421c8d26906b0e9c343835b0522240c1c98a848feb332465f883519821fd2348c0a3013a24e2186c5c30d220b2c356830c8feb16c42e38759016a248c35687f4906b20d465f483d8786170c0b8883c90bf1bbc3994835999220d4566483d828e1c345e782bb115a084447048358b1a16c4491884b0f1a368c5f58d4d18c220d43568dfd0e121c144288e092912)) (q (ReplayFast.packedGroup 6 0x2f945618c87073a16441a4969f197213fc2d3858704861e3442587610ba1090e2d38be5073a36a40bf8c59022a1bc470482430a5d1dae00c8161077e032c9fa814505960834152822486c3058400c80cb059600bc0c3961f197e0d6c4b282dd0fe21f9c2e685b119e10b7626983ca82c30064017818710d6058416e8b61030e00bc2d98361118216445618ab7151e0ea41c887cc86c3212485b918b192d0b7600c802f030e0f044358161041a0a94405876b116a35f41c682b716c216cc16e859115862adc55583a906c10b764608849109656cc3c68ab71b5231320b0c6c116c205840dac59115c1058646088491096215485b878d0fe606d4858816115c106d65f28ac3073a350c6d4817f1972316408a86f11c120aec17882dd036a51b2435c187005e171cb0f8759231e21ac4608b6090d7061c01788550fe621ac42a87f3109242dc0c3802f0b6625bc479486b968e29a400f8b3e8d4b01dc1a28164830f00640c3802f07e2008c67885b110d5061e0178b61030e1a92435cae1291e2fca352c02f0c2621aa0c3c019054e00bc5b081872d02325c0178b610b6600640c385cd10962b846a686a518e521ae2d981870b9e212442590b7231621ac64b46a59d82061c3a981ab06be1e3484186a490d72b84435966d06be0aec6a48cfe90d72b8446f8c728f6329a46d48b308d4b22345fa8a8f28f61ec45ea4673917609bca3c402f805e008c0584629868252b2017c02f0b861d0400c42438c5219cc35241179096260a037c3a5106900be08b806f005e008c26b899e822f01bc01789fc80df00bc011824310f216342d984d70b9e21543f98849102e01bc4b486ad10d62fe408b8cc890f3090c01780230b1a16cc26b85cf1092205c03789692cda1ab44358bf9108e3422435c0bb0d85090e01786130b1a00bc01182430b6628444358a40848716cc2c685cf0046212c446806f2cda090a43bc3b923c921ae1d48966907313245b54783818a03240124733852e2e521b0c38f0f9900be01783610e661e0c4cd88390f1a1fac5398b51003e2d1241cc67b0b6226523c1c5b30cf616cc037473386c21ccc4cd89070cf51cce00c83b906c200bc2e385b3231e1c344b487590d761af433d88490f0642dc15d81a10e662b348588133115a09ac139838d0af2515a399c5b30cf621543f9884b0f1a212485b8da30e662faa3c1c8550fe61e0c56683a92b622ac23c1c8550fe6212c3c68849216e1634181873382c242c21b0c02f0b8e163400c87330f060d843ac880b116a20e433d85b10e8e2ccc5a0891b14d520e642588550f1a1fcc439883914c61dcc5324839872636a4abc8b2c868f0d9c1a38faa8f07171c2c685b306c21d6440587830b99202e1e082a5041a53344058579018219fc051823b0e7226240d986e903b1202e1e082a5041a21ac11d80a30366235a3c1c5b3109242dc8c588550fe632349138c548ed70f041068363176a19fc060886a86c30f042e082a5041a086406e8da11f320d84a4094cd138e06cc0cf823b1ee20124ac8861f0c5238dc7ee8fbb03e611148eb473380321b0600e80c909eb0e1447d82c1033d11be1ae873c876736a46d18bda80df212442590b70f1a462c4c8402f80de0064153802f10ee0ecc2378b790b1a262c3c685c1063e212c5b8880b12d911be1d98b790b821d4c18f846f09e90eceb368b78805f01bc2c6802f07665a0455f43b3acda2be2017c5b300de00642c683b3005e5a042e6884b0f1a2642017d66d0b66163439985cd10961e346d18bdb12d20f9c4b182bb06be09cc4d3802e876716cc00c858d0d8217344268765076617043a9900d0e961af437f870512311b0600c86c10b1a5a0465846c1835659b436047338b663532360c5b30b1a1734425878d1b52321233dc58d0b99160e87b8b1b082f097487b858d2a525a044258bd92dd22f820d5c35f22d901be00c806f054e19ec424884b216e1e34446946328f6345c5308a8b0b66462c79d8a8c80df0a9c8b691ff041a0ecc2e3867b1092212c85b8811111a540ca3d8ab11e765334051819f13120324ac89737020a01ac03784c709da06ac2ab8583082e38142d9918b0cfe36bc55c467b8b1a1734a9489068cb30edc2e0875328e6403468e874b259e4f041b291990e65143e57c8ae90a1e2a5212bc3ab0382095a2d5c4c915d113d65b88b3910722d12237c5c1076e1d2c3848705062e15e48bc82a91112214410886c088af0a2c90b428f868a11220c3c58908dd00660c38c2f030e006414785890b1e0c5c67f428f8032061c147845709ea170c1da83c519fe445c0f244f5830e00644918b6288af33c42d885cd10961e3468b8ae0851f0ebc0c0828f120a33cc2e0966d063e115a147c3af120a54a4b40909110963244099888d0e1a0a3a26ccc0d1b522a7a237c3172c3d115e5ac8ced1922162cb40428fa00651ec636418792f60a3c0c384c91a1243dc574428f830e135c264828f0046283a147c187099230e40c3897b003213242c68bf91a120a3c3488b6a851f1964a9496810266212c64f888d0e1a51ec33d41e5ac121d2a0c3c97b03ca061c2378c48830f07940c3802317a1079600c897b030e115c26c828f0b1a1dac3c180b7017a4f5c0f244d98046301c2e8884b0f1a379c54a445788ae2974237c9b128c5115e0118a1084872974a318a1083cb) (q (ReplayFast.packedGroup 6 0x3b61d5830480af03b40da81d10b1a006402b8a312d0227d40b883c30b8a49540c68187a262201c8a54057830e17141e1858d0032015c152888f06ce334c2d785cd1092213464687d30f121d9409c8345170a0eac4b982530f8d0d161a2816500e21c8202bc187078605c400c8057041a032c2f2819080af00640c385c50786223c669858d0b5e173442687650f1221243e98367191a04e402b8b85075626fc4b9825394fa04543688dc480af0d140b2816300e2045402b41878b1a00640a7818706ce184c09c968104a5184e59e8b99026e0d74790425396060d141b38f2083a30edc2e381d10e4605c4129820d054645b4a9791ad1c0638142788613179249249c38a0d24fe078a1eec51124c1094e00c81d10e46163452c85af0b9a21343b2878910921f4c51b813907ba498450686ff068a0c24129816487bb223c2e283b707ba0f6450692552be21c821eec88f07b913b68bb8dfc87bb0f7450640579b9219a402b43dd8b8a0edc1ee818d0cd90f76334928323fa199a129c1ef0e3907461db858d00320aa40e885af0b9a212c426878d0f12094c0b885c51b6a5cbc447875324aa0f6c0c68133066e0c3c0b294fb00e20f742bd8bcb1a2e2a121eec5c50cd249e4b6e425383a20aa400c814f04a645b42c685af0b9a21343c485c707ba04e4b40883909d90f762c685af0b9a212c3c68b450cf64c3a129c019029e16340e885af0b9a21343c482a9076e094c5a281390d123d141ee833702ca562c58781e71e7d1a260e8858d0b5e17341298b45027200640a7884d0f120aa42e3883909da2c3c1a281651e823d2410093a71e9513b619b8165161e3c9c78f820109da11ac79441d185520064344972f28f20742344c2a9076e006434483db0d861ece4c18d028d870cdc92a8133111e212442688170f1205940388d03267602dc36186ad1bfa2f1493c857a8d1300642e381d107d31d4c43541d183a22dd20dac019036a0fa20c3c58d030e1a221f4c58d118216bc2e6884b0f1a24120dac0ed036a0fa2391c58d0e4506d60da87b30b1a16bc2e6884b0f1a0a8ca3c89188f675cbc2c685af0b9a212c3c685ff261e5a0433dc36b02fa2afa0dac01914b25cbc3e5858d0cf6212442590b70f1a1ebc8c581b487d3006407683e90b1a171c46b891b0f66171449147b38f660cdca3948d785520edc4ae4677990a529c57c45ff8b1a16bc2e6884b0f1a23aa129c58d00de094a1f4ca5912fa1f7c425867b0b6231dc682825d15cd07462d983e881db03b40e881ab148213d63f183850192007210dc0190621074627a80ed0576163400c8cd30b5e1734425878d03a2277c50c889d00de28fc4fa8bcf10e6495410789570436290c093953883a316342d785cd10961e344a981d1179e21cc10784b7199e227456644b785761bc446b82f083a3254c2c685af0b9a21343c4884b0f1a0ef400c8677113a25843788e090d361a5410e8b9b02d212dca279159273a074490744b78de20aec19b84b70bfe0bc225bc2e3096d25865a5806f1845254e15d83bd0b8e254c0b894fb1a7e1d648914957911a1e344ab49538b1a309c486c06f16a1235e0938125043618040c84873979e083c1de82bb02e253ec0d981b1037a086c6fe88b7032119de54e806f14cd13d6076835f09ea1784a39835f0b1a16bc2e6884b057629746a489e689eb03b400c85e114b103b6076858d003213d446085af0b9a212c3c689610b1a16bc2e6884b0f1a212485b8677016e032c6d588728cef086433b476b8f1a045c66244f581da006446b84f52e5e254a27ac58d0b5e1734425878d054613d4a3c890d0ed6132451444f58b1a16bc2e68849216e083415183bd12c636ac05b827d039613d24b1c839125d235e52c87ff0b5a1d043e547ff8ffe19ea2ffc1152b722d42076c58d003203b446b85af0b9a212c3c685ff12a625864ef8da91445254e2e285c71236248e18f855c923716342d785cd10961e3448cca2d121b529c2fd89e8920b241463045ff8bfe03b2482d4a7159923ce37095d891af17fc52c48c1959231740c388de8bff49542ff813d033d03b607688c08f6716bc2e6884d0f12212c3c687b313ae36a44f847b380de1eccadc40ed8b1a16bc2e6884b0f1a235c076892e91d729cc6d48b3891af16342d785cd00de212c3c68248918323043e5867a9183212442590b70f1a230459b94a714dd23062c688c1099222fa460c5b30b1a0d848c488bf95ce36a463b48b5874a29f2452c7d314f922262d783a70a5521e61c382ee88ab1154681486ba32a1572182c34506091f3609c86a48ed722343b589e928f6276a3b5d72d2a0628ba3b0c7e101611b6609c87010a711a265a6907b191119de00e8bea8bcb1a2440343e99956462c85b8d1307d22bca1b0cc0f2e5a2a82121cd1315e643dc5ff41b594de36a459b418789923312076c4c90ced01be1d7930e805f01dc14c80ec8033061c00c802f00de27840118a8f05361a1c2688ad880df00bc00c8023030e1d840b081b5293216441ad82430d522f74452806e848728cc36c8a4a836b008c4fb8b1529162d620c3c1870032008c0178a3b17ca2b0ca458cb682c30e4c2c885b30752173448185e52121006601781b5003200bc0c3816101960b2c1b0876b04861d8467884d30b6214aa3b0c39107262a3a121c3bf27ea04cc16585c302e2) (ReplayFast.packedGroup 6 0x34f4425878d11b60454aaf858d1b52368c408839302d62fe45fe8bd90a5611dc26491951c120deca0e811684372ffc6d1878d10961eca0e8c0570a1e015c00c82430b1a16bc2e6884b0f1a368c68b8c06836b0f0c2898190822f169c33f872b068a512a02bc019000606d402b81170b1a16bc2e6884b0f1a21243e981d102e2086c6fb8aa5235a1f8c15b88b5157d087e15d887305e1086e2c685af0b9a212c414878d0492086c55888f315de169c2d5817111f616342e6821b10aa1fcc5588773157e0b0410683c322b656c41bd83790b8a261c23b8687051254bc75f84f70b0e214411d93c9007e262210dc84b0f1a37da0e8c0570b1a16bc2e68849216e594c425878d1bee29ca08bc58d0b5e173442a87f3097a2a141d3821e80af045c2c681d1061a015c0b883c50efe310410d87e309a50c361d3821b9a0624ec57941d1878a1dfc0e883a7074a0ea410d85d110961e3445f87af0b620d84065801c84371f2c59b8d4d14dd074641f8834836b006400181d10b1a16bc2e68849216e594c42a87f3078a171c3ac81b5043605c41e180b524c21944186820d0fca123a186c003078a171c3ac801903a216342d785cd109621543f98849216e594c0da821b24c202d432881710f1a4f7caa9871104224d2c33b421b878a171c3ac8839125e29d46d08911003e2cac3f18b44836b0f142e3875903a216342d785cd109242dcb2988550fe6212c3c688d5061a05c41e180b524c2194410d8323041a1f942c685af0b9a212c3c6961d03690c8eaa98249183608445e7430d878a171c3ac858d107220f44758b451b421f8c438421f8b1a16bc490421b8b1a0e5444441d1800e0f142e3805702e20f0c3ac92610dfe074410682a50196064413e813300d606fc1948807195620fc31441d1822e16340e885b11a0a30d41ca830c83a3173c42581d112b2248457a41d1874e2a84a818c4280af2bcc0b08b748007000c94c8056830f554c35f8655225503e62e283c32865000e2c6805709ae03743f085af0b962124425800301f2171c10f88170f1a13c42e283c302e2135c06e80190b8e49540c68d8d1b1215742d381d1030e23720e8c0dd267602dc92a85c5078605c400c81d108a61f8c077c0ef2295074606e87e10b5e17141e181710b1a11dcadf8ebf0d5a13dc6fe8587064623fc1c640f98006015c2e384d701ba22c2077c20f269644c2001c21f0006171418f821a8007087c0b8800311f60adc02b80dd0b8e0064278858d0fc2135c2d785cb109a1e244278781109620443c688490b8a0f0c07780f903a24e1c403925483a3163426b85af03a2172a07cc2a3041a1f4c0b88d412cd2379c3a1889d2e0e0dac07c916d066e381470191f102ca19fc7b28077025e122a07cca7d18ad03be2c680dd0fc2135c2d785cb109a1e24427878110961e342e283c3035606d4b348de70e865c1c1828b968007015c10f858d01ba1f842d7841708ee03e41b5837306da0dc475f84f900062a942c680dd0fc2135c2d785cb10921f4c40b884b078605c4b9181b515de1ab453e8dfd157e1c2c38382bb08aa1bcc68d400381ba1f8407c83730b5e11dc2c683711d7e13f427d836d06d60dbc26b85cb10961e3442487d32cd2379c08a84bf000629f460e887300e70d7c75d40038b1a135c2d785cb109620444208daf0c2a1e34b3481191bce11dc42787811092205c42a9723017a273c35786b101de023c2448073000512fe2c684d70b5e172c247c84b0f1a19da07cc58d01ba1f8426b85af0b9621343b28789109622343c68849102e35045529723017a2be447381b50d5a1abc35884bf01f21ca43938dfd0d061b4436986ff129a217422a8abf0f9a0d24331871c88ab21cc1af8f38882f2ba406e87e10b5e163426b85cb10961e346f38d08843f015c06e821f0ec22d442c684d70b5e172c42490b72b6e332210fc21f25310c1603b8e92843f037426b85c709e2362c4198ea5091e147a08bc4c91a05015e02b8019022e0c142c685af0b9a212c3c6821f17d50d161fb852e860b2f9c564876b1b45087e6d18acc822f045c02b821f060a16bc00c83450b1a1734425878d13190d162e28171076e5cbc99d9255031a030c1a2940f13463b0c1f4d3c109d90d1699d80c305760d7c98b43058032094c121421f822e015c00c821f068a0c121d9c139026e27ca1a2c5c707d10c162c685af0b9a212c4468345060a160c5bc43458b1a16bc2e6884b111a1e341a28da30766518c2648aea8767211c57c4345952a105c603421f822e015c10f83038ea6465410d421f80321f2c22a884b0f1a223410f83031b46518c57a43039522105c600421f94de368c58c411780ae02c402b858d0032087c181858d0032094c08b85af0b9a212c3c6888d07660742129c5c50786063492a933b02e222eca3993c11fe5045e3ef811704a5087e02b858d0032087c181ccd30b5e1734425878d06062b3210fc057003217941a285ff0c262a94153971506ca0d142d7858d0b9a1d4c2ff8613154a0a9cb8a8849216e29cc2e38dab016e43f435d86bd043e1572309c58d00de29ca2ffc58d0b5e1734425878d1b4636a45ec43b3876636a4476952c8bcb00641a2858d0bfe16bc2e6884b0f1a06d42c6841707650d163e587fe860b2984a318a7484a72fdc68290f715cd074642581b5911a1e3433b947b1561)))) (q (q (ReplayFast.packedGroup 6 0x55ec34881b48d831b040bb46b996be1794538460f99aa33f46228c83074e183a344cb6f097b0e9c2f343538bce33d2180c9090591094e09c868882c7046c0b184bd01a505de5e38c0302ee335457b839d0ea60c048ca8d0d04a60d745bb969f026a04dc656966d1a210c060bb8cd528f205dc66a82a7188a0a243a98d07178e320c1a98af7076e300c129811b16ee0c041d786ad0fba4a1c68846b186be0aecb19866724ce192c895465990fe1c72129c1712e5e094c99d94990cb11abe1ae8fa48d3b1cecb2481d88d13046c4df87010b6a090c25ec4bd0f0919961b6876c8c5304d41a4969e834b0e941c886ae82ef05dc0d2972f16ed069660186290349173e34487a90d261a6437381d905a106961d4866519fa05dc601839106b60f1c3f490b71a3e344417c8c830d622bda0bbc177195a300c622839106862bdc30b87eb0f1a1ef434e8d4319063434704867f223905de35c8b77188a173c601866519fa17141ad861702ee08840d2417795ee0d6c30b87eb02d60e440bb8c828d73300c62285cf074e576c9db8c448a3716a439c88990dde1af414f41a58b5217140b8934b261a161c92a8147027a142470482071c160aec3f587bd0a360692358c3a90d5f0f1c3f5869d82361a0a0d0c3c10dde0682344cddd0f521cc437686bd05a115ae349821684434f7c3d341778f1a420c0bb856b04410be617c86930d32250416786e90f410be62d487391bba226437786bd05f11a0e3c6817683431ba434181d922b24c6c0e681a08d0716a4098931b037919ee3498699037919de1ad94b48cdf0e3413983348cdb1a6444c466598060d6c57b8da30f1a1fac1e78629852e2f1a309c1310e95183e2f28af68bff4a9c19a45e58b3652922e7c28d18050e061c08283870e0afc141432986524622127c20d04760f04a6681b313121af435d89c70af2093a2e5c7d908910936126901c8b570b3c3d044c98cd21324333458389f219ba2a0c59f257d14e62d187570bbd145604880da8a2713e428a43c9852e0d641e4451191a237f2287c74d0e964f7c32895530e221504a55437d8b861a7212fc37d04bd13f6ae3860489f757cca7c44f1878602d493081712416271c348851089db06f43a744d985760bc226bd55b17d1132634d86210e71122689992232c01114e1b4887706cd0d163558fe0863f053c45942c386820a44abe828e84870cec069c2431b5100761a28da88007000c570831f082e007400c80d30606000c16192550b8a0f0c0c6815126761dfc2d781711a7a21543f9801f291e2f9440395cc863f034c2e283c30606000c161818d24aa00643bf85af02e2105c00e8c87156e28cc1c98d3d291e21545ee87f3100e24fc60942c3863e0b0c06e84890e4a105c163800308a62b8225fc701027216bc857837b0fd212f62b390c888a704e42d78d3d109221343e988310f121d94380834912e643444df853d0e3a14e41848165023201440f7860f087e13ec03e86e510ea1dd218fc2c301a60c0c00e8003190e2adc1c98d3d10aa1fcc1ad82dc85870c0c00e800300320c7a069c303003a000c00c82c308a612f406984ad14d1034e2c88d3d2d0221540698b46897b321c55b8161167d0b0e1618adc8607105c18184898006007424485c700321ff425e961f1fee21343c4884b0f1a29343e6895a897b587c7fb884b0f1a326468b8ab687d30fa410b431f99262b7465d8349074a0c7c49b4489803a000c00c8cf9091249540998c970692000c00e8c972c3e3fdc42687650f1221243e981650e020c2438e81ef176d1226b0f80190006007467c8ff7109a1d943c4884b111a1e3442488310fa616bc06e8453192e5a045b18a69074205ec39387010692046436d83090a7a1c742448164895b0dc42b3968089471fa415c88a489171c044404489887e07bc22ac05b29b1114e09c8137167d0d8626884ac803b000c00c8361003a105c570859119f216bc229839306f614ac1d382bb185e46b43328bb688a732fc5e7875311760d7c93086790e1606f40d0885f0c564e4220bc00300322b842c88416863f16c4677401d86c2000c00e907915c2000c00c82c308aa34f200ec00315c2000c00c8591003a0b0c7fb8849109642dc3c68da908a50b0e65d816116b900762c88361077a000c00c875309123fdc424884b216e1e343d88da9261e01bc6d5836b09b202dc7ca8c6f18da0c7c2d395b70afe51c439b8a270dce1bb400e82a70586539c35c448996ba16cc6a68c7086c3000c570961f0032000c67c8ff706c2122467f884b0f1a122c8418bf2891f0c7492a448b857621cc4ab4489ac3e0064001841799f23fdc425878d082d0d86b0f801900060d8467c8ff708ab212485b8b612ca632fa229cc592ca61ec21bdc35b22fd0d8600c800306f60d841af82bb2c3e3fdc4258cff1a922b821b0d61f0032000c1bd8ff710961e34b0f8361082f36a4639437bac3e33ec56e8cef04ba16c42e684a318e10de670486f10cea0bb4117912c86e7169c3788a9286e30eb438081c2849309243c5436f842600921b0cae30bf62aaa1a2c11b06aa32ba194d0b90c2d0c8e1a695ce861b012c8eb424990624342121c11b195d086e09c81371679074614594e2822f0d041844087852a297202bc08729f9000e08b805700062a542d58687052e2a1208bc00300ae074400c821b0b5e) (ReplayFast.packedGroup 6 0x15c96d85c5064a021c26f84c91561137e154895e810f015c2e2832500222ac404384c98b22321464096e71fed021e00892db00ae17141928ab124aa04cc99d80c3078652641be859118f2321462a8bd90b620d242e6937d010e212c08a85a509fe102c44684df0a5d129e8f98dfc80af004402b8c6087db171c25385af104d0c1e1f5933f1bf9004602b92db00220c1c0538302860f004434885c7060e1d64142c003046343a4378855c81df139c2b1401187da03bc00884251e75004699d80c3078617140c69255281e08c40088b8f171503be1f680032676030c92a85c5078605c40778285099238242b5934a850b000c92a933b0b8e1d6414284d7827a060a077c3ed00064cec06192550b8a0f0c0b880ef0b52132415d8221027a1da4ad244c98b5206340b8940f1a764c344d143ed878617140c69255003204fc16442858b8a0f0c0b880b524c20a141f640ef959a03bc66b44b78b0212da077ccc901de333a25fc6d9157d12e61cf942315dd12de2d287f90a5d061e0c3867912f1129e9f0948f04a50fd626882531a023acc68443e9952a301c7598bfc87bb29744f38d4714a90c1e1e1817107ba02d20bec5b1099a17220a2c8e51a75015e02b8c11028a015c558414580ae0fd463c40f9868603e2093c40b08120c1a043cc7901de31f202bc057024e000c5528087072616441f4884b0f1a05f2043c147094e021c61e81450f1a557a253c1470786170c1e281710b8e1d6405a8285094e3acc61e44a7987e30741d2919a87d316442e68d3d0b6230d20a2c5910fd6212ca9f801f1829049e02b800307d2049c053814487a30a445424145872e0514167c14324a9051655f84bf15e5049e92a813f028a0b22043c5c5078605c47048e9b193a0f442ab869308fe049c43782cf010d127e15d93a487d3127c1d382cb07d1127e2c883a7028e0fa42d889431aa10f462d483d087eb0e9c2d883e98b2224821e8c6f11c1213fc2539118850b327423e8284872f0a3454a42cb8b5e20ba0dbc28d180d060e06382c8828f0f0c16589690e1a051c45b40ef8b62206a043c777036e154c283860080af021c6088057010e287202bc08701de0f1402b868709a230e2043c087145a021c5588393030624fc3f087f10fce34f207cc7012b9502662c785911565021e04381710786171407c92552676452c5e78099226248fc2d4801884a7134457442458b8e21aa077c02302e203ba120c5b115d1021e1208087074e09143f085af072a59c429542459b66021c1ca9671074e0f343f887e70a8a0f14b388ff70efe170c0b8801907864cec8a58099193a293c2d89526810f59c41d389e914a60e4c2d880872301090614a83a702e20904122802301dd0916b0885c7079a1fc43f382450ffa16bc42d895915d509160b880190b860f0c99d914b01323274b0d83d115d617cc57240ef87861714077925484830e4c2c88295074e0f3411fc9470fd5060e2c883930f2624fc3f887e707a22f5a0b6c16d026a08fc0c1824504825192118c171061e0fa41c6422f8752265a115c2b907560e5c99b421d8b3a1aca107d2a92341050e0a1813d059106d607d933a836301948aa849e833f01b40a6400b801654da0bbc08100fe00920a0c177014e05dc0da814102e206c410682a507ea032c1df957b243a09f4a6680a3033e195403588510972135c2ba8738836305040bb81b10ea636d20d8c1b104a606d20d8d4d1028206d410e84b7041e0d9c447901d04561bc4a68821d041e0d9c25b8141078605dc447901d045606d411782bd099206c430c422ba9a208c411581c129522e9c4338bbc8993050410784b706ce17141e18177036a21b49c888af031a067a25bc141084b03cc99d420f828249540bb81b5179e21cc0a3820f096e1572129c17709e20502118cc25154630ec91c85e68457322c91c8252828305044be8176828306d40a0822b02ee202c8ae8367046108ae0a0915d06ce3eac0a0915d06ce06d40bb821d1f0e08ac11b8e08845705048ae822b169e29c45b792e30bcd08c60a78844845705048ae8367043a3e1c0da817704623e8c212822b046604041798f9f0e5a12146fd8f9a884b252c66a8f2125c604d4129cabd0bce328a118c141036a05dc39582350462094c179435387263fc2129c94b1e4108c60a08135195905060da817709ea17840a0422f8de23824176867f018208ba10ec21d19a908ae1a98ade843b31141488bc6829315e42bf86132a4505060da8177043a10940a082311c110506a688af7028208ac5a74141836a0ef40bb821d084a0e2c1088af70576094c2e0870d11c222b40a48141033d094ea688253023a3432212c3bd02ee4d2c060867f176a53446be422b8d122c9a10ec177051206d457b821d04563824686886719a908760bb81b5077a4d2c2bc857f0992363c67484250de238246cb821d0e260012212d34b0afe0ef42bc84c902e6157408080fd1bf6067c212847286a732f44b8835284a7344433b87dd075e30920dac17712fa183c0da8cbd1596166caee8c5f0d82322c15c8acb02ee0a9410683c1198e36a4129878b19a256cc3488b4e836b183c36081b51906183c1e08177054a08342f280cb032209f409981bf1625179615c83a50c1e0f04aee8177054a0834ad886b92b661fa20dac177054a08346298abd192a179497181710196)) (q (ReplayFast.packedGroup 6 0x21c3e681c308fa327a10dc2c7002600c42e382f90eb2086c1ec85570cd6022c2e384f311d23e7c2e88fcb1c5a212c101878d150a2ec4a4a8a00843700c42ab866b0116171c27988e91f9638b47c682012d0507b62fc972882cf155c20b405383b2226a018c48300320b1c009823d0782059c0f68311082e4a1c2e084332a86099413586bb0e963abc7c2830b00a6182c2028fbb0a6236842a5854f1f923cc48f386471006202488687b71ade0ff40e48f7100620bec701959d1e1107b6163801302ce0f0418892870b82463c35e874b07c20c4429880190a96153c7e48f31082e10cc7cc83671f56037c75795f324d651047c281ed129d059e0b382b50ea60f642e383710ba2086c425878d07ba01dc1ae8f9f12a2389a0b3c2c70026171c26483370972171c1b885d10436212c426878d0f120f746e6807702ce04cc08a83e91f1a25444cc43e985320fa2264c2c70026171c8f7875909730be42ae41858b5e243c16d85cd109242dc2528b0f026e16ccb7e8b9d0176061206fc0df03fa07fc71b84711fb9037e16d8a071faa037c8e844a5940a462c4f540d190020344493447da93602ec58d40d181a22002235d5251095117e1308e02885f270c98844178b8e13cc4748fd487eb080c1edc0fd1c6d0e5e1cb87970d190e5e82c88191cbd0de626985e686df00e4b09432ba3521e8caf0905885b30b6404142db9262283216cd5ef2b0505660ac891e853f340408e8ae8838700bc3e68be083430dbc11241879f1a07d47e540cd857644dc1954019858e004c066933b003214c41df8171030e02d2097c2c708a60b941388f711f0a07740974187a4c209d435e87e4810f1e34b38808713cd033e0ec8501030d033600185c7038617143ac80190a6205c41638013267603341b38453042a09d428d8699053d033692a80cf019a0efc0b888070342503c0a8963f05b106862d482bb03422a4a16ccb8f2ad507961c382bf03b209fa0e1d255003214c41638013077e05c40e1933b019a033c13181e483870b1c009933b0196070a122c4a5020907964d18979281d070e16380132676033c00c8531077e05c41ed8f3b061e503c47d9214830f1cec36781d8828f17148634127950a1e34a4a8d4916fd021e68b90831425006616380132e5e171c0438019000e218c4354087810e091400340878fc2021c1638013030e07940e182db0aae23a47ea80cd0aae051c0938529011619ac16c88a3085e2ec2093c4ff02e21694b7f847d024d0b6e05b83710ba2212c3c683dd05b6086a1b8c3f514ba295475989e683cb021c0f281c285b700bc1f441e5858e004c2e384f303ca495216cc27b2a5649aa10dc5d1109622343c68bbf043652546a38b7e84372a1c25c8a7683cb117c23583bf02e2153c6fe827504de48741c683db03b20b6c16b84a50c65070e9eb8086830f14d4043417d80da0c1a043c087058e5cbc0094087858e004c3bf85c7010e1d642e183bf03c9021e163801305f20062009c17d0026015c0088003030e01bc2c7859104360ec41af81c3289e021c3788af8810f021cb0d421b830e01bc2c8858f04365c441428ac0830f061c2c78ff710961e3468b8a72842f374c539418784365c445bc41319e623c841ec8f1e810f0edc2d4875302921cdc0c3867b0e91004e0be80570022004c043813100de05844c24131862e3fdc53996e716f1021e495890c8027004c0be8531010d004e0be80570022004c09841b7996a133466441318262163c2c8831712562a5c0db83af2c5e594a098c06f082e3fdc42a87f3163a2d42009c01102fa015c09882ad042e0ebc0098d1f216e212469e83971599085e1568216843714c418842178a62053c03781370b223c7c1cb8285156904c6008817d00ae105c10d82ad00270ef415d85310b8e15746bd85a71c124d2c33a8ec3042e3a74009801b029a0b64098867b11920c6c1bc42d99e3e0014456853327123e2a10dc0570022105c0be8531029e086c1568f1e843716bc09c821b127229920e1c115075e16bc298806f026e159c69081c3066e1bfc9ce86eb22b105f6008805702fa2dd45798591075e532405f8d02848b218c122417d85b205f41b88056895b47546a343e78b66586c2e6884b0f1a5a046538be31a862b021b8c371075e12b405f858f212204cc1f3896a895b163ca1743718032170419283710b222be21b8c0190b820c941d7909129925a0409980bf07ce32820bec2d900220dc418b8b7914e63acc5b8855716d62d54b73817c86e318e400c43178b1e164453a42d980ae0dc416c84ad075e16cc2648591282602fc18b8d088993256457c44ad80ae335c2c784ac85b30dc402b84c902c22ba416c80bf15c21634a0942d995d2462405f90b728261fa42c582d915de1b1454a44c986e2015c5668591095b0ebc256437180222dd400885c706e21d645a88a7316f2463c5a2801f0fe21f9c483952686e3004402b801906e21b145a883a716e2466c5394371882e2d4469b87f10fce0dc42ab85d116aa13345b5437186e22dc2256d4c9017e332220bcb51051a2c6a1b8c86714e50c5e2d9858f0f6904ee09d837080af304400880571652105c18185c7189216a43a9831710d5105e2c795292d02212c60d82bb06be35245524285826e12b202bc011184e015c59440878b8e0a1202bc1611549004600884170022) (q (ReplayFast.packedGroup 6 0x532405f8c7884730a941e080a3299a093c3c1867f0d360e0406090cc846316d4a0a421b87724c1210bc3a9078d08562ca85128427165ca8241ed8ce64cea009c2c7002507960b988a0839f16bc1b041c3801e32120d5c2df020906863708d0e831316cc23585cc830b0a6c4f341798fea309a0b3c73317b104be1de8334824f048c5b241258cae4b22067c9351459033626381048193003c51640c5867a122a043c5af101d014e1c883c88033027c064400f801e0b1c0098003014e008c2e380190fc606ac6d082310eb100662e38053010e1d6400780030032029c3f08023029e3cc409b8346810f003c163801307825334001820d0b8e0a8ca1a80a701522624011873b0d7a157429080cf0d2e22a2029c00f058e004c00185c70d8a12e2025c3b9039622b200bc1cd1159003e00180530096005c1638013001e19ac7ee82a70032021c1ed8da1040607bc0fd8fab1f0a3dc4133845e801f003c029804b00320b1c00994171f3219ac7ee808703d207d47c293851ee1021e5428b0f02c22ea2007c2c70026005c029804b230a171c00c94170ac6003c05b8e371f3246148c78086801f38dc2d2850b1b4209140828fe5092a128464e923f27763eec2a38f311f9200b430a80050872003c1ff404b818a005c07e8053018a005c00c82c70026033428584030aae3eec0798e37005a10cc24183fb0fee469c15380dd1d5e012c0528607024e04947ee969308b23ff47e4826b256a3fa2093c367029e3eac0ad8f30819b014c00b82c70026031418882a7231e0332092cda107ea07bc0fd8fab1f0a3dc40e5938a819b0c4471b8367118a0332062c2c70026014ca0b8f99002e139c7ea80c508b63f240788eaf09662eec664829717f10336798854f0a923fb2062c2c70026005c2738105016e014c71b809f0192505c7cc84331b4200642e38087231e157428585a50806140c0928fbb1df214bc097815d1f55021e1b383471f5607f44aa941329920eb45cc4053802e006416380130b8e031402983b905765bbc3ac8e090de23a6c17c8373010e1a4c33d869d066e14840b481cd115a04cc2fc81b905e204540cc828105120334093859102ce52d45664167a39a2b22093c5cd2122212c426836b07521e343c4817f2b722b22066c0cd0b2229ca066c5cd109621543c687f302f20f3c5334053818a0b1c00980170032171c0298759078238243788e9b05f21a4c34e814f219e03341b38373070e0afc0b480f3050e073c16440cd8032053c86782c70026027c2e380cc80a703141638013002e027c00c85c7054e014c0a790cf019b1584064c4e702ee041406482c880a7031427f85a5002e0b1c00985c705f21d6415391ef00a6155c37984090cd6446417186330cfe030424d96fe810f16bc3e54053810e03342908052818b171c062855c81df0f040ec8265243903162e38563002e0b1c00982f90b8e1d640778127018a1974312862108e20b1c0098017054e47bc19b80871e760be4b0d83c1003204140b380b711364c4437f9557022a19643c6818502f253241d68abe830b1e340e140c5824e005c163801305f2171c3ac82a71e76021c07785ed0bde031444d818501e2152c11c40c5824e006400b82c700260be42e38759054e47bc79d80ef066e17041e0873b02ce020403f9513031203149e089a2831301fc04080710b8e1d64153961b0342116c2838553026606242d985cd21de21320c4c189038729cc68b8b78831343bc3c74167820a031406493c1014a544c4d140ef8b8e03ba093c2c70026171c17c8759010e005c1538f3b23de586c2e083c1003252e4066889b0d76076415f85ab05ca24542738167024e2a1458785b30b9a212c4ab83e6830b0414ac3828082cf09ec13995890209049e8d293f10af503361e0873b0e0a10ba043c6bd0e12226a018c5eb0bda19b200bc0170062105c2018fbb232a120c0b380cd056a0b1c00983c100325c7404340cd858e004c1e080cc81bf04e409b8b44819b0b1c00994171f324654003850b00322bec0f68087019a5ca457d841708664d8418c8e371f0a079c0278ba9150a062430340cd858e004ca0b8f99082e00647d580df1d5e0bfc8fa4087800e053c0e18f30802f021c15a85c7010e1d640188e090d2619fc74d86f1058e004c1e080190182005c33d934b0a421a741098169039a22b48738280802f171c043875900623a6c10d88630de238242d782c700260f0400c836706e60a0c0f280b700ce499c16c95f30372486c16d85d1109242dc2528dab002e2bec1bd8b02810f086c43185af0062006416380130b8e5c4404383d92c7e061415d86b1024e085406692731a461584a8c846d2a8108560a681cb00be3332093c90f024e46ba0c2c289029e06140e1835d0261070e0c281370385021e00c821b1e76053c163801323de00c4b888863030a070c09b8f1f010e0b8c78d81f503e607747948e1511b23c72043c0190062086cb888f3b058e004c8f783c1297e218c0c285c70ac2100c0a78999010e08549bc81c3026e38540f98f1a838716bc18b81c30b9908562bd92ad08e6131c2e881c3026e38541008f28838721343c4884b0f1a2de45a282170f9a27b2043c863030a171c2b084030b4a0024af98225042a021c93c93a711c622e4257931f255612da043c57b255a11cc26385d11096213c42687810f12) (ReplayFast.packedGroup 6 0xd6c00843118146268a17fc01323120b2a141c1f303c23e4c7bf929b24ce3aac30f86230cd63f7c7da8459090a43d47e187fb0966553a120c44305fd005e1dc870f002d01be1208b3900de07b4642823f8786068a0f6cab10e4a01bc11f8c6103da31f4355812d0dba04743aa8f1883db0c441208b3903da01bc188883110fa0c5c38e8b950cc20a0a18bc35d17290c4603782458dfe47aa11fc59d047e0912141c55b18d109161208b3906b60e8403783cb074e3044a068a2d07ca2e52120c24504820914630828319022ac4187c39327d10a0e558806f0aaa31f409695de848b09141878283145a01bca0585bd02de4afc7658c850b3e1a9c476834518f90c3e0378283285228b2001c00327b9050600181408617000c8a44303800624f217fc0032a69024e001809285f7000c6e142f98006445217bc00322250b9600184dc85c3000c27142dd8006138216ac0031a210b4600184da8597000c68342af800633f2142c0031a190a0e0018c830ad21ab40b78c8523d61d54558828317b25024a1a828918222e5405c8003190605bc64280772b450a0e63c8003156216748418791102a1e2c40b90b7190616f405d82af1be23154639870d0b4232042ef84c309ca31a2129c341026a0ea414a80b905ed09160018755190509060018c6119062ac41c98245048231f2122c00319061d446428eb3156109069f48555190107b60018c830aaa3204b4c855b026631e41188c68839f0da439e868f1dd1070e036805f08e506de2ee8472831311cc2ad93ca830b38dc0ab8ef883071584055c5bd0156177a0b3c2f9145905862db813705c2434c38a8d2082935034707414387264b64aaf413f87824f92093c003178d048e0018af681f301a499f40e795de03e455f40cf8a46038c0728e0c8197032c5e086df1725032e36e86e1172d032600180e6818b000c3bc40bf8006300a04cc0031a29021e0018b7680df000c641405790d21422026c5870d9617a4284402f800632b2011c00314b5004e0018c448023000c66a400f871e24fa001c00f0022004c0118003014e31e42d88ab10b22059c1bd40238026008c0178a2c8047004400987e1145a2ac469e88550fe60fcc5ca401180260044630401380ae008c009804d00de021c04c846309a6155cad887eb0f1a529c57484cd15a9026657982cb1a99021e1c788df106a2bcc23184d280df015c009804d069e0e3c0019253018a01bc2698abf09460b72037c0cb02860642026c023002201340db8acd1a9a155c043404d8022237c56640138046015c00982c70022171c1aa804d00de1dfc23183630aae23a4a8d406f80de02642989253152a06141f6868680df02641c785a7058e1f849298253106a1a1c1d383a505122a940378abe8133495409983552ce2034c4f3404d80ae00442e392550266008c1aa82c7017e02643bf846306c61b5c02640998022026205fd67101a6277a04cd253159901360268f9e80df0834a9783c302e2456c4288be90e71008e011806f15de35342d88d0080df0d5409181210dc2090403740238022008a02bc09900ae02fc53989071a9902fe1c785f10752058441a8ae9099a2bcc2ab8ad480af004402b4099813202fc06485b1024e29aa064c3551a9a29b409086e100dd02fe1c785b307520584496852a81330044492828301320e640918189169502660088acc80df162c1c790371206212c1ba87cf05a9015e02b8a670e8e353202bc0110b6635345664023959a048c6674013862e163c12e947b112a1f9c12085cc8023004c00180a70026004415394790046003c04c8057001e004c008972f16722ac45ec8c372a51015e0e1802380260044b97833c8027015c0118011002605c447d85c5076e49540c6830f22d9004e02b80110546003ca3c8013019e015c01180070ba2212c05f806f05c902fe517950313b501bea818ab080af004c064802f801e31e4558948b17b1004e008801303da00bc1888316809b155c279402f802600440f682f914b9004e163830300ae00bc3f085fb005e004c3f0925314ea494c09b81cf15d5004e00987e0805f01bc05f802f09a2013468440bf809a2de2017c04d180e342405d802f179501be17f8a5c80af1d4c008814906ca51ca009c5fb14b9004609f80bf0022015c0018013064a170459c8c811562164403740bf827e060c181813f064a17041228af3027e0c0c3a991750d321a4c5c38245027e1d4c5528a73152a2ba41d78285231202fc55f879d05a21f1454286ad08ad091609f8303064a16b46a641838a6a000a09fc013027e004402b809916720ebc122413f867a0bec99d925506720c2c1818af3027e060a19ec339062e1d7c539433984ba0c5e57c88cf1a110c2e2fd830a86230974a3d889504a64b2a17dc3b71a4a0bea185d25315f10bee17d8057002632142c78a2d2caa2ce217dc2fb05fe0136a3d88950fce54a40268b6a85ff1d7c4fe42fb98922de452e83af1b7e342217cc25d13cd0b9663d892916750b6e8a6830485b30ce416c426580be05320a4c3b7029216a48ba85cf0d321a4ca3886fb05a2456c132947885b30e3c74a42cf876a4fb2143c35502c50a0e08d8121158d0316008925300060a0c57c9255018a050c55f42838022494c55285af000614d4566834d071e0e9cad889030fd2159c41882cf097d093e44f8508848b))))) (q (q (q (ReplayFast.packedGroup 6 0x155467b8629047e2d820cec067055e3acc2aa8cf680cf33e4157835b061e2d841e1806724c2067437f8cf72b96068c67f406799f20c3c5b083c3055e16f41ad8393048a008c17b825d0b3a01bc3548bf300ce1d3c37f94690da2087c64b956f02721fb43c48305176d087e0b88393048a008c3f1821f185e045486e893e80cf0d6c67c824500460bdc2ce86a917e60974037830f16c20f0c0b882af0b7a1cec14781330272065c64b87e3115a019c8c6428f86b633e4122802305ee16743548bf304ba01bc1878b6102e24df408a80050e02325c10f87e30da230bc1d38976833b33e41878b61078605c41ad824500460f1405a92610ca21bfc0ce80d300de465467f859d26fa51a435481150da22fcc10f87e506ce21e20cec30f16c2498405a8651055e0f0c0b88139192e0a3c0ce8cff04ba127c037428f816209161578ae10726091467b855519f20a3c157824519ee0d6c2ad8cd915c20e4ca069255185e04cc1d383cb0fda1e24b1e8bb6848b142c1228ae12abe1e5444b8393055e346467f82f7047e463c5b08629192d0a3e9f48b60848b046467c42118b7a0e0c106821111864f92118c0871d662dc42aa855b16ea2dac5aa853108322d5458796d70cd601ec7df93251c5d059e06e8166823303740b3830f01cf09140738b7114e60dd4aaf811d01be1e3c1de882b034608545bc40e78a620374a0680e715de30f41ad8393074e0dec92a8d011a1e04cc2da90f312ee4df487083cb00de1b4436d811502321fa43f687d310621e240b2828f194a1c0418482c32a1a08c422a853c851f087c1b9968a81cf0374073848706e909160918141050a0e4c04c818da8461b74448882b0425059e01180e702ce050404391cb0131059e0738167157e29cc38083412ca642dca2387e906da55ba0b3c0e714e60d6cb2990b70fd215cc08b416380de048457741178c0a2be2073c023024608fc57c835b0246058c92a80e7027a495409985bf072a50340b88aa515de2ba40b3859f0b6a06342c384f7022e14da0c6cae90b6a5034552925502664cec2df83c3031a0e5408b853d0dfe37f416488d0822f20ec3f983d12361039e091925502664cec05b83c3072a0d6c2df940d02c614c455f870101ce2a9457481670b3e16d429e8d3b106e20ec23a87670fe61f6c26291b1048e045a0b3cae915de10642ad8ad482c70f140b18141062e1d6404c92610dfe572a0b1d40d047e2a941d3835b15f2165436e83d112fd03be0a08098804703bc52e824513fa08fc01140d382c6159406940ef82ce0a3c52a80ef14820e5412289fd06b653cca01428f804609144fe85550ab629645238529051e3f220b3c0ef1482059c51b8343074a0e6412289fd01de49544f38a4102ce28dc09980230ab6291c528801f0fd220c42aa8a590e0208c20b3c24513fa03bc92a81331482008c1ad81670da21b7c36e806f14aa279c2ce937d022a087c50890f7149a156c52383390cfe4ee444887892c7a283219cc023048a27f42df81710eb6572402085dd0aed059e4f380ef14820d6c12289fd02e2430c0b38977112e0e9c3f98a1d079e1f8cb5140ef80461d54077806f0dbe0d544f3811b0b3a0ce43e88a36867309144fe83b500465a648f5831d07bd0a3e20c8a50848b0a3c1ed8a5d048a296409b83e514820d3419c43e5848a296409b85b7051e008c8f589e70dfe0a1a122c9e707da28dc09a83ad07ca29041ed8a5d051e008c2ce824509550fb601183e514820fa63aa918e87cb008c1ed8a5d051e0e6c1f243dd826a0ce636f833887b70a3c1ee8a41069a0ea41c7802307d2295409086810ae60f6c50e8a371a42092c15c856f02d90fa61f48a590aaa008a1f4c3dd14820a3c01196530f361f5c8628573146d0f760b78022851f0a3c4f34339872a18144ba83390fd50f6e1ad83a9004604d409b8a3714b215cc2aa8a5d073357dc52a428f80460fa41478135146e463c3a88398851f0fa41ee80230b7a01bc1ed8a3706920fb4520875502de45e48f5828f14ba1b1c50e83a103b225143798a5487db008c1ba83e487330e6452e43e987ba1b440378a59026e0f6c51b83490e02178c09d80ef14aa159c52086f12a9a29721edc3db00dd0f7603783dd01de29021eec02307ce0f7452e43e78b4651221eec3a900460e541ad93e92bee0f9452c43db80460ef40d18a5d01de29041ca835b07b625d2147c3e713fa008c8f586ff026a0f743cd87d7051e2832077c3e713fa008c0b78a5d13ce0e848f586ff076e16f43aa91792812214c1ef8a37141a0cdc09a83dd2d3e1e643cd8a550f1a1f5c2cf85550ab605ec22492bf029e47cc9b48115143a467c07743e7804647ac37f85bd0eaa45e435696991abe4a74099940910a602dc50e8289146e28340e095e3051d0f962aa8a5487bb462c1edc5b914a10e66011875514820e643f583c986b646aa1ccc0230eaa29041d0888d284229542aa93e914b10e1e061933a870315a492391ea81f70ed46af85bf2cf603ec29c437ba8fe13ac2af4375872648121b9c3bb246a16fc26b819286e3168c3a8850e85b3500c332887c849704d416c824b0fd215bcb0141c582e2098cacd81c486c33ba471395012aed0d3e2f58b7a868f2f443428c2e868b1df470a815d1dc50cf6150838b018219fc11d954086731594a1d43259f4638c40ae8ef2862f) (ReplayFast.packedGroup 6 0x19ac2ad804328fe03cc15482a5051203dc335855b28fe0d740278cd716a205e466784ad1599013e0278a7315d22a9407a8af8809f21c41c983c70fd21fac85b878d2abe2dc461e91891a01011607e82a9054a011402181ef28fe03cc144804f0ab603de2ac82af05f1013e5d8828f121603dc6b096d7000a23c45d48a8517961c4c38b897680870aa41528045009e1ab408184eb0cd6010c5d8890b0bba35841f740438b7a040402192dd2435010e2de8101044e06d45b48043077a0c843a740438b7a177402141b586d254f41bb82e3233d04065a18ccd046a089c1b4836706ee06cc33e837481ef242c03d93891a460b6a079c1b50b7e05c415482a5008a013c356933b0786025c92a8dfd00ca076c8b580f30cd60a1c5d88b430e42089c701836881e749546fe933b01860f0c2df855b01e652e42ac91f309ae0df2079c09724aa37f48b58472809f16f402282a505520374079804f041e040414182ed1fb2075c17986251ed635bc11087fb1c66080c41180f71cb20b92179cd9529720e0c1bb86ae85db0a949d691bb03dd0b6e5a1837319990a0e7da8fb104534eb48dd420f886608a47da820f1f6108a62198443086a080c9d68229234238ba114d1a125f63efa101cfd91c664d5c7e1410181e6011410181011f69080e15482a5098e51fc5d8855b05f201149d691bb045104060798bb1009e03747ec810108e238ca080c1d704320a0c7b582350c4a3f7c933861521f23dfa027c0f3098e0114152821901ba19740808441040603f471982ed176211cc9c48f7f009e475c16d42ed88820374719822105b708cc7b542038882080c5d884c701fa0a949d6947f014e4bd40338485046638c40fd8f6884071974263947f008a0aa42ad820305f208a6114933b054a0a242ac82af86b60b6a114c0f708e6194c2ac92c8840719740f7c2a901fa08a4119921b297a0dda080c0f3008a3ed408080fd1c51040626381ef0ab61974a3f8045054a0aa41448071020211cc17c86530ab24b2499d8871055d07be02282a503de03f47148101176107be223843b1c524bec7d640f38b7a011415280f31b023ed47d793ad020613ac8d08e291f6204045d8890b0bba4c2c29f85d929561d8a080cd8103f6080c0f78f611f360bcc7bb40f3854a0bb49d68101061a10cc07991bb1f950c3615293ad061a46847e5430d81e6111421b8e2d25f63ef2079c21901ba03f411980f31c5a3d9475281fb06190bce11392ed28890bb60808fce8507110c2308221850607ec7ec41d7890a08dc7ef410b88b64c92022c2a9008a075c2ad8467021604b41b482f28217075c233855b008a0404154822128fe042c3be835b06ba0be2085c10b014e14b2085d1b9021608cc176422185520884a5b839984520dda110c2a903ae0d9c2ad8101054a0e64316947f0b7a088437a439983ae0aa41b38467008a467c26c8373844e0dda0ebc0fd03ae0114154859f0a4e149428b80a7228e0dcc1c3c36709b20da21b9d62b05e711bc3be42eb86b60d745d441cf877a06f44568592808b011415282a925d2112c0e7866b03ae15540a785f9014e14948a3841109b20da42378372839f112c9748045054a0aa42ad855908ca053c2fc80a72796596420a84d90bd6073c1b494611619075e05393cc808b04040eb80a7046616fc0b882a9070e0d9c1b4845d07760aec02294fb05e21204316947f06ea4e9428e95f883af4cec15480f7018e0e1c05382330b7e05c415280dd28fe495422582eb0ab6167c2aa85250a2e19ac294962b0b0e11bc24085f503ae2c341d742eba4aa112c1e185bf02e20bcc1be840d29720bac2ac844d08de503c11091dd0732161c2ed8d4503b62c343478f08873312042fa81d7161a1a3c1cc437d8b7e05c42f785ed23ba1204b798e0e85e70f0c22e841506fa4eb425342eb85d60bcc292922e875f0e645ca811b02cd0e667828e131e06369477d437786ce4d2c1b44375877a13b21b9c5eb26d6149c3be94612c9e2c344de8bb0839f04b40e74287850e228c73c893286733cac19c8e30869b1494b2c433982ae3bca17cca7b17460bde7598cd685b70b6c1c982f715fa12f458442f7845e2f1216dca81150e297c1ca822e85a70b4c03742c38232342a157cbcb251e2efa147ce2f1f96110c7d8428791460a1c22184351cf50a1e739843d20fd096608c8ce4848b358498583ee808f513420790bf008d059e566816715e5090e2aa8cce843f2bbc36e8af881f7502c2a040d38b7e14e407d863509dd019e03380d300dd067631b90d080cf019c65f82af033a357c05b9699026647ac37f85bd05f245e435683b707c2214c94e83df176e0a2464b8c2f066e0962069c067197e0abc0ce969902662b840b78cff0b3a034c1218c9681a7019c65f82af033a5a640998ae123d61bfc1f48cf906aa034a0cec2af00ce32fc57091eb0dfe05bc67f8b61033a01bcac9878b0fa626cc64b83e919f216dc09b8286833b0abc0338cbf15c22d840b78cff07420be40ce802328164afc429859f192e18a467b419d80ce32fc1578ae116c205bc67f82f9033a30bc6788bb7017601dc1bb943517e506765b0821f01720abc0338cbf23d61bfc2de82f922f21ab40ce8d2d192d087e1498bb6833b0abc0338cbf075e0fa467c8d1f026e0b6c5db406795c2067467f806707260abc17b918f192e)) (q (ReplayFast.packedGroup 6 0x339209dc00f28fe03ba07acb5501ea337a077cad715aa021c00f8c2919d60e9cae383cc810f007c61482911761007e56a800f003e1a04675401f81de131c007801f0b3a021c01184e900ce337c34294011b45021e07784c7010e007c14d88130176337a093c70d191d03be007947f010e007c1c893e919d60d6c0078087075257dc0774123a8fe003a043cb5515aa021c007801f281a008c675859d06b61aa2043c00f003e0864a0690ed0245007e043801f001e0f040d18b5519d60d6c30287e9216e544466f41038aaa003a043c3c1001e068c04387eb003e2d541e48ad4810f2b5400f800f0f1a040c5248bf116ae021c635941119c617c42aa8ce68207007c2ce802317de2d5404395c118d1007e0b8823d15aa2fbc093810315aa323c00f87eb111a1fa43e983a5001e0efc0d18ceb284246b407782b714f9049e00783bf0346097467541238ea256ea081cbef00de1f8c61440ef99ca155467040d38efa05641a240cd9d2e3d1c7a582fb1e9103260e28263179e503a062c3490dba0b6438d40bf8b4213a495f40bd876a16fc0b885a10eaa4a7428740b58b7e05c42d19699064e51ac3ab85df01e6124c069409d8aaa103a04dc42b02f631aa04cc3c128b1024e0d0806e810f08e40438af9014e019c11c83c1014653343c1820d000609f404e802f0206003c0de808715d201ac0c88acd0b322afc53985b901261e7c8c54093872a22540b387270aaa087a043c08704723424043800f037a028c1e094cd0f060834001827d013a00bc035819102062eec64f8cc916d60cfc27e4087801e06f405183c1299a1e0c1068003013a00bc081959108f21af404385b90126026423b8d170f1642dc04d867f047606cc33389c706ce462c6948ba08137167468b8791102a03342464099814e019a049c239014e33fc11c800f037a335c1c983c1041a000c04e802f020637dc3c687eb19622f2c19f9578810f028c1e094cd0f060834001827d04720274017806b03222de400183c1014653343c1820d04fa0274017806b032208c2017c3850621004e92a80652675004604d838c801f048c008800f0026024a008c1d3005e00440438135075a024c0648023059603bc2dc8917024500460078099019200440118db5017d0266049800f0246004e08d81d3005e0cec15c875306960262008c00f024605ac0e9802f01260cec064926100461bfc07781272e5e1c7c1158012801f003c00980b500465cbc05a802301de024c00881d3005e0cec1ee8086816b004404981d3005e0cec05a80bf0536069409140b5818a004404981d3005e0e94ad887eb0f9e048c1d2833b26ca1dec2a88066801f004405a800f010d02d6049838f03a600bc1d2833b0572092c14a816d00461c7c077400f8022003c14a802301de074c01783a5044e024a007c1d3005e00441d28093001e008c077821d0245003e00880b502760b2c1e18171047a074c017809305720b1c06e80c9017a23d400787e90fd61f0c3e781951bfa1d6438487050d9a210c428828529f6169c0c74195847a074c01783a501260b1c35693df04b60b14103838c8277024c0e9802f05aa1c0433840b58022074c0178093017e0cec30b87e90f861fac00881d3005e024c05f828d0496021c1e185c5071e0e9419d82b9058e02d46f19216816b08f444786ad016a0d8c3ac81410562372c107409380de024c0eb4131876e1704a37874b0d5a1bfc2e582568127074c01783490126049e0e9802f026604d409c8087059e0b52049c0930046074c017813105aa04ec04393d707e251d4009812703823dd44658f7305161a4405f413b824604ec0e9802f0f32076a09dc0930046540c07741318126008c07781d3005e14c438081ed010e053c1d68d1f0b6e511c3ee813b02621e643cd836d0ace22343c491050eca1ca40b2853d032a1c720f6c1d3005e1c04049802301de048cb97812700261124a8187d483af01bc04980230282074c01780110682075caac41db83da462a0ebc36703a7080c03781db010e074c00881d700460b2ca8890b70fd2489a0edc1d303b6004c101806f00220e9c11080ef044f43cc09141db8b8a076c3a080228443076c011420f9b8e0932101c0930046075e0a081d683df0d5403741db824e048c049806f023603740ed835100ee0d820edc1db0022074e0f780230282074a0f7c0c90ea6074a0edc33703b6008c049806f071e07bc04383a929761fa485b820283df07bc92a42039d320b2a0f7c1db0046024c037838f0266048c08d83230d061e1a0f6c5b90595076e0f6808701de0e540a083c50eb24fa40ed41eda4aa05041e2831d2995075e04c81d300220e543ac83171f56075c043972b03b7463c16a41d7891e49820e9c09903ae07b40498f3b0046048c0e98425010d075e04c825d0245074e0498023036a0d7c15d80991a921e6417f41bd8eaa50620dac2a7281206d20d0c6df034106d607796ef036a048a075c5a302810356075951703ba03520dac25d03d905e60338b7d0d0a2f2a0b1d6cf1ece3cd47af4103877250fa080c3b90bfd03f6037811b02c503de6478ad5196a33841d2814281e7176491f401d8b360072075c0eb2049013e7ac8e8702ae3c52022c1bd0659010e21e81d28007109402182a505520a2400880ef00060d5c093400380060e541e387e9216e0bfc0434043808a) (q (ReplayFast.packedGroup 6 0x37416c83bf23f6038cae842d981720b5416e800e81c71564a0740b985b20a6405c83c1041a0a2420095888173037416c92e7267602e41b391b501c63b6216cd1b506ce0b62071d1b506ce038c16d42dd81ba139441942db81ca46d471340e381c6100474f42d586ce01e48da82d51c4d0b667cf80e51c4d065e1df87bb032d0b5606e808a850f0a1c66480bb16a10a1e14e8bbb01762c3a05cc0b9053a11a204ac095050d0b467e5801f1f5d0b2e1658e291c5e0884715429581ba252414a429985a20a7414c8bea85a32df414d8ba8859f05140ac8fbe85970b2c7d882271f7d0b2e11c801f1f590a9e667829d177d0a1e24a84808507139400742298452096212bc559001d094602a84b302de0942114d1cf050508262ee800e83a3003c2ac92d4834f12c4070417f81ba0c0a0b7d1cf050d02fe0048412812f4c9485e81048043000c00780bf004205bc6034021817e003c0108755012d02fe098806700420a2405f8209112502fe0078755001e000c8f583b728ce1bfc54a859f17fa1b74a34833707bd025e0b7856928ce2f2c3568af90b12167c1ce809702fe1e2c3c887c30f7e095c0e88cb1034e02ae429806e812f05bc687811d15f1008600787550596003c1538003055e00842aa918f0c5e2ca45528c3d0c52306a010c2a7059e000c165800f017e0d1c39286a70ad247aca058b8d165202ac6af83eb012e48cc114818900410b3e00182cb001e0abc15391eb0dfe310455294670b6e04dc2cf809b18790b2e00782a7059651ac62442cb801e05bc0078003017e1a9a162cd571b6e4c8a161c11d04290ae603d8ff0856f0ee40d142b38bfa3b0a158c1451f410abe1d0839f15290ab61ab81428553155406542a58b7a003a14acba9052303cc011428fa0aa40cc0ee9016851b40c482881dd202901f6219807c851710cc331428788660b92142c43305c10a0e21982dc84f310cc1fc426388660ff212dc43308410966219841e84a710cc20d425188661072126c43305a1007e222801e8497135400f4249899e007a120c443003d08fe220801e847310fc00f4235887a007a115c43b003d089e21c801e844310dc00f421f886a007a10ec447003d0516330801e81c310ec0a24045877a0112021c0e10085083e0168240840f0f9c00741a38346003a101c16d0e7107ee1dc866e82531a7c09441a5868206920f6c5f90df107963bf816f000d076e15680030565075e1288586817302e413c8afc817302e405d8b88828307ec794407980f2007a095c5a1001d033e0678f8681e70a74079410d9eca39940f9904281e70a4c61340d383ae03fc069405f80be563c92d814c81d71e0c14040d381e6076c0a081d701d6000c2ee85d50e6e1cd433f80c11bd6161c28c86c923ba142408680d281e7076c0a081d709d203ac00185bb0bba155439b867f0d2a03040f28deb01e6034c051812a83b705040eb85dd042203ac39b80030cfe03044be8376801b003400a808883af51fc0a041d38cb6193c07b41c58cd603da0d4c01b002a036a00ec06702ce007403741a196a204dc66941958586333a0c7cbc502322ea20bdcb5119a60dac3ee41799f3a3a7c7cf82fb1f0d05b62d1800e82d7007c0d48fba82b3106400f414585a20c2c41080010ded049e355868f01963c1a03dc07b003d03ee036933e81ef11cc143801e817b14f42b6853a813709247ca401f803e32d400781270aaa003c093859f0136357cb4c85bf076a02f456a815901ee05ec08a80fb02d605142be80c9280d05161da81710a3205120b5c06f15aa02f4ac980f682b3003c04d80b519d602f456a8de719b103ee00780fb024f02f456a80f71a8e338207bc00f013602d4675409b801e05bc05e8ad50136564c675409b824e02f40078ad50136167c07b9467144903de0938ad5017a003c04d855518ce318c07b8137024e56dc3cd8789060a2e42098c0bf001d049e0078755024e003c4298c8f069203dc09a8159285204c20acd419070104c6007812701ea214c64794190b763b2c3538fe502f230a40988bee824f003c0b7812701ee2b5405e8ceb02f604540078159191e0aec1af92f123d5056656a80bd19d6351c09a8a4502b2462c3cd87890d4a2eb20acc5b919b5049e093813b810e214a093c00f024e1d540b78c8f01ee155418f8006824f1d54a0c92b281ef02f456a80f51a2e2d5a05ec0bd01eb05bc00740bd801e1d5405e8b5501ee1e2c85b812701ea506400395b7004503d63c590b70b72462c647918901ea214c605412781ea1e2c85b8c6319ba375c4298c8e81ef003c2aa80bd01ea1e3c3c483b7024e31ac42983df191e0cdc07b412799c2514c56a40f795aa2d5c67181352c5902f607a878b001e5a648f580bd0a9e1d54055940b09dd02f62b486ad23d61bfc3aa8d5f016e5a6409985a1017e4afc2a784c7000e15c46318853017903d607b878f0f12003c07a816f001e2b54673898f026604dcb4c8b5681ef003c3aa82c7020604b42158ef881eb1e5444b90e515a9021e3aa800e803f007c61480f7078a003c043801f14361d7407a40f7801e021c5238ceb03461d441de83c3191e094c5aa40ef8ae6003a043c00f01de1d440938259231e323c1a18087078a03da093c0ef010e007c00785bd0ea246541ad813b098e13a4614823f00de2d540338cdf071e08bc12582fd024e) (ReplayFast.packedGroup 6 0xa36237828c878f017c3008264806f4d0447c8037027b0eec09e87aa878b413c828822b20990eb670e8e19047e387a0ebd0530442413a094c66b025208241d68294825308240eb8209025210a409188f68253063410481032c2a04a4031866b05a104a608196150a7e06341968209227a44cc47b94e71b160b445ef8128875f024c07e8f0e849f16049f9824e875b010495843ab8046147c74e43a58a3e008a0f0ce291eee07847b0439f848e3e242428f90873b0a14180d32b2a41077618081f303ba393a124c24900450e56095817521d50e4600192f2871f000c15a4311854a0c421c2c0d31715075e00182c30911003e0eb800e8707443c00742c5858a003a143c287001d0aa6154800e80bf017c0074381a646003a0f2c1e5001d027604e800e837b06f400740b5816a003a1bec3e9001d0846108800e86f70e0400741b7836e003a0c4c189001d05260a4800e827f04fc00743738a72003a1b8c80d001d0db61f7800e86c747ac00742cd859a003a1b0d359001d0d66765800e86a35a64007434bacfe003a1a3cd45001d0d16a35800e86874afc0074341a402003a19fd219001d0cee2b4800e866b16ec007432d8bae003a195c5d5001d0ca62cf800e864f16fc00743238bbe003a190c5db001d0c262ec800e8587539c06988f681a319fc06080d1065600e4a1c82bb02a9042e001810b01f2041204cc099001d091e00180dd1eba3e347c48e250e7e3dca121c4b10c7e05ba0cece571c8a016c32381c882fb003c2d086491ffe174c35f4159800649b414040ed808203da05ec00f191a5cbc61383ab24aa04cc15b8cd7017a03b46fe86ff018a090a05ec00f1992334c0be933b016e4954099801307865cbc6468c270756000c0ce8dfd0dfe05440628349199e156c1908159017a20ec3ed8309048e3e2a0cec6ad033a2b32076c00f2e5e0f0c2df8171191a1ab41618cd70aaa4cec92a80b702665cbc61383ab199e2b34a10888b0f861f4c0768ba885870dc4007419da4aa004c6468cd302a233242da933b016e495409983c30e020c84667819d05850c8600785b50b7e167c2ad90d902b202f423a86d4860f1a0400741df8ab6003a057d3e5001d02b60568f5d03be5372056c0ad03fa02ba0efc1df03ee3912182c0a725ad097e00181048383229c9fc8dc881db070412f80ec860339040f38ff885e712c4259904924663b3215cd01f03c239520b7c16f04b106360c6802285330a6401142b78786068a158c1352bd103ae00180ea855b01a407b428fa656098a0ebc755283d004600881d6851b0da41574289a48a0962125c4e9001d085e104908e840f003c2ee90a6840b13ac00741bf89520c020d2c02b03e601f20c6c24b00cd046e2fc919c81df17ac244405381fa024c78b4021851a087c147401d860e0be2001c11b00420d6c0778425003a014c007828915e62dd41d48d5500ce000c3a8820700de340c0d283291956173c62040038006046c179835b05120074029842516ea085c3f5878d15e6345c68940ef8006014c00e8bfe804303bc0108053003a1094144818d16e22c2c1ab8864831b03bc0108053003a0a241d48bc5055a342a077c01d00a62bca010c01d00a60084564801d0006014c0108be71996350c3ca8897073a10945a68629284632240778cd682cb12d42588ea28237014c00e802119a5014e0b2800f0aaa1564212802100060a2419082b103b608bc1b3818d05e60aec1dc8053060a29cc1d482b70571014e0078559028a01ec2aa842500060a245b88bfd042e0ea43f787ed0f721e24102811b037e04cc19a86ff00a50ac600785590aaa10940108003051219ac11782b103190c860078555025a03f401083691dd105961ae8164859f38a411f8e2e85734a3c0a18af8855f0ae41578241047e399a15cd05f1cca007c83542af9cc2087483042319ea209047a7418d977e2a140c68b0e845f2fac5d48ccf159a0bac1ce82b8831b0ea40a1416586b60cdc00e802103b646d42378ba507720aec386956912d1046e1ae8164803b046c00e842516f208c4539411b80060a2408d835b05e608ba08dc021001e046c0ed83c1175233242ad85bd0a6219ac18882ce82cb01ec0b2411b804214c40b38003003a008466b82af0a62063200ec11b026e14c400787510b7a00847658323232a007208dc11b06410c8e1bd800e8237046c010853102cd046e144835b00060bcc117842510ce2dc4103800305e60a241ad822f084a219c5b885310236003c3a88ef90ab61d442d189a08237046c03742078de2081a190c021084a2d4218fd09904823a1218bc23f003e3a02188d30b28561d3a122c245001d0c363a8800e802300442c3430782322f12182c3570571063666b8ccf031a334a029c14500a60d6444242ffa262503c05942fd847238b2179c39307222a52168c2d11c590bb608e812114c50b96578811b05c331fc08e8ab2802f005c06d42dd9f763f7411f8fd485b7008479d4295852a0b6c7d8821f1f7d0b6e11f822b1f590b669f191aa817b056405e42d5a0d6417c110906482fb05f43d68306852b3ef47d782211f950a1e27481b1020908a625884b31db90396072820e832f18fc2588228824f0ee4106959081c704b409340b9801e0a5414c820d051202e407185bf032d038e1b380b9050e46d474f40b985aa02e4007829509ca)))) (q (q (ReplayFast.packedGroup 6 0x62691981048307409c82081e71cc5007604a81828033006412b81032cba007200cc06d00321194154406da276077c946401d84ae040c0df401981da0074001855f003218b40d584d9029d0076001804102e20c9c082809105be1804088928b01660d34a124019829e0b6c2fc800303be105400e832d050e00640b98111251500761c18003072e007200dc0ed0abe17e404a801b05fa062200dc14f057617e4036819f241e006c17e80b301a608b4017831505de57e488f42fd814e06e20dfc0950abe153407b81bf27990b3e25884bb1db10a7e5f68ff0815f0d1c47780ae846b0b3c002418d846a0bf2033c067098e048a033c067067206340ef8257000e08566848d01053e2ba46a3943d04290ce62658022864b424c84a823f210108d61928235043a3efa195c4f9023a22742cb94a0863f0e847f842fd9f7a0bf47e542f19cee087484642cf935a3c7a0c9c2af02b60b3c71640df81be32ac09a8b74827b0eec09e819285cb142494542e1876a053a168c2e1058e0484172423981da0cb419082572ae2467cad241afaa42440c0d741a5834a08e4832821d20cd08e611c823520d50b2e1668e2c808f011c15282cb01da0aa42a18041117a0e5420742a981da157a110c5112675011e16a82cb01da088402093cd0cbe126420985ef23ba011c1688171029d011e0768413277e48fc1c494b72a26011c178806b06ca03a41548d9685ab0b2c97480ed0082104c2f791dd279a000c08280652a260b46152928a837f12640018335020a01940df42cbad5e0a52010c1e3063e008411f822b202508c61d68231003e08747a640ed859603b401142cb83be19ac0ef80ed011601e416a8e2902060b2c717823f05a208241224329841238da16ac1df05aa0824076808b065206341e68e2c865303b40ef83cd05aa0cb407681df0116102c69185170652161ca7a933485ab0b540c143259c5e08ac71542d583be03b4045832b05aa12741e68d3285ab03b40ef84ee84970c9412582d5046a3a1a192d09d212608e474142d58456092a0d2ce651cc608ac7334129a10208ac846411586ce46d408a82d481db0b4c09481df034a53d407641a5812a000c09480a70306161406082c50cfe4004b2d8525034a021c1c341d7812a000c19281d6812f040c04b41c5812a000c08280630f9104a60ef8095030604a416980030652071428b9147008210442f6838b1bea161a0e2c1df01db03b40e2866b0112018c04a8294838b077c04a80030206025c0ef8095038903b60ef80350cd602540ef80030206025c076411586ce46d408a4325878a087c11f9054863f07d4010431790ae0f4a182cba5026e2c0a0d2c2d3034a0b4c001851729fe4a2a169c09506d90696a7a85270a4a0e24b2b936b08de369c6ad82d31bc1045608a821f047e419a08ad06104564172049c66b00a701bc1aa81df04ae03f408a834501261aac2338053034a0d941d88003010e0f820d2c09501ba418c8388207090a404403380a70df904561b4846f032a56f40b340e781ce2dd207ec1df025a0454029825703be037403780fd062e06941e4820f0609069607e809503fa07cc0d2834501a60da437e8efa834b1aac0d2809326d63db218bca85177e160c5e243058006037477e844d08ca4dac7c58f011b4a3d7208ac1df022a03f470841a581fa1aac1d7809301ca3c2a015c02b2d5a1e940d242cd9dde05747cf421783c23884103c4850739002604a80dd08b20022029c053022b077c096405380a604541b4832480a7045412b81df0006021c02983392202053a102c0950245045604a800308b611c408a834506d211bc8369069208e41cc17d80f11db504560ef847101e2116c3558093012a000c84f905b212e429417d8ee080a70d1435582cd00a502fe028819680133f0405f8305022a120c3b8910d001211947d995211ed104560288029022a000c1028008817f3f040288029022a000c00480bf040b01f47c88339064a079c9318f7c817f002412b8051022a000c3b780d9020a3e4419c83251f9a498c0cb8f7d1fbe079c6b588d124ca08f417a81b1064e062c69d832105fe02766da83668013002404e8e31046a3f32004c0091f8102761048fe480130024335809d04123a2c00f8206813b19ac0048317063d002604e8205042e0f2c0048d93017e0f4619a853f251502feb578f57017e149c0ab8f1280130f2cb3a913d0012040cb1843cb840a19ac845409d9f66184404e8009226617ac081840c842f081473a921f1d0908161028e75042e15341e882170a7e0cd46c9928a842f02fc29283cb1d11081610e821707b618446c98205017e149c78681572d5e3d4a1edc21d1b2615341e882051f990f469da8338879b01e401143cb9ac25ada05fd135085217ac05f420586120cac24882050b0e14fc89a8429002a581a10bc21d042e42121e4c003012a3bfa1b6c32d0305075e04a800303ae415a125d095043a39f2113c369115a0d9a110c32902564f32102c3290656474a0b5c20902d503fe1048220812b0814104866b012a03fc1028fdd049638da110c221212a420400f8e7c827f0db409f93de8443089c11082391ced092e00f8fba812b092c102800311064f348a38041251a17b419480950656145c2c3838b8716544c11d9660844f3a1c113908c8307077c0818182809f01c4397821d009d) (q (ReplayFast.packedGroup 6 0x3dc9e981f4808b0ee46e480ad043609fc312864b13850056010800d002a372405686250cce17d402a82bb0089015605695a91b91005600a8021001a0214141848300aa499c30f915f2cd60124030846f019e02e404982908173410482182432091018615d963280ab00840068085050603dc0fa8d5726d608b405080a7179e54c414883aa802b003404281df0506017c9d682a504ae46348dd801501ee34a4172404b86ba008417a800d010a077c14184831cca398c0258e6b00c218fc2588e53049a332440f829d234e008c08c82528097398c732804b1ca6017c91980cf1c1a12cc02a82fb1cce11949d58e611c7a00cc75e405f9b924f54056404b83b609bc135823d00be383472384b30c8e0a240e440218042076c025800d04da09ac15287208097008400191b5001a02140258e63010701dc011404b804246d4006804b00c3076c14184831cca39ac258863f00be096440288230499017e02d80551c8e09a4706404b80ee067c010d1b5001a02140ef82830042018402f90491ca64104025904280bf017c7318183040207cc83393ab2011018600681df00c249248dd80530c4218949d6964d1c364e44056957104f60892030c283001a021407b96d303e9017e06e805f00c202e404181a51a06046466440b98d6a065c03a805b1c8d020e9d59161021a01240cb40619cd608040f981e720ea403c9d5902c80bf017c735906f0402079c11490752b0240b202fc4b1059e399435a82012b0241aa010d1b500be008405c802280430a0c00680850906394c820904300a20184010904880c30a0c821808520820034729848304ae018423281d9207e182c31291f3005a098c056904b0fee0bcc32191a71b61018672980512086372482282f30615017e8da8283001a02141488e532082410c0259049275a51148dd8dc8809701442418021896218fc03b816e801b008401c808b2a020034973825700be064201ac3a119ad00860d9812b068a008401c832d01da54042848265001a4b9c1548467254a06cc042812b0906008c1d28061006a4d6ca8f804b275a52ac1a181cf0105018604381da8097120c753804b052607a461c8ec71d89012e76b8ecf1da6069c7684039807206cc1a640398262008405380ed00e20c3401c4021a54a095c0d9808501da022c001829500764efc04480612349003600681b3067100360068003011611c4010803526b6057c1c74021801a06cc0958021054a0db2010c1b3001a000c0458467004200c62c29519070100861b4836705760ee4866838e801b00c4025802100764a940688089001a0184b6a88a6801b00ec006808901da49441bf93bf070d03462338020819b4daca668d56809704c4018c0210076022c9ad9441080a07641404021836604ac1a18031004202140d992a504ae04ac241804b117200d420094c3267a4d6c14081c30106040439d833e81070d9c8da8083208a40fc8208ecd208612cc07040838efe02e41d980cc8097100495280eb022a00c4076812706ce0ee415d804b01060dbc31386f50e560342025c1b300424a94075812706ce0a0408a812b0386012c39d8745067d049e0758281254a229c31581d8822b0da40e040eb80620184a614031826200c401091b506ce095cb97814f01be3c82018c1b3004201fc19e809f02ee020412b80ed00e20ee40da82c101d60554053805327e200c401c40eba54a469401081b3254a095c200815301d64bbcb6740eb804206cc03f809f02ee0b041dc833d013209cc1c6403985d6065414f81668043022c006802100c20b22010c08b05520cd404292a503660b540eb800d0256008401c808901d6045416285810aa61cec1914115811606f4093811483670254141808a81d30a94a5c4085810a06ec0d980e9071e116c12b92d50af5044e1c782991c750216074845b01d206ec089808704ae4b5404241bb88b203a20d9c0e908b203a422d81b3014e044c07482830256095c96a81bb11722c346ba836506da0e620ddc0a7046e0d92089c11303671134074411381d20abc0f581b30bd6108c2138db727460a0c1c08577007e0a8423f81bb0372009416b850d022607e618a82e106cd06ce074828303f20abc0f581690c560e042c2845b04ae447c96481b325aa097c116973708a5097eb11828304bd06ce0748283055e07ac0fc816904ae4b2488f845b271206cc12f9622836708cc05381b306d2051c1d288aa83f304ac0fc42af850604ac326844f0c4a05a40fccdb70ba507ae0f580e908b6095c96a8dc9000608cc15a41eb81d204be141833881d30e2c074407b80f638da074c0e903d619ac0fc9129025d07ae03193fa825f04bc6b096af066246d4157820903d504beb5780e906d20b5c1b391291ac204ba074c66b22520aa46b096af07160e5404580e906ce0e240a2807b1c7e26740ed8e3a872b14fcb5783352252000c453836706d252641ca81c5002f488c0348016871735841b143898772089a0fcd21f03f10db61ec832283f30db489481f916850db607693be83f3018c0fc436590f6008a19ec17305920cf20fcc45126b907d60fa96631eba07dc0fc8e5a83eb07d471e8f5d0402402a0fac3651cce07d4729436583e6565a0d2c25703490d5615b8b70869b04ac1a2c2a506450ce6095834285fb17bc92c42ef8fc60a620dfc5050a02157a0cfc0030045) (ReplayFast.packedGroup 6 0x130435689a4806300c4041402780c200c400b806300f601c40018095020a020c0c58f7900ea0bd402a8027007e26dc027407580060f841b340638016018c23280610062005c04a807b010a0d9c17a808b1e9a3cf403a802d009d022e1b382f506d2002c2328071012a000c18a808b0126013c4db81e71ba20222027c051001603740274093a8be00b46f280888117025481c40898a1a4b5a042c00b04ae01c404a8f27012a000c08294190361020e04a8f2680f700c4030806324c63cc203ac09500063d0c0f38f3c80c701840188071012a03dc031801b1e61018e04a8003064e0d840828041018604f404e80b28037002c0ef913b01fa095c04a80190c62006a030c031012a3c9c03880950006041416f82cc806302543018031012a000c7c6404fa7b24992018c00b03be025401881f31eca055c0274031812a00c4a2f80290016077c027c0951dde0b8c0964047a34e0364323804e8063055c00b80951dde002c0ef805101ba01f43b89145025a002c04a82c705ce0b8c7b283d3035a187430d909b08ca421a00bc0951f79002e3358031012a000c005810501ee4be419d801680170254023925500c2071403192f725f2022404c800a80c302540188294802f025401880470462064c15480f700060414048828d06ce526400b4031806203b49e6403187ee01d41ac803109ee06fc28b800d014e021c1178a850c7a2efa018c66b00ea018404a8031251501d619a82d30abd018604a8003012e025400180ef2c7100d61c9803480bf06540b3804506a6068200ec0951faa0074238805f01e23f740bf8eae809f013c0e3405f803a116c7e4401d803e0074030805f043e0fdc04a866b0649017e030801f003a19ac02f812880c302547ea401d8a9a0072027c13904b5007e0278095003e19ac16e401f803e013c02fc01d066a040c1ac88fc809f022c00fc04f00be007c3358fdc803f013c71b801f06e1017e216805d830a3cc2027c04f0cba092c02e80751d0608fc73b865d049601842af854b1d1e44cc928805e80eb007c10e90891ac2428c38986b721410186081842880bb013c32e824b0cae018400f821d211237fc851805d0c89018632e824b0cae3a0c6998e8f047e39dc02e805f8e263a3202ec5eb0bee149437a855f081a05b41c184972775013e027866b1d0d013e027866b2139013e335824105e201749da804e80bb0904178824b048a38041e8824a80970174156403b80764d9a021c641042500c66c28d8f0456362a012c16b0529007600e855e804309eca984015801a0bf42fb8015004200c402184071aae4dac02593df004a0752025c00d057e012c69488fa80970d9ca4e92df23c65c4a021c1d101ed00c60108015001a0bf40fa836906ce0c6415f831b0062072c19e81fb00e900c6018800c8043005400682fd03b60e3c13382610466008490e80a9242235b40e58366802b005400682fd168617bc6ec4015801a0bf46e48367002a00c69ef8025854a1e9a00ac257001a0bf46e4836706d20ee400a822702660a943d3813f01f606dc012827d00ca4a4ca6f8e030085009610693c11aae041408940158e0e00360068085004a005407b828301fd00861b4921a802b0054141800d041201ea00ac3390062009400680210af600c4010801506d20d9c12b804b0efe021418c92df00be08d4177829080bf0cf40e582911af5012e0068025010a00c43818131002a0d9c0258055864e04f2025c0310262005419b825707ee03b402580a7032a059c0d0832b01ce0ea45ff82970285012e0188131002a0da4012800d2da6010a022c19502ce2404b4f811d02f5010e00c8e1502823c6a018c025001a02140c64025809603b4006927d0cd60a0c12b8055002a00841b483670086017c0308031008a187c9408083115a0eec012828302560414191809f0936036c0d48238810747740418327050d020e095882c80eb0a94b0c40618cd6015400a805f06ce0084141927d001a0c6c0e98313250622e40c4874e80bf017c335927d00aa00541b383bd01d2187c022831b0009017e335825700aa1dfc00a836906ce0aec141927d0042010c04286ff054a0ef4334874f02fa4e94018829924c608d202ac12f0cd5012eb49862524fa19ac33382830c964b5c021822d06c60ddc00a40458506021400680f70042010c018804b052203cc05392d7008a26da025c2830256174c45c8085001a03dc0108043006205f400a8369058e0d9c241804b1eba0ae40d782191d6a0ef43a7868b063a2662025c62506e9010e2c28c33070100c600a8367001a0a0c042802106d2120c018804301ba0ee415d90cd01ee4b5c4db8247008b07840ee80e5042d010e1418021001a00541b4836707720aec866808501ee4b5c11e82f509060a647ae82b92a421fdc06c8083033900c600a836707720034141808501ee187c0744025865a0352010c01506ce0da415d81db071e0ee40108391001a348c1198d72802b00540258003010500861dc828304d607340e58ddb014205a420280a900622164012401580960084141800d010a120c00a8077008601140e681cb067a015493393ab2506101472e80611eba07dc03a80b880870a0c00680850906017c32a81cb067a015402f923324924eac2328e5d008601860f981fd1eca039480340439eba30640fb9043208240fc180804280ab))) (q (ReplayFast.packedGroup 6 0x2549378123069e029c1614021802a00040058095000603740828e2d004201a40248e2b032e38cc7ff806d0095006e00d8087002a007471b40218026025400185150209006e19b80190026002c00a81df00bd00362fb800d0585006612b800a802b000400a80950c3e048c95e86a1014e1a8a00ac003012a01c4082801301220004036804b01b6002c12b80f70216448404c400997762dac6648d091a060d5c8de40018016000c06e8001004200540048e251f1e116c7c5830301e23a72004c021002a0004005805303be037401380091c5e119c22d8fb11f7e081c24286151ece0a14410910d04c609e408f8ef105d203c41018ea70966085412840158016025400b845b1c590026013860d0006025400080210016004c01481050012005400c844d00364b0c7158e151c2e388c2bd8db9008e2172014c0270c1a000c04a800b00a60374233845b00523eb410384851ec60a140788821221a098c13c811f1dda0ba41718fc50e3205e2014c00b00a6116c233802704ae03c431d82fb0c1a002c04a800301ba3a84103848502a60a144108825221a218413182790516047c0ff8e9105c605e2013c095000200840058fcd1c623f5c22d8fc105f603c47544021801601c4004844d0006025400080130036041404880150042385c2bd804103be095c06e801901be3c947958d651e523c7c152802b29b63c6c01493cb08623b8a00cc00100060254082809100260054010857b0016014c0ef8257004d005600180950016000400980090036113402081050122014c0ef8257005a54c413b82710f06006416d818f019a005411d80b28033002c0ef825700260cec00c402d802e004c005800301ba15ec70b802701be3c940cb8f2c804f0b6c0c740098006025408280910002002c12b801301ee012c08591210132036a000c00b01ba11c422c8465002e0024000802d004e3f7c05f8fc0805b005c00580dd1f5a02fc7da402781ba083a000c017001603747188e2b1c52009c71981970c2a12c41268001051d00260018095001611c4082809108b2005c232801301ba008401680091c6238ac7148e231c4a1854142839d1042207c710910d01b2098c13c811f1c220b7c9d48e151d62389a004c003012a002c23881050122004c010802d08b2005c232825701ba00240178fad1f123ddc02881e7050a207c06c804724ca45ec791402f8006025408280910026008407293d5073d00260018095001611c4082846508b20374004402d8016116400b8003012a11c4082846500a6095c06e8027005e00267d98f911efa3f04004802d03ce016c779807d05be1dbc0238f2a805f005c005800301ba12147d68f891eee01440f3802b1ec200fc0178f9b02b6057479181991dd500be6c093a901123bac0fc81571e45009e71884851c5100668da80df0089004e00980a500aa0d8404380bd0016004c12b8361010e059c0098361010e002c052805504ae077c0ca91b506f1004e0018013010e0d8c317814907c645da009c01302da006402a80a30d4e004c190801900aa00fc92a800b00a6009c155831d015d009e00580190026077c0b68003012a0c8400e810500aa010412b95f9259203dc88883468033000c04a80130642007408292550316031c061800b04ae5cbc0b882ff02a2043c00c8053042200ba00ccff50719004e005801300a60064005801300a637ac44f40138026227c00982bd064e05c42c083c30021004e005825703be009c102801324aa4cec11081510c02233418e87070bda1bd415540278016095cb9781df064e05c402640198016095c0ef8deb0032034c0b8824f25c100666f5800b04ae077c193817100ae161a00bc019009e005c013801d012a021c1b38f9e804f00cc00e40178016007419684710102005c12b8003027a009c19b92a3012a000c7938f8d1f9607fc1ad8304804f002c12b81df004e063c04a800b1f3e11c404a8003030e3f2c4698f6525de02348df40278016007419681df012a000c1b98f3b036a014c9fc8031025a009a018c00b08e2025400181e32d0a17dc01c88f6804f000c005801d1e760254196837303be01940714017812a005c7cf8017006203c40134033810e46d2013c00b002e00c40408257003a0f1c087832d006e009c0ef803300c211bc1c2835b05f1018600192a2806746d40a3814e8063025400181ab0595009e00b80190016025400180271eca244c2388e4c804f005c00c8031012a000c0138f8d1f9607fc7cf40278016095c04a800308e21ad4035938f22be5cbc2fc40178032005c04a800b08e238b200bc00b002e009c04a8f6503be095c0018061003a020423383c7065a0424031814f05ea0c640f1806506d23e347d78f791f960b1c019831724c901961b9835f0d1e032c3558f0e80c70154043836680c30064027c0951c59009e00c80310016095c0fc80268063002c04a817502e605dc6974027801636dc0298255007e02542868e03037217b475a972f253e46fc7e54019802e002c04a800300e2018401381050062013c07b801b00da05c40c580fd003214346ab404f80060254038810500ca002c12b9263009e00fc9bc95a9054214341ea938c809f02540388003020a3de4323819b00ca02dc028800b01ba517c4db807d009e1dc43b782f501b2469c0a88d6b04b6096408385b5044611ec105808f103a) (q (ReplayFast.packedGroup 6 0xd8a004c343000d00160038003028e00040238005217a19ac194818c800b001c00183510a9e040c05a866b000a002438b800a8013011c0008e2e8007001c004801b0256007400180070012006c00080471a46003c5b88103009e0edc009400f8006005c00080471c22047453940098002002400a8257008e003c7164015801a005c0008007029e021c02e4009801a001c10494350012095c1bd4009898e00040238008801b03b400a8019000e02d4006806e802b001c00c949906a2051c05a8171002e0d7c03982bb1e7625e400a88730566311a00cc007003e3cec0018b710032000c539401f80062dc400f8a730033000c010801700023844023801904ae2bfc2c18b0a8043000c176401f8042001c1d88017000223941af82bb004657e4978832f2256007ca3080191a5644da011d079000d0086003835d03de41e400fc00316e2297c7598b10802f001c0438007002e04b400f8351076a077c081844b0025007e00b812d03be005c01081ed003d008600b8103025900761418342802f005c1548031002e0aa40ef802a802f000c003800104ae011c00b82e7265219ac9fe8e2e802f095c00e866b002e231a00ec0070696095c081804700020cdc3358e870017011c0a28a8517960c7c5df40018002077c005400f800601345b540018002001c005810300a2021c00f400b800e03d4001800116e2000c0008a731d662de2000c00706a202d404383630a9e000400680ab004500060ef8000800f003c0ef801d0042011c003800100160022000c66b00022f0c0129315066637f2010c103001f000c0078029000e2a540138007159a2bbc57c835b004257f43e040298052009c003817115de2be42f9839b1f4e0e9c0378abf0fc62a92014c0071599009e15b801d8006003e0038a72801701345744009801e38da003c009000e03b417b8cce80130d6c005800701da007468780092b8e0f3a00ed55f023a1e5401388971a322f2a005c007006a03b43c387890f1a1fb47ca8ccf007a2efa003c003000e0adc5a8400781da001c8cd83a30345001e1aa8003806600a4003800303be333a001c029001600b40018257005d001e0058007003a16e41ad82d8805300b4003804d008e003c0168007003a06040268043005100ce043802c806304ac01d402d830200cc01b8283006200b201bc007003a00dc752834d009500de1a68181006100ce0238007003a060471b80431d5d00b6003801d1d5d004e33583110049002e0168257000e004c55291890f361e240c0800b005a0074026804700520ac48c78abe80270f040038013159a00dc1ad90b703461fa408b4013805a03d41be836315f22afc37f81350026040c577402d808a001c02090b70fd200b4043830d159a182457c402d800e04dc00e81811e620124757402984123a92007c2091c59001e57480291a1200b4007800704ba2fe40378dd30f1e1e240ef8047056204ec64f402d8052001c6808033005a350a019ceb317f500b63ca88971a120e84a118d00805303d4007c05b00ae00b2003c053000e0d6c1c983a926ca4fa48cd8cef020633b2003c181000e03d418683070071001e0298cc90302021c014818100a600e40038c9f026a00cc7984007a31e001c09b800f1e6100e6005803f1d5d003e1a3831d001d00a61088363076e54741518039006200a4909822480a7014c02a8059005e016e0818cc90752466c680405980aa015e1878cc880ab021c029cb871a123acc0768d0080770a0c1a24001800200ea028c0010235013e15294f4809b0004124404b8002019a004c2a700110126000929280230a94008404780f20022022c00103c9010e00084fa808356dc004403f88d2002201ec3f3001100e61eb8008806f544400440338002052a018c001106500be0008862805b00043bf40078002001a015c001007900a60009386804f543c0044023800257c2010c29b0011007605d800880370004058401980ee002200bc54f003d004e1a48012802b0efc0644013818a0daca01400d80260b1c00682d10d5604b43708ef48027343c006c25d15de1b8c09082c70d5604b40438f188017000406b40098002008a001c5b7026e04742cb816106d6010cb4f871501350006009800b012a000c06e80010cfe030400c801b0056002400a807f0102005c7e58fd9004e3efc258819700b62eec02c8f7b001a3ca4ac3831902c6053408783b902a9005e00a8009003600040788158802b0024015802100320054000800b012a000c06e81051c5a38cc7178db728a2388471584b1032e2eec02d805903e2388c70a92631c4d002600c8029002e00ac00d80150006000433f80c10026002c04a81230782077c9248e2f1f7e0074043818f00120bac2598fa11d4e0da413d82751c064692015c019002a0004009800b0cba009c015801d010e077c175805e8057025403680f6804f00640138029812a042a013c01b00324b540018281024a0262010c01b0032005400580031c4a01fc01092d5267e03c4140402180063e2c00580151c4a11c47c780951f1a037401083031d390086001801501e2389200dc00b004211c4010801b0052005a00dc0f1004e000c000801b1b6e058c0148165177500a6005845b0041009e04a80030002008401380191f263f3c7ec80291f6a03c475582fb110e3f0c96a8f7e8053002c2338020804f) (ReplayFast.packedGroup 2 0x58001000a095c0038003076a0034004832106c647ccad5400b800e000c1a8800d076a2474002825702a2043c088817106120a0c0084001800e000c0028257028e000400580f701f20cea005c00700060d44006800504ae503c004834123e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36961 : (runProg 6 (evenMask 217) (s36961,get4 s36961 0) p36961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h70 h76 h78 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7506,(R u1 Z3 1)⟩,⟨Z1008,(R Z4784 u84 84),Z1008,Z1008⟩,⟨Z1737,Z5497,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z6670 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3860,(R Z7740 u64 64),Z180⟩,⟨Z1197,(R (R Z5082 u78 78) u84 84),Z1197,Z1197⟩,⟨(R Z1920 u103 103),(R (R Z5639 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,Z6858,Z2744,Z2744⟩⟩,⟨⟨(R u70 Z395 70),Z4232,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1374,(R Z5196 u84 84),Z1374,Z1374⟩,⟨(R u109 Z2115 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3009 60),Z7232,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,(R (R Z4573 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5327 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R (R Z7420 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7570,(R u65 Z31 65)⟩,⟨(R Z1116 u6 6),Z4826,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3991,(R Z7816 u64 64),(R u70 Z283 70)⟩,⟨(R Z1226 u56 56),(R Z5109 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u70 Z1963 70),(R Z5685 u103 103),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2781 u120 120),(R (R Z7072 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1401,Z5226,Z1401,Z1401⟩,⟨(R u108 Z2174 108),Z5939,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R Z7438 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3737,Z7634,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1151,(R (R Z4855 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1830,(R (R Z5573 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6801,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,(R Z4122 u78 78),Z323,Z323⟩,⟨(R u93 Z1292 93),(R Z5136 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5723,Z2001,Z2001⟩,⟨Z2893,(R Z7094 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z554,Z4428,Z554,Z554⟩,⟨(R u12 Z1419 12),(R Z5250 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2218 108),Z6122,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3245 127),Z7332,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z941,(R (R Z4679 u56 56) u120 120),Z941,Z941⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5401 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6434,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3533,(R (R Z7456 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7691,(R u65 Z117 65)⟩,⟨Z1175,(R Z5058 u78 78),Z1175,Z1175⟩,⟨Z1856,(R (R Z5604 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u60 Z2648 60),Z6829,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z360,(R Z4167 u78 78),Z360,Z360⟩,⟨Z1343,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1343,Z1343⟩,⟨(R Z2055 u56 56),(R (R Z5770 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u60 Z2962 60),Z7164,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4524 u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5281 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6202,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3327,(R (R Z7401 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z992,(R Z4759 u78 78),Z992,Z992⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5450 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u49 Z2490 49),Z6522,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R (R Z7480 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7513,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z4789 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z5509,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6735,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3868,(R Z7747 u64 64),(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,(R Z5088 u78 78),Z1201,Z1201⟩,⟨(R Z1946 u6 6),Z5657,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2756 u56 56),Z6875,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4238 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,(R Z5201 u84 84),Z1384,Z1384⟩,⟨Z2133,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2133,Z2133⟩,⟨(R u127 Z3042 127),(R Z7247 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4584,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z6317 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3434,(R (R Z7424 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7580,(R u1 Z37 1)⟩,⟨(R u70 Z1124 70),(R Z4830 u103 103),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1812 u103 103),(R (R Z5547 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z292 70),Z4015,(R Z7841 u64 64),(R u70 Z292 70)⟩,⟨Z1241,(R Z5117 u78 78),Z1241,Z1241⟩,⟨(R u70 Z1968 70),Z5693,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2785,(R (R Z7077 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4354 u56 56) u120 120),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1406,(R (R Z5231 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2178 108),Z5982,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3182 u64 64),(R (R Z7301 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z905,(R (R (R Z4636 u56 56) u103 103) u120 120),Z905,Z905⟩,⟨(R u29 Z1556 29),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z6362,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R (R Z7442 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7639,Z88⟩,⟨Z1158,Z4866,Z1158,Z1158⟩,⟨(R Z1840 u44 44),(R (R Z5582 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),Z6809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,(R Z4136 u78 78),Z332,Z332⟩,⟨Z1309,(R Z5142 u78 78),Z1309,Z1309⟩,⟨Z2032,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨(R u113 Z2927 113),Z7101,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R (R Z4455 u56 56) u120 120),Z558,Z558⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5260 u103 103),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u108 Z2222 108),Z6146,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7345,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z962,(R (R Z4694 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1628 u64 64),(R Z5410 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6450,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3545,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,Z7700,(R u65 Z127 65)⟩,⟨Z1180,(R Z5064 u78 78),Z1180,Z1180⟩,⟨Z1860,(R (R Z5613 u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R Z2677 u84 84) u120 120),Z6834,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R (R Z4174 u56 56) u78 78) u120 120),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1353,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z1353,Z1353⟩,⟨Z2071,(R (R Z5779 u56 56) u120 120),Z2071,Z2071⟩,⟨Z2979,(R (R Z7191 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5287 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,(R (R Z7406 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z996,(R Z4766 u78 78),Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z7519,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R (R Z5517 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3876,Z7770,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1206,(R Z5096 u78 78),Z1206,Z1206⟩,⟨Z1951,(R Z5672 u103 103),Z1951,Z1951⟩,⟨(R Z2760 u56 56),(R (R Z7038 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5206 u84 84),Z1390,Z1390⟩,⟨(R Z2157 u44 44),(R (R Z5853 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3049 u124 124),(R Z7271 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4599,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5342 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z6327 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R Z7429 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7591,(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),Z4838,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1817 u103 103),Z5557,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z4023,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R Z1251 u120 120),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1983,(R (R Z5703 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2806,Z7082,Z2806,Z2806⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4390 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R Z3205 u125 125),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z926,Z4656,Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z6390,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R (R Z7447 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7646,(R u1 Z92 1)⟩,⟨Z1166,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1166,Z1166⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R Z6817 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R Z4148 u78 78),Z347,Z347⟩,⟨Z1322,(R (R Z5149 u78 78) u103 103),Z1322,Z1322⟩,⟨Z2039,Z5738,Z2039,Z2039⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),Z4491,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5264 u56 56) u120 120),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨(R u127 Z3293 127),Z7371,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z982,(R (R Z4714 u56 56) u120 120),Z982,Z982⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5427 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6462,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3566,(R (R Z7465 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7709,Z141⟩,⟨Z1186,(R Z5068 u78 78),Z1186,Z1186⟩,⟨(R u108 Z1864 108),Z5619,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2708 113),Z6840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4190 u84 84),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1358 u94 94),(R Z5176 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5792 u56 56) u103 103) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2991,(R (R Z7196 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4547,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z6270,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z1000,Z4771,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5471,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,Z7489,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7552,(R u65 Z27 65)⟩,⟨Z1095,Z4815,Z1095,Z1095⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6769,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7803,(R u65 Z233 65)⟩,⟨Z1213,(R Z5102 u78 78),Z1213,Z1213⟩,⟨(R u70 Z1957 70),Z5678,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2777,(R (R Z7068 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z470 12),(R Z4272 u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u108 Z2165 108),Z5899,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u60 Z3067 60),(R Z7291 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5352 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R (R Z6339 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7611 u64 64),(R u65 Z64 65)⟩,⟨(R u70 Z1140 70),Z4849,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1822,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6793,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,(R (R Z4035 u56 56) u120 120),Z308,Z308⟩,⟨(R u29 Z1255 29),(R (R Z5130 u78 78) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,Z5718,Z1994,Z1994⟩,⟨(R (R Z2812 u56 56) u63 63),Z7086,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4406 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1414,(R (R Z5243 u56 56) u120 120),Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R (R Z6110 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3209 u94 94) u125 125),Z7314,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R Z932 u84 84),Z4666,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6410,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3512,(R (R Z7451 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R Z7677 u64 64),(R u1 Z103 1)⟩,⟨Z1171,(R (R Z4890 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u108 Z1852 108),Z5599,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2616 113),Z6821,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4160 u78 78) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1336,(R (R Z5157 u78 78) u103 103),Z1336,Z1336⟩,⟨Z2048,(R (R Z5757 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2953,Z7120,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4499 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1431 60),(R Z5277 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2273 108),Z6186,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7387 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4754 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1650,(R (R Z5439 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u108 Z2472 108),Z6494,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3577,(R (R Z7475 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3855,(R Z7731 u64 64),(R u12 Z159 12)⟩,⟨Z1192,(R (R Z5075 u78 78) u84 84),Z1192,Z1192⟩,⟨(R u45 Z1880 45),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),Z6848,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,(R Z4222 u103 103),Z386,Z386⟩,⟨Z1365,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1365,Z1365⟩,⟨(R u45 Z2084 45),(R (R Z5803 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4559 u103 103),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z7415 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z1004,(R Z4776 u103 103),Z1004,Z1004⟩,⟨Z1733,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2513 113),(R Z6599 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7496,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7507,(R u1 Z4 1)⟩,⟨Z1009,(R Z4786 u84 84),Z1009,Z1009⟩,⟨Z1749,(R (R Z5499 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6690,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7742,(R (R Z188 u76 76) u84 84)⟩,⟨Z1198,(R (R Z5083 u78 78) u84 84),Z1198,Z1198⟩,⟨Z1924,(R (R Z5643 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2751,(R Z6862 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z398,Z4234,Z398,Z398⟩,⟨Z1380,(R Z5197 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3025 u63 63),Z7239,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4575 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5328 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R (R Z7421 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7572,(R u65 Z32 65)⟩,⟨Z1117,Z4827,Z1117,Z1117⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z285 70),Z4007,(R Z7817 u64 64),(R u70 Z285 70)⟩,⟨Z1229,(R Z5110 u78 78),Z1229,Z1229⟩,⟨(R u70 Z1965 70),Z5688,(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R Z2782 u120 120),(R (R Z7073 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z478,Z4320,Z478,Z478⟩,⟨Z1402,Z5228,Z1402,Z1402⟩,⟨(R u108 Z2175 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7297 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4632 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5366 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6350,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R Z7439 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7635,(R u65 Z69 65)⟩,⟨Z1153,Z4857,Z1153,Z1153⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6805 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,(R Z4123 u78 78),Z328,Z328⟩,⟨(R u93 Z1293 93),(R Z5139 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,(R Z5725 u103 103),Z2002,Z2002⟩,⟨(R u49 Z2895 49),Z7095,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4436,Z555,Z555⟩,⟨(R u60 Z1420 60),Z5253,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2219 108),Z6130,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3246 127),Z7335,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z958,(R (R Z4680 u56 56) u120 120),Z958,Z958⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5403 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),Z6438,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R (R Z7457 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z7694,(R u65 Z118 65)⟩,⟨Z1177,(R Z5060 u78 78),Z1177,Z1177⟩,⟨Z1857,(R Z5609 u103 103),Z1857,Z1857⟩,⟨(R Z2651 u56 56),Z6830,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z363,(R Z4168 u78 78),Z363,Z363⟩,⟨Z1347,(R Z5163 u78 78),Z1347,Z1347⟩,⟨(R Z2056 u56 56),Z5772,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2965,(R (R Z7173 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4527,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5283,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6218,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3328,(R (R Z7402 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z993,(R (R Z4760 u78 78) u103 103),Z993,Z993⟩,⟨(R (R Z1658 u80 80) u94 94),Z5452,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u49 Z2491 49),Z6534,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3595,(R (R Z7481 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,Z7516,(R u65 Z20 65)⟩,⟨(R u29 Z1056 29),(R (R Z4791 u84 84) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1756,Z5511,Z1756,Z1756⟩,⟨Z2522,Z6736,Z2522,Z2522⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3873,Z7754,(R (R Z192 u76 76) u84 84)⟩,⟨Z1202,(R Z5089 u78 78),Z1202,Z1202⟩,⟨(R Z1947 u6 6),Z5658,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨(R Z2757 u56 56),(R Z6877 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4239 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R Z5202 u84 84),Z1385,Z1385⟩,⟨Z2136,(R (R Z5839 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u127 Z3043 127),Z7254,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z767,(R Z4591 u103 103),Z767,Z767⟩,⟨(R u93 Z1496 93),(R Z5335 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R Z7425 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7582,(R u1 Z38 1)⟩,⟨Z1125,Z4831,Z1125,Z1125⟩,⟨(R Z1813 u103 103),(R Z5551 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z4018 u103 103),(R Z7842 u64 64),(R (R u70 Z294 70) u78 78)⟩,⟨(R Z1248 u84 84),(R Z5118 u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u70 Z1969 70),(R (R Z5694 u56 56) u120 120),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R Z2786 u120 120),(R (R Z7078 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4355 u56 56) u120 120),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨Z2179,Z5986,Z2179,Z2179⟩,⟨Z3195,(R (R Z7302 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z906,(R Z4643 u103 103),Z906,Z906⟩,⟨(R u29 Z1564 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2381 u78 78),Z6366,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3496,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7641,(R u1 Z89 1)⟩,⟨Z1160,(R Z4868 u103 103),Z1160,Z1160⟩,⟨Z1845,Z5587,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6810,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,(R Z4138 u78 78),Z334,Z334⟩,⟨Z1315,(R Z5143 u78 78),Z1315,Z1315⟩,⟨Z2034,Z5732,Z2034,Z2034⟩,⟨(R u113 Z2933 113),Z7103,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4462,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1424,Z5261,Z1424,Z1424⟩,⟨(R u108 Z2223 108),Z6154,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7347,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z979,(R (R Z4695 u56 56) u120 120),Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5413 u56 56) u84 84) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6451,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3546,(R (R Z7462 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,Z7706,(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5065 u78 78) u103 103),Z1181,Z1181⟩,⟨(R u108 Z1861 108),Z5615,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6835,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R (R Z4175 u56 56) u78 78) u120 120),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z5170 u78 78) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2074,(R (R Z5784 u56 56) u120 120),Z2074,Z2074⟩,⟨Z2982,(R (R Z7192 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4538 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z6246,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3339,(R (R Z7407 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z997,(R Z4768 u84 84),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5460 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R (R Z7486 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,Z7522,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4811,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5523,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6753,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3877,(R Z7775 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1207,(R Z5097 u78 78),Z1207,Z1207⟩,⟨Z1953,Z5674,Z1953,Z1953⟩,⟨Z2768,(R (R Z7053 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z455,Z4248,Z455,Z455⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨(R Z2158 u44 44),(R (R Z5858 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3054 60),Z7278,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5345 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R Z7430 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7599,(R u1 Z45 1)⟩,⟨(R u70 Z1133 70),Z4840,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1818,(R Z5559 u103 103),Z1818,Z1818⟩,⟨Z2574,(R (R Z6789 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z4028,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5125 u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1984,(R Z5709 u103 103),Z1984,Z1984⟩,⟨(R (R Z2808 u56 56) u63 63),Z7083,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z512,(R Z4392 u103 103),Z512,Z512⟩,⟨Z1411,(R Z5239 u103 103),Z1411,Z1411⟩,⟨Z2209,(R Z6026 u64 64),Z2209,Z2209⟩,⟨(R (R Z3206 u94 94) u125 125),Z7307,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨Z927,(R (R Z4658 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5380 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3503,(R (R Z7448 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,Z7652,(R u1 Z100 1)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨(R u108 Z1849 108),Z5593,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2613 113),Z6818,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4155 u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1327,(R Z5150 u78 78),Z1327,Z1327⟩,⟨Z2041,(R (R Z5739 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u60 Z2947 60),Z7110,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4492,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1428 60),(R Z5269 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2241,(R (R Z6174 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u127 Z3294 127),Z7372,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4715 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6470,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3572,(R (R Z7466 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3841,Z7718,(R u12 Z146 12)⟩,⟨Z1187,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1187,Z1187⟩,⟨Z1867,(R (R Z5621 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6842,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4208,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1359 u94 94),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5794 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2992,(R (R Z7197 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4548,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5298,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6278,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,(R (R Z7411 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z1001,Z4772,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5477 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z1102,(R Z4818 u103 103),Z1102,Z1102⟩,⟨Z1786,(R (R Z5528 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z6770,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3902 u78 78),Z7805,(R u65 Z239 65)⟩,⟨Z1215,(R Z5103 u78 78),Z1215,Z1215⟩,⟨(R u70 Z1960 70),(R Z5680 u103 103),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2778,(R (R Z7069 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4284 u84 84) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,(R (R Z5218 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2166 108),Z5907,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5353 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R Z7434 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7618,(R u65 Z65 65)⟩,⟨(R Z1143 u94 94),Z4850,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1824,Z5567,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6794,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z309,(R (R Z4036 u56 56) u120 120),Z309,Z309⟩,⟨(R u93 Z1281 93),(R Z5132 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5719,Z1996,Z1996⟩,⟨(R u127 Z2828 127),Z7089,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z531,(R (R Z4407 u56 56) u120 120),Z531,Z531⟩,⟨(R u12 Z1416 12),Z5245,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2213 u44 44),(R (R Z6111 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3242 127),Z7323,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z933 u84 84),Z4667,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7679,(R u1 Z104 1)⟩,⟨Z1172,(R (R Z4894 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u108 Z1853 108),(R Z5600 u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4162 u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,(R Z5158 u78 78),Z1337,Z1337⟩,⟨(R Z2051 u56 56),(R Z5761 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 Z2957 60),Z7123,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4506,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5278,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u108 Z2279 108),Z6190,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,(R (R Z7398 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z988,(R Z4755 u78 78),Z988,Z988⟩,⟨(R (R Z1653 u80 80) u94 94),Z5441,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u108 Z2473 108),Z6498,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3579,(R (R Z7477 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3856,(R Z7732 u64 64),(R u12 Z161 12)⟩,⟨Z1193,(R (R Z5077 u78 78) u84 84),Z1193,Z1193⟩,⟨(R u45 Z1886 45),(R Z5630 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),Z6850,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z389,(R Z4223 u103 103),Z389,Z389⟩,⟨Z1368,(R Z5193 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2095 45),Z5805,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2996 u124 124),Z7204,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4560 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5322 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3370,(R (R Z7417 u16 16) u80 80),Z3370,Z3370⟩⟩,⟨⟨Z1005,Z4777,Z1005,Z1005⟩,⟨Z1734,(R Z5486 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6606,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R Z7500 u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R Z7511 u64 64),(R u1 Z6 1)⟩,⟨Z1014,(R Z4787 u84 84),Z1014,Z1014⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6694,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3864,Z7743,(R Z189 u76 76)⟩,⟨Z1199,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z1199,Z1199⟩,⟨Z1936,(R (R Z5648 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2754,Z6869,Z2754,Z2754⟩⟩,⟨⟨(R Z404 u80 80),Z4235,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1381,(R Z5198 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2121 109),(R Z5826 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3037 127),Z7242,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4576 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5329 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R Z7577 u64 64),(R u65 Z34 65)⟩,⟨(R Z1119 u6 6),Z4828,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z286 70),Z4008,Z7834,(R u70 Z286 70)⟩,⟨Z1230,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1230,Z1230⟩,⟨(R u70 Z1966 70),(R (R Z5689 u56 56) u120 120),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2783 u120 120),(R (R Z7074 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,Z4328,Z495,Z495⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨(R u108 Z2176 108),Z5974,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3158,(R (R Z7298 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z883,(R (R (R Z4634 u56 56) u103 103) u120 120),Z883,Z883⟩,⟨(R u29 Z1554 29),(R Z5367 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6354,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R Z7440 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7637,(R u65 Z70 65)⟩,⟨Z1154,Z4861,Z1154,Z1154⟩,⟨Z1834,(R (R Z5577 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6806,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,(R Z4124 u78 78),Z329,Z329⟩,⟨Z1304,(R (R Z5140 u78 78) u103 103),Z1304,Z1304⟩,⟨Z2003,(R Z5726 u103 103),Z2003,Z2003⟩,⟨Z2916,Z7098,Z2916,Z2916⟩⟩,⟨⟨Z556,Z4442,Z556,Z556⟩,⟨(R u12 Z1421 12),(R (R Z5254 u56 56) u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u108 Z2220 108),Z6134,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3254 127),(R Z7342 u64 64),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z959,Z4687,Z959,Z959⟩,⟨Z1606,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6442,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3540,(R (R Z7458 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,Z7697,(R u65 Z125 65)⟩,⟨Z1178,(R Z5061 u78 78),Z1178,Z1178⟩,⟨(R u108 Z1858 108),Z5610,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6831,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z372,(R Z4172 u78 78),Z372,Z372⟩,⟨Z1348,(R (R Z5165 u78 78) u103 103),Z1348,Z1348⟩,⟨Z2067,(R (R Z5775 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2971,(R (R Z7188 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4528,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5285 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,(R (R Z7403 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z994,(R Z4761 u78 78),Z994,Z994⟩,⟨Z1659,Z5455,Z1659,Z1659⟩,⟨(R u49 Z2492 49),Z6538,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3596,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,Z7517,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5512,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6737,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3874,(R Z7758 u64 64),(R (R Z193 u76 76) u84 84)⟩,⟨Z1203,(R Z5090 u78 78),Z1203,Z1203⟩,⟨(R Z1948 u6 6),(R (R Z5659 u56 56) u120 120),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2758 u56 56),(R Z6882 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4240 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5203 u84 84),Z1388,Z1388⟩,⟨Z2144,(R (R Z5843 u56 56) u120 120),Z2144,Z2144⟩,⟨(R u127 Z3044 127),Z7267,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z768,Z4595,Z768,Z768⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R Z5336 u56 56) u84 84) u120 120),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2331 45),(R (R Z6319 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R Z7426 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z7584,(R u1 Z39 1)⟩,⟨(R u70 Z1127 70),(R (R Z4834 u56 56) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1814 u103 103),Z5552,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4019 u103 103),(R Z7852 u64 64),(R (R u70 Z295 70) u78 78)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5119 u78 78) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u70 Z1970 70),(R (R Z5698 u56 56) u120 120),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4356 u56 56) u120 120),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1408,Z5235,Z1408,Z1408⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨Z3196,(R (R Z7303 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z907,(R Z4644 u103 103),Z907,Z907⟩,⟨(R u29 Z1565 29),(R Z5375 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨Z3498,(R (R Z7444 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z7643,(R u1 Z90 1)⟩,⟨Z1161,(R (R Z4872 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u108 Z1846 108),Z5589,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2604 113),Z6812,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,(R Z4140 u78 78),Z340,Z340⟩,⟨Z1318,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1318,Z1318⟩,⟨Z2035,Z5733,Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z7107,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4472,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1425 12),Z5262,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2224 108),Z6162,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7354,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z980,(R (R Z4696 u56 56) u120 120),Z980,Z980⟩,⟨(R (R Z1630 u16 16) u64 64),Z5419,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6454,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3547,(R (R Z7463 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7707,(R u65 Z129 65)⟩,⟨Z1183,(R Z5066 u78 78),Z1183,Z1183⟩,⟨(R u108 Z1862 108),(R Z5617 u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6838 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1355 u94 94),(R Z5173 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5789 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2989,(R (R Z7193 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4539 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5290 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6254,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3341,(R (R Z7408 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z998,Z4769,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6565 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7525,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4813,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R Z5524 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2528 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3878,(R Z7786 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1209,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1209,Z1209⟩,⟨(R u70 Z1954 70),Z5675,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2769,Z7054,Z2769,Z2769⟩⟩,⟨⟨Z459,(R Z4258 u84 84),Z459,Z459⟩,⟨Z1392,Z5213,Z1392,Z1392⟩,⟨(R Z2159 u44 44),(R (R Z5864 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7282 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4607 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R (R Z7431 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3719,Z7606,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1134,(R Z4841 u103 103),Z1134,Z1134⟩,⟨Z1819,(R Z5560 u103 103),Z1819,Z1819⟩,⟨Z2575,(R (R Z6791 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z4030,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5127 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1987,(R (R Z5713 u56 56) u120 120),Z1987,Z1987⟩,⟨(R (R Z2809 u56 56) u63 63),Z7084,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z518 12),Z4402,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨(R Z2210 u44 44),Z6102,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3207 u94 94) u125 125),Z7308,(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨Z929,(R (R Z4659 u56 56) u120 120),Z929,Z929⟩,⟨(R u93 Z1582 93),(R Z5385 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),Z6402,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,(R (R Z7449 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,Z7654,(R u1 Z101 1)⟩,⟨Z1169,(R (R Z4885 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1850,(R (R Z5594 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6819,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4156 u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1330,Z1330⟩,⟨Z2043,(R (R Z5743 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u60 Z2949 60),Z7112,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5273 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u108 Z2269 108),Z6178,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3300 127),(R Z7376 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4716 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1639,Z5434,Z1639,Z1639⟩,⟨(R u108 Z2466 108),Z6478,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3574,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3847,Z7719,(R u12 Z149 12)⟩,⟨Z1190,(R Z5071 u78 78),Z1190,Z1190⟩,⟨Z1871,(R Z5625 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6843,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4212,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1360,(R Z5181 u78 78),Z1360,Z1360⟩,⟨(R Z2082 u120 120),Z5797,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2993 u124 124),(R (R Z7199 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4555,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6282,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R (R Z7412 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z1002,Z4773,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6586,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7492,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z7567,(R u65 Z29 65)⟩,⟨Z1108,(R (R Z4822 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1787,Z5530,Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z6771,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z276 70),(R Z3980 u78 78),(R Z7807 u64 64),(R u70 Z276 70)⟩,⟨Z1218,(R Z5104 u78 78),Z1218,Z1218⟩,⟨Z1961,(R Z5682 u103 103),Z1961,Z1961⟩,⟨Z2779,(R (R Z7070 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z472 12),(R Z4296 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2170,Z5915,Z2170,Z2170⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R (R Z7435 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3733,(R Z7622 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1148,(R Z4851 u103 103),Z1148,Z1148⟩,⟨Z1825,(R (R Z5568 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6795,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z310,Z4043,Z310,Z310⟩,⟨(R u93 Z1286 93),(R Z5133 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,Z5720,Z1998,Z1998⟩,⟨(R u127 Z2831 127),Z7091,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z550,(R (R Z4408 u56 56) u120 120),Z550,Z550⟩,⟨(R u60 Z1417 60),Z5247,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2214 u44 44),Z6114,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3243 127),Z7324,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z934,Z4668,Z934,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5398 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6418,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3528,(R (R Z7453 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7688,(R u65 Z115 65)⟩,⟨Z1173,(R (R Z4899 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨Z2628,Z6824,Z2628,Z2628⟩⟩,⟨⟨Z353,(R Z4163 u78 78),Z353,Z353⟩,⟨Z1341,(R Z5159 u78 78),Z1341,Z1341⟩,⟨Z2052,(R Z5762 u103 103),Z2052,Z2052⟩,⟨(R u60 Z2958 60),Z7124,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4508,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5279,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6194,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3319,(R (R Z7399 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z990,(R Z4756 u78 78),Z990,Z990⟩,⟨(R Z1654 u94 94),Z5445,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2478 108),Z6510,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3589,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z7733,Z164⟩,⟨Z1195,(R (R (R Z5080 u78 78) u84 84) u103 103),Z1195,Z1195⟩,⟨(R u109 Z1905 109),(R (R Z5634 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),(R Z6855 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4224 u103 103),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1369,(R Z5194 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2096 45),(R (R Z5807 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2998 u124 124),Z7228,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4563,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R (R Z7418 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z1006,(R (R Z4780 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1735,(R (R Z5490 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6614,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7512,(R u1 Z18 1)⟩,⟨Z1042,(R Z4788 u84 84),Z1042,Z1042⟩,⟨Z1751,(R (R Z5504 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2520 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,Z7745,(R Z190 u84 84)⟩,⟨Z1200,(R (R Z5086 u78 78) u84 84),Z1200,Z1200⟩,⟨Z1945,Z5654,Z1945,Z1945⟩,⟨(R Z2755 u56 56),(R Z6873 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1383,(R (R Z5200 u84 84) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3038 127),Z7245,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4583,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5330 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6315 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3433,(R (R Z7423 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7579,Z35⟩,⟨Z1122,Z4829,Z1122,Z1122⟩,⟨Z1801,(R (R Z5538 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2553 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z289 70),Z4012,(R Z7836 u64 64),(R u70 Z289 70)⟩,⟨Z1235,(R Z5113 u78 78),Z1235,Z1235⟩,⟨Z1967,Z5691,Z1967,Z1967⟩,⟨(R Z2784 u120 120),(R (R Z7076 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z505,Z4344,Z505,Z505⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨(R u108 Z2177 108),Z5978,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3181 u64 64),(R (R Z7299 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,(R (R (R Z4635 u56 56) u103 103) u120 120),Z894,Z894⟩,⟨(R u29 Z1555 29),(R Z5368 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6358,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R (R Z7441 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7638,(R u65 Z71 65)⟩,⟨Z1155,(R (R Z4864 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1837,Z5579,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6807,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,(R Z4132 u78 78),Z331,Z331⟩,⟨Z1307,(R Z5141 u78 78),Z1307,Z1307⟩,⟨Z2030,(R Z5727 u103 103),Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7099,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨(R u60 Z1422 60),Z5259,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2221 108),Z6138,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7344,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z960,Z4688,Z960,Z960⟩,⟨(R Z1627 u16 16),(R (R (R Z5408 u56 56) u84 84) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z6449,Z2435,Z2435⟩,⟨Z3542,(R (R Z7459 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7699,(R u65 Z126 65)⟩,⟨Z1179,(R Z5062 u78 78),Z1179,Z1179⟩,⟨(R u108 Z1859 108),Z5611,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R (R Z4173 u56 56) u78 78) u120 120),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1349,(R (R Z5166 u78 78) u103 103),Z1349,Z1349⟩,⟨Z2069,Z5777,Z2069,Z2069⟩,⟨Z2978,(R (R Z7190 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4532,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5286 u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z6238,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,(R (R Z7405 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z995,(R (R (R Z4764 u56 56) u78 78) u120 120),Z995,Z995⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),Z6554,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3613,(R (R Z7484 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7518,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4805 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5515,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3875,(R Z7762 u64 64),(R Z218 u6 6)⟩,⟨Z1204,(R Z5093 u78 78),Z1204,Z1204⟩,⟨(R Z1950 u6 6),(R (R Z5668 u56 56) u120 120),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2759,(R Z6883 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨Z2156,(R (R Z5848 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3045,Z7269,Z3045,Z3045⟩⟩,⟨⟨(R Z771 u80 80),Z4596,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5341 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R (R Z7428 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7587 u64 64),(R u1 Z43 1)⟩,⟨Z1128,Z4836,Z1128,Z1128⟩,⟨Z1815,(R (R Z5555 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z296 70),(R Z4020 u103 103),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5121 u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨Z2803,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R Z509 u76 76),Z4363,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨Z3198,(R (R Z7305 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z908,Z4651,Z908,Z908⟩,⟨(R u29 Z1567 29),(R Z5376 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R (R Z7445 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7644,(R u1 Z91 1)⟩,⟨Z1165,(R Z4876 u103 103),Z1165,Z1165⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6813,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,(R Z4144 u78 78),Z343,Z343⟩,⟨Z1321,(R Z5146 u78 78),Z1321,Z1321⟩,⟨Z2037,(R (R Z5734 u56 56) u120 120),Z2037,Z2037⟩,⟨(R Z2942 u125 125),Z7108,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u76 76),Z4487,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1426 60),Z5263,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2225 108),(R Z6166 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7356,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z981,(R (R Z4713 u56 56) u120 120),Z981,Z981⟩,⟨(R (R Z1631 u16 16) u64 64),Z5426,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6458,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3564,(R (R Z7464 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,Z7708,(R u65 Z130 65)⟩,⟨Z1184,(R Z5067 u78 78),Z1184,Z1184⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6839,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4183 u78 78),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1356 u94 94),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5790 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2990,(R (R Z7194 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4540 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),Z5293,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z6258,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3351,(R (R Z7409 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z999,Z4770,Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5469 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6567 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7533,(R u65 Z26 65)⟩,⟨Z1091,Z4814,Z1091,Z1091⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6766,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7788,(R u65 Z232 65)⟩,⟨Z1212,(R Z5100 u78 78),Z1212,Z1212⟩,⟨Z1956,(R (R Z5676 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2770,Z7057,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z463 12),(R Z4260 u84 84),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1393,(R Z5214 u103 103),Z1393,Z1393⟩,⟨(R u108 Z2164 108),Z5883,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z3061 60),Z7284,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z776,(R (R Z4608 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1505 29),(R Z5350 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R Z7432 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,Z7608,(R u65 Z63 65)⟩,⟨(R u70 Z1137 70),(R (R Z4845 u56 56) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1821,(R Z5561 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,(R (R Z4034 u56 56) u120 120),Z300,Z300⟩,⟨Z1254,(R Z5129 u78 78),Z1254,Z1254⟩,⟨Z1989,(R Z5717 u103 103),Z1989,Z1989⟩,⟨(R Z2810 u56 56),Z7085,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u12 Z519 12),Z4404,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨(R Z2211 u44 44),Z6106,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3208 u94 94) u125 125),Z7311,(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4660 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,(R (R Z7450 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,Z7661,(R u1 Z102 1)⟩,⟨Z1170,Z4887,Z1170,Z1170⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6820,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4159 u78 78) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,(R Z5155 u78 78),Z1335,Z1335⟩,⟨Z2045,(R (R Z5748 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2952,Z7114,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z567 12),Z4496,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),Z5275,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u108 Z2270 108),Z6182,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3306,Z7383,Z3306,Z3306⟩⟩,⟨⟨(R Z985 u84 84),(R Z4751 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1641,(R Z5435 u103 103),Z1641,Z1641⟩,⟨(R u108 Z2467 108),Z6482,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3575,(R (R Z7474 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3854,(R Z7722 u64 64),(R u12 Z158 12)⟩,⟨Z1191,(R (R Z5073 u78 78) u84 84),Z1191,Z1191⟩,⟨(R u45 Z1873 45),(R Z5626 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),(R Z6847 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,Z4219,Z385,Z385⟩,⟨Z1362,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1362,Z1362⟩,⟨Z2083,(R (R Z5798 u56 56) u120 120),Z2083,Z2083⟩,⟨(R Z2994 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R Z4558 u103 103),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R Z7413 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z1003,Z4775,Z1003,Z1003⟩,⟨Z1712,(R Z5482 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6590,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7495,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,Z7568,(R u65 Z30 65)⟩,⟨Z1113,Z4824,Z1113,Z1113⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6773,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3984,Z7809,(R u70 Z277 70)⟩,⟨(R Z1224 u56 56),(R Z5106 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1962,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1962,Z1962⟩,⟨Z2780,(R (R Z7071 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1400,Z5224,Z1400,Z1400⟩,⟨(R u108 Z2173 108),Z5923,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7295 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5358 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7436 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,Z7633,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1149,Z4852,Z1149,Z1149⟩,⟨Z1828,Z5570,Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z320,Z4044,Z320,Z320⟩,⟨(R u93 Z1287 93),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R (R Z5721 u56 56) u120 120),Z1999,Z1999⟩,⟨(R (R Z2836 u103 103) u120 120),Z7093,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z551,Z4416,Z551,Z551⟩,⟨Z1418,Z5249,Z1418,Z1418⟩,⟨(R u108 Z2217 108),Z6118,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3244 127),(R Z7331 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z936,(R (R Z4678 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R (R Z7455 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7689,(R u65 Z116 65)⟩,⟨Z1174,(R (R Z5057 u78 78) u84 84),Z1174,Z1174⟩,⟨(R u108 Z1855 108),Z5603,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u60 Z2637 60),(R Z6828 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z359,(R Z4164 u78 78),Z359,Z359⟩,⟨Z1342,(R Z5160 u78 78),Z1342,Z1342⟩,⟨(R Z2053 u56 56),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z2959 60),(R Z7151 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4520,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1440,Z5280,Z1440,Z1440⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6198,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3320,(R (R Z7400 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z991,(R Z4757 u78 78),Z991,Z991⟩,⟨(R (R Z1655 u80 80) u94 94),Z5449,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2485 u80 80),Z6518,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,(R (R Z7479 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z174,Z3859,Z7735,Z174⟩,⟨Z1196,(R (R Z5081 u78 78) u84 84),Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z5636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z392 70),Z4227,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1370,(R Z5195 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2110 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z7230,Z2999,Z2999⟩⟩,⟨⟨(R Z696 u6 6),Z4564,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u29 Z1483 29),(R Z5325 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,(R (R Z7419 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z1007,Z4782,Z1007,Z1007⟩,⟨Z1736,(R (R Z5495 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z6626 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,Z7503,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36961 ok36961)
