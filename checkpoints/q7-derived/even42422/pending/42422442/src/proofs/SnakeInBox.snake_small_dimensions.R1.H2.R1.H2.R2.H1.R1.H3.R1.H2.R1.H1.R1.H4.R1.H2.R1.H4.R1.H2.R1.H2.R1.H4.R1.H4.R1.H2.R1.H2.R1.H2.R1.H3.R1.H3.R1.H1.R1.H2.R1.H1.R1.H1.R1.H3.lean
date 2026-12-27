import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1153049061109858372) (lf 57349)) (node (lf 1269787) (lf 7084360451406527102992) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7822320306140008218676) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 91269397528596) (lf 7047258181) (lf 7047258181))) (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 1008889885857595416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 10403037198) (lf 15503909063) (lf 15503909063)) (node (lf 1958123) (lf 1153030366324899862) (lf 1958123) (lf 1958123))) (node (node (lf 96216999387271) (lf 123156241842216) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328850567594819598) (lf 123155772080156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206673) (lf 1071957876786708536) (lf 15101206673) (lf 15101206673)) (node (lf 140753999036600) (lf 13959364688) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508531) (lf 13422362664) (lf 65424767508531) (lf 65424767508531)) (node (lf 761883) (lf 1153029265873731592) (lf 761883) (lf 761883)) (node (lf 3408159) (lf 8707908129171172032550) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1062963868517204048) (lf 1335435)) (node (lf 990895282651873428) (lf 8265096187314162008080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 14362001462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499205) (lf 954852741401444376) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999369) (lf 711654506655629340) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 882790749048438804) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 129753378816036) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 11677491246) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 783713200205316126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 792710509358055432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16510730430) (lf 17181802604) (lf 16510730430) (lf 16510730430))) (node (node (lf 30238247673875) (lf 5756068777307456864272) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813337) (lf 7084360466799689891884) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1153055654153191432) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 1062957276011003972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9003074085033454960744) (lf 9463472261)) (node (lf 1335331) (lf 86871619387416) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 8265105225299742343240) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 140747421188116) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 954852741669879836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 7084324429206577840156) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1441947) (lf 128106595131529) (lf 128106595131529)) (node (lf 134706483601589) (lf 13288996934) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 792713258540826760) (lf 963877534721294388) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 101164197019656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 140749300858916) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879239) (lf 85771570872336) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 141302345474257) (lf 1153012773467504652) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473719) (lf 134152230699096) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 783709901670432792) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 1044920334828765192) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 135249997512726) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 963857187447529502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 7896017197248293535772) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730767) (lf 882795697320525860) (lf 16040730767) (lf 16040730767)) (node (lf 16577880279) (lf 135252279214136) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 11677319208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 747672310840082440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408145) (lf 1044931881714122790) (lf 3408145) (lf 3408145))) (node (node (lf 31337759285257) (lf 9664004112) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 9002947957855609290808) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3293529) (lf 936857580050448454) (lf 548883)) (node (lf 1286299) (lf 864770297587744784) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 108861583835156) (lf 7315693605) (lf 7315693605))) (node (node (lf 40134926016521) (lf 89620398538776) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 8265006119719660945432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 882790748645785614) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 140747555405846) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 810742501865848876) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 774706000279437342) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1107993270875504708) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790460) (lf 135253889826896) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 14362001448) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 1153030365385375752) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 882806693846089784) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1153049061915164752) (lf 7158066364012550996100)) (node (lf 34636696838159) (lf 6420169582758764707864) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926223028280) (lf 109964048269376) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 1044931880506163220) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 963877532842246168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940896786378424328) (lf 7895918118056491204636) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333810761) (lf 1107970730417373204) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662515) (lf 11812519974) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250851336) (lf 963865983540813870) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318524526737) (lf 8264925058224903012382) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206597) (lf 6789041405042750504968) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248821441) (lf 135256305746036) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650327059) (lf 6420151563962208682000) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 864785690750533676) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 81373255860236) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 1044943977013116998) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1153055660864077932) (lf 10000375941)) (node (lf 417827) (lf 783709901133512728) (lf 417827) (lf 417827)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1153055654958497812) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740152582149) (lf 1008913529384468508) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532865973856059428) (lf 7895981168451274506268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 13959913552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1103514964915290292) (lf 15839133804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936845489248256136) (lf 109964249595958) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579237) (lf 8265042151815214858270) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 9127526408) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 1044925280483475492) (lf 3547567) (lf 3547567))) (node (node (lf 7895918115861830975622) (lf 6346391609265000529936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 810743594062610478) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589652176) (lf 140749300662284) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359035) (lf 1099005864239333480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 116559171977283) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284114751620) (lf 7895990173451506008088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954873085387358340) (lf 698139315498287116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 792724803948953622) (lf 893035) (lf 893035))) (node (node (lf 774704907278172292) (lf 1008913529518686238) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 963856087936057372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855844004038) (lf 1071946881670430756) (lf 130855844004038) (lf 130855844004038)) (node (lf 16577896633) (lf 13154058308) (lf 16577896633) (lf 16577896633))) (node (node (lf 15944596496389) (lf 963875879145463872) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573477) (lf 900818886352863272) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348761) (lf 882802293115224072) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 828753596807315494) (lf 3178773) (lf 3178773))) (node (node (lf 10330573028832560988180) (lf 774698304369164304) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532541) (lf 123156980039726) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 135249460641806) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 8707908139066776682552) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1062958370959065158) (lf 1204357)) (node (lf 1286173) (lf 105562780467216) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 12885426230) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 129752305074196) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 878297595049787416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 1098963530759962638) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976913) (lf 91270471270436) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938911367) (lf 11543273516) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 1008893184392364062) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 130852286480472) (lf 16309215443) (lf 16309215443)) (node (lf 17249001711) (lf 15972810840) (lf 17249001711) (lf 17249001711))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 6641611587432091074604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 1153035862943596552) (lf 1728667) (lf 1728667)) (node (lf 3326245) (lf 1062950678941237304) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 140753058463832) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 7379400274593406222360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171377) (lf 123158187999296) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927751) (lf 7674674278363839266836) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803498022609028) (lf 878296495806578716) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7181033515) (lf 864776894657396764) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 85222218203158) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007157) (lf 114360350015526) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 98966985687092) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995961004) (lf 98966650126366) (lf 105564995961004) (lf 105564995961004)) (node (lf 990909030104334484) (lf 1153002877594271752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371463) (lf 7379382255796850196496) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511025036863824265240) (lf 7379562415175108132908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376054815) (lf 101164465455116) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 1044949474571255888) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 1008889885857480728) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 698140414741495816) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 101165136543766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887652990688889487364) (lf 878297595452440606) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 95667980976156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 15838961772) (lf 1925323) (lf 1925323)) (node (lf 1684411689229664342) (lf 2097328) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 5570224147) (lf 116559171977270) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 7896161313535881281566) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 134149546344456) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 1153049058962374692) (lf 3293449) (lf 3293449))) (node (node (lf 963857191810515078) (lf 7379409277394614468624) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 864786790262161454) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 1062926485121859596) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 140753864360052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 9663963152) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 828747552983023628) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 828759098526203926) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750411) (lf 105564055535656) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 891803996086911014) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248985321) (lf 135253084520516) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004465157) (lf 13423370312) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 105557411676200) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972287513) (lf 1044931879700856840) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 891803991590617126) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462601) (lf 8264916043329066860560) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 900818886352879668) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1044931880103510030) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 1153030369411907652) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1153051260267364422) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 8265042144118633463824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 13422362678) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 864774695835664408) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 747682760227078164) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317522370640) (lf 108862657576996) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 6420178585566483398790) (lf 1008900880973791267) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1108013062084804712) (lf 64327403610181) (lf 64327403610181)) (node (lf 17181884654) (lf 130857453863016) (lf 17181884654) (lf 17181884654))) (node (node (lf 7822230218758660702340) (lf 1008922875703066708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 95669054717996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321749) (lf 8707908112678497615880) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 891820490170613828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 140753461166168) (lf 4630618117)) (node (lf 87421510402190) (lf 711652306692849688) (lf 87421510402190) (lf 87421510402190)) (node (lf 869299194305118384) (lf 116561655005256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 891794095985967124) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 107212853133340) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 1008892084880736284) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1107970730551590934) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852433461) (lf 135251071254566) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316510998665) (lf 13087703092) (lf 97316510998665) (lf 97316510998665)) (node (lf 105564995944592) (lf 10603642910) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653250196) (lf 1153003977105915912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293443) (lf 1153012775078117412) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301523) (lf 8264825971336519286800) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 8265006130714777223212) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348696) (lf 134149814779916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 140751448440912) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 828747552714588168) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 10067050518) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 900827138461597726) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 7084360458003596869660) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730827) (lf 2097179) (lf 16040730827) (lf 16040730827)) (node (lf 16577880279) (lf 12348751928) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 123156241842230) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 11543085096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211594469526) (lf 738665111585325064) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244301) (lf 828759099599945766) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 774698303698042896) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 548899) (lf 81373390077966) (lf 548899) (lf 548899)) (node (lf 3473729) (lf 8560181064089500958776) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 954870333050617872) (lf 13355835527) (lf 13355835527)) (node (lf 56628540203047) (lf 900803493190090776) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1071941932861472780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906668716) (lf 8781478923887937257494) (lf 15906668716) (lf 15906668716))) (node (node (lf 87420906365067) (lf 116559171977256) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142112669538808283150) (lf 7896107269240841109532) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436416017) (lf 11812429912) (lf 5436416017) (lf 5436416017)) (node (lf 140753999134952) (lf 127556637229126) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516071190675) (lf 1008916274136809507) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 123151745204264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 7674728314962298044424) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3473693) (lf 1153035864956862502) (lf 3473693) (lf 3473693))) (node (node (lf 101165338640532) (lf 95667175669776) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 8707908115977032499214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 1153035866970128452) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 1153051260133146692) (lf 548869)) (node (lf 237595) (lf 98965710602256) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 8265042163909842763828) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 11812372500) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 734172511369134104) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 105563317338136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 738675560569667598) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 936831191771381782) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 123158389325864) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 7896161312436369653788) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085524113) (lf 107762542116932) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753864818872) (lf 127557308317776) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 963880277192015912) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 7674737322161552801800) (lf 778323) (lf 778323)) (node (lf 3440927) (lf 1153049059096592422) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1098992666073038928) (lf 1597579)) (node (lf 990895282651873420) (lf 8265105194513416765456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 15033172022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 7305658332095684329492) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 954846689523949592) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 7379409283991684235292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333745221) (lf 85222083985428) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986896947) (lf 130852890460196) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 13087653934) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 95668115193886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 1152998479547695112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105569) (lf 134156391448686) (lf 2105569) (lf 2105569))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 761885) (lf 1153056753664835592) (lf 761885) (lf 761885)) (node (lf 3244331) (lf 140750643134532) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 1153051262549065832) (lf 10000343173)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 1153027620096901296) (lf 117661971955796) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 8707908119275567382548) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7379472334386467536924) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 12349300792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547861) (lf 13960085584) (lf 16443547861) (lf 16443547861))) (node (node (lf 936828446616682632) (lf 1008905283517022260) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 107761266884616) (lf 65426915254295) (lf 65426915254295)) (node (lf 3449251) (lf 1153022670682914852) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532435) (lf 7822122127965194256400) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 140752589652176) (lf 936845488912203788) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178809) (lf 17181311064) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 7084333434206809341976) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1098963530357309448) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 17181098006) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 963857187447791646) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681671) (lf 891802896575283236) (lf 16040681671) (lf 16040681671)) (node (lf 16577781975) (lf 17181376568) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 954858784151683112) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 8707610875103090622472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457297) (lf 1098975077242667046) (lf 3457297) (lf 3457297))) (node (node (lf 48929945329673) (lf 1008885487810969616) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 8265042160611307880494) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 11812323342) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1153035866164822072) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 9664118800) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 7896161325630509187124) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926082057) (lf 107212584583192) (lf 40134926082057) (lf 40134926082057)) (node (lf 126455045701766) (lf 109961363914776) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933166964805) (lf 85221681332238) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 8707908120375079010326) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 94568939175980) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 10603528222) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1044943975603830854) (lf 14430150867) (lf 14430150867)) (node (lf 208914994659388) (lf 17181573200) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258023) (lf 15033172008) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810635) (lf 936823495189987336) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 936849889374634040) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1153051260938453072) (lf 1089541)) (node (lf 52228882882575) (lf 6641530511643681980440) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926223011896) (lf 8265042170506912530496) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986815079) (lf 140749300727828) (lf 7986815079) (lf 7986815079))) (node (node (lf 900799099506311300) (lf 1008913529116033048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 10403102742) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250834952) (lf 963877534318641198) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106114751783057) (lf 810734797969588254) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330671253) (lf 9076437670186895654920) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 17181868148) (lf 3162371) (lf 3162371))) (node (node (lf 47830836371475) (lf 6641512492847125954576) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 11543167020) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160135106716) (lf 6789077436038792790028) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391789) (lf 1062958375522631750) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 900803493189976088) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 90170020102166) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 89620801191966) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 8264916049926136627228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 720923) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023543) (lf 15973351534) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248239752) (lf 1335350) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 127552476479496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 1062939679261392932) (lf 3178761) (lf 3178761))) (node (node (lf 963857191877664914) (lf 6641539514444890226704) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 17181712592) (lf 1153022669072302092) (lf 17181712592) (lf 17181712592)) (node (lf 3391803) (lf 1108013063494090856) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 878285499884830736) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 8264925054926368129048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026930679425286276) (lf 10403020812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893029) (lf 6789149499130388987926) (lf 893029) (lf 893029))) (node (node (lf 774704907479523460) (lf 95668450738216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709976289488486540) (lf 1008892084880850972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114362766901390) (lf 96768163627035) (lf 114362766901390) (lf 114362766901390)) (node (lf 17249001705) (lf 127556503011396) (lf 17249001705) (lf 17249001705))) (node (node (lf 29139004497941) (lf 1008911876090257472) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 12080021544) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 891809492369981448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277077) (lf 8707691956389057855526) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560988168) (lf 7084324422609508073488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 17181032462) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 1153051259327840312) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1098987168514900038) (lf 1335429)) (node (lf 10478020865789331144716) (lf 7822284257551779889168) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 954868679756480566) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 130851816718356) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869319544422404) (lf 810737553325326360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 117657945423896) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 698140415546802196) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944145) (lf 11812503588) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671480967) (lf 954857684640227372) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971431) (lf 774706000950558750) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 134150821412952) (lf 14430134419) (lf 14430134419)) (node (lf 17249001663) (lf 16375513176) (lf 17249001663) (lf 17249001663))) (node (node (lf 6641530511650192507012) (lf 963886874261880867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 783720896786710572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 1044909887320686600) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 1071957878195994680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 1071986461069115480) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 85772107743256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 7896161332227578953792) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 828743701202665492) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 900805692213231644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679253) (lf 11140792358) (lf 7852679253) (lf 7852679253))) (node (node (lf 97316511015049) (lf 864790095440904244) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318457409680) (lf 7822230222052832739358) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364884) (lf 82472499068936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227907) (lf 747687704002871332) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 83572547584016) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 105564659515436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 9395961868) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 1062963873080770640) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 107762206408726) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 810737553727979550) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 7822203199355556839452) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 16375832692) (lf 1663115) (lf 1663115)) (node (lf 1684411689229664310) (lf 107764488110136) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 82814444134824463330082835) (lf 117658683621430) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 8265096195010743402526) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 135249057988616) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 1153051257985663012) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 11677384750) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 140746884317196) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 140753998577782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504451858498) (lf 882790748511567884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130307833233580) (lf 1107982275423682582) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750407) (lf 109955995164712) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 91269867700262) (lf 1712209) (lf 1712209)) (node (lf 17248985273) (lf 17181474884) (lf 17248985273) (lf 17248985273))) (node (node (lf 46732801187861) (lf 954873077803057187) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 109955995058216) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 1062946278210371592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 8560181054193896308774) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 6641611572038928285712) (lf 101715094446217) (lf 101715094446217)) (node (lf 499757) (lf 12080037940) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 1153022669206519822) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 936856480538820676) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1153055658313941062) (lf 1335431)) (node (lf 121506572181645) (lf 116557896908816) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 954873077803057206) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 7231862348601457147924) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499207) (lf 878307490654584856) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833158153) (lf 8265105198911463276568) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 96766955577364) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317522337872) (lf 114360215797796) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1187857) (lf 95661135872035) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7822194193255813709854) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 140753058881640) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999085758) (lf 135255500439656) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 7822230220957683957892) (lf 1008922877850550356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 7822203208151649861676) (lf 1515577) (lf 1515577)) (node (lf 794717) (lf 1153049057083326472) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 936856486444400708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 140753863868504) (lf 2483200005)) (node (lf 104464276209814) (lf 6420178589958019465240) (lf 104464276209814) (lf 104464276209814)) (node (lf 9445602264933595545776) (lf 117661166649416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 936830092259754004) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 140747891458070) (lf 128106595147913) (lf 128106595147913)) (node (lf 13724904574675183108148) (lf 17181229094) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 954862087988478004) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 963857187447685150) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 828759099465728036) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 5829873768000938803216) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 109962706092076) (lf 105565532881048) (lf 105565532881048)) (node (lf 1585320401457348688) (lf 135249326424076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 127555160834136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 7895981166252251250712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 882790748243132424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 127553416003606) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 10940039198) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 7379508363183486566428) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415695) (lf 2097307) (lf 14027415695) (lf 14027415695)) (node (lf 2023655) (lf 127555697705016) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 123158389325878) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 954857684640038952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135254360342678) (lf 8707601867903835865096) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162383) (lf 882802295128490022) (lf 3162383) (lf 3162383))) (node (node (lf 31337759301641) (lf 810727101253877776) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 7822284274044454305838) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 82472901722126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 1153030368606601272) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 963849490866397200) (lf 11208417415) (lf 11208417415)) (node (lf 56628003266567) (lf 10200989720) (lf 56628003266567) (lf 56628003266567)) (node (lf 14430052551) (lf 1098963530625744908) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 1153022669743390742) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 116561319460904) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328850567594852390) (lf 8265042150715703230492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223377) (lf 882806692436803640) (lf 6510223377) (lf 6510223377)) (node (lf 1153056760913526968) (lf 129755660517446) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117108257235091) (lf 1008916280780783688) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 12885426216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 882780299661443080) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490077) (lf 1044926379995103270) (lf 3490077) (lf 3490077))) (node (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 7896071253637961613364) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 82473304375316) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 1044942872669519940) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 1153055658179723332) (lf 548871)) (node (lf 253979) (lf 7822230214356251344912) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 101165002326036) (lf 7852630117) (lf 7852630117))) (node (node (lf 22541666230281) (lf 711652308504789016) (lf 22541666230281) (lf 22541666230281)) (node (lf 95668720124038) (lf 7822284261949826400280) (lf 95668720124038) (lf 95668720124038)) (node (lf 8486466154191170060422) (lf 96767426281486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 1153035863883120662) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 783720896249823267) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221931) (lf 8265096193911231774748) (lf 131403519221931) (lf 131403519221931)) (node (lf 123159329702032) (lf 1044942876092203076) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852630109) (lf 129756331606096) (lf 7852630109) (lf 7852630109))) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 1008916274136809512) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 891787498916200456) (lf 778267) (lf 778267)) (node (lf 3473695) (lf 1153051258119880742) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3195235) (lf 140751447720016) (lf 1335443)) (node (lf 8117414155484147122316) (lf 702645107438092312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 1008922871206674486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 9002758786880050085908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187435657) (lf 954870333587488792) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786378440740) (lf 86871887822876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166948361) (lf 1044920335634071572) (lf 48933166948361) (lf 48933166948361)) (node (lf 7718199347) (lf 135250937036836) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 954858784151683107) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 7822203200455068467230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 5534662808028219293704) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105537) (lf 135255903092846) (lf 2105537) (lf 2105537))) (node (node (lf 47830836387863) (lf 684626310882066448) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 7896017206044386557996) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 78074720927756) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 936857585956028486) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3162487) (lf 1153055660595642472) (lf 11074084997)) (node (lf 319523) (lf 7895918115857467949080) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 963856087935901724) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 13154607172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547829) (lf 1441880) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638247921714299016) (lf 1008913530995081268) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089970077883973778) (lf 109961766567966) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 65426781003799) (lf 108860778528776) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 1153029267752779812) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532423) (lf 8264843985735028801552) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 8265096202707324796972) (lf 516123) (lf 516123)) (node (lf 15101296848) (lf 1044931879969292300) (lf 15101296848) (lf 15101296848)) (node (lf 3211577) (lf 1062977067220303976) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 95667712540696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907571875973) (lf 1107970729612066824) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458493610) (lf 6789140491931134230550) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774698310208405636) (lf 963877533244899358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 10469425180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 90170356072484) (lf 13624729743) (lf 13624729743)) (node (lf 17249001717) (lf 108864805060676) (lf 17249001717) (lf 17249001717))) (node (node (lf 29139004465171) (lf 954868679756505152) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 1008901980485435432) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 1153012773199069192) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490065) (lf 1107982276497424422) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846101) (lf 6420241635954756255760) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 1098979471933505592) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1153035867104346182) (lf 1106053)) (node (lf 1269907) (lf 954842291477331984) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8265096207105371308084) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 9932832788) (lf 7852564517) (lf 7852564517))) (node (node (lf 79790579942186610048679940) (lf 774708756306296856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 7822320290746845429784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1044920335231418382) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958063) (lf 1153049058022850582) (lf 1958063) (lf 1958063))) (node (node (lf 10671480971) (lf 11543085091) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155279) (lf 954849988058611742) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309199059) (lf 1071965573368102982) (lf 16309199059) (lf 16309199059)) (node (lf 208914457788476) (lf 15570108504) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1008922871206674472) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 8560226073697495678984) (lf 1810587) (lf 1810587)) (node (lf 3260709) (lf 101166881636408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3211625) (lf 1153055658985029712) (lf 872488965)) (node (lf 10551816850382935736334) (lf 702645108377616408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115691389105) (lf 116561118134336) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274567) (lf 7231952420594004721684) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 107212853018652) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154485291) (lf 774704900767809564) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 738675561106538518) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 1008901984982138926) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 7084360459103108497438) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (node (lf 3187075) (lf 17181884534) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 684626311821590544) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638497305) (lf 954857684640120876) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 90169349013516) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 140750777352262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3309943) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 10200875032) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 91269531746326) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 774708756708950046) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 6641611578635998052380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 1269848) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 65428660084791) (lf 16376004724) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1543675923) (lf 548918) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 117658348077086) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 129751499767816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 140748494929956) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 711647909585862672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548467) (lf 98967723868206) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 891789697939456012) (lf 942181) (lf 942181)) (node (lf 3473723) (lf 140753059053672) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 774698303698001936) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 810731499434704920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 738675560435449868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892973) (lf 747680007421476886) (lf 892973) (lf 892973))) (node (node (lf 1171471) (lf 98966985670696) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855844003982) (lf 828753601303609382) (lf 130855844003982) (lf 130855844003982)) (node (lf 17249001657) (lf 129755526299716) (lf 17249001657) (lf 17249001657))) (node (node (lf 46731190542357) (lf 13422362659) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 954862082686615592) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 936845488643768328) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293461) (lf 1153022670817132582) (lf 3293461) (lf 3293461))) (node (node (lf 84122774184073) (lf 94567664025616) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1153011674090078222) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1153052358839484472) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 140750776631366) (lf 1597573)) (node (lf 10478164998020038606868) (lf 109960827043856) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 963875879145439286) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209030) (lf 83567380447256) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 123155503644696) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 10403086356) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726417) (lf 101166076067876) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745222791) (lf 963864884028997667) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 7084324430306089467934) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 17181139032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936127) (lf 16509747288) (lf 17248936127) (lf 17248936127))) (node (node (lf 7822122132367603810436) (lf 963886874261880899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 7084333445201925619756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120960373571738) (lf 1062924286098604040) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211559) (lf 1107986675215024184) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1099008059235991640) (lf 1409392645)) (node (lf 105014031999119) (lf 7895909108658213191704) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728433) (lf 8265096213702441074752) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798663) (lf 8560117993903508357140) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885787659) (lf 878300893853155356) (lf 2885787659) (lf 2885787659)) (node (lf 11745468587) (lf 10469310492) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1071941933532561430) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679221) (lf 127554489745446) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912544912) (lf 7896017198347805163550) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 6789077433839769534472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 47832446984199) (lf 7822104113566684741648) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953526453) (lf 7822284272944942678060) (lf 12953526453) (lf 12953526453)) (node (lf 12986944728738600517712) (lf 127552744914956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 1098992670099800144) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 6641602569237720039448) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 738675560167014408) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 108861718052886) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 107212987351070) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577771) (lf 7895990175650529263644) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 16509747227) (lf 15772246155) (lf 15772246155)) (node (lf 13798700558169410289718) (lf 108863999754296) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659219) (lf 117653516083254) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 8265105202209998159902) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 17180983304) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 1153052357497307172) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 7822131135164449013776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 963865983540707374) (lf 1564843) (lf 1564843)) (node (lf 876611) (lf 8707908114877520871436) (lf 876611) (lf 876611)) (node (lf 3408193) (lf 882806687940509752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (node (lf 30239321546759) (lf 7822230218754297856024) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027664485213765386246) (lf 85221547114508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906717868) (lf 140749300744214) (lf 15906717868) (lf 15906717868))) (node (node (lf 9961448974183116652550) (lf 1335336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 109961632350236) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223433) (lf 1044926383417786406) (lf 6510223433) (lf 6510223433)) (node (lf 16443580601) (lf 114362497499206) (lf 16443580601) (lf 16443580601))) (node (node (lf 83418980840614172431630340) (lf 954873085252239432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 442408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565912) (lf 8707691939896383438856) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3391773) (lf 1153030367398641702) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 783705503623921680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 1008905279020384308) (lf 499741) (lf 499741)) (node (lf 1990851) (lf 1062927584633487374) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 8560226106682844512324) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1153056757825585222) (lf 1597575)) (node (lf 846763051944411276) (lf 117657408552976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 1008916274136809526) (lf 1564831) (lf 1564831)) (node (lf 15906676901) (lf 738671708655091732) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 10201096216) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 96767426330644) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317388120144) (lf 11006574628) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9346855575561) (lf 95668450803758) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 7895981169550786134046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 1108016360619688046) (lf 64327403610133) (lf 64327403610133)) (node (lf 17181884606) (lf 17181769832) (lf 17181884606) (lf 17181884606))) (node (node (lf 7822230220957885309060) (lf 1008923970718318659) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 7895990184446622285868) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 9003074032256896827400) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 107763951403076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 140753998102616) (lf 4630683653)) (node (lf 104464276209806) (lf 6641539518842936737816) (lf 104464276209806) (lf 104464276209806)) (node (lf 1153027620231151800) (lf 123158724870216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 9002947938064399990804) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 6641602571436743295004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 11007123492) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662549) (lf 12349472824) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844559501) (lf 963869287243235380) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 1008893184392478750) (lf 3691421747) (lf 3691421747)) (node (lf 65427317923927) (lf 91268592222216) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326211) (lf 96768029818916) (lf 3326211) (lf 3326211))) (node (node (lf 87421443301511) (lf 6420169578360718196752) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 17181016076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 129754184122456) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 8264916047727113371672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 129752439291926) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730823) (lf 747687708499165220) (lf 16040730823) (lf 16040730823)) (node (lf 2023639) (lf 129754720993336) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1008900880973791272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360244374) (lf 1153011673687425032) (lf 135254360244374) (lf 135254360244374)) (node (lf 3244303) (lf 936845490657034278) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 864770297587630096) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 7896071250339426730030) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 6789077437138304417806) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 936849883469054008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952419553314) (lf 954846689523843096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512007) (lf 1107970729880502284) (lf 13490512007) (lf 13490512007)) (node (lf 7449927727) (lf 1153029266813255702) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 117660831105064) (lf 9731956875) (lf 9731956875)) (node (lf 11142328842320922066958) (lf 116558702215196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101206729) (lf 101165472350264) (lf 15101206729) (lf 15101206729)) (node (lf 140753999134904) (lf 135253218738246) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99516339626131) (lf 14227767331) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 954868679756480552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 1062940778773020710) (lf 3522845) (lf 3522845))) (node (node (lf 101165338640520) (lf 8264925050528321617936) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 1153003977911222292) (lf 7315726437) (lf 7315726437)) (node (lf 3424597) (lf 1062957271447437380) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548875) (lf 3277145) (lf 1153056757691367492) (lf 548875)) (node (lf 221203) (lf 8264952072126085890064) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 117659824472116) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 107762072190996) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 126455515504802) (lf 7896071238244798824472) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646665) (lf 828747553117241358) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 1071939182068957206) (lf 1958119) (lf 1958119))) (node (node (lf 10671497359) (lf 810742494416699427) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155303) (lf 8265105201110486532124) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1098986071620747332) (lf 1728595) (lf 1728595)) (node (lf 7852630077) (lf 134154378182736) (lf 7852630077) (lf 7852630077))) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 14227767336) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765570287955020955674) (lf 8560181037701221892104) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522847) (lf 1153055656166457382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3309923) (lf 8707908152260916215888) (lf 1597587)) (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 1008923970718318646) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 936845489449074708) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 963853888912908312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 7822131141761518780444) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 1098963531162615828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 17181212708) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023080250851340) (lf 963865988708352046) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751783085) (lf 7895990176750040891422) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 792711608869699592) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 17181818990) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447000599) (lf 6346364587667236257808) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 8264952087519248678956) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 792711609138135052) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 108863463030854) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3211639) (lf 1153056760107286632) (lf 13221568645)) (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 565315) (lf 123159664394326) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1153049057888632852) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 963877533110681628) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068316684945203691532) (lf 7822194192156302082076) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 13288824902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443416757) (lf 15570698344) (lf 16443416757) (lf 16443416757))) (node (node (lf 936845489248256140) (lf 105564055535670) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 114358336749576) (lf 65427317907479) (lf 65427317907479)) (node (lf 3514795) (lf 1153030367264423972) (lf 3514795) (lf 3514795))) (node (node (lf 711652314142883974) (lf 711647908646338576) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417835) (lf 8265105209906579554348) (lf 417835) (lf 417835)) (node (lf 17181712604) (lf 1062946278478807052) (lf 17181712604) (lf 17181712604)) (node (lf 3277113) (lf 1071984266475061352) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049378) (lf 7822203197156533583896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276696404162) (lf 140747891343368) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 1153011674626949142) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523466) (lf 1008895937332641822) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 954848888547098652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 1044925283906158628) (lf 16040648847) (lf 16040648847)) (node (lf 16577896681) (lf 114362363281476) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190509587) (lf 963875884313002048) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 864790088797028392) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 828759097586679816) (lf 53332287348809) (lf 53332287348809)) (node (lf 3358995) (lf 140749300875302) (lf 3358995) (lf 3358995))) (node (node (lf 48932092846089) (lf 6641602564839673528336) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 117659421818926) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 9530179598) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 140749837107256) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1044943972181147718) (lf 1138821)) (node (lf 1269899) (lf 1008885487811084304) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 127553281785876) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760533807327459983364) (lf 774702703288090648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 8265042148516679974936) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1071941932995690510) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976937) (lf 1153051257046138902) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 963857187447570462) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 127553751547992) (lf 14295916691) (lf 14295916691)) (node (lf 1711431637323710524) (lf 15838576728) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 1008923970718318632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1044936280431722552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1062977062656868440) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 7084252369413516525592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 117660629778496) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274535) (lf 7305739396888977145876) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609030) (lf 774708756574732316) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154468875) (lf 810733698323644444) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 882790749182656534) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108019665060905138) (lf 108862791794726) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 97316511015053) (lf 1008913530592428078) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912544912) (lf 7379508364282998194206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 8707529810309797806088) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 792724804888477732) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327047) (lf 7084234350616960499728) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953443865) (lf 1008900880973873196) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338079) (lf 11812306956) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 114361021169744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3342711) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 963853888912687128) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 11812388886) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887580933094851559428) (lf 783715955963707422) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532865973856010252) (lf 783712100693688348) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1486246156182241290) (lf 15570526312) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 65427854778423) (lf 16510222454) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 3422740499) (lf 1597494) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 123155906297886) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 130851011411976) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260681) (lf 8707908128071660404772) (lf 3260681) (lf 3260681))) (node (node (lf 963857191877664902) (lf 7084261372214724771856) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 936825694213242892) (lf 827459) (lf 827459)) (node (lf 3506491) (lf 140753327489132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 107212047826960) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 96767426265100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906717924) (lf 1153012774138593302) (lf 15906717924) (lf 15906717924))) (node (node (lf 25840603766799) (lf 10939187240) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 7822284264148849655836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130855843971214) (lf 882796796832153638) (lf 130855843971214) (lf 130855843971214)) (node (lf 16577798329) (lf 134153572876356) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 1008905279020367912) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 96766150770696) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 1153029267886997542) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462613) (lf 7822194185559232315408) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 864790088797044788) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 936845489046421518) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 1153055657374416952) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1153049061244076102) (lf 1138823)) (node (lf 10478164998020038606860) (lf 7822320286348798918672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581247) (lf 1008911876090232886) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 135249863294996) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209028) (lf 107212584697880) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 7896161310237346398232) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 738675560972320788) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317522370664) (lf 107763145932836) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11745353871) (lf 963864884029186092) (lf 11745353871) (lf 11745353871)) (node (lf 131404458746023) (lf 7379472335485979164702) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1071984265065775208) (lf 1744981) (lf 1744981)) (node (lf 16577847487) (lf 2097240) (lf 16577847487) (lf 16577847487))) (node (node (lf 7822230220957885309074) (lf 963886881576763476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 7379481350381815316524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 140746615881736) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 140749837828152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 140753326932056) (lf 2483134469)) (node (lf 855771350710796430) (lf 8264843990133075312664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197695665) (lf 8265105220901695832128) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033517067) (lf 89620667088924) (lf 5033517067) (lf 5033517067)) (node (lf 11611234443) (lf 954848888546983964) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1098963531296833558) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564533) (lf 130853024677926) (lf 7852564533) (lf 7852564533))) (node (node (lf 114910844559503) (lf 12080144436) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995960976) (lf 8264952079822667284510) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002017000365523092) (lf 8707538817509052563464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546404981246148614) (lf 7895891089861657165840) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 7896071249239915102252) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738600517712) (lf 129751768203276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 1107999869354557520) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 7084324427007554584600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910847266882) (lf 747682759421771784) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 128108541542600) (lf 114359276273686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 864780749256523806) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511141) (lf 8264925057125391384604) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415751) (lf 16510050422) (lf 14027415751) (lf 14027415751)) (node (lf 2023667) (lf 114361557975096) (lf 2023667) (lf 2023667))) (node (node (lf 12013707411) (lf 117660831105078) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 864785690750451752) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254360342726) (lf 792723703497785352) (lf 135254360342726) (lf 135254360342726)) (node (lf 3195149) (lf 1153055656032239652) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301653) (lf 8264852992934283558928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 1008901980485500974) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 1153049057351761932) (lf 942147) (lf 942147)) (node (lf 3440961) (lf 1153029269094957112) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 30239724199943) (lf 7896017195049270280216) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736542807803314182) (lf 1044920335097200652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307833233580) (lf 7305739397988488773654) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9961448981879698046982) (lf 1597480) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7822320292945868685340) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 108863463579718) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248886969) (lf 13288276038) (lf 17248886969) (lf 17248886969))) (node (node (lf 86321931657363) (lf 963880284506996808) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 117653515976744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 1153022668803866632) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3440925) (lf 936839987864404006) (lf 3440925) (lf 3440925))) (node (node (lf 84122707067016) (lf 7084333429808762830864) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 140747018534926) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 8707800059272789360708) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1044949469739286608) (lf 1204363)) (node (lf 990878240020267148) (lf 123154966773776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 14227767350) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 828747553519894548) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 107214061092910) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 76974940848136) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181819070) (lf 135255768875116) (lf 17181819070) (lf 17181819070))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 8264925065921484406828) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 1153051256106614792) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 1044942877501489220) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3228021) (lf 8781713156148537688168) (lf 4630814725)) (node (lf 855771350710796430) (lf 7084261376612771282968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151792) (lf 7896161336625625464904) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 1062930883168370708) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 774704901438930972) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 11141341222) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662517) (lf 13154779204) (lf 16443662517) (lf 16443662517))) (node (node (lf 114910844559497) (lf 963869282075697204) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 11812274184) (lf 65426915254343) (lf 65426915254343)) (node (lf 3350935) (lf 1044931881579905060) (lf 3350935) (lf 3350935))) (node (node (lf 118208171548823) (lf 6641530507245635469328) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 1585320401323098192) (lf 1153011673955860492) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424567) (lf 130853695766616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 6641611576436974796824) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 85221278679048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 130851950936086) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 13087522846) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812916909) (lf 7822230220953321111580) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027382927) (lf 828752501791981604) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 130854232637496) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 12886237248) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025196665124454420) (lf 864786790262095912) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 792724803009429512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 96768164036646) (lf 3293455) (lf 3293455))) (node (node (lf 48932092846103) (lf 900799095143464976) (lf 48932092846103) (lf 48932092846103)) (node (lf 855787295240175770) (lf 8265006131814288850990) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925349) (lf 675618015336906766) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8560226100085774745656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 963853888912801816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 698139315632504846) (lf 118210990497927) (lf 118210990497927)) (node (lf 1648378493627318318) (lf 891795195497594902) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 87420906365063) (lf 123151745089571) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399313) (lf 1044936279022436408) (lf 14027399313) (lf 14027399313)) (node (lf 135256306679992) (lf 17181491270) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 1008911876090232872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 8707745983091911983112) (lf 761939) (lf 761939)) (node (lf 3359007) (lf 140748629147686) (lf 3359007) (lf 3359007))) (node (node (lf 101165338624136) (lf 810727101388193808) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058205) (lf 109963242962996) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 90169885884436) (lf 7852597349) (lf 7852597349)) (node (lf 3539285) (lf 140750642413636) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p27930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x604a8001012d438e0f790e2a3531dd43c05131a2621f8a8d3c033231146961228637071a0a028d1c2450c720a028d0c6410515467e3f9919104fd46763a9919b8fa21fd489c5199889218d429f8478a32f0c2c8755195883a08ea16ec82f0ca10b4e16e82d307bd464e85487eca323204c3cd518f85c203928c6c5fd0ca1462e328911910554626223860b0a321172893c451096a449a8c3c50b0ab5461628d845ca0d7113c83551838c6a152423c5181a2be017c8bfc82f22fb024c3a8c8130ea145ee03780aca2f3191c0398484a2ef0104096914aa21b090c886475d90921d728bac011001a071a8b9c5010b890dfe36e81ca86f70dfc1e6837aa2e311ec2ab50a780fe429a8b7c1bf0ab5211e0c285a90a6520962ed86d1104a215442350b1883642c28b6c041014e005c07241cf839e38140f18ed8839f07840f38e0c8397073c00c81caa2d745ac8b68e9f05363b6a8b6c29f05423a528b5cd4b1a820a7469d51699e563a9c1ab8e189aa334b46a883571a75459e125804b04c9459620585af21f919e62d285c48ceb19e42ef8674a2c7217c3d6c83b0f59458627784e9017e04628afc62d0ca1457615682fea2b7188c13651598a4e16528abc4fb106f166c41b5155821a00a241bc66d106d454e0aa81c8a2a31ca42e548318fa220c284bc61b212d1cb6396882a84b3090c01b82c504b1453e0aa8198a29b02e408c514b81720392891c3c92246215a842c20b210a1652146c24d0c920a328a4c5c5228f162c274446f889e169423751458b4e17123dfc8510f7d450e17382ef056e038a11ec4190479088e1048222a28302e4071513f8a1a1aba89ec24f056e00a2896c05f225944ee1c282808fd71d2c396c72d0fd611da89cc63908ef112423b5137889201ac23c51358f1a210641a8840851319140388288a26702443c5c78b226321543a6512fa0ce20aa896c44908ee0244895c7eb10a61d2a3fec8510ff944a6346811909d5449e023846ca24b0f243e9912390ca1f22890c243213e097242cc40908451d0642c8741102e16e288fc3e7084944761f4870888b7111c22d511b889211ca88cc8530fd5445e7498ec705263aa288ac24304b1444e03780a8a2230fbc384510f888e180424f845a8d4f1a9c2ca510d86a2180c01d825a8f87180425186508f270ec43c988530f85442e15a80bd023144260aa8194847f06fc11f40eb883a1c7a073c0e7001e03aa87ed0fd0b71441e102840f034608c2882c4170dae440e392871ca1cb1024872510187d2166c2d690ff8b7643f621390fb903a207c3ed423b841608ea87cc72721ef105c38f44438a961d0c3c1419d840616e428e8214832f065c008819c8883092c022862106de09aa058c44307961102057c0b1001a02ba87ac06f015d1cc602884688e5f002c398872ea1230c9c848477190a21dc2865c0050002432a879c41b0e4143c630a8466a1df185c32b50ed90061d3a3b6c60304b10a2e126828a8e771cec3b645298a4a14a42ca50eb849a190414450e98d8e1bfa873c451096e18fc24250e587d2109a403d0d10f891cde39b88070aed438e0aa81cc8f8f20d43e34285849a0a12870c44f08dd437e30d8466a1b3436432850dd8e76210a86dc4d70aa21652647cc8f0b294366868882ca1af188c029846aa1ab204c3f350d3900a434642a878aa19f14ec2bb50cd8a362a323c8c15707bd1cfe39f87908183083c0604303860e0c0c1ef50cb8aee426c22e4803906a201a3bfc8030efd1d263c385bb0e922082864c01f03a142ee85d877ea18f0a3432286490e414316324828aa187093414650c182b6071a85fc155038d414e2d39052a17b100411050bb90ca205285cc18f02fe00a20c4c17b031200a2110c5a9044142de27084e71de942d685185baa1673b0c6f184df1d8108f61058117047942c6346871ea15f0934325828ca15b0fec21f475990921d62850c209214142ae3f2876b906a1daa3dcc7490f7142a642a87e2a14f192c145480190ca2002852c775102d1eae42d87aaa147417c40b480390ca215a3a1c743100542861fd8222a13f1f9c409878ea13b15dc84dc7e310aa201284cc7e310aa20b284bc65f0ce142563da885110b9424e3b08860a11b030c333908c9073021469f4699a0fa19b442f86990e8b1d1441c507d87e241f2848c3f9087141561d99054a11f093c12883dea11b0ad4175508b8f26214c3f0436583ee0d940fe5071880e41c2844c7d50eeb216c3ba4765a0ea108a3a3c7470ec91e8639687a10565421e088823ca10b057411d508388a611542ca508182c61ac4299507f8cda0b3283ec5a320f719b43865079856a0ff41ef50778406168c10a5075a0be1f52839c3ff030610a2838c33d072541be2d1870aa0db062c0ff506b8c3e11b2834c78920cf214c3c947dd8e921f72411c72d1046176a3d8c83b0f611ebe43287aea0cb05540145063841608f2830c50b0a6520de34c870d106e417e42d8858a0bb081420584270466416e3e9905990ca1dfa82bc0c305d541561fb8438a0a71004111505188121dee1f38203084e032c3ed82170ec31d1c3bd41278406032c10b812708571dd442d8760844308240c282208853082411043bd88560ef4214504f840616741f382148b7f08142d7840b046116f62df857d0b7941361d284070851412e33283dd0b29) (ReplayFast.packedGroup 6 0x456292dc04504c94966886860321b1495e01e8447029a214c8e3525580e2029a929d0d104b5494603984bb0155493e3b5878ca49b011c26080aaa49718bc91351f7807e117412d851723ed480e317829904fd472e02e829923b9454e01e91ca90b70554901915286330c6442d515980d2456236ac69f23121b543fc87e4a49316e4923c7b3102d0c4e18983dea48b163c27652438b2613aa920d193235941c603890708a5b14b4870523f8bce19ba91ec415087d48ee20a9062a4730bc419951fd80de47f291bc347077548d621b8336a4671e6c14152318eea413a1b8c3710a5d48be3e68772a45b0b8433a51b7a36e1f7a8fed1fd014d48ae2d28530a453077c1c3854314fd462e88c913888ef18b423b86012315489e3008650a44b17fc328510f8072443a911c60b08b9488601c845a8ebb1d7407a521f808e421a90ec3fb0851486e05d80e2a4330104055521780e202aa843c61508d53cee8438f3a8ebb1d74399428986160a2290ac52d20d5484e0398850a4231ce43cd520f8c22195a8fec0110399475682c82308c87190c24251cb8a3611628dec61b08d5467e2c784eaa337034c01451858e5202c28c1c5a707fe088a8c0c7230b95431e2d3821ea10f3cfc14b8f2ea0ff47fc2e2507189de2196185885b8c8a430a42ac41d20c5214e3b5800a8c97192c24248518c7e1212426d1fb0b8906762ce819c9097113c8e5484980f60a1241dc49b2301049e1f88126812b18bc04a48358c62467a3c9c05d0f2520a6035919a904f0934863481f87e641fa40ec06d23f9204e24b91d4902318ec32b480f870a2132406c44923051db6121876c842b080c10a422d840a08b2119c2050465095e121825684bb090c12e425b8486096a10bc203042d086610182188427080c1094457888e115a22cc44708b1117e223845e90170e748384231840a08c2117c205045d0a0e122828288f3112423c427f848a09fa13ec24504f9202620c90868fbf128c8c247878fbe1e1a3bec7df0ef91f2e40f87ca8fa3207c40e47358fa21cd239ec7d10e791d4e3e887528f4b204c3d2473990261ce23fdc81310111fce40987f28ebf204c3af479f90761e7a3b1c83b0ec51ed642887b48f67216c3d947a390b61e8a3e6c8650f99054e43281528f7721943dd433f906a0cfa3fcc8351095133e42484ce8ecf21243b3475790aa1d5a3d3c8530f4d1cae429872a8bb720a42ed47f7904e176a2c3c8110b0d1f3640585868f97203c2c347b3901a161a267c7f9099d1e9e3fb84ce8f4b1fec26743c98f9a0f223d1c7cb07910cfe3d9833e85671e9415947678f460aca39ac7a70565054e3b3815280171cd400547338e66002a395c72b00151ce639c800a8e7b1cf400551b1841246f28d6c065236145e62289178a2b712648d646098496456a144c24d051109663048258a27301ac89c423f841608fa886c29d22191cc62278730a123104c84850df889e437a878c44f21e1483603d828aa0a708248294161841a058215ec24f05790a1e1268286843b082410e421f8412087a112c209044909b6125826c84d7092c13542678496099a134c24b04d111a62278468890b1144242434584a20d1228ac4550a29099612582648473082c11c4237841608da837c3f520dd11ae227846a88cf113c233520b80f643128e6c6472399482603d91a0a36b01dc8da50af80fe42ba86bc44f21ad11ce3168449231611ca903c50b0aad48160dc8028a40703e401451f3894647ca900c06f03e202b287ac1f121e90a063178245225e0a02177c4d30b290ba617483cf05dd47fe2c584eca3fb04cc05347cf8b0e0f243e7880ea30b00f48c251fb8b1613aa8fcc61b23711f3e40f87cea3ef0d1c0cc51f580e243123cec7d10f391cb6316872ca3e700f43e19099230947c603880ac812b0a5c04a912fa25e19428f7c72f0fd947b62c7855ea3d70bc407a51e9849a192414350c5849a43128c2c4470c0246128f3c05d0ca220c48ee51d9a11210828acc44923b114ae2959158a3cb091417b827e88bb111c22e51e3848a0a028cfc24523620bdc8cf47eb8c5a1faa8f0c11d0121477e3168476a3bb00bc0f18092a3b7043c01451d98a8211e28ebc0bb0b2947562ff915ea3a718648e8c65f0cdd20c64188752a39f1a3487951c383e6470a8e6c45100fa155424251cb80a211aa426c29500ba21328e4c60b0a3e1aea3c9c295070a1e4c04a475b90a61d6a419c84910651f2643287c90791471e0a681d90a3600f40ba51c183c614742bb47ef8fde46c28d1d1a3011d466e2a0919a8edf1f443b751a38ea61f443fa8475889211d28cdc449052a18e48e0838323451f8e22381e50fc54376035919b2345429e12690a6909b18dc04a869f100b1b5486e879c8a7307b405645358a6a162429c47e38a3600f42bb88051012215440987e3109a11742e686d4a337466c3ce51c58fce1aea8e1c043015911b6227846ca383464423c51bf85ee11dc3f7c0f50eba1fba8dec5a9043d44ee3f1885500d644ea8ddc58f0aad46e6227804d08d5467602f919d012502561228094a36f1f8c28d8855100a15ea8dac30921d546ce2f585ed005146468c887f2a36318c423b51af8dae17e28d6c05f233146ae2598656a1bb1f4442747e7a1ba1f9a422c853108944c6898808ea2771fb489c4097a33a023a04ac6372275)) (q (ReplayFast.packedGroup 6 0xb6c9a24a978b221634298819f0ab233cc6788cef19321f3e2a0851b03b22a5a115c22904561f3a956c6212559493e3068357249d4f2e1c192c4a43304ec90c5133a26644529e3c30900ee21949e353c9852202429e3c593215e13a29e2c3e70b3a45929e1c5a307ea1c329e0d05b084946fe25384af1a0518c6059863100ca46fa9dfc7ad0fb14ebe00d801d0c764eba429c85302e94ef640a85b6a7771b742ab4829893220a2965c1dd0a824b2a9dcc5e30bca00a29dbc61b008e12fc2355399a73233129dac04303f14ece25d8656996b0834107844f008e00a222cd2091969059e854872f02ce11629d8c6ef0ab54ebe30883db0b22197c2fc86f50dde1aba8d5c63f23554eb6308923f0cad4eae28d8736a753488c8d38ca2a7270f441ed92cd2726013c1bc4c6d806200b4636426d809e09b223cc53b08f121e643e856110f14e9e172861d0cdd11e602f8478a74b13fc0a553a383a2429c2ab4371841a08242c68591032a0dc40c953a18c5619429cec05f05364e729cfc295273b079c04951b3841a083c8d946778bce19da9cdd12108b54e66663848d199d4e5e9cb8053008e31529cbcc5b008a33829cac5af077d4e4e106820f04d2092c2f18028a723102c21247378a7e1cdc8cc538f80fe0a2a9c6c36f04cd4e2e203838f271310949c3c7bf0fad4e162d480bf0b290dce2ce9094838b070c0e2802884db0dcc1365383837e08e29c0c1bf04754dfe2ce9376a6fb16749bb90a50b714dee2ce9377214a16ea9bcc58f0ab50efe11982cfa17616e2165c2cf077e0b2a8f6d1ed09e14dde1f880cb042d4dd6081848309dd4dce28485650a454dc60c1837a9e6f356c7a782991e6d4dbe30c867126db17bc364426d8c4209b29b5c48309e14da620d83238dba1c7218fc32307aa0c7a9b3c1bb0ab54d960c291b0a68f0ffc9a353638dba473a98ed31d0e194d860c28530a6bf07040fe535d8e46106c38f535b8b4e41ca9acc4170e4e4d329abc51302c14d562098332a6a7010c055535187724d4299bc3b9266d4d46394843ca69f16242ad534d87ee0ecc21e534b80ee0a12996d32d10b94d2626980c0a68f060c10e53458c3a09a297cc16325f14cce2099332a687169c8b952b9855a4ae29a0c07b217d4cfe1fb843c8f531f243d482c8a67b0ed421e533b8c3a099a99cc72521614cde1fd843ca66b0ab442b885f0f5e1eb43a282fb05920a4c34b533386564152998c2ad05994cbe39185c686bb0cf435c835ca65b1ff4291531f89a64c7a995c7390fed46161dc9184a6530fbc35c870aa64f100406e821d02ee0604969858b013200a489e930702660302991c0db26454c9615a832902121a3420d8320a647035401453218e464bc298fc0fd01814c763e58860a6371d94385531988464c5e83a870c86bb0fbc1ae870aa62b1efc3c153138c3e11aa988c287215e1a1c277530f8c8a0a1a3ffc401261d1ee61488f6086c31ffc3dc8360a61f169c969530781ba087498382eaa61b4c14172530b8b4e171a984c4170e4a0fe41dc843ca60f0b940c093058c3a09aa981c3f50b46199c386530183060de297fc7450d354b761fc832725b94bf62858558a5f712042fc52f98d620de297bc27107214bd606e821ca5e70ee405852f18a02172a977c5a522e54bb603b8028a5d7169c39485c68b6b21843e885b4a5d301f485f52e78cda41f48b182c887930cf413883c90f620bea84ac16b04290d7684a835ca5cb0f6417352e387aa0b9a970c4170e4e10fa96fc19108514b76209843ea43b169c90e52db8e524b5a96cc33d0f9108660b98218a5af16942e352d58c820a1a969c0dd04454b4602891bca59f013c13252cd8c2e099a965c05d093218e4049912b08f14b260f2851b007a427422e52c78c2e011413452138976484a962d2a106a6201a961c1e125061e2c000484b8c2a212a832c07520c909fe31c827e82af055c1a252c18c0600c43a6874b21a2419c3b6825b24060fac156862f00ba480c8f1833d257f103417f87b10791488e28f9222a57b046c896431980ee0c6295dc62f0ca14ae63e487a905994ade01784a524e94ad60258268a5671f2442b8708a563188413351ab8c2a46aa955c62325554a9602792a4a3ef183c8fb46a98d520d12957c04f0c420dcc1354317809a11a2189c3170625198e311805321c10af633182bca5330c2494c51e1805a01648f052ad86de09aa955c05308d9493e927825a85bb1d4416e52a985ee480a953c615097a46e290ac05124294a3630a928c89cb13942ca52a58c2e4a8e1b6826aa5430d4c306825aa53f183c22d529d897a195a94dc63f0cad4a6609b8332900f201c1d8524fa49e05d294bd18b0e954a561c18b72a5274a3c14585dd04d64a461b1830305094a3e16b836b04c94a36259846a885b0b441ef430d861a10b419b528b805a0474944c059235a4a1e895808ea50b1cac3aa80d0a50700f41a8825aa503019c1c191e2a4ff18841355253a4a620b293ec1bb02c149ee03891a0a4f3185c13452778a16165239fc03f0c1e49d41a887e90e7e096a93ac51b08b949ce0f680a6a4e301bc055526f8c4609aa936c3f9087249ae1ea82eaa4d3130c32b5267808e12fc05552658c4609a2931c2d904d149860ec925fa2b2150439bc7370fe147be0a680b3006a47ba92ec06f03e2029a8f7c44923de) (ReplayFast.packedGroup 6 0x32fa09bc593026e32544c985e7108211622f3c9930fc608a436586ef0dce179c64c82db001a4e4a22cc7e3132634341b88c950daa34442c981370b1a1644647848704522384636891503ba11624c9c64112a70c2c143491580b231e468e811d250e4662470c6411932003414547e38cf6325409b85930fc6210625b84ec8fc704dc3f146d58412083c17086d5027a131c02680e88fc7164c33d84f08dab082464b45e799d2347414d86ef1a0108a61148641026e164c8538287061613c2114c37118be16342c88c570bce31441148c4f03b21b5462c8cdd03f60a3c1c18c990cb24e5c298851b14f91b566288c4f18be076462b85910dde156c632838d0a8607dc53f422986e2179c6288c5718be0f5c2c887e719ba1bbc2ad8c650c6e0e342a1822912a64ebc390422986e21bbc6328c5f0056014462d82290da9179e1b885e70fc633743f3c04f19311f8e37781ef0fc51b5637a86d518c51f8e2c8820b217e072c03e85568bcf0dc42f3865919ba1bdc633465980a632622f3c371189e317c62d82290bce1bd466e8c99001a1b9c62c8c57041a082c63281d1070a18dc29d87e28bcf08a41b88c5f189e00f42238c57048a1844631860b23121f843f288410bce1bbc63286370d3e472441183570cb2332462a45e786e20f441ed8cdd06f20b6c966422986e2317c243848b14ea3172100ccd106e2083410585e704a6187464c82db009e00340158267068e0804114939718c2317c6278601094649d428d87e50ed6200c8e38c51038e07440e990ce8453333c14c8cbe840333442f3861d05b6099c1a38c53271a3264029804f0a6a00ac006804b04a60dc42c88c87026e43142ad89930fce08046468c8b18fe324464491bf0452469a3f3ccb3195e324c6588cb9196e180495b851b0d3e4712100c0590402343c6818c751946344c8df811d03aa44c49d442018402150c68c8d091952180495b8229a156471a100c2010412082c3f382470492245446288e107e208a43d447e78fce32a454b8c7c8fcf016429a820b0fce32946538ca118d246fc31591a70a321b5422380b30fd22d440d4873c8fcf2a5c63b8c7b18e646fc8d3869f0fcd2a5e0ee8059023a02cc92b8d051a0e46fc8e090ed011d264e2c8855b00564e5c62f8c4f189631446268c65088e471c28d814d016601842a1876913261caa2f3c5e719bd04de9e38077026d179e1b88cc318e22a5c00680771906327408d811d0bce31da64ec3711986321c6568c711a1e2a5c03f8d0b0a821264673803103ba016c8d14a9786e2330c6438cad18e2339c0188d0f03ba016c2c890c51a32156c54b8c9d0e96023c24384990c96342a64ed11922b6429c6854a9786e2330c638820902362a5c641811d18ee325e17080e6990f08342c8820b00f6482c9d14137826e2a5a638c29f1979314e1b88c5318e2325c6704c7198b232746304c5386e232d464c82db009e012c006802b00a62194669929918a60dc465a8c8719da01646388d0f19fe31dc68284a503ce02cc08e808f25121d2c685875b23d642ba638c059237e0a8464f8c7119f633f40f187df023a44c2669ccb5001a21946694cb5996a318462b829718b133b668082a11a2d321e64682a1190d337666e8c5518ae0a3c62c4ce585b619d22f3c209041e179a671c1090285334e2c993c709d9330e6698cc318c11f9e3f391c89907323414f8c82995b32cc14f8cac99bf0dc46294cc985b619c265accb51991337666f829b052a337266fcced0522337a670ccff053e337a64bc2a1192d334e6698cf50522339a669c299053e3372664ccff053233b2661cc570526315265ac2a1052a33d264ec29d0542315264bcc610536339a64ac641241d2a5e107820b061204622f3c2e101c10dc654b927b197e0dc4661828f0bcd254e106820f12a6255c0144c6b898a02aa54bc3711986333c14e85e7997a14dc66043718b220dc40e981f303e2179c54b824d218a32d42ad91a118d6192c9cc8cab198e333464a8cc519ae01a49d54c6b814646cc1454a9786e207c42c88c6b152e4ec49094c6f8dd2156a635ca970bce31ac6428c6f06e132160998cc098df1bbc0f881f303a649346558cbf198e333464a8cc519ae019c24593aa98d70dc42c98a9709d618441ee83d70986195c660863b077204fc19283368bcf01b403880730bce2a5e6608a970a6e32f22f3c593275e13c21b8c371041a082c65585df80de071a29bc04519310dc61b8802b008e01140208043198214dc2f785df0bce19d415f8c6b197a33143078c6f1992321412e878f21aa4a7c88784870cae333a642cc950b1a16441a3835719a614c43644c6f827e31bc0574a758c224a6a29bc371008601140238c95198a32f41e8858d07b61644337861906fa14dc66983570a3e29d40ec8ccc98df12e43e7c591033e15642c68531198e1f3c666437186e231bc337820d041e4ee2637c20d041e17c42f9802886e301cc660881d06e2490a54bccbf0526333a1b8c371027e33023e7cc950f9e33121b8d3b7033e16342c880af014e121c26184b900ae01b4038855906e214c454b8c970c3a326413482e318de34146528d0b0f9e343a637c2450c5e32146378cf919ee47bc64e4c978b221634298819f0ab2325c6708ce30f9e33941498d0e99c7342c1498ce299c333841498d04992f32941498c969933))) (q (q (ReplayFast.packedGroup 6 0x109c3ea905f0e420f4c2f783cb18f20ddc1bc804f24f21bfa2f7c3e92322109c3ea905f07fa3274921833707d2470466f8aeb0bde2ae2921c33721563af290fd1cb0322487a911c3e920f6218c3ee90e517d141ee5e1907b1889487e19b930f23ef308c5f48c931715470635886c723ee1c2a879c07b218542ae54a83a51845324e13883a31eb10c767938f1d0d1e3c820c8c68d1812472c0c890b1239e1b94375823d19260ce436d85930836487c18e90ab21e6027423e91c09927064485886e506721b6c20d8c92a43f0dfc75e8ec51c9e077c5408a9b953606cc52350f387b20f3c1bb410b821600a2855c5e50bc60f641e782bb06f20ddc027908582f200a2825c23b210a0732649c31d07b20f3c4044c279502309c0d28b3c98f31ac43638c788d5f0d0c3574c798e121c2c336859f178920261bb83790cc3013c13445ef87463af2170cbaf074a2972109c66d17850646346841b07d2084c33385930bde17842f185e50c32098408b91c710120ff41bb91c706820dec0c8858b056a0ff40c6822305c231e22f7c68d042642c42c9866708360fa433785ef0cc2045c8e786e5238e0644404c58d0a2b168c58041918cce0fa4104819120f20d0428a85950b2e163638682e390c61f742134117883643b415a81171926482c192419187fa06442d4822505c60dea109c68d056a0ff41f4858d0bc6179413082ed01861b141bb837b0682058c40491c7084e1f4c3ea90590eea084c5a78593188e16c46418231152a06cc0c18aea8b271b74879458d8d1a0ff485890ab0b220f6c2c68593209643cc372899106ee092c1cb50ab88360ff4847899121560ad4901c4d10cc947e61a080288df71b1437d51f78b3e3112404c049083620248a090629013012406b8808a3d70be41c4822c98e30fcc2d18c711a111d1e3a387daa39704ac604431d863a46fc19051c9809a13328e3c40b080e2cf28e2c04b24f146462049190a38332a426451bf80ee0a2a8dbd089077946ce6f18b7f17be305c9a591af84e23aa28d3cdaf1d86047c6f15191880e2f5a8c7c1231b5d45f616c837c99ff33fc1be516d87be423c15c85f8a2b74f04883442d87fa0d8c2165115803e0732095c12b222944c61388f66a22b0edc5bf8a89182e021468b833717be09c4888cd3f1d52344e0388284825704ac33383e907360ef43ea905f0e1a168c58083e9076e0e6c1de87d520be344c37687d320b2199c386859f0afa1c243588a951846311488381910a6a2d3c30d841d23a21c82866c3351da135ce19c8ed082570e6c1db812b067243341f483bd0faa417c6b950ed883a1c82867c66d1d9141ee2cf907a9ae72f0c5c5866d1a0e02143868d731602165c2cf916d07fe31140c88224a19b0edc54a412b876e0e6c68b8337077a1f643cf87630fa61ebc1fe8a951716308c5f48085080e09c415382a304a60ba417380c3055604ac34982faa18b1a242fc50b586c60bb2651c5a9194542ae1cb91cea12b101c3b24d1da0de058c35885349a3316c41194d17a39e1bb48584d13a162344619b8ed09a1f012c9314cb187fe32c2686c1b30b6208c2685c18b0a69202640480289a13168c9bb4d07a0fa168c84993769a0b0ebc1de4d018cda3c8267fc3d905d933f61b382ec99f70ba417682b5066d33e623d855c99ef0fd49734cf5991e4c9a631c03b18c5315631c8c54932712944c94cf384124e12678c05d273d33be24c939c8fdf01943f74ced894646da23bc48d08ed33a630f8466992316a46484ce78bfe4e82629c60d18a53396289936699c3142c9b04cdf87fe4c0266ec3ed2129334e25791ca999f185494e4cc980ba4aa2663c037253d330e0ad81cc840f01348c74153840e054a19fc249067d0ace12382b28e6b091c39a47a1848e1e823b3c2470ecd133e22584ce8f4b112c3d247a788961e9a63ac3f518e9317e0398c5e997f00fc94f427f80d609fa65ec59f265132e625291a6996f00f49114cb583de4d02659c40125a532c62d492de901b01a44064caf8eca4442404c20b101132b61fd82208a5b187c2964ca980a64992653c4c1243d192e03f864a8c13014c3044ca5a1ae47e41724ca38852088c05c90b89943063c1124c9f8fba439264ec3f50b461dd482f821525f241ba64bc59f02da0fd410a4c9587ca1082649c419022e08da648c1910d8e14ca647c0dd268d32360d185be991716b42ce85b88887110c1184c8987460ef2643c3ff0441214e059803510a5320e2d881a5046131fe196843e98fb041c8314c7b883a1c7263cc31d064202e49764c7787fa4b941bb4c758b46085a639c6870db61c62638c77d10c61c32636c72318d31b7438c43c18d0217e21cbc6db235d0e561cb83c10729319601886031075318e28e835702e9318602e920298bf12e490c4c5da15243448fb452d80a214b262dc4bb243d316601f860f08b9315e037815503da073262ad15923224a02629c35704b531461c18280989f3314666848b198d2a5e3078a96989b068c6554a97807e2a5a41ac06b1069312e01f860f22292a5e22d909f222929f647081e122fa1e3a4c9c1e32199245630792c291c3183c9414841908226ac0b689be908305cc0b789a08fc7180422d46d5896246f22f3c4b121ad116685a870c826f04dc6604229876e072a100c47d098d04de6688201045204dc6728cbd0522) (ReplayFast.packedGroup 6 0x4ad49a3412b823609bc095819085c3422464a426f876a064613790cd03222ebc60b83f3238e19b49c2842719621f549548c2483234334782819107e60b846588cdf1686291c5a991c7074a19b42cf931899bf0b84658819107e609bc8668f0504f2103c66f842720f61f5266fc40f07e62a2461a866d0b3e1c3442b905919064d8c61b42e1832209bc8668f0504f24e341708d57239e4d8c1bf8cdf282d355e68393ae85c3341c57941919e0a4334137834702362ee40c8811b05c2297458f8d5703463504728917522253c16866826f068e046c9cb92c3177230ac33684f90cea141478250cd84f2106c1fb842aa15742ac60b90cd1511507633a8edca0f7417c83d4f2f9e5e0c92a0bcb071a0e2f1aa06c0851529472e2038420a18b185c309837a9b8711ec9e64d57a81a29725aac1a703462d5269ec4d124ed34ee1f9866d103e1c268b187088d0b1a148624321864201ec18d43219aae0c82693d3b1057b352c69e82931a7509e66938279068e046c8e540bd817a0af2693c3b504f134866908d27023a04846e152238a261652170c2e1177141461f2842684f3414413782791962488c61854118f061dc40f450518e4a414297dc4ed09de134497d540b931a264401452b5a8164ad41ba5229a4523b12a05c3750c420de2988c6751d9143361d38b7ea0a309bc828811b21994146058811b04de0cca7c9cf8b1f261a4c7c742799602168c13c931120a2504213cc26f282e502a13bc27904ee4caaa0dc075038d506615682c6a82f0fdca0b531184de4c42a0bc4170855502e5ef940b1771505620b94138e4a4d32a08c26f1785503e83a906ea81b021c5de53dd88221ebc9ee82fea8170ab40658d090ef21eb440f54098cda1c229c2d385175d501e14e8f60824b032c092540581964fee3bc87ad05954fce31d93fa888716c4221534b8b424d2a79fd14d001a4502797d0a709e134a60de82388f7334a479f87b91ae134a66948299053e3cba9f8c5a107ce4d2e0b68214a5c70a4c7554def84a64fca6f0c2d906e9355e345828b06350da61ec836905cd34ae971843a9a53355c1498d5e854f105421e426f854e106c1374d2581ae0302153c11b04de105c1a391cb054e09bc20b8bdf083a2d0c07783471bc2305c5bf91e926960a146898def1a5634a403d83871a493786153826f082e2f7c60b8b7f04e20d1c6f7841d168603bc08d92c31a7a4fc46f0540387ea41da9f6c5110db21afc35747678ece1cca9f2c2711d7546ce3468324a12303ac37690ec9bdf046c04492c3185509be1538c31076a09ba413c4e70ab909be84882a727ca09bc1da91b3104e37ba8d9cbdf168603bc8d94def854e37bc5ef93e527da0a9c6f78b7ea80309c46af53ff83b234c29fec23b00ea418a6f7c3b504dd369e1fe818d01be0872693cd271b4e048c6f74d219a4e348408f8d6ca7f718f4390510ba216453417553f788f613a2888c3d905c909be15393e527ee0ff421c8b7f1d7a09bc14391110c820a8476353f787fa10e49fb8bdea7f3010405453f787fa10e45bf93eda35e305a9dcd3b91ac94f969f683b527c94fd603693ef014d4fce0b18374a7e301b405593ef801e04629f6d3e507fa10ae392843c824b31d42158124a7d7147442943c198e60f0438f53e9a7d20a6c14a8e90a7d334f41478d3aa7cf4f9c14b82951a954f9e75a82a11a794f9608d8336a7c7058c0fd53e19eda359414d8f38a74308ec9d09062a7bf0a7474853dd8cf61c7a9edc41708794f6603d8864a7af098463b53d5a61e47a438d53d380e20a2a7dfcfbf1f761a3c7de4fdf890e1942153c41f054d345e28e870a951f14647eb42a79fbe345c153483997d209c461142a7a72e42ac1de87d90f3e046c9cb8347032202bc19b82a710722e2a153ca6b14a22a0454782710112193c15353d183460e4a9e7c50b19214f368cf8558a78f47a4857828500f615729dccd5d0526366a9d8c08501122a3a89ad1350d754ebe51b83a515d54eae1f4870aa753067c67c53a38d8e062c1bd53a183724552332c4d10d0219929cfc47b098d4e7620e8826a7330f5417651eb81de47aa9cbc3b71fbd4e4e036807503ed4e3658f8d0715554e166838aeaa6cf11ec2775345838211fc2ae51f784a247e27efd1f702360d1c0c8850518462e2c61e83a30c9e13e485891cf0dd63f7a08bc68d022d4d062cb9072a6530ff413086c506ed47ae10290590f5e47ac3e447478e8e04a2902c1bd24094c9e03680aaa6232e7c6838ad6a60319b415682c8a3ef046c1a38191066e141494191f6a5f3490c83b52ed883a03b483152e784c21b141bd43c7878e2eba8aac11322a90be63dd87af04e20e8c17c527183fe49c40fc52e58d624b7e2858846a5a7168c38652c3832230c295bc41104654aa62cf91dba0be1c3208ac11523b54a7e106834120f149d62d183f524ea0852898c3372261044632a86c50dfd042e088810aa53b097c0c3837aa5333de474283831fc54a1e07784111a314a0e9a59310a50309c47555275a12641ba1e3cd0915d50be697b83c705f1452e8a6800d229549962d58594a4c705f40c68028a4af416c1165243a112109a90fd05b084d470682d823299bf06cc7284c798812102c59445ef87fa0f641b382e4832306448e58c09243e0cdc2f786db050e47da413c82700ee418a2f7c3e92322)) (q (ReplayFast.packedGroup 6 0x2eba83bcb1f16522cf412a82ad0cda0cf420687a898ff2c4455c8b7916ba41dc5b24c278396309a511c3f918fd1ef60ad89e313fa281c20b871d0d9643dc33d8a0f073e0cf4206827125ee1f043d882fb05fa0aac15680ed13e20fe463d89d7067a1ef41918a2298f7082c63d8236a56b09541f582ad0cda1ea28fad30123ea1eb41a5885f287d4aa60c481fe99ef09541568cf6a47b0fd43ba905f18ea4b4c0619432a3eb0fb42d1866d0f921ea442b8353287d41de15683ed040a103419e85a30cda1f243d4877310ae50fc1ab9076925f24bc91e51eb882a31f28b3d0590f761f2411682f3071d056e095815a925b4db4337415b82360b540ad841b1a21056e16a815b023642c419b892d0e39056e16a815b16fe2c445b783e308162de41ce84210fa641646868323171d38068b392cf04390b5620b871d05aa0ee40ad832306fe309e54d8e6297db2f3c5948bd714ba2fb254dca9b184d33862d48ce094fb00cc53e4d738b52088a16ac2d507f64f6a693c06d27de02a263dcd7307bd007e00f941a96ab4fec5d74a9b96aa2a6a0adc15b1da1267e95a8b7916de0e745bf415b933e107416a8209023631ec8f58855047610040ad908f13224554661c0df1957060410e4c7b883a0b5463d93fd0476056c20e83230399056e200820902b60554169821c98f7267c08d91ea981b101c9c4499f85aa0fec15383b5125f31ec1fd82a7083a08ec9fe885501d608246b983df017a0b4c10e832321c50b5616a8ed0925b24b409586ef07763b1476381d3125e267c75482991a7e07cc0228e0304d633b43118ebe933f42c48f4492f9d8e445c74991f5053e34fa496c12b256a3af2473cdaf1a7e04746f1483983e208ea00fc01f003204623e7c28f1d350f1e0b68c0c8727139c27084c485ab046c16a90b1066d0dc630f86c885ab0f1c20b832719864afc16a82d10e3a092c20b83230772072c1cd812b0d961b5c377839307820fe45c584170256046c131862306e2380426484cd0c4b137487b4371a552029c1a2819300e60f7c3e78caa85ab105c38e83c7064e105c95f93d507720e6c661832307f204ac36586d70dd21bbc1c982d502360dc4a1b83c086e30f04473892c85ab2e2c16a940d05790b565c5812b023620e431282d525520dc44974839823602bc0958461032e20e49aa8c08925f0d141ef48e986e20bb21c9c8e9128a24bc4ad899f08220e4a661c41706460f1c19383f91716046c1058c7b01d64e7495f86ef077221549fe823b09c2139c0e68cc300220f7c05382d10996349a95fc3c707f24f6a8f5d42106690e4e19e83929ae7056c35543c7878e046c6b946ab8d560d128d7c2ad257d33ae3658a5d867a1ef62078392878f046c1e380b121620cca1e3c3b902360f1c20f8d72878f0f1c5798bb902562e2c98a8bfc878f1ef485883c6887f19b412a8edd26763a521e3c12b082e046c199843f07c21c748f483c7174e2b8c5e78b37055a34248f58772878f046c5c58333289646bc1e347bd882e08ec9fe885501d631ec0958b8b06321ef4a1080b106461bbc0e69117002209923dec85501d62e2c18c812b18f61b2c08d833301620e6c3de83c7235e2f3a3decb8b078e0cf4a25840d04e24bdc67587bd0eea510452e8acaa8972e2c56b9315173d08661f685a10431512610182051555507e1f4839d197a41d442c4de1830637849a353b1838201b40fe531584aa19b498a4ca18b52100406f8ca09c03046c05793b11aa920e65c58d13107238029aacb05283e28da582c16b16094a061cf9280a5674d5421e42c187d60b041a9834925651ede3db82ab0f5a0b22a23c2551d2551161f183e5174d510e5e7839d17ad1b661f4870c8a231b6428885569a5345546948028a6e705bc9b95441855a0fac3d1523d87f648f29e8c33d07424f42a1fc3ef0e1d0b3616684ec869b1eac3d1834d059150f61d591b719b94e1e19e840723964e1c1c8543b873a4f029d7d3af20ed4e261ce9388a8733b0c270885491cf423c47380ef190150de010801b023150d636e9186a867199c17452d9881a4b62846d08d0fa950c61e682eaa85f1ab4289834486b70cf41ad538b867a0e749c5542d8a0a13aa1acc3a106b150ae23d84ca960b05bc5825429a71a424c65e54278756476466e542589c208daa11c04101c5476e22491daa84303ac1888854a3d7104409591eb17e9507e0b581731531484682d8d0ca3b701ac908827ea0bb439482e87d50afa476a9fdc2ad17ad0c561fa93fa817b0c5405e473d82ca05c439e54178816109a180c61d0601012e02594058c2e09aa180c04504d50bf618083c305f94fee3ba905f20ee0d548375389a712202a52ec5a314b94ebe1ab906ea72f1b0c381538d87da16840b9821485c30b8468453858faa472a846c3f50b461dd482f908c94bb33746848a5c9a1b103c686508d98ea4234386531581964fec68452e38eea08521e3c12b17ea2bac5d783c70cda0954a02526f80a649ba961c7770f6a0d621c9c1b30b620e4c98a8230a56b4ad45fa83a9182d4ad61cf83a317f910ee209832708754aa60088019014d444e36185f8a19b0bac173804b24fd41ee25c85589e0b008400980e29aaf4b8c76d4cdf824234fa523c3e505910b36278847b0a0909e61f282cc84df00340ca40e5802e0034072412b84f208f409541918306) (ReplayFast.packedGroup 6 0x19a41218cbf0fc2446441191bf1eda1b7455951bfa37e429c8f48df31fb60c2c8d68fec95670a4431c8d7724263f6a53ccc29068e17ec55992f926e22dcc1d78a78a6e30e8c1d28a4aa5f33f5c7f58f430cda00fc9cd4ab386f6058c9b893a31832101c559921787d24be28c2d243209d2ace5598af707462a3e5478fe6a243158464550d5a7a63dfa844d015239a429c74483831efd2a3e5478fee9f0f4224a014f75827e02aa297c5a50a5d3d1e0b1853488af115c6c04d65854e02c41fc83329a5700fc1478d2b1f0e1e3e3c7851921aa117a695c25d051e0d4c7c34b879e5e3dd41478fda88af3d1414d8fd685ab485c5c386150c22185c32a85fb0dde1b9c375948b0cda3d1c16a9185015e524c22b8d2b064e359222bc66d151628540428d811aba35dc6d0803f0a32115c1d691209acb02bca2b89b3011236046ae8d7709160a3c6c490af1ac9524e5dd945714b1461605892d7065a2efc5dd857114b10b5633682d5230a1414a498bbb0ae6296216ac21329260b528c2d185292213d45dd9493865a34aa8c2c0af291a364474d829b1fc53d1e3368f47230a141416a948d29233a6c7fc902d290e00fc28c948fa242117aa46c4f509f62852a43ce9b205a0d4c7f142d585aa287a8c2c66d01620cb41098bbb0ace1b745e04f47a2a24b5c7a38501230a171c2d39487064e2efc5d194291589521e8c294870665522e37586111e4152267f58f53051e3e1290bcb870c2e195437786eb242e52249dacfe7276a3d3290bcb870dd6185c3778fe71e9a0a3c7bf8fc3242e4ed614d8d96a42f01c4146832b0caa1bbc90593b5242d52260578f4d1fce0a3c7bf8fc300e20cac1464b878c22185c32a86ef0dce1bac5c3426f803209ba695c3f91a55515ea2b81e7094a3f5aa2bcd811aee122c0ef8d89239a34e284fc48f03b640548e68e88a06f427c22f4b87970e2e045c590370ace1b745c4503797022e2c27a90371e9a40ec7f390250cda0d4c2828b5916d60cb463b4b87a8ae4b5c7a38b6b170e1ae4824866d16b2521e1fc841726a1515e5c085cb25ae29345c385710a02293405789e1010e365a7a3d45726993cbe7a3848b1e890f3e1e783cb09ae137c7974caf87c619b465754858346103c16754838b4a418285ac3fd07b242d2007c00f001a028c9545481a80646a4118547f89fa1712a3ec39b0dfd4c5e1f4866d262e4142a3dc68709d14cb665e86b9265951e61f68214a8ef01dc875545ba8b6129c24d8f98a8eb0994133800d0bba0a2aa39c7dd07794d862d4936098cb0a7c6324cef806233ba28ac59b0a29314e01d8c5286e70fb41b952c185324b02115c2050455059e2238166879310341e4531d87d24c72983c401260d47be03291ee90b701d442d44598b361162a38caff0ac22bf289fc3e7227d4f5e30993d69af735ec24f8d92a8df12746a1546d87e61c2aa34c3f1042d45961f4916492eb51a44bb856112e94e8e1db93a2a8d7005c00680e8a8d3159c2b68996a27f476410b4f8982f244fa6b4cd691eb60a547c454678b3616e2a32c61f21c1518e2058c82a8c31dd463a80c307fa517e17583d91939415e64e8c7507b2415a88fc40b223d4ade07792b6a88301f42424de39bc616ea4d8d441136151769058556a8b73e7c2478fa8a8b333fc2344fb787ce43fa6b5cd711ad212346b54fb58bba12126b6c58f0b1614ca407cf8b1ada3d747db880f1f69515e1e983cb06ed51560c181fea8a746ec27854518b7a43ec1de544b8496512a7f9c08703d51b0669f8ec705323aa21a1c3430d81285e2538ff29363285c4d8544f87fa097c94e836906e951361f38216a897093c17354418ae615b44da543f8ade30e223bc05f08ed44fe289913ea86f435c23387310c3e0deaa19c6130c2e0dda9fdd3fb08d150362ce859915f933fe0298cfe86d30ff41b453fb87fe0634026821ca7df0fa49c8527d921e032c45d422f8b5e1d24117513f868249f233bc5dd0ced0dbe1b6836e8d831b0489f4d579aae3a5208cc00f001a04629edd0ed083a473411d516d87fa45b29c4d009203e126c6c5536d9e1a18b477b50858086421405653558736109268fc11f0242347a98ac073217701140554de3a17608c266fcde319be3b0a167c5af059e08c297bc0cb15494b4e20591c0a45301149934f7b8b5a16e27a4c1f706da07f2799c06718a135860c3817922a935667a48d5905260a7c6b04d599ab20a647994f499e92364c1488f7a99ff0ff4026805119fd463e7678e4f24523af26b3cec3231e34fa6afcd671eb23d841508d5e9acf4b4c6b882971acd4b4e14c82951f1d4b3e1a092ce8a9f153c27252cf82f2058295fc28f1d2547e6285927709ae15621b7d0d706de14d28fac3ff0412423c8fc83dea2cf41d41de42e387d20b8c9d551158b7642ec1195113881a4bda1dfc5af08160efa856c58f09e141de3e885bc942f15bc50b47478e8e0ef263fc3f31729309e00b911497db16a46594bd7820e4e0a5aac019001a066a511c411040a459a35ec6bd22251ef60838854887f302485887bd082e10fc856832d0cea084c20b91eb06464cdc0e58a9b1d1d10fe85884170f7a288c85887bd23d6512420b8323184e0ee421e83e118fe41dc21f839f15d62d545eb8baf0b46104412a866d23e910fe858871d0d9631fc1918bed21624f547558271087e)))) (q (q (q (ReplayFast.packedGroup 6 0x26448a8896321ca13a43468922a06f113c3ba905f1a3a500c8378981201a147477448a589e6113c22884c72112229440b87751a3a260464b9036a11340b4824c45508a24eea816c5ad0b5e13cc228845311ca13ac08384fb10f92296279844f08a2131c2d185b9205a412243cc8a5132e15bc27d8879115122962b08569114a13ec43cc0a510f141264c48569206f13ec44f80a510ed40b622a90238dba45c268ec77520be3474a01501ba1264f0a806c77520be500c28f906e8a5f113c22a85a50a5e14c4802c6b102c649d2297c44f08aa14ba7f7c5190a3649d27f6c44f1de53fae02091c89fcf01c48e1408d823a0232048c059024212b40484fdb80b63f6a7f1c05f006244ca7edc03103b60a6c04947ef816604743f74d6ba8b635aa7ebc3f30cda166c3864fd18c0e4882777cfd11e1a3c042498ef69cab3bbc72a85431df93bbe2a0853f1cc138567778e070a323852777c51d0a363bba7e8cfd11e06125c77a4fd18952124477c4fc1891244ec65f4f9787ea1d949e14f77896a435a7b7c06f24e51f0e8c490990f853d5e25c813f2629019603291de8e6f14fc86587369eab077c92f4f538a76315a0f0c05f005e07840494f45a27632da04ac06b01293d0e02792a29e5f42a422d483f827e02ba3acc24523b5001e41e883f10461d6400380d08e5b1cb440941a183421cba748d29723b917f62fe883a9d071a3c78f4e7b8dbe155a73ac0712175399e30f94829be71804246915e9bdb0fec10e415786ce055a6e7c2bd053e0a647484dcb8c96372626b92769447102c1f1833d0842288c3e94a7989f603bc53c4dbf881616bc87f4d7787e619b422c4a798b5e166c88a47c594f21f120cec7d50fb61dd482f87d1033a41ba695c41d282531560b69403214a4482625c41722052fc6307948e84bb00ec306825c8e0f0a3c62a453980de010c29c47058e0a1c1c6c44b87a1a24a8254bc78b25412a3e24380f70f8b18f432b478fa7c20a541478d5c8e0f3fc425290148e0b1c146cb848f1ffd1c1624584991b011b9e47788f1073a23b222fc03127910f3e0ee85410aed0b5616c91c484ff18e489b422b8dd61bbc77140f78dde1bac30a8a7908be0f3c07b8fdb09163f5a07bc3cf0e0a117c22b80f714f20b5430a86170bf61b9c31e86eb1e5e1f14383813f066e0ce417882bf0456122c01f8c4b0f1e406a115cff1200a0d4c12b878920ce09fc11547c5893a12447f847079ff2122c80643cf88be115c07b8a790c2a185c32a86ef0dce18f437591cd079e4f4c383849d1d3600fc3e292991d0a40b40ef92c48f8b29e422f86eb0dde185407b8655239a0f3c22b863d27a61c1c24e8fe28e0f39f47b78b7507063f5a1e7c70508ae0b5409f8337079e0ce2382c0f70c2a184430b86ef0dce1bac38287c521a22a3c7f58f5320061c1c8244a8f88ae1bac37386ef0bf6185c30a8a7901ee117c38287c521a22a5c7d1849d151d2a5e7978fa3091600fc7ed92a120351c16382845f01ee29e430a86170bf61bbc37386eb1e5e3bcc245803f1fb6406c3c792a0951f3d0401f825904b6372462f94868e0b18f422b93d30caa473422f80f70c2e1bbc37386eb1ece39d47cb8f411fa2077c1c183530761117e3758fc30dd603dc22b8a7908be04fc2e587050f4f13d45c5445f8c7a115c22f93d30caa473407b8a7905aa185c37786e7015e0cdc19c925103a60f3c0158a8f0f4e3f72547c4f913c11e9e74d90231d064f2c7bb445f88be1bac80a445f8dd6185453c84571ffe12247e1845f0e0b04fc780445f8dd60b5407b845714f218f430a8fff0912117c3c490671f860cdc178827f21a9117e37586e70dde185c30a80f71ffe117c3824707807e4a82382cf4d007e3e5c9508fc088bf115c07b86110c2e117c09f81391d36408412c8dce88bf1bac30b861505aa03dc7ff8339057e312c7a644578c2a1bac22b8fff0dd6115c6cb86eb0dde195453c84571fce03dc30b86e70066123c7a6909f20764224962445781ee29e430a86110c2e19542fd86ef0dce1bac22b8d9f094a400a22bc457093212947eb81e71fe240147a291cd006239f49628383214e3dba22bc66d1aba36846c085191896054601f903681ef29e430a86170dde18f437580f702a2115c9da84a50916357414793e1271e36220a8c6eb02a203dc30b863d1e9a0a3c86a415181ee185430b863d0dd605447a2828f04574f4c7b7415182a219b407b8a790c2a185c32a85fb0dde1b9c31e86eb093a122ca4893d3170e34ac79c91cd18be137c26e8a971b7e37b473380671eaa00e41c182f70c66117c845828282a3184430b86ef0c7a1bac9e9948881ef29e430a86ef0dd63f9c7eb84a51aee29e437586e70dde18447f386151fae122c24e84470c2e19542fd8a8f1fc63f6c7a18feb1fde137c8e68c5f048600fc334866d0e0e1c146f98e7b09ba372c22f806101663fb485387e10e563db43ad87a702a2053c17b80f70f4208aa5b9c3571c612ace74a8eab052235021e7c2b50c22185c62f84dd079e0bb254bcf451eae14647a64a7985aa185430886170caa17ec37786e70dd629e46148a9716d24be41d18bf0952f1bac37786550c2e184430a82d518522acc5b9839d1fae3fac7a1866d152d2ace375863d0dce1bbc32a86170c22185416a8c290bf60ea47cb8fd71fde3fac7a184470d6a) (ReplayFast.packedGroup 6 0x3bda43ec64d28f921be27d945090d713ec2de47bfa462205a3c7c29b14f91e0e04281288e870fc49a5471ba7720a4414f8f82887b10f475346b39e76114e229828f280d17ae95980b08bc71e3c771457f882e1c6a22ac59f0a1205bc99644539eb20a4c7c744518e461722227c40b20a1009e196802688871024213402787f24b82011c3fb087100564c88015124500760cf8444802b008c20e823b002a4124013801d0399086e08288548393518c82d9390804700540e4889f002a008c013801d038e11542288453089e17ac22184ff098e13ac642821b2105110e4a488d90bc625da0e4c0150886009c00e81c708aa15fc00e8015004e071c22a81c88aff226c4438897111622a49088c8888ab114422a86dd0abd072600a8027003a07242bf8e628bc715a42dbc59b290915fe3598957034a2352221c01d002a009c392841706460724221888711aa1acc73144438e4a42c420b8323002a15fc221840f127115fe45488970a8306cc73144438b5e312c3658725082e0c8c221878320b21efc3a188150bc615042b481a50a9615fc2dc454192ae4f444a04443a20e320c4ab4023802a237c2d789890046258c20b872521ee312c19184e10d9616dc208854110d621bc43e9107034615a422190590afe4ef22dbc96318961b2c39290b1082e0c8c4c488df0b5e005445288911256247c82c8569034a103c40a85b70afe110a2a0c9890b5e03bc208823320b2205400e8027038e11446408de51bb6420c2cb85b70a8222a4359895692c726244c08962931313cc011498192ea237a4bdc59d07ce36fa4bac59b07d236fa452c41721622292274c41712e9008e228801d08a6008c89484e892eb1c9499b4971a1f610924adc17311f9253e20e8322928b0a4474d49398822247a481c6c71a1523f670a8e0c91f71bd429a48f7883a4e02461ced51a82126c76d48b9891e352a458c3e9263522b61f787651979220605281fe90f3105499e45e3876a4cfa21ecd5505223aea0cac4fb0b75005643c896311020ee420b8725266e10f41fc85e3002a0d1c13581951d4e22b412a88b09103220445c48bf9e2e3bcc28d8e18917317ac4b8488190f2258c45f8195110224e41dc90730306086c0ff933725e602941e984131bc20cca45ad3e9156522061fd83f7116921e6440893910f20fa40ca88c3115a0ea48e588b8918f205c82f8cbc90f30fa444088c3118e166c824844f08aa4d8446488fd11f616b465e90a310f123261d483bc918f26444a289030752472c4ad48c39102264422784550faa417c45f88c3128a4d8465e899a918722fc3ed87d10faa417c440904908aa166c9d586b1108e21e42d68997197a250243cc5eb14f2114422785b90b7613cc43c84c6910341240ca8991089e220446488c70b3616b447b87d50fb6417c3e893ab0b721ac42b08d0b118523de4408195115a0fa44a783a3239521e643c8974910341241db8455192222045f886b10306166c22788f712f616b481689971c2a16f247bc3e910421f744a788f7239525ee22785b91c2a2602440c347132217ac4bd898911012fc682483e90b364eac43088630fa21f744a791cb074623f447d85ad0ac216e253cc97712ea3dea4c4c0a528a923de1d188f691cb067c2df487789c2172a433ce551cb117ae43388e5092e21dc24385eb0bc6113c32b8eea91cb113c43b84511dc921de433848b0946114453c8ef890cf178c24385eb0cae113c7748d0308a23bda359c1a3034e23922fac03f17e117c67748ef7091e3522222c5af081e378a10dc5f10bc622fc3378991189e086c2d484870bd6178c228801d0bea1b2437286f30de20d1c44084451dee3c3c78a8ed91e1a19ac04a828b1d65111622a84510aae26042b089888437313c2f885e3117e19bc2d4848708a2111422788771dd23bdc7878f130cd619a443389810a3e1acc706821b1b663f443f088230c6a4db43758f1490ef16a42cb8991004e007400a844f004621dca05898109f638542b7908b0436227c40b934720be32f449c4c4f88a2009c00e844f08aa13fc8a391fb1fda131c2628133014a1c442ab86f70392463a45fc195117d26460ca89910b4e22fa4c8c5c509fa25c4228844f189e2644666845114f23bba666c45308aa33162e08594932326442288eff09163c5a4c8ccc508a2113c4c84195832a11442278a79199a3b9477584971dd133360ca8a79199a122c681c48d1e1933360ca845114f23be42518ef694f3121c2f585e30cad264677284911dd1234680d94029157091c12487a2914b247c46887251a1a0c8c495452f882229e20cac971114a340c68e852f1322266ca148fef110233344cd821108a2009c00a844f098e0294455819502da38ea666cd1d132214bc4cd9429110213fc4b849918a5e340c4528991199a3fbc4c04ccd9e02170478b49919a0626447f78ccd210526464c0852f8a5e34744c84fed89fe40da68ec8a50b46422c681844f102e40347f64d03914a331449185a30422113c84588170eea417c68e940320de16ac4c0851d1a05422e22884550b7616b49dd89889a07340c8414fed9a3a2602662d08b1fda113c2e08cc52105422e2278ee6914b22944b8503788a2114c81b50898eee1ff42905037820e13aa491c027003a0054011940a914b229481b87d512452206440812b1289248e279845108a6)) (q (ReplayFast.packedGroup 6 0x1c4e20d841d18d22474467801b004a07442a08926871702c48658f0b0d22225c79040b187163c9c1e58713085e23ac058471384960e2c751824d1d6e0f2c2f280130036009420e87131e4a1c5c4a58385071a3b7c72f81c703e207bc1108d4f1e220a4487086f31c2a23e238bc38b07961c4c792841d04963a8c1268eb7080a1c5c76f8385128e22dc6e7900512b2234c49a471787361c8c37b86f3127a3c647918f110e2e0edc4788889119623bc48083e9034633d238bc24b1d46093475b8013004a24d41ab8e13115e064c6a781d300ba00c4257883087171c54768830f082e0cc418787171e5a105c12584050796093c44b82ed066e092c753824d1d76336409c812f1aaa37ac148838a91d717cc2f290ba871723c447588ef05e60e2c1f4912521c92666205943b1a19047e1f3840b0b5e25ec213811f238125461f391849267004c00d8025004213eca054931a11624cc1d1893088bb11ec22e49438796093c125889705da04e447688f4927b09341258eb71d460a4c78c493b83e2156a476c24d04960af437b88b4912f17cc44b48d387ea166c8c2835705c5224e21b8eba8bb71adc35a85da90d30fd41d184248ecf1dd440b8e68848317942fb86c91176250c120893b0ece220c449904f0eea1f5482689308ecf0b0c4698931080e0f9c4768425033a16b447b893c85870f9c20585af033a109a120c0250026066c12591692852090447c83a91c0a0ea41258e9507520d5c8b38ce6848350a4434859d07ce080c126824104960e6c37b88f912a2101c8e5833d1f2e313489f87d30faa1f643e486050d6a1dd482f879f058602d432e904f275e00d40b28275270e4e2c1518f3500b618ac995427584e209d43b349438bca17dc36480250026066c6e788bb049a092c4a189990d7205cc7108e251c9224041d482931c6e1bdc72248b38d6222ca84ac40b262d21de075887710a9420e083907f8a0241fa802c25104960ddc802837485c3101c1704ddb8dba376a7cac24d0496420c88b8e738dee3b42738c39d1c830fa484a870a99eb16bc8244ce78b364eaa626d40f0849242e1f391d927e123066cb8e8903aa3902459c163290522862cd82e2910722cc44188a0916722cc460893a919b23344858ce71ce1242e1c68cf51eb123367ca8cf51ce502c620b80b0911b16bc95b4433855a448a105c66d121d02c6881866d0162093c00d802504a210cc1d983f7111a242c1ef820b119a071c62644338162093c128843321f522be009802503e6064a219c43307f6004c01292f3032622bc70c40b18e4a02c2881c5f30bca19c476450fb99820f7a441c89302e6220a87ac4fd22a14356128841707bd3c162f985e5049e092c782866f05d923060b588c09247217c43187ad0fba09e41e184228be3248c2f84dcf8e46435215ecdcf057a3ad41488e9ea1ab23d42e590cb8bda1794126824b1d4e3aec14982911e3a49a46aa50999d4e3b8c1a89098a13f0e7484f50bb8cde512a85cd0db28a523b649883a311d942962d2932e88df11bc8b94c6f8b4a142c6379060a13f48f49c2509986a649d2459c16d02de22ca845c39f0752251a403c351221a079440349098fa615f48ea48af921222340b588aea107420c75e5085a5a60ef24a2c9451d61420e126824b257e3aa252ec39d14b9420603a807d23f5419633689eca0b704ac50c40e3802e00340715049a78208c281bc90321ae4e8a79dc017001a3cea816d2db0d91406e205921f256d378e39186dd0e324cbc2e585891bc540360d28569059d3fbe08382389fdb106408282369f07169c9974f7b81de495a79dca7d01fe08e24c8c5690b71254e83193fd13211b8e2d689528387144c0e1855a8dc31b8c37085f89cd315a46454e3b8aba156c26e85890b8516361f4858c9bcb11ec2ac410f856a035c08793489bc713742ab47278e4e105c38e4de1a0b216fa6edc50b22e135861f185a3284d34a627e85ca9a3b102ca0882309a171dd482f940321021c2a681c6870d0217e267ac38707063d92673ce73070a39a243fc15b10fd3336051809d005111768cf9170807300e422e40498172012400a4ca3a0c60f2c1114c91a36e4dda353c6a70a521b22046c059005a0232090cf091bd204846a94c8987d2505a4a9c5990b71214ea01885318e920c6049883119cd19163228952802b0054832400f802a003a642c01522d9320e00a91f6990300546b04c5d802a4aa2627c01523e92fc600a9084968f005493146bd802a1af2559c0151a5129f600a92048d0b00543424a79802a4bea1e0c0150781266e00a93a0822b005408a4997802a4552085c0150215264600a8ca2872f00541cb41c5802a07120c4c0150311262600a90b8930300549914977802a33d242dc01510b5258e00a913c8bf300542fc4029802a00a216ec62f00ba180c14d803112c6478c16e80930742494c95d42dd8c060b724b1c62f0c060a6c897495780ba4b0422f4949800e1aea4a0c135264d24e602384b508d524ae090912c9247248c6a2848b1a85248e25284991dc9247e284859f2659237e023846891b300c402d809291ab05540f6804318b922a61ce91ca914b50a45a3489f8c3e1bfa22fc05d08bd226e09990f4912f1794337489188160f9c2ce9243042d222e27d90fe88af18f422b8656859709541654887802a03648cd45498a92) (ReplayFast.packedGroup 6 0x78475282dd24b2179e75c86291e4a0c2c85741e1812e3c6c78a80ad1aa60a840178efd095e3b3c70b90a71d7218bc6698751105e463478f82db0bce3c2434990971e4900be70b8f15015a354c04b8f1b095e017c0178ee105421fac0f0402f812e3c6c3168e171e2a02b46a981e3095e00bc7678cd70e5e3a9402992ad1e5217fc28e883b24c20a647308eb900f64a4a397c1e318c902b678a874b1d4a02b477e80971e3618b449586031d9e385c3978ee111e61fcc417865105263ae41448f250d261a3c78493b71e3d23ce04b8f1b0c5a011c76791591cc2480492e84bf02663c240328de88e5f0a7492c40ad9e2a1d2c7528e17012e3c6c7678047125612d448e80ad1dc20a741a88b690dfe1b1449c40ad80e602ac09c8dbb026637a405980ad0c0600ec12192011cc20534030872f05263ae4144864b248a24ea397c8f30e5e429c41692bb1d7124ae0238ecf012e3c6c243849709523bf4784891d80e63dd23a5cf151d9e025c78d874b092e12a477e8f571e111d2e78a874b1eee3bf23a5cecf0a6e3c7c04b8f1b0e96204634a8f088e97025c78d862d0c463b3c6878dbb008e385c25f813f128239d40558de91d7201bc12291ef1cc1025e04b8ece8d23255c752430d892a24aa04bc097194e354a04bcf15061a385c01781e3012e12ce6f4861509664a9c25e8811235636ec7928efd09324a2a259cde901063c2409084ab096646ac77e44b380b2023c3a5911922724a2475c91971e49025e70b8f1503c600bc1868de900b2020c2598e6100fa01ec77e8eb909321a4409080968d23185495384bd102236ec9458f248967385c78a81e3005e0c34041819f03ee020c78a83111d4a10b475c8081052218fc2598a4b199e12ac784442d9bd20164041864100fe333c77e8e55024212648d14311801a020c78a8de905aa36ec08e928d0102157472a8641136e333c0a1430d9c2e0c44006807500da01e403b8e611aa63bf475c81d5005e251c7528ecf24f2501478a891d09320c34895827e86233c543488ea512ae3bf48d08eb900a6385c1888d53005e078c24c8ecf24f2501494b830d80ba335c678808f1dc2046c186842c92af014c946431186223b3a348ce170d223ae44a5d1b51d9d1a464a58efd0966139c26f8f251e121a4453a8f1e92973b3c1888d530076252c4b882912339252e0f18f14812718e476783111aa60a4404984952579251e76783111aa60a44018807500f2398477e92cb1e2920760a6924e81273b3c1038f1b0622354c30a8985103a12cc77e89471c2e014404985570a164382049cecf040e3c6c1888d53052200c440e84b31dfa3c549658e61130a251c70b815500ba252c3a5809303a607324a5cecf040e3c6c1888d53103a12cc77e89852315251e76782071e360c446a982911e2a0174748481d840e3c6c76783111aa60a444c2861513be048c8dc8dba862301b4099924c840f3b3c1888dbb017204bc1038946862303b466a83111aa612b4091869312ad0c467678133008e252c3498f250622207478a8efd09263b3c5478ee1246a3cb2547c2930c5e1c1c92c8a8e9297011c767813300da252a547ce1703da39824acc04712b126162558f1492e3126478a473f8e7e3c5246ac8d50fda3d4c13f49678aba39545c1495980e6252e25a80aa86133c5432684871de2252c77e84c5027e256475c82891e4a0c24770829d1d4a14dc741430985123c9431689670086385c3ef87e1223246b46f483091a25259e92a925d03a607cc730925f0a36385a4acc62d05260a5c7528ee1008a14dc220925d1e3e3ca4730851922b2497c3f681d92152385c7e8836d1b760b6492d494b89723c2449e8eb905263a9429b89478d2a3c7a49ec28912631a4c79249278c5a37cc8f9882b1c2e446444b91591cc1247603a80791ca924560f181dd1c2e012473045238b4205cc291490981ee4e5a480c6fd151e1c0a47cc011001a0732477c04523e123ae1f991670e191d9e205905112124c5a1b9c76706e5235e05281fc919f0fa490f48cb87ce1f4c3ea90590eea16fc0ec82149063019c41842f9881a0be245bcc8f260d21e61fb88788dcf24c437345c38b4a170a44bc0431edd10ee1fc843a80cb124c032425d86ae09721a6c3eb06990b0616282c084ef091413b4889a7fa412a0b3c03d02cd21fe1f693ae90630a5c62847f9830e513a3ccd0df28b11b4e1f18c0c8d470f8c9c546a187e64c022e6c29b1229150665893fa871718449eb4389882e1c94191431da74632a448142f592e216e2179c3cb18f9095e12790d4846b106c1ef414f87ce427a058c409083e0bc4058814f18fa093c66d825107be3b441258ea7083e17b42f285f7066a32142008dcf126a22ec469887e829f093475d824b1d4e006c01280b106461c740e888311cc6232c0a785b11309053e1f490e50fa641641268ebb19b2102411982f30f920e2447740b1816219ec00d8025029e107463488d7128e259c0e88540829f093475d80b10e260bdc6f582f519b219ec202801b004a0fa41c590e50fa61f543e4905f029e398c11a8c6903a1053e1f480b1049a3aec319824b1d4e019c1c4814f23c61e543cc90d10ff21a8c796831d06920cfc2e686a12812095a351c6a30da50c76058867b0be61794115866f063920c6149828f04563c72389c0b10cf61c4a38bc68f0b19))) (q (q (ReplayFast.packedGroup 6 0x3ca428c8f5518ae3982032c6170c7e4eca02fc0011de2121c78a848b1dfa18fc032803d1aa600047788f1509163bf424e8f0918be36ec243863f241e3c7c1628ecf027e49a4928861300863ca470a8e1706ae17d201ec1a100be00f475280011de2121c2478efd0c7e43ba02fc02d1d72000477880330126017c3f44093807a3a940008ef11d9e0b546dd8f151fa2454c78f87e71c2d017e3a9872e807b00f402f874d011f42a40008cbf1de1017e0168eb900023bc401e80330e5d00f600080ad1de100b60008ef1005a385c93d8d53007a3a9476791b51bd2016402f8ee1015a1e3a02fc03d1d4a017c93d8d53005a385c90480bf0dea39843f28f151e5205343b58c62807b3b3c01e927b1aa646d416a8de9023a36ea01ec09300be49ec6a980011de200b470b803d0c823b3c8da8de900b2023c3a6874f2152434440180bf1dc2033c75290ef090e12dc78a8efd0a360f3c9448e6127b23c92067c29b11c1023e0008ef1015a023a049cecf005a385c0008ef124f6354c78484a10242024c77085cd1d4a017c01e91b505aa37a46dd80590166023c3a690a90eae116c06785d102cd04864a58120812749ec6a992091cc2016c0008ef10942017c0168e17007a023c3a690a9196e024a02fd27b1aa600b470b81d524123982016c641005a4f4c6a9402d805a3c240008ef1010600cc25092091cc2016c02f8ea5254a46849578ee100ee3ca40ed81210c16023c797874c80bf4824730802d1e12017c0d0c02f1dc1017e0008ef1094200cc0f3805e805b00b40f084b703423c520f3cfdb05362a5a0f0cf15005a14ec32581a1a412395205fc0011de21bd478a8cb91e51024e37a8f28805b00b4017c6f71e5900b64a58de9005a49ec6a98641005e0a1a032d0ef1d4900be770802f01260192056c4a51e29024e32080011de200cc2478ecf061643bc79286571d4a46b430987ed170e3ca2016c02d00cb3bf403f91a080bf3ca402bc6f11e5900be66b829b1d4a3b3c0279279280a0c1c1b39078805b49ec6a9805f090e3b840008ef11e2a11d43f687f521521d4c65c8cef1e524abc75240018002354c0168ca71e3500b60008d5300ae12fc01680651d9e00bc8388eb8805f015c01787f3105e024c7528603090e0a4c95d406581263a940008d5300ae12fc7848ecf040e24f475c402f8002354c02b84bf1e123c54243802d1dfa18b4017915900ca39846f4889702663b3a049c0570002354c25f8f090d2a3c7c32c8ece805b00046a98c5b096a015c78d400180023c6c0498ea5005a255c77e402d805e024c7528cd700a202b4730824b005a37a400a80bf0a56198a016c0931d4a000478d802f015a39849048eb90c723c5424c92a51dc20a5441a8f250c763b3c16a8ccf1b763c24016830c815b00bc0008f1b1e2a024c75292a51dc2079c041819f03fa02b477e88291d72468403b83111d9d02b60008f1b0d22024e018802f00023c6c78a861500a24a342358efd097a3c240568eb905224b2c31c8e61061a37a403a8092815b000478d8f150062482473081dd1d9e46d421684b2800300bc02b848700023ae40568efd0c5a14b47948f1503423a9414f8c651026079c0ee882b1dc2398488c807b08f2438a0d0c02f00ae3c540008eb9015a3bf431684870c4606847a1866300f63b8428b8f551cc100060008751105e0a6402b8487005e14b479485ff2575000602e829900ae121c041802f00023a9422f81e109623c5477e852d0e5a3ca20f0cf09040e0482000c00103c200ba000c29900ae121c0178ee105ba3b3c752824b0bfa1d2c6dd82d90c1209b479485ff106239840248001027a198c65880e68003121c04181210002079c78a45fd8c5e015c24385fd005d1d2e01684870e5f33c478a40ad80fe02b20d0c1a11d9d17f63a8852d105e489479441a1805e014466b81a105420a7c77092931d4906860d088651e4906860568efd0c5a093402b8487005e014466b8f1503423b849498ea50bfa36ec3978e6103ba456489588d88e5f0934017805102aa32d414282f102161fbc6f445fd9e2a015c243802f0a5a3ca44098c651056245488c91ad1bd1068601781e718ca3a943118d0f0fce36ec78f802d0bf902b602b84b11e1224c44328ece80af015c1cd864d005e485437f4057805e3b8402b81e11d49015e770872f1d72015c6a9874b015a00bc0288f1503423984853920d00f61774871846d0a4e39ea3a5c1d318ca1d2a397c0571aa600c4056802f242a3ca42ff805d0e5e074c78a84af22fe4aea397cecf00ae354c01880ad005e485479485ff0c9a3c5425792bb105a1be48688437246e096a0d0c4af03ba292a02bc243015a00bc0288fe72402470c0f98eb91cc2015c0368073015e37a477e8ecf089220fc09c8f091b76124c03280b3006e292c3f681a121b902b601780ad1dc20784752829f0526354c7f38eb883c3188c7a140ad805e0144150829d052e354c7528eb911de188c955818b04d5025e792813f0e5d014e31685e71df900be76780971e36385c78a80ad1aa612bc0178efd03c23b842f387eb1d4a014c95690a71e523ae42ff829923cd1fae04b8f1b1d9e00bc77e85e71e2a02b46a984af1c2e180c14f87eb23ce3ae23f5c02f0e97429c77e472f8d263c222f3c62f0bcd07860178efd012e3c6c78a80ad1aa612bc7678e170542) (ReplayFast.packedGroup 6 0x41c32184ea8027004c7ca88f4819f08741e5823a8127147401d881c81231e2c629402f8dba43b2012c4f51aed008679b80211f020a446cc4021853e0a4c6b1401b834609c4737401391ea00842f985e50036004c1968435085e19c41058cd1211d004e01080910272004c0ed80248027006c048802f0026009601080910266056419840138042250c12885ed0bca17dc64280210266024c2f685e5049a004c012824b0dce355c32b86f1098202940c981e0805f00840488139026604fc00d85ed0bca004c2fb8251086e033c0ac802f0662076c64288af0de6078449c91fb233e14cc87041e18a6a09044af41db849e092c1e888e8819f10dc049c159005e033c198402f804210bc017409191da006a017c9430661006e010824d049600bc103801a805f00842f685e5049a092c09f84ff0cae059a00dc5f30bca19bc126824b0036095c65381da8037006c048824b049e0bb41fe8093004209341258133005e076e1348ea6805f17b42f28013004a195c05284bb032647ec8cf8e190a62220a00dc0210be617b42f2801b004a095c09f8133027209640ed8657014a12ec260867303c20a3c115845d039a082c815900320323c7c0178e8e83b7076c12c42699e3a0a4c75d41db8be6179433981da84b3092c75342578496093421e4207827210f20edc1e10526375c0ed904283c309340f041e79efe3d341488d9683c33e146e081db858a243a0d0cd23058a367a0b3c71b27723ce414c8f5082b30934127841b236504861f4915681c341340d19256819f0824200908e817f16bc80d40b189f635da056c59b0b6a32f204bc56121f90086010895f012e02c405688731b9e22ec7828933131a23d41fe897b11da24d446d80830752215407687468163008419b80970802082420d908e815b025c0108873015a373c0ad84fb1e16432c4788f0b2196092c7538cdb049a3aec2f685e50bee094445d80b10e26423c1698c8505be36f449a8f2104b2426446987890736101c83383bd04fa1f64317863325fd02b60108097041210044af80b10e26423a04bc3390043025c1fc801300420fec070843510e649f46de409784ae105c215843719b5024e126824b11da10f2048c24f04961004176408f8b36163202fc6bd00bd01fe28584811cf501de73986c080bf16a44c4906080af429ca2e4053a61e47a438c403f84be320a01cc5ff1e6500be2448cbf23262032016c06101661d72000c0011de200b478d802f09463c52017c02d000200bc7788d5300663c6c01f8039105900fe01680011d9e014c7788057244e3c6a017cecf005a3c6c01f8f1f1022015c017802d1e36000402f8ef0807f14dc75280771e4a0a2475c802d1e3618bc0008ef1007e015c8e98f290f863c5203bc02d1e3600047788057005e1a4c784805f827e12e478a89271df9015e017802d1e36000402b8f1f00be354c1848ece80bf017c75c802d1e36335c150829f1d9e3b840488ea480bf00b478d82990526354c02f8ea480af3b3c0178001005a3c6c02b8eb905320c246a94057805a3c6c02b8ea5053e354c144809680af00b478d805710ca025a02bc02d1e3600047788cd7001a01dc038807f1bd2354c77e82a11dc2023c16c8dbb0c8a015c7e8408fa51e099413483630bba0c0c143402f805e354c0478cd7005a3c6c76782a11dc20a6475c829f1d4a024478f868f0c8a3c92048c61d05b63264133800d06d64a42047c0011de200b478d860101263bf404786510bce3b3a047c0931dfa0004778802f1aa600cc0168f1b105e1d4404780911e11023e0168f1b01263bf40478f1f09ba025e3478f24811f023c6dd922d1d9d023e0168f1b00023bc40178d53105a42a4417875101263bf488791e1011e3c22049c0011de200bc6a9802d08ee3c6a048c0911bd2139c498408f89be37a2029c02d00a63c6a017cf15005e00b478d808f1dfa18b40008ef112ce14e48f98e16805f3c540178eb9005a3c6c0498ea5053a3b847f38e171d9e0a24792808f1dfa18b40008ef10fbe1f8488c9159235a398444d8de8812700bc75c8ecf1cea00b478d8289012d023e01790a71d7100f60218539005205642ad402f805e3a9401e8f1f00bf14dc767403d805e3a94022802d1e36000477886951d9e3c247ab813f1dfa02ac01e90a91fa236ec16c80e4807b01ac3f691de805f00b478d8293011e20b40174039a1521f8a017c00124963bc2016c0011de200b475c803d1aa6017c01c8ea51d9e00bc70b809303e602b48e180af00e604e477e8dbb2272464c66340ad805a3ae401c8ea5007a354c0008ef1098612ec7848fc11df9024e0178e1700723a9402f803d1aa600b475c80011de23b841478f15012612ec77e870711aa3982049c0391d4a00b475c8ee1051e00bc70b805f007a354c29c92951cc100be0168eb900723a9402f80011de200bc770828f0e7d00e601c8f1480af49047924039807a354c0328efd258e092c02f802d1d72000477880571c2e4a9495780931e5214ec2ae860b0a3209fc0378155112e1fb44c090a90071015e02b805f00023bc40568ee11e52182c964853b017d02b601e8d5300ca3bf402f802d1d7200047788441015900e601c8dba817f00f46a9802d1d72019477e805f00023bc40498e1700ae02b67a28f2881273b840168eb9007a354c0328efd0c72017c0008ef1255e)) (q (ReplayFast.packedGroup 6 0x25a428e87bd0bfa21ea1e0c7d3036e00142f2859d0406113422581590c121f320dbc45b11b900261e085e5000a1674226844b0406002492485ad0c7100261c4800908b60f044714009800a17dc0e985e50b3a080c2eb8009000611342e7844b0b5a158422487cb10c241bc35883b90e4a1c0c37e822b06aa06dc0ba45f78c5a116c2f283c1071217e21e0c0050bca167410186230782205c2fb85ba8c47188c2f2463988b60e24471462d8bca00142ce844d0896080c92486238b5a0e244c345f78bca47ac27d887488b700142f2859d08b617da2c3c615060d116e22d85e50b5e188a22dc00507ea18b44b0845b081e253222dc0050bca16742d7844b089a080c2c3877d042a116c0cf81d9113a0ee40fc462d800a080c225844d0bca16742d785870fba505a311c1630891182e882824f12121c72223c7770ffa111a23cc5e5000a15bc23c4449800a080c226844b0891179e1f381b30b6241220acc1bf286900160ac898f000a22f21e2c5e70ade0f122f3c8a30ad226521fdc9650ade22621c3c4830ab100162f38005070d0f162b088a6870f0e1c44e856f12fd0e1e658859b070e0f142b483fb07121c944718cd90b5e0f044aa8781220d0f161c48725114e336449785ad0782221444a87811a190e1e2cd844d08960e1c3058899083a02ec16e88a7080216b444793170cda0f1498e460b9962166c2b4841d05ba100405d8969127e245c1d586018cda23aa05dc0bb07c31b7428583cf0aad0e1e65883870b36113422585f9040a16bc3e683c10fa61e041f088a71a1a22522fcc8850ad2238a1f0c56912d224fc1d593ee870f1b7400942f3902e206c410905f0e8a1f749d5869b077a1ac443e41b78e76210c35d40058bce0bcc4bf8561130e0bcc1f085610b36175c2e988f70dba0004368884f0ede00142d788dc800b0fa40e988dd00120014226844b040a102c3e6845b0fa606dc1c3842487c317e4274860085e732b44b0822107c206142cd844d08960bcc10285af0816116c3e6819f0fa64d540fc42f384420f2c179938111b90bce17986098b5a261a179c5170b360bcc11083e1089a112c27d888b0b760f1492342f392fe237443a82f3044118064b4856112c916662cd888a88ff1ae4738421f817207dc9c980410051063e0c18f89268e0b4c0e0809903ed02ee658850b0b5208240c79061085214c410f86c30796118c353823b017607120c7c50b02fe063c2cc8cf3038a00a423f92fc8b33142c2d482090472328c8eb81c48a43100497a4447888e11342cc85208bdb101c17a45e7917a179c0ac85ed0c0226741c4896a8c03166c2fc89690e4a17dc22088e28bf30e244b045ed82b217e44c785ed11ba1ef443a45f98bca17e42fec5ed11c621ac40b882120be1f747eb90e5122e045c49445f98dba473c2fc87db0fa221aa2fcd0e5124117de226844b040a16bc92445ed8b5e17b22fac401043903fe11c80f981fe03e401445ed840a17b22f9c415049917b6225844d0b3649222f3c5e50b5a1134225859b199649221fdc3fb082a0b722f2c159131d17460398fb5224d17360398642888321e4497439584e20e520acc44102b22582220c72908811126a0185a3245d110621684471e2e3bcc96b84670e6225fc30f8e190a3a3caa1e7c85509ce4f6a185d05f0eea500c459906e82b311242209343085a14048b9858b079e0c2c5eb8158888311249a1889d085a25bc45e872325ae11044bf45a18b3e1632224c8750b4210b4224896f09f21c8c07590b710a9172620e824c8b433e0c1e7457f88d2119c0068fb48a7b05dc13444418ae211e21e7c8dd079e22f4220840b262e10b4488820507d2111c226844b21ca0b8c3e987d50d621f343ba905f0b6208544c38163290625fc65e851d0e4624dc3cc8ffe88831c8c220453788f645c437584ca8967069c36944b18b4e10048298489809210a223cc447089a16840b6908927e111de2c4855888bf169c2e4445b840a113422585870f0e08c2220d0b1124110b63918d28885702940fb43cf8b4622f2009c07f0b5208242858557090649dc26884d300250f06225844d0f6501ae035848b2332464c62c4397a0b6300a15dc2bb01810dae01481930332035c6b942f98c7a18ec1cb82f8844710041114363856a0c9217cc65318520be431d863d06ce43b43298c3d12ea2d1217cc653185218f431d836706d613cc329863d0c8218ec31f90ed07822d2463991cf09de51ec64486f717c60d8c07691bb0fa609c417c83a318823da429e908487830dac279863d0c7643b4329863f09de51ec1b180ed23760e8c61d8b450b5a42121cbc7250afd0dae3298b8086cf1c8c38c43638ca63062188c31106c628c40b98a8c86c705ac0b78af686232b6c538816d18010c3631e80f724d1017e1ab913504b5004e009805e807b004c01e404980260122185c0131e750c260098ccc860f004c681430380261b8216ec01312a50b4e0098886802b004c00a400f8026003a14dc01319010a260098c5c84ff004c5f8427d80262d1a136c0130d7909a60098ab284b3004c53e425780261a12128c01314f1093e00983c0849b004c4cd411580260452125c013132d042e009810a8483004c1cb41c5802607120c4c0130311082e0098980840f004c4bb41e18026216a0edc0130bf100a6009802880cf019c8d24159a106) (q (ReplayFast.packedGroup 6 0x4d5a36bc5af0e922232369c019001a066235ec37f0f351aee06f80288d4f1b5c12b410b8832175c353810b20c51a9e0dc823a8ce30fb410b45e3860e178a322c04703fd11e637e8703061a115a13cc6fd120204863e287028037048413c84790036084450e841726a20fe407386710cea19646db447984f204849758afe824309e410d847904f230bc0908723265e4b5c2cb83e9084e3c5c1718aff0faa310c3ba851d042911e67c1827984f2107c3224279988e09e432286bd143909e611e8c470c8a287435e847904f10486204812088f311e4322801b232a067c2f28a1d0d762b544628ae915c2439420484fb0da61f64450808f0d3e1d1430286690d4d179620e824d0baf100466144798c8a006c8ca88550bae10741db847915aa102445086b10bc91b4659a86b916a11af62cd83e909f636fc5a646bb943a0fa427d8be721ca10243e987d50fb2228404791851306301c3dd8775062a1d14302866902e20d3c0b286b518ea03143538c21072309dc1c846a7846e19f4315869a88f31a9c09083e9011e109c33384790fa91a9e87284090faa023c33384788d3b458c40f46458c8a4ce4617445f8f4a117a348c37f08bd1a163ba905685af0ee43928d6485a30b4416b83de8ce70c1c87646719782032c57f4645985e2874322872502b62f9c2978b4c8c8b191433a865906663b2232cc66d1781191600d82a787720fe439282a68c5b060406f8dec81c3102c070401b80362a4a2fcc5f90bb518a62cf86d88037032410d801a8c4b058401446238816188a16ed4211da100b633682dc8007000c01645db8006176a13ac00304e9182600188528bf3000c39e4277800609da2c0c00327d5143e00187328017000c00544db80061caa22fc0030fed1086001882286ff000c39c42378006209200dc01b083e032411b82798cea0cd413c42dd87d203bc82e4279a19e2f0211bc279143a0b742d18a1d083e2f9ca1e840921ca301c171858d0faa0ff435886670eea51349f894030186310c0b185a50a6a14cc19b8cfb19fe143c17590d704960f544b184fd046e01bc6904279943a09e416ecbe718422d3420490e503463dea13cc72315fe10742d3845f1112136c42a401b952609e461780c900361ca4858401b95fe03245f382dd169a1ca4393837f00a6308400d8b8885bb1ca443c92d7032e38640b5816d181509e661792eb0191096e0ee8e62819303246234129a0be1b64094911c849f0fa420484210faa4c5c33682ad195e04a62c0834c819303245494121880e2f52064ca1d09f6093c0948a1d0b364c5c30081211fae19b41e183af0756217c43087ad0e8a1f4413c8a470d3a21ac064860304b618a42b990d88253093c09485f905ba045c5e042dd943a2f045f390e50fb61f44435856f0802107416e424f849e30ba2fec4d31a49178e37290ec825304a45494447902e208418a9472825317e411e8be70bf22874127885501da2bfc61783f5081243948c287d90fb61d8c3e884fb0252078c43543fb867a444a127cc47049e08f42fc424f8bf21c949ce83fb14d229fc1278a77149e09c41cf8446849f28742208a3514fe1c940759105082a0ed427d8d0714b6293c1388f79049e509413091fd0bc50fee3928c4b273a441420a824f17ce03dc2fd8a1d09f61c9461085fd17120e9c13883fa8bfb1c947dc8f671f9a18941388fc31f5a15cc23942dd85ba310a2fccc470bf228742fe859b0c5a16bc30486448ca30e948ad4645943a17e42fe862d0b5e166c54384fb0b76205482c9107182918e62d780b08c5b166c5a08a450d1a473c8588b3b0dda1bac1d284071dbe1c5c76d4623880e2cea2feca1d0b362d342d785fd0c13102c1f4888a8bfb14bc5ee40bf87d202fa08fc11f112117e662393390bf22f9c2978a1c8bf32c9c20b8b0f167609c439293d51d7517de20b87252679179694e824c88831c9422045d9a0fa41d464a45d79b4e4d1c05c82588bab1c9497945d39b4e41cc9a381830b12035c12c823b07a6058413445cf8396393a23cc77518ea030c1fe83b7066e517a22dc71d0dae093a226c3b725cd112e86b837c889341dc43044479ece0fee4498f6c878b1f5487243c1881243fa0e6c07b039908fe03080f102b31dd40ac421b8e4642c20dbc40b0b364c5a0acc00307ea168ca018217029a00d49424007a4de14d2002c2d31955000e001897f000a11e444e81b711ee0562002c005036e056436e90ed07ea000c20e8007037e209c11f4009a73a2332003c0090bca001444c83fb269605b42234003800e000c0048961209a2532003c00702b3000c0db8009000a17942ce8203089a112c4c389610b5a1f3440a85bb21ca13ec490821b10e9001e0db81591139000e1e0889d000a17943ed87d11cd2261c2e985d70bca00143ed87d11cd2173c00185170faa1dd42ce8cdd20be41bc35d883d108a1b4436e800080070f043ea8775001200141fa800312ca4d2c44c40038bca00142ce83c1036e1f6c3e883c50faa1dd463a80c320be0fd4386866720de1b7487680090bb2175c00185d30b9e175422488a319ba41f449b86bb12264fb400383fd060e046c1308cfa88930f0423c889c878b00242f28005078a322c4ca896908f2229a1e0c3c10faa417c3ba87d3036e107400285e50b3a080c226844b20de500c3e685ad270206dc00485e5132a) (ReplayFast.packedGroup 6 0x67c8b8948d06d61e3c2d787490b7d007e06f848922e2144c67c819f08f646ec117806927da037c2cd85b3003e071c166845d00de01ec34084f3066e194c1b886c1138d08be11780df07c21222184c50b0aae01f48c340dfa6c616cc06f850b09f6408c179c50505e5037e9b1830901be047c1f384650886109c2038b2088cb037c18487db0fa21f543ba904f20be047c5a5846510d511d62038a6088cb14746734309847a037c2ce806908ca0c2440b4465a73a1b74876885500d24fb418381c309ce138413086c5291a1e6477a8e9b1e0e16f477380011d62146403543098eea513482780c302c61b748768855129e4fb418381c309c2113497380af246a359a117c06927da070e23d86dd10aa10749b18cf903864e0412540df81be02a441087dd26c6439456840df8b3602a406f8aa50b5e065206fc0df01522bf427d85bd0ade28cc36e81bf19f1037e0548af515fa13dc3a6406980d2142c811861e80d3037c034859b045e0c2423d851108fe1b7467c91bb033e0dc427993f70b0e1a0418381f10ca6227c26243718b5e16ec22288151bc22822184c5b300d25234282878b1e0108be47b80de82330464117848d117108be77c84a71a8904667728eeb0936350a04ac20d244501de023805103ed01a603b861f08f6037c05482bf0a7602546f28cf90a26121c0e98f171dfe398c03484750fda1fc4401857702323cac37481fd03f2028c0cd4119845e146470c8ef300a2066a04ac61f00ee037c05485b319b602542a99265037611ec28884d109a60c0c32983090e2e1194264409581be187c03b847b1dfe3c5c0e081bb0a22121c0e9853b22e2000431a911b0fe21fd4401879d0aee13ec7858d11012a42b408a80a30232195425e86c9117e07bc37e41198df20dc4264409585e2095c345865505161c0478e8ebb03e231846aa407789f6187c03b86dd19f101de9b180df0c3e11ec28880a9037e02540e0853b20461b742c48591050a0cdc03b86210e4242e41e583d502323cfc986910a8c43121c34083070ca617ec37f8621222e11ca03bc1c1037e1b7414290230b22162423d85110a7607c437b807709921cf418390e1023242e239ec4870bf611ce76084731d8d02569b181bf038211ec8b0847b1dea0704288848720461b743408687060e163c0008653218617ec2c38f031d6207c404a8ed68c3f16cc282948d26c60bce19b8ec2845f42a48688cb704ba3bcc3318ea681bf037c23d84870152065c2d982bf0dba4d8c67c9171237614440ae824b10aa117416681c709e61a04183807b00de194c2fd873d045e198c3f08dff057a38247f18d2c8497007c876824b09c21a0418384650ca61312117d40d0dba33e48b8815d033e11ec28891bb26c6065c2d98855059a071c33d8681060e038c03786530f861cf4331861f045e2cc43f18d510f8a379a117c5af045e11142dd80ef05e62f423f1cb311aa2078c52040df8152065c06f89b11c1a1f8642089c3136a05ac50240df8152037a3e5c33711cd1f0e3e18dd88f8b04746d947c39a5a04746d440df8b661b749b18197291a1414705831101be3c042b68573148614bc53340df90aa43b41e790b71dde3c04878848b1dcd02a620080df0152142c2d48ca1030a1e1c11280d70f4b1c5c6f247898c2a438211ac2b50469161e23d93f7273e161c265476f88021aec4b18181044911fe23f89ce8153037c36e8ce5015205fc9a290230d761dba0bfc78b06d5037e0bf80df0f4917d603a90be81bf02a436e80df02aa17d423d90230a2246ec2c482230332012435d84f100de01ec34083070ca6098415e89e08beb02a4244436b8b660daa06fc0df0b1245c4244c5b313620dae282948d1e0102a620080a90b523284a1a817f030a1c5c06b822482ff50d436e850b0aae01f42d493cf1942100406f817f06d5037e200842881531b740548ce501be15749a784830f11037e36e80a919ca070435d80df0ede45c206fc6dd015233940e086bb26c616cc06f81ed0a0a071619b8d6681bf1b740548ce503821aec2fa40a98dba16cc3d281c509121414a4687c300fa1f1406f83170152382c7808d4713263b9a3e2c7a5038a12242fa47c38802155c10e8513233e01d435d44898b66122403e83cf217d122636e85570ede0124282919e838b1b74200847b22e2162428981c50446066435d806f00f6122423d85110dba46ec9b185b3059a1a04183865304c21b1415e86f90dfe48d476287c30ade29242978a388f872d8c2978b0c838b1b740e247a58dba15749a7855b0906144c3c441c5838a1dbc2ab478f93a215cc4d1478b943615b450a447f93aa273423f89ca8f131aec111478799c24c4c96f476f8b12088a3b5c3d919f91d7667487988eaf1b943768378838b035c0e244e589ca1562329c6530caa076a3a9c4810dbe15723a7c6eb0ab91d362b685bc838b037c0e2474b8c26195a3a3c4f718511cfe2c580c08e7b46ec264942c8e77120c9e6473987c622a238bc1c10e2d1aee06b86ba8e6707042ac807303ed066620085890a26088c21480df03311cbe40b905f0e5b30b465e8bf68e57120c2ae471b80524d1437686e08e2f06ec014471381ae0b92383c1bb02ee07e2373c96307bd1b86014830926bd01e62eb9383037e15740e1916f00f2162401480b9044514f69c083d3270606fc08682690a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c47c8c83189e09f405e80eb0eae43b20b4c1690b5a15a4403881303ae0e943ce41d79672166c8064169984230bc5a6862307d21942082c1d70b3607a40f08815104241643ee837308aa069c0f088210fba205c82f8775102a1eec08d8085068e029c8268aed12ba315463a9403278641bc0b486050d9a19b4334810517b20e545bd445583d2075c2cd81e110421f741d0cc110fc60ef21b9c569100e20fc2df904d1671075e0f480a715fe1ef40eb41e98bee0216053860d010a006c2b485ad06e616dc0f48bf317ee166c1f485ec83d3006c2b4876b034e0e840f487390fb61f4441641e9803615a42d6859b08aa28441f781e10b52205440b88191002417c3b8870b1fe607a43588c2902c614d429984610a0e14342a586cb0ce51dae6088a0b101a21ba1b9c0850882029c306801b0ad2072c41f87251d11021630680a70b6603242cd81e1102e1dd43b5859b03c220643b8856906e62fcc0d3808516d50dce2cd81e110321dc42b4837315ca069c0428ab48bdb20342f6460d8f7a16da02fc60d00bd16de05381cb107615a42db883f106a201c409880d107920fe0d381a5167116de5f985b7166120f62b485ad07c6166c17a4807900e2cfa41dcc21169a301c1f781a3074216bc3f78c2f106b1c947314455985e2fdc22a8c2c906313ec4fc482d8b360782415c66d1fae458c16541d7985e075c5a646cd9fae2eca1cac3950d9a1b3c4a4482984aa36b218dc6b926e507862d68990839b100406e81e0820b107415a929f0652041411c81cd063507868ca885511f2078410e432188320c82413c3af074a2dda412c1a701090c8608283211fd9026e081809a90470f4c64e481f9116286a40ec4f50b7919462d78650901b0eac4064813880e102c59c481188161942403c59b290a30420efc8070fa9075e1f3859d0b5e102c0ef85b905ea075c167480d874a2fca403d05f1fad1f860588a58874f13ec9bd4085810a0e9c0f54773a1463f5a3b5c9c119ba280a080c5550df101fe03f826c8137026c0a440a7a6c6029a07dc0fb020200a20efc3e70fc21dac9c8877303be37823f0d04f07ce1dac0f293908f87068c20787c28f97067ca404395874e0e52224c4fb08923f5a091d3f50245029e1c480a68f8b067c2b7c4ff1b85092e040820a814f029c2b784f30f961f8412580750dba1f943df80130b361f142b9943e8f8b16bc3e285b88f7f13d45a241d783ae1efa3f1c3af16e9029e3e5824b0fc215bc05384f50ff21f945a290e50ed61f8a3fcc4f515e91f862b784f300ea1f82179c96305e5179e20785e6800b0044002476b8b3a232a371c3fd0ed515962b086e280730a5c01c44558aca11523fbc01f0035174625a85d08bef0fdc2fb4275848e09d23fac39d14451fce1f289228fe30f9c62647ef8816412239bc48b0e6d06761fa819c8fdb101c43447eb853a201a3f4c40b059d1f9e14e92c48fcb13d45f047e389ea2d149e28af48fc313d454547cf8812102c591479d8b361e723e5c56f014e02a627a8c28814f15bc279807588f6144436e902319f246ec22e851327ee161c03a86810ca602a401480fd014d1f0e0b594808adf1f0c2b785af0f96166c2dd881520b229946468bd28f9715bc3e1859b0b5e16ec3e2cc9f104115be3e1824b14822c8c87287db0fa216f42b9856f168a376c5a547c38b361f0c2d785bb102a4164541910718211f0e1258b3e8f3313fc9b3473fa0ca023a2efc3fd0d0913de0b68bf888e70f9442c424b8f7a092a1e7d06307aa1cfc651432fa7da1b140ed424b879e13dc2888487065e14ec36e902319f2144c1258855215a071c2ef8681060e01ec32985fb0d8211ca27bc32f09ed11fe376855c879f1f0c26f847b065e007ca468799079e452c23f47c388f616cc282832f090611ec00f948d0f32337c9fc91a68f3b0fa417a47998cea41947d9432f803e0cba2adc6ed0ab51a1682f86848f1f1e3c74d46e7808e4382342d3030d091aae35586e685cf435c65282e685273acc1498e9c8f2325146a3478f9eba0a4c7d8478b9be235c408e8dc4807f030401f82ec8e9b0d4c5b9474987b205844b1473d9d621f3c76b4711808e010c29846e980de01cc97e42eba74e0baa364c47b23f513be27784eb0e2246ea345c6e50a65195679e8f5f05263eea31acd6f1f1a0a547af46219f1a3eec14b8f5e8c3f3d9c7e682931e8117f636f80f70cad15de6ab8577052e4f7a2bbce9f051e3ad22a9c04728c9048e6aa8dbd02463c2a27bc5b30a0a523476141cf839e34b46a081e51a9113462ee923e86d716441b544bd91fa3c4c28f8ee8891308343c8447f9a4e359a232d14d00ea1caa1f0c0730ab10dc62c4934f25d2155a0ccc50b03310daea1783de85e700a435d80c0845f0adc2fe41c3a15e1bac32090f30ab9007e1c4801e80d312bc2518d78803f4d8c00f8069142102a62628047099501a600f84fb0b3601a447b8b3f0b5e16ec40a9059111a2f62034c22f00d202a481185130dba33e423d93ed0386092c0e380e300de1f2a117c4fb0b660bca00fd363003d05fe203840913e9037e8ba9108803f1b74034801f01be08bc81b817e845f01a400f83b702224d149f680a908f633e48b88337037e0edc2cd822f060e199c39084050b1908be1fe87f92216450c8568261060d007e36e801f0a1608bc06f859b286a) (ReplayFast.packedGroup 6 0x4e742e4831d076e2154076801b0b5a3aa475e8673079e09c414a8a09024a2ea22e4c3b703064d1c2e4804103fd19ce5608aef15e23f5c85185648c4b17dc312463188922afa312c00903790f3e4ee80b116ad09a62b08c2c837b021454141b9810a297a002c10718fa3fbc1e581b9037a0b4c00283cf04d1178e570856115bd14862908cb30bae05dc2c5876a8ba70214532429ba1263f5a004c7bd001105fe2b6881c8193215420e83b70c4a093414d929d089a1afc2f14009819200240bf87f7140613ec0ef9101080e2f220efc4fb081244020bfc0c9001205fc4f381df13e505fe0648009179a13ec204910111ee006a004c3b70012174c318817f0d0a26f41f484270ce61f52342c5d321ca1f544e0867387fa107c19b86848c630fa42cd87f70b5a107c27d888b08b216ec1e084070cce205c567833728c111d6203859d07ce222a004c6310b3600244f2817f262d002620f833508ea18c427d8009003616b488080b1080e2e4a004c3b7037e1b7401780090cf62e4c34c8ace8c630fa4204859b262e23dc00d85ad111627b21a5c8f7069511d61db84748c4b107422d844d030e172223ac183268e21548bb81fe869716b400d40c9810a26cc04284fb01920d2c52987f708ea44021a5c59b08ea4c5a064c40909f616cc05391010191077e0ef90e486930fac20882c085bf027c0f98624847f102c87287d30faa4164119823f04610b5620582c98b464c5a160c2ad0cda0b02094c66d055a04a2160c2c906920b0495c42c98f520d2c38482c8859701a43184299802200340e8429784e21a8a050c13310a901ae3de806b0e4a02820c9c29903260a5c1508d6283273e0414a8d98814310fc035c2cb05be01ac19486750426028476e406b80d6064c16a82cb02722e2c96a81d3077622d20c9c2cb05be074c0358193065219d410983bb1db9064e16581d302720cc416c8b8b077645aa034c19300d2048a0c9c49d095212ac6be406b859601ac16f81930ce60ca41098edc8ce70b2c6048b4f18622fa43398c228da73c3c6a681e31c210a667f48d7505323daa337ce0d1bf60774696465f9b1a4e2424b8d828c6335ec6c545718ae215ac62443c79b2a40bc14c8f7c85bf1f8c3bf8b7e80d701ac0c9c2cb0143074c1dd406b823619d419482df05b60b2c26881d317161f8c3ce920f0c22121c337865f00d631a41438a9b039639ac73c8dab1cca0a4469a8133097618c2035c2cb0652074c03590eb0032003403881cf0da62fb40c9406b8dd60b2c5c587e3014222d428b8ca709763aac7698e951db23b54035800081431bac24382cb17161f8c0e987f5026612ec0508807043a0f1a403c11b032e453c659934f153639ac73c8dab0c6337743188e768feb22d45c5479d8cea13443ce8b8a8fc70eb41d78bfc8f3b0ca416d879d218601c48b5479d85b615da1e3c1d3032e1e7470283c715c5157e38b855e8f5702949d2479d832e2c14702477f87562dba1d0c3e5074119ce0d187f484b3096404f86728597009c16587bd169d16de19482b5116d0e563ea8c8885970b2c6188c230b6e302464783fd16021e74194877f07291e7616585b71812323c28a8b01184630c42058be921ca0b8c2c687d30faa1ac433390590572343462387752806058c1fe83b7089a1b749f68c9d0dfe076c1e993f28b6f0b2c61185b7264a2fa22dbc33d18620e7415f840b040a0fa44c5811b283e216462287d30faa1f2415790bd0fea2c040d78158859730c45e184230816084c1658c228847102c2db42cb97860b2c60483e920e6165c3bf931885970fa41ce85d9115a108c5808c450faa4d943d580c305962e2a3bfc3a317150c8619482b506411dae07c80ff037a0bca3abc1030051096663e8fef07aa06e40de825904164c7a339cfef020e06e40de86658416050215cc2b90cc9194604c80288c1b0c1c390438f814a41b204dc4ff013505e60bc818700510ac60cf93e284ef0fd419e81650d6a0d5435b87a3071e0ac413b45ed8efe34322dbc515262d092615b931e848f091c12487c88a9713f423d91488a0f0fbc1fa8a2a88e747fc32191fa88ab1c8c07543a187424cc21a6c34d0fa90e869df8472872b42349f7437387ea342a1b4c39d0bcd0c2e1b490cc85bb12040ed41d79d8a3b1c2518ebe82473fd480f84a51b1901d65178a8502e629ba013ca9500ea009c33a87291a022962013c729004e048c52092dd14ca48ec52690f906323aec1388a7a82471ca49758227136643e496e8a6501de37ac79f84e1024501d654a8a8300ea075a11ac14d0c1101d603a81e18f7a290203aca7b080e01d452c93170ece167c0cf81b3152250d4549407594f60fa43ff8a330b46078438693ab0cce08d453290e50fa61f5482c87751a1a08542808a9306162a44a14851f0a3a29cc39180750eba3ffa11ac7ff146629ec194841b0e464da438e8a930d9634342f38a5d0f020e6ca308a7283c3218c3ee8c8883af26cc0eb8a4103c24e7453d872314ca44c452641e183ae290439182dc83af0fa453d8407084e1f4c82c8d0d1526086c53280ef045a067c39186dd039b38ec63641698412100411a41058dba31b40cf8e3a817b13ec5054085810a07a42d980a70192166c0f0881910421dc43ee83a10ad24134508882516f5021604280a703d204140b483ff083a07348ca93fd10aa)) (q (ReplayFast.packedGroup 6 0x27ac2b08389143906e619782cd067606e49998bb2837321b40dc89e8865f08f431887090b3619442d6867284af0edc9f686dd0b261a243418257065e1cfe86286fe8e1318c432cc59b0cb118c6318823d0daf2d2c2b08673a6c62d32318c6312672166c84a93630ce518c699c936305aa09a61348c2e859b0b342cd87090dae16bc2dc881520b2046c9b1801b1a1a18c236bc2cd023e1b5c2d7859b0e1216e440a905902364d8c00d8d0d26722ea2384c2cd06760edc36b8709158e15842b68ac90d5a2b0a384c11b023e4d8c00d856126722ed236bc639059b08f458c833b02360edc166823d1a0e2a9c2b0856d00362a8c356d3ed0dba1b5c2c942cd847a1ab41668a9c8d5b166c683833b076e08f458d84fb0b7a205c3ba905f28061ab40b1851f0d620dec6548ee88daf044412b46bf8d1a47fa356d06f28da2a72351d2f7163119260d987ee8517429c324828a86771a8c1a38097264a1a8c3fb85ad010a0cec2e9859b0b76205482c8a411a1a29ea351c33b0bee02142cd86a31506102c98b8a588d4702145204225814e0892324c6490ab91a869718816892b1254807469da866202234dc3f10b3a08522e9c4fb13650cee1a3823d012d063e13e821c812f17dc04b40c99fae2c4a04bc17f087a00240428a83012e290410284090b5a03242b0859b07d2439446787d51a3208c43ba88ab046a28ca04bca831962025c06485611521025e20485ad0b36290c1f4809682ff05fc2e9818f044a1fdc196841720a9063e004843d02fe174c5a6869b07660fdc5e0859b031e0cec061934715fd1a6e2e9822486770fc41568411040a41f442b885f10c21f243d6876106761a846f782148d33167432cc5af0ca31dcc2dc42d38ea6195a0fdc10301fa07ea0facf8903064d1c06980d905a61c5c04c81f48ba70e240bf4587813e1942224c04903f90b3622489ba831f0ab434e8fd682ff05fc00d843d00122d341668c2f044a0edc0c78afe859b104400d8c2f044a323c32c808e831f10441f3897b12a2109c27a81630fa6063c61d4225810a2a4a0fdc09f0051063e052905911ca07ea0bfc43d00121a640bf818f0b3616d41668224889b131c81b42cd814e4fb417f903707d2166c2da85af081236fc21384f50ff206742e94225803e0cd48329310831f05fc0538409031e007c2cd85b50e7d05fe11282cd08122a941f38951084e058c3ea87db0fa2417c2cd80a7076e4fb436e82ff206e05fc1fe844d060e208c39042cd844a029c34d8ddb206d089605383b70b66063c9e78183003e0cd411285b30a0a5234a1b8e271f5e3e6c28d8b4a844b1b741ff93ed204604442c4858f060e08948a582cc82ff1a8c0bf85868d4741f458b469b8b36102400f833521ca1f5482f869b1d8a254498b88a10a3a2c6a34dcfd715391a6621e8009167e166c34280a7076e3e2420885af27da1b7417f80a90b76205440d90590e8a08c40cf87530aba120c34c820b049205e4014809f03f51a6636e83b70cea1a6433d8681065e1bfc326869a8d331b741db93ed0e420f4c1e583d524060cbc0ed94330dfd1a162cd85b51421182642b886120b21d8411882b1280516d627d86d685ff408c27f858f05fd03c62ce84110b5e0b3c9ca85b900c203c440b905f0b69174e4b984d385aa08fa263c50b08f613fc05284c708c61e9426980fd09d516d683e81588b0f4c5c58d456989f62752222c3e5203510f60928bcc882b0af437b843c872b15b414d41af910202940b187cb03f904962fb8124835313ec09341258012174c0928b2317b21054647840b07d216bc2cd81d3088a06a448d8acf119e16fc1198395046906a60048b2317b206a420588cf1a1a2f9a0d4c5d3001204945918bd9088a1054647840b0b5e074c46785bf0466067c0d481af286a24945698609072b1dd41ca4445882a323c22285af159e06746444445882a323c2d78ad1033a1fb45b044158fee102c1f485af0b360f3c44589f4879f102c1dfc8cf1a1906e620785af0b3616e41679395102e06bc3ba8159016631d2092c0090ba60c7459183bf17b2102c2cd83cf0372049498b8b9c8373046c5ec818f0dba06e21e7d317173506e6205859b262e06e4467856d0b7e4ea45cb43bf96462f64418897485ff02942c342a78f12132a092c5610aca0b3c41081b302490a6e2cd8fd709ea16d211ac061046a08520dcc5af0b3616e440b905f1fae1dd40dc8abb120a0fa41df87e9042e01840598158824b1f7409241b98b361d047eb8b94824b04945e8412783661112092c44f172503262cd91648013002406481b9024e032400482ff17960a9c00480c9024e0bfc4f98b91024a2b3414d937e824b0324004812705fe04945e542ff9a562f62093c0090192049c0dcd1eb17b1049e06481b90bee03240048a63024e006c2b489f709f616f440d876310aa03b43c18b5e824f27dc27d801f005e2e5463f867b106d032606491eb0829032609383cf019200241538bf684f709ec17e4127819200240938a0113ce0ab442a89ff01da10347eb88570f5e0bfc33d872521ed049e1e7800901921a1416b8ba115b2167427d92ed024d1a161e780c9001213a45fb46258d5a0d12092c3b90666049220ac0c900122fda1e7c0c9010a29ca14ac0b11579049620a80228193107463e812501921892092c6251a561894004833511ee) (ReplayFast.packedGroup 6 0x5d496f86b11ce22ce20bacb3116961ae440988a0809b061467091b1009a034c3c38717085505163e89466823f06dc00280c71662003c08f818523622ce4061839d02ea3f5a08fc1b7000a031c5a68b31072a2d2a030c39f06b5003e007800500c2047c1268109167e16bc0768bd9082208cc3c0905f0d9904a621e938d17b5047e576806180c206440a285af001e03b4205823320b21f4c88f811f0252031c4f383a913b104a60c8800f025216bc076840b04660f9c205921e8253001458c8005001e031c59881090251064600780ed000a2a942d7840b046641643e9844f1589003e0c88bb3000a003c0c881bf01ce031c59f85af1422032c9bd8da50e8e347c5fb80a316f60994414424d97662cfc2d783a7142106fe5768191849a001400781bf023e1a8c07380c716622c642ce944d0eea1f543bc87ad1b7a047c1f3877b192206441e182c706a636e437291ce849b003c4f6824d0b66108a126c005001e274a0dfc005049a2a9427d8ac507ca06fa126c00f138106fe2cd8dbe801f06fc007824d1766031c5fb8bd919ee2dea0dfc2d7049a06fc0078bb3065e4d8c617432f8b5e159c61480a5239e42c43768c11081e18247eb42d7849a06fc0078699176509360078aec837f003c0028b3e801f003c0a281bf00c216bc08d890d047e2e62030c14505aa06fa007c145001e145c0df8061049a4d8c8e78bc10d9629745d5424d818e2e8a030c3e70b3a0bc420585af040a046c0e98061089e25443e987d502e2059482c87750b7e08cca2688ab000506fe0db8ac4825306443ea8b230f9e04a20a2c005028a06fc10fc005163106fe0028813262d05162ce8aa4822714340ed400f801e30b400780c7028a044c3be8863018e1cb20a2c00f15d9044e0df821e821b0e74324400f82265034007810d028a2efc205817312a10516089940d001e04341f3840b0b5e046c22787d30faa25ec4a890590eea13cc27a817302e205942df8233042e30e44be80c3000602941788144821b031c5d185af018e09342dc85bb089e13d43e98c0517fe41642b085bf0f8a301a007cac5281a0b5c086800f281a16bc2dd844f0fa651c43fc905911ca15ba16bc0c715b905161988144849b102c41087dd20a1003e41087dd1192003a089c00502260934a148b4a849b0014552421fa71a2e820dfc69b185a05cc5fb4191a1ca2c8a089c0c71661043620585af07c616e417a882107521f74007c40b20a22ab2002c005047a1ef416b4005883a1ef4002800f09e65234086818510aa4d941269177009a3fac47d81fe821b1ef40738005001e5234063841d10aa044c0868189049a028c0c8400f800a1ef411e8335001d0646231853525620152007c5b31d86107412688550a0a1384848800e819306142d488470a621b0c8dc4005832223dc0df80050036032411e83ef0b5a166c2208be51436307c616840d111506fe11e800911ee001400d85ad0ac20cbc0c888f7000a006c2b08441047a0cd433a90651f79033e9c181bf0a7a00440c0821f019d0cbe27d80ac800b00140c8c7bd06960f3c11e8191065e2ed45cd8725273a2eb475d827116b50cbe3de83cf047a00240c8832f074e0f3c11e819115de2b4c392939d15ce4f9455b432f93de270c50983eb04060cbc506419191ee08f400483e3079e1ef400d85ad032227bc5638b9b0b3a15a6204888a832316b40c883a700120f8c56984090b3106462cd819113f50f3e47b823d00121ef41dfc01b072b231c2b2432f867a283442a80ed0e4a4bcc07594210cf646bc4fd42cda0fa279a161c255283108d62b0891e837316b41ca41758cda1fca074c29928d64324074412582120502064c23d0011031e2cd8347019217dc0928175018e002459f819188124c5a0bac0c7068e03240048b18818f0cec0ba9341068e0cec0ba80c9076e05fc0dc85670ac2031c6439455014a30e2063c1b9018e064419d80c9063a0d1c0bf812508224c5c2b085b51425064619d84e902eb166c1a380c9024a104419d817f018e06440dc856102ea0c7498b8aee82eb0d1c064817f0ac2049420885ad0676074c1fa81751fad06e61a380c902fe16b42dc881720be3f5c063c34701920494208817f067606440dc831d0ac214ec06383bf175906e620885ad059e16e40d98821193e2ea20c8d415067505d642b886120b21d8411880d9a0b2081411982470469032619d831d047a036419d81b9019241cc58c87730dae16f427981090d7d03260c8823d01b20cec0dc859b03060b0c0ba801b0b5a03242b285690b75032640b882120be1f74828840701910b0e19d89c9162613ec203910104ae2c720c8c23d01b20cec0dc84e9162a273c05885ad26c6006a06cc1b901b205d40c8833b20e6165c84a419197820f3c5d54175867606e40c1825681b30cec0dc83b703060ffc0ba934701a603640c88c83013207fa0bac33b03724d042d7818309d2095c00d8175058615840588a12858716bc2dc881520b206a66868c1082eb27ac0d48ba8819b15942dd84fb1425031e5da8561176d018608f859d081616bc82889510fa61f5482c87750b7e08cca348061029a0334063817501ea1d6c3b441b9865e06e411e8b1883730cbc562832f03720b0c5df421587ea1dd482f8d17042906e619782cd067606e42c99333176a0edc2b0856d176e1ab45d8459393de))) (q (q (ReplayFast.packedGroup 6 0xfbc20885af040a105c156866d1fae009499a885710be1ebc9ee92d90e8a0bec07982810d2d055e0028a3b14c229a452981458bda3f5a094c7c107921ec415582fd01da31ea056c3ed068e094c9378f47015903c61cf83fa81b3100410482d905a209ac10e85e102ad02b6961947880eb01d427b805d82d605bc577400f80ba089406c808500ba0cec5398395152202b40078c4b14f60e6c67540d9810a0174541808500ba03c406c822481e30cec53940d980ba021405685af07c6043453d40ad80ba02140f040a98752293204bc097001228f202ec005028a001a00ec1f903fa02640c44007800a4c9406c80070b5e02b42ce801d00ba064405482690b7102a6056801d00ba001c06c82030236205440b81750eea04a41fa82150822091c078405d803a036400385af015a1674002851702ea16ec1fa80a90f021e143ba905f0f3e500c837870d17b225740b186b10cce19a434a84110a6a0ae4230824102fe1bfc3298b7b0a1a1abc02e8bf682ff257482f906f0eea500c1fa83b717ee01745bd4175902a4164054c1a90599007606c80070b5e02b42ce801d02fe14ec0ba80a90e5e16ea00ec0d9000e02b42ce80a902fe304400e943482ff046c056800701b22f644ae82b101e1036614a80ad000e16bc0bf811b033a036412c80a5037e06441398561285205d4603427392fa08fc5f241bf88160f9c2d7859d05ea0e6c0df40d9800e067420580ad07ce16bc2ce817f03a6046c28b8273098e0a5c21387d30faa41643ba80d90b7d0a5e20583e704060a5c11f90e511561f5214bcbe706d22f4a139c17f04b31f942d784f512da08fa0cec97b0159001e3de8b3f0f7a0014003832904b206740564259800a02b41f3859d04060a5c12c8b230f7e1024872808f05c625443e987d50fb2199c3588163048e1e7c15c85351616118434a86690482017459883b70686194c874405d84060c541a783570f460a9415482af00ba09cc2fc4297889a50d40cf8b3116462c2c14b8b3884b31f3c2ce82cf1f6d001e0029325000a096459f800504b202b4003819d833a16b40ba8b4b28522cc20cecb231696067487242cf8b5a2d32003c0ad000a0964591800721ca2cc416787d4800f10242ce8005068e43944a882e30faa058c358800724790b3e1db85de856330a42b38c2e837f16740df82b1059d0b3661684c7185d0b1e81b875c853705040bb823581921d5a056c005015a051619685d4815b0014056852101ba323c200821d217a058c11a8b3f028a2fda11ac0ad000a0374200821d02ee32cc2cb85d7040e08d41f480c90052040c0a184f31b7d08d60568005217a16dc647852105362cc2056caed015a0b1c2cd85af07c60a5456883c10ff2064411a8afe858f1ef455240ad95ba02b414a8175046b102c4678d0d15c902b600280ad154905162d78c2d046a0514617819118510a6e5918b4b283e2ce204dc7ab0136082a14ad325000908562d1821484f30f6418542498b3e0d72119c5d3004d08862b98570843f167c18d41e983a607a20dbc43d179d05fe15f8004812f0d1c04b4175868e05fa0afc15f0c49032606a8248810b074c042405f881a0e4201fc3d9007d00ee01d805e815b0c84004400f882e02b2002c00f082e00141dc80ad8e4a182a002c00501922efa002c1b702ea0324007821f04f203240ba821f2852003c1c480c902ea087c1dc85af000a031c1198ac9015a08d427a816311022b0a10fc0c7157a003c10f89e70a5e4ce421e421f818e241c007811b07121c945d292f30ac20cac078843c82eb087c064c00f09d205d4064800f000a088431c8294844327547eb8857044241646868a0c852b2a9c1d385ad07122d4213cc389077d05d60ba800f01921584110c389003505d60db800f071205d406483be82eb03240ba8220849b3f547f2851f1c650886063801b0b5a159440b905f04424df41664221852a26fa0d7c44903fd032600784e9019105d61c4800e8193003c1c48221035e05d40078005018e0934a1485af019209e40128c3e84f3159c7eb885720b2343460d424d84662c0c2b380c915ed08ce2b6856101922be2110c1af02ea003c00282210e4a4bcc19582330ac22c3467b8b2484672c3c67b8b2684432aa42b08aa6835f003c1c480c7000a003c0ba82210bc616bc1dc872525e60cac21e8411035e09e49b78d0084432ccc2b08389166905d6007838902e906fe2d786a10b7106e61dc81fc82eb003c2748174836f13a400741758cb2003c00280c7019205d40db8fd710ba1ff414d85830b5a2aa45a886d10a4506de4528aa282eb2cd459981b9165d03261dc8881014a2d540fe815503a1003e064800f1765047e2d685af1681003e0648005167e16bc00780b11421003e06380c917ee003c08f8c2f072a30b40c291b1018620ac5bd411f982201345fb8c2d0e5a1ae442e87b516f601861f5825500c1032608f81b701920fa420585af0b3227b2064c1bf001e047c0638ba30b3603240ba8bbf0d7239c45d540c9818e047c5d181b70b5e003c0648bbb028a2efa0dfc0c707d206dc2d7811f17462f040868baa82eb061467081752362118c0698716836f001408f8b18832311ec28882fe82eb06142858221236207e40fb83cd01a6026416f40c9830a142c06491b0828b32f42b6814510c1047e08f80c7000a003c0db859b1662) (ReplayFast.packedGroup 6 0x1f5482f810f005a06da087c005040a32f45f58349049d01fe69e807e821b2e9c65e8bc48217001415e8b8481e3436c08c40d9800a2e9c4568bc480d30b2c03480d9024612847fd40d9895a285a06bc0050a363112011c0052889005e03c92eb000a01e421f801f003601e41dc87070c5a10041048023085e036400b850501ae42842c480f103820f840dc40f192c61aac1ef82ed0aae1aa453a86fe802f007c00d807907721c1c316871b002e03c40869170804701e400f801b077218b4200802307aa043c282810b01af1c1c06b86bb0e2e4ec439d410f87721c1c316871b021e035c982926c821f18b4200870700461b841ea8712821b100410487070dc2005c355410ba61a49b201ccebd1d52393c76381d700723b3203cc01f00361b7400f801b00f2175c0878ce50e2e1cac0144079803e006c36e801f003601e40858465044616242ab934f09be100410e81ed20a60714058410b803e006c2eb8401045e1c5c2ae9379269e10a424180ea81e310042c485130ede0daa075c18102ee0bca00fc005003e4d6c0958005003e4d6c50f401f9f06001460484e9003d03360028255042619d475040c7800a2e2a00fc025003e08f40028b4f000a0fbc2d8810d184502161d489e2803f3e0c0028085003e06dc4fe80c3800a04aa00fc4e9003e172400280851811007e0028085003e04ac058401f800a281c59b8bfd07d2267c00f40859f060212054c66d177d02160028be901520214204919510aa067c07680bd283e1ce43e987af0f76202c36590ed0cf645740028c45217a2f0a05ec005184502a605e80a9018e3e0c0028185083e0fbc63c8b29217a4d9458f833501860ab43368d3b07420d5464d82c0818f02f40548f83017f001463c8b530d72167c45883a9162102f67c1800517d202a47c185b107de406c058c005143d02a67c18084814f19b45d94097a5d62842047c00517d102162748024805f00146224025800a30c200fc40927824a1a007c5b120350026002843e800f417c3ba83f518ea41bc9e188ab018a181422f4005800a0cec00480c708364a7c15a90b1239e1a341db86db0dca4a7408a832524164f4c0fe4005801e001c002802f003e00243fb85ad004a001c08b8a9f139611d4595402f801e001c0028009000e00940428b31021629ca012c7f7003e102c2d680070b360fa44458a02800b02140028a72803f001c012801f165a00240428a6f022e001200fc00f000e00942cd85af140213ec31c85bb174220543fb90591a1a2fba004c00f010a001c004801f005e10f404b80050fee077c4e9402f800e10f400f80bf000e10f400f802f0fee001c21e801f0812233c6868a0a805f16bc063800514aa11144d5401f801e00940038009167e001c21e80250d09001e0428007047a029a003c0a70f7a023c00380a7004a007c05484470162006c3fb802f066a13eca1c40b18b3a16b411985ba8153001c4d9401f811e001c00f89a1145213ec204859b262e44043fb8a26811f001c0128a82800f029c05480cd0406166c002811707c6009400387f70b5a02c44fc840921ca0f0487e88a1011e25443e987d50d6e1ad41aa834f0cd205c40b287bb0f4602f4157805f0a8609da066c025000e00143fb859b022e0f8c2d6801f15a215a44e040a9814e02a41018025000e00143fb83ef0b36045c2d68a1109f62f644ae85bb08b2205440b866b0cd21eec3ba905f062a51e4338870b02e205941a780c50d6a3044206805f04ee1b3c0da86908153009400f8aec814f003c05385ad0b3602a41f1801f019a274c07580b18b3602c2075caa1080e222a066c5ad0b3603c405440b1888e0652054c0250152003c3fb800514ae26bc31c8a3e8153003c0128b3f0b36284427d81271821007e0078085003e029e053801a803f16b400f80cd01521f84054801f019a02c4042859b134e18041ce89ac8153007c06680b10fee02142cd85ad046616ec41087dd01520ef200fc0b1003e0014042823312ea290200fc01f003616b4075808501620f8c1a3859b023e274c27d85bb102e208482f87dd0e16290422186b11646211c0af8168823f166c00f801b0b5a02c4078c3e3081604344458a0a81d7029c00d85ad0162166c1ca8b4b08160f8c40f40b1801e02c401281bd019b179400240b1804a06f40588347004a00142cd8a11019a473c85881690dca057c42340cd967e16d45ec40b1804a166c053811f0162029c066801a816300941a3872e814f029c00f8004804b4ce40f4814523d605142208025003e006c2d680b1028a00241a384170b3603ac27d872518961b2c283845b0bf611643348a65068e141c2d685bb102a205c3dd8129144a03c45164129a0be1c2c35a8775062a51e410b817102ca0d3c062805f14f503ae058814500120d1c01283f9082e26a44d0850704061c9462580eb135a2694365867b067a09c41cf81292225055e2068276828b0094058800f003e006c2d68145147626a42cd84fb0b76205482c8d0d14c1051605881450a5e29020a2c00f136502c69848025804a11040128005016228a45298d0723d626a2058c02523d6001452c80250012001406385070cda3f5c1568857028a31c4058858525b228b20a2c9a104064b644d640258e4a105c22d85fb071200140638157004a295451e8a77028a29b2012c00521ee19ec520800514b2)) (q (ReplayFast.packedGroup 6 0xe400c811b057e1ef4163804f00aa0464068864b27ce077c0f482250466085c067819c80ab06fc1658169059e0aa40678144809f012c035804f058e0ff400c80c9275a1bc40fe81ff02f201f402a86e306ee43bc2f882f880ab0ca400c804b03fa212416c88b5018d013e035804b00320b1c0278f1d1dc6355477982a1094e0612027c06b058e0d1c194804b0032074c22b8ee31aaa00043c98ebb02be42bc382404b8192161c106809f040e026405280390032012c03583fd04fe320c1ba837905a21ac428a840505c60092025c09f040e0264052801d00720064064804b017e09fc64183fd06f21bc4768404ba64a081c0528039003a02fc163890300320264064827f07fa027c6418d13059a0d341bc86b10a2a0b8a00ec0190192012c46b804f013e161c7c4851300d6007424086df0abd013e00c81fd009700640648717013e012c035818703fd012e064801903821c5c04f80db0376026c0a5814101ae04240ff8051009e0ba426890c3241e012a01cc32d07f2006420b84388033006401c83b7077202fc01ec5d7040e0374200829b0439006606481d3003207040f881ef0e2e06ec10580390136052c0a080d7021200f486b8263278e012c37b865708ae13447e78fa31f5a3f4c7158fc30c0e146c39b404b82321b040c2403d83e206ec0e081ef00961b749034019803200e61db806a803300f401c80c903ee006424184d709be035c0c480eb0b56025200cc03903ee006427f855925fa144c3988055028e0ba4098824a828f134490781258232042a02ac5590a26157402a820b024a0a3202ac5590b1232cc2c8858f25fa07dc0818b5526d60ff41b28313261d012e105802905d2437c02a4019828e006402541478072035c0fb8f490ab24bf4027819b0b1232ca06bc48309be1992025c0390192012c014804f03ed012e660803d0a26012c0bd81770b56156426b8594809700e40fb403d807203240a5814901b603740818029198207dc289817b0b56139201cc0c9014a02642c38f890a2601ac14583c100720c042ad861f018d00e605280c90b0e3e2404c91c3013e144c3a4806b26ae0f3417382790a6a156c7d18fc301ae38aa00ec0c9013e1c5c103801d0b5600e406485870a26027c38b855909ae025201cc0c9013e1c5c2c385130ab2429c064809f0e2e00742c385130ab207e410385ab013233042ca803d09c60c7c1d380c90b0e0f040a380390d66012c0c243c18bfa3392025c7a71d8500e6064809f0e2e012c937927f0071051e06485870a26027c38b80991982081c0a383c1060200f49ab8749286100f6289803c878303242c38513013e1c5c04c8cc1040e0f049ab803d82f600f42d5854f0ab10f061e6911085bf07c416f42cd83be0bcc15482cd0ac618821dfc3e926310ea605e83a3018d0e9e04c90c287430f2c34e43978982011c23641e583ca0d2a12ec51d04ba434c1974395894642743ef4007800e1f32002c00518f101ae002806a804f00140134391800a0e5a1b5c0051535056e002815a86bb00144cf435b800a5122109c00504250d5600290aa86a700148e3434d800a46421a5c00519d90d260028a0e868700145cf433b800a29aa197c0050ae90c960028578864300142bd431b800a312218ac00515d50c2e0028c1c85ff001460b42fd800a2d4a17dc00515310bd60028c2485e7001461a42d7800a2faa167c00518810b360028c36859700145a442c1800a2aaa15ac00516790ac60028b36855f00145a142ab800a2a22154c00518550a960028ba6852f00145034295800a2ff2140c005150109ee0028a3684ef00144f84273800a2eba134c005163d096e0028bc284b300145dc423f800a2f12119c00511fd08be0028a50844b00145c74223800a2dba10bc00516c908260028b5c83d3001458841e1800a2de20efc00516fd07160028af2837f001457d41bd800a2b8a0dcc005138906a60028b8c833b001455c4195800a278a0c2c0051709060600289b882ff001456b4175800a2f7a0b4c00512f1057e0028c3c829f001450c4145800a2f8a096c005177901fe03f90608257355412d8f16817302e409694228253038c90c4127956a032c5ac41238e46048c20d871c82471a9c9ae411f879649aa08bc073090903ce0028ed91a8239440fe81dd004d03466a08edb095e3b6205fc005186202b600287bd264202b45718c0f166e2fd44cf85e6815b001499087bd2892046c05680d1264a02fa068c00507d22c1c555899915d502fe00291c7017e0e7459e82d5175d02fe00285d9016a2c7a056c7bd2642046c05f8115000a0afc8e3944900d6046c05680b528860c541e240b58b460fa488f913f0fe23e5c3e987d50d6a1adc33487af048e1dd4a01816502e20d3c3e480b501a21d5426d87a1084203cc33e827a815b0014a1485a3167a2d4c1ce833d029e39c435880ac822b0014580410f800a2d3a05fc00518f251240878aab15ae2b2c33680bf055a32541a68cae821f001463c85a3262e2c7c5e38b9f1232033a086c0051811033e2d8823e817f08141a440859caa15240004017800a00b400f801b019e275c00b8a0713e2102c002801f003602144568caf25ca2882042c005010900b60118f830049008e7c18005003e006c00b8023019e1b749b18c790026109c3ea905f021a00b405f8b36821b0014086402d884e) (ReplayFast.packedGroup 6 0x88a008c0ff1775003e39188770e464bc439183e9081243943e98a15168a4164077800f045a041400d400b8b4616c4205820507d2004421392170b1a0b8c3e987d50cd241641238775046231d40d881ab016600d4005815906fe143c00782b3099e1e8c3d986a5069e0cfa03cc7ff00f104be1f4840b243e518a092c05300ad042e2358e6708d10426392815b003202c2081c3e907e60962050c0a1052a0f9c0de40a187c60fb40e2408b8236040c12d407d81320b7a03dc07b011601f40508d84820f19b45ac41038162032c08a40ff942a032c57a40758c66479202ec07500ba2b62076c5a524ed02ee076844101c223dc01293630176009c1a680f3821a03c61d588ad005d03b61c480e1021a23dc013823d01da00941a68d6081db23dc11e80e102fe0c541dd819d278e4a02075c7bd016103863de80ce81bf06dc0bf938d05ad034628d83948193145408a943d021900e610985150db2218c3ee80388143022c2498d92811701ec03e84a90922361a03ec4ad0956125203dc65f271212bc24c900a80a716242e2404b87964e6200ec61b003900fe09991fb0b9a47fa01ec03d01a200f405080c7065a009401e813f027204cc0358053009634143ea8775065200141d78133027e0454485940302c600fc8fd919f0a2a0dcc017403f8652001408a806b026604e428a802f11621ac46b6807307fa22c47cb86b10cce14d401f84b50895014e1fe80c91966087413e807323f5012e0758026807b03ac013932101c203b4196832901d6012c03d807d06da058c1fe87bd010200f422b86f718e61c740298657241e0f5430a82ed027a057c3c8808b28de352201ec32d065203b40b1807b0f7a020407580e1009601f41b6803d050a0af2040c1df033a001490b403d8f7a0384076832d065203ac025807b00fa0db41cd8163010242bc24182bd021608940ef81e90ad616c401e8d1c810303b403d80eb04de0cb4070804b00fa0db41fe815f02323bbc968813d05da0f541ee810709b214aa03ec7bd06aa350476c81dd1ca2037c0e590bf0612120c0af8457118501ee07080ed00f60db413082db19661ffc075832d0f7a0ae403e81cb01e101f6181837080f732cc07080ed019209f402585410ffe03ac196808101e201ec03e87bd024a072c22b837081e30d54079408181ba03b406480e104fa040c0a18cb30b1616240be8da70ffe32c41fe804b01d60ca407880ff070e0204857930f09e1020604084dd020e0f54176836b275a042c1108e871bbe39b46ac82f7042d041e39086ed0e3d03c607680c901c209f4659804b0a821ffc075807b00fa1ef4092845706e208a2076c0e107fa4bd40a581cf01c20ff402580eb01da0dbc078813d0d8e0df429a83d3216a31f48ba91bc81e3012c1b780f107fa03ac363837d2182072c840906081e30ff463e810707a6050c363917c81db052c0e780e1009603ac07682d905b64aac130825f01e2050c083823502ba072c15c824127da0b742ab40f181d60ca428081090a02012c37b87bd057208a40af93ed05ba0462076c3fd009603ac19480ed0a021d742d581090dee1bcc3de837d0452057c1ed80f0821321240a340ed81d60ca407685cb2506051a076c3fd01d61bcc1be83d3068231f4a0d8229038e120c27740e181d60cb403587ff0a0219e4070404b81d60cb427f804b00d61ffc33c802701c3065c1dd81ce809704c41fe84ff019203ac194832d00960b6409787bd018e4a0c45a82bd0dde1174114836b1c9a34cc1488e4a809713fc0a181070206063c0258163021203b41aa80db217e05141b68169082a077c0f080e103d105a613d921705550516728836b285608ac67c404b821205a40e7833b045e051402541698212051c37b8149099650ac273836b1cbe395c3498e5a829719bc0a581d503c639620a5cd4903b234ca0a4c1cb2836144c81141479c32355478b8ebb03c60cec117814584e20a020a0d47f0b12140c29b85ca826f1bac8b841318a064602084d0af28ee132a075d3210031036e1a9817508220aba06bc58b0b8903569a785c481a304fc8c040c1856e035406084d505d5033633688d080ab19b41f98407074a4c62008c40b243e3462004c08f0012031c193825b01860434008832701990026047832b001206541a4839f0bee0a5a004c05500120c9ca0e405586560c9c0754009886e0ed4004401186560c9c06884370862056c0758413076a09dc1f98195026e094c13282671c020a5c00885e103720ee41a2834903020f7c3db805481a30c9c10980db02b60c9c068843502124cec92d92cd01ae0822084ce0124b64b3499d94750326341c0ce40db864e0cac06d80eb8cda09da06dc0d106560654193925b259a4cec06bd4750325034619580cf818602c205fcb6716fa50a4558409b8cda2b1204ac66d1631015619e816b06b1013e0ce85df0411012e1aa8eaa807b08bc0d281e8807302f48268024803b0144870401980720074027803d017e4c9402a804f009600648578287058e19046b5815e8033026c01c8055009e012c00c8095019e05040638d5f0716195c953863f0be1033e064810302f207fa04dc04f009600640a481af029502561548145030a324c1854055809600640648054809f012c00c80c900d6013c02ac38f09fe22040bc818708fa0a9c100404f80d6323c194804b003a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c7d480bb1f7501f67ce80cf1f3101e600b807903e6169c21483cd218e04ec069805300f901e600b81f3218e010403c81f1003e0394985801b015611fc25c9144818f08ec1e98239013e04d407c805302c1028632593150525020e32a878f0102004c7cf4017802e02c400c83b7021a031c00b80b1076e01ac92d944704b5005e08d80170772009200bc017010602f200bc0b10186005a041c41f01620e6c09f835b01860ef405087d3000a416400d8d0d0582020c158413f83e24652041c0c7073602c4041833d077a1f643cf87d520be1dd43e984071f2e0b84a018c7510fe1f2432e817102ca031413a82a28243121c192411f890e0c82007c4a5001d0466327800e8223129c00741058946003a044c089001d03ce27c800e81df128400740e1893e003a06fc4ab001d03762b5800e81b7126c00740d98932003a067c497001d0326247800e8183123400740bb8916003a05ac4af001d023e256800e810312a4007403f827e00fa03ac40b2901013e20f80ac802f107c00b404d8c7e0412016c06300e900a608d802c804718541cb4013893a003a002cde30026001402780b1004e013408a80cb0a2a50f2002c0bb009e004c05880050dba461c0cf80290712008c0508353084e1f4c82c810f045a03bc9b1808e800b02ec0278013016200a41c486dd26c6001402680a1084e1f4c3ea90590eea417c06f808101de0ac465e82fc81030014040819f045a0ad4158941f05f902062ae8cf908e2003c27c815d21650136014801301620e240169363009a0664811800f0a0a13e40ae8ec2809b084c33a83351d9100be08183530eca00ba009d363009a00643de804f000a00a436e80270192004c079404f87120092026c08f005202041c487bd009e036c1ae804d021a0e24014835d049d013606c804d016902061c487bd01b600a417f81df055e05d412c8295040a0cf495a404f80520e241dd835d00d63af2014c04f00520edc6f193ed0dba020406093cf0f7a043c3de835307d20e6c21287d520be033c36c866701c200f406e82e9023e098430640e18faa417c01740cf87d215f42cf87ef05f6068c17a402f842618a401740c19bc604546f1804f0f7a0d6c040838900520fa41a9839b084a1f4c36e80010a7603043f883230d621bdc9b183e702ba3b1c76682470c5617fc34f82370cd23e5a060cde3009e1ef41c4802901020d4c1cd841b02ba3b4437b87151d8e3b2c3478f9681030e246f18024809f378c06740299bc6033c36e80c10e321c841e5802907a60de437886c706ea4d8c3de804f0712020400792ab02ba075a060c02927da1b7418386c50e7d013e1c48de3009e00a412b88f70dba0bfc0fa81c502ea0d6c06d93c702ba077c1388f591eca0e04060801904b103061fa843320f9013e6f1838911ee00a412b80db03ea006406093c702ba0fa421387d50592013c1398c93068503060fa817f062a4f1c0ae8c93033900a66f18029019e06446f18029019e1ef436e811127da0c1c040c6dd0f32052467c4029a6c6058c6f1838901c205dc0af81691bc6020407080cf0052003c36e93cf06e21cc46598de30cea084c090402982d6378c0408389005219d408c40298712378c0b1808101c21b748748177031a05f41ff873102d214140b5800f27da08d406e80c10bde00a49948483060e47b48bd8d6a82ef043c012840b242e04520b5c38902b905a61c4815d0dba05a40b593ed060e43a40408de3071205e40bb80e10cce4c3c35981a903be036c2d041798c3a05de1aa8f8b1f221a547c7416b82d202046f1838902ba0d547c941699bc60384040815f27da1b740b4872107a60f2ca1982510bea0b4a0b4c6f11bc64fb41c483070c22185c0ae8c7702330d541098f908103378c0af800f02c64fb41c486dd0a76060c06787bd01b604640b581c30de205dc183861502ba02040b48539119a0bfc90b831482ef1c849ba83d3079605e4a1980fd04a105ae6f180cf1f124fb436e86ff0d8a4854183825103f601a208ccde3019e00640c5815f001e4fb436e82130e6219d409086ff0d8a0c1c39083d52406076c240875303da0462090c3890dba1bc4090872107a60e82090c4dd02ba04820b4c6351ad21274407415fa7da1b74634832307a60f2c18394330df50576198803d066d05660ad80b0829f2d645bd87671615052e30b8660810b02144334087810e003a0a3cb7d156205cc5b3413183fe073c01340ff83ee03fa034c069099a003a096cec91d8e1a5476141219f423eac2458fbc820f01cc26b80ed090902d61f48ac504d209cc104840b0406168c08d83a31c82109435887d5020e02d415241078eea500c0b183b7063a0dec11f8ca9042a0932082c4b721dd032e061810c80bb074c02e407b899601ec00740118232003e00785f702be1ca4008813125b604140cb8e1880231c941dc801102421bf2008c12d0196004430986570bd240b2008c12d0e4a4bcc1dc8131028e10ec19592b10022039c33a8db51b6236dc6d6829d020d051e39280cb22a24bcc2809309066504b69ac80cb82622bd40a3814f025a1c9468487790f5a032c1c883f125e606141618008828f1c9497981458bee01aa096c109025904c60af930b0e52003e6148131001e057a098cbe10436057a082c163243a0c4207fc14b004d00d601a83af075a0a5201ac1df0756) (ReplayFast.packedGroup 6 0x3c8004075820e365a004c01724720022030c061140601d42fb8a1080eb282c04b89c100c2280c05489d310e202c40028a1d05aa16c40d989ed09a6179c03a89f90736058c9738122812f02a44e980ad1415018604b802707de02a44e98205016200147c18a0b143a270419e840f036616c42d183691422105c393935125b61b2c1fc8a1b13da419435c850902e61c3c42b885d10c21eec40081530f921f343da87610732153405b82ad06be018410c80370eb1025e05489d3016200145058a1d0b621f0c4e080a7012d02a605887230151029e05889c10192274c8ca88550962029c4f640c9938202b61f480050036007c2d88811004d02a643b80b0814f02a405382c9138102a62038a0a814f3e0c058409f9d02150c80e409b822a3584065407986f6154c0984077826a0e4c2a5406d81b2033c05d8d3f1d8e329c75f406ba1b65102033c3850001017602e80d9001e3fc202ecd8901763602027c0c9202900f631b8066805f137481c4017805e140433c804f00ba0014036803d002e01e45db8c3315e21d0c3be8863009e00f4002806d20fa2eda02ec04f000a01e46218aff000a057c0278623002e209c4854055811e0264878902e809f14ec0af801703a6072c02a81a5007a19d402780a71cb9013e01e804f0cea01ac29d815f002e074c0e5807700aa069402e8e5c80d702b4017405da8c61e043ba809b27e202a2027c079007a01b400b8055009e01dc066805d158a2b64558806b15dd0176036801700ba06942d894812806103c3bb809f0ffa087c60940cda8c607243c083af07561dd45578c9716d9027e00b806d007a2b645d083f100ee2fbc5fc910723524d2a02ac15f00da2cfc04f8054815b169c8c1813d08a1015603b801702be00f40178b4b0b3e3e0c56280551541027e00b815f013e02b40b68077169502b6066815f007a02b2066c017075e3e1c1de40ad819a2c2204fc15f00da2cfa03bd0a5005d00fe0068484802f00bc9a1802700ee005c04f802e802f00fc0178027002e1bdc9784017805e01b40ae80170a0219e4034831719c5029685380570ab101de01f802f004e0294280802f0b96057c01580770dee01a49778468814b00fc01780270a0602942e580d701d200bc28180a5007a32a430a84610c3601ec853839b00da0edc05680a7004203f2074c15f005e140c05285cb00ee11bc06b4077853201dc06bc6f700d1026607780df1ff900fe0178027007e026404fc0a50281026603c803d005e01b40ae81450cf202640fe813101d2067c092814b116a00f40af806d029d026601780d700da00f40998139013e026415d907f0b0e1c5c1878305028607e2074c1310e6201a201fc02702be00f401f813903fa01e4074403f804e03ec052803e828709fc2018488807f00bc01f917281f7009c036802f02ba057c0fe81310532055407d85010285057e0368149847a05720a2c501005d029e036803d014d04fe6a480cf1a89040e818808f2049004e0098fff204a03bc6cb401380263fe406f8d808027004c0078d9081c3352c0818d4881a73bcc78b800f1aa9020e0a485c101c2020a043c0dd010e07aa060c7bd021e068c05e407d81a601f406081051f4d04ee762853f1d8104b60438d54823f0d4471e41079b3604146c040c789be031a081c1051a8503e66cb8d9b019e3622063d0a709ba0c7a00fc01f003502fe90d84ea8173051c02886448143011c23588df0bba041a04ac5191972426c08f406780ce0e3440240839dd6057c7864079a68600ba036c02f0a024542035c3f304aa0eb40b786b906c2087a01cc3f7076617aa017c145005e00e43de82ae80730ea401e802f0072167c3de809506a60efa017c145004a051401e8039044e145c1d4802e8073001401c404f87ea0fcc5624039828a1ef4035803d020600e418e82f305ea06a41d1802e807305143de8355009e01ac01e8cb10071013e17d82f305fa072418d4039804e00e4012402b8772005e00b81f103e6028405c802b0472031c11d806d24524c9c1e583d50832011c020815d028e23dc26f82e5090a19dc096402b817202fc0238469076e00ac03c801703e207cc637804f0106021437692d68107020c00d40bf802e07cc05f85350de64b5a05fc0b9014200ac0f981490de62d2c70a84bc8173005c0f981d301421c8c2e58f1d1e2e386425f834b1de502860158079002e07c40f983b70dee1bbc2e3934f2426021400d80c7010702b45a0402b82760014015804f002e07c446f85a522e6171c00d86ed0109013e023801700e6174497780aa8057001409d8079002e013c0a3802b00e6190c62f80d7017213b2027c00500f207c40f992130dea14d41db86ef010a006c0278c3315e2256c5fd402b800a04ec03c801703e2051c039864b090a1774015809f0a0245cc07c803f009e19e41358083017d00ae0a391790002006c09f80e109be00ac2a181051ca500ae03980ab005645e4000864b1cb2379c75980a11b6606ac0d880b3048a1af40334147828e3be478680bb1dd503860b080e1020a3c020b0cee901023b9a0afc0131e05052678b8ef3020a3c72085c0470215051e0a380cf020a3b920a3cef701823ba209fcf0d0a86396a09dc42d002d04d6a3f84fd0d9103f60a38b6716e209245be40f981320294280917300a64b3c2c380fd08e503962c585c681a7)) (q (ReplayFast.packedGroup 6 0xec6ce806799d2135c294403b9b2a02046c7808b0c9a334401d8f1f239a34dc86b8d5b09ae0194325857f004214ac00d8d2f01ba024a032c4d7239a03b402ec73101fd00ee34f8d950102363c3268cd121ae356c02e8517018a372c010803b1a5e017e26b852a80bb435c6ad8d950e6234bc28e81190075015e7768057011e02d4668902100ba135c07687310da5017666884d70afe14ac3694057811e02d4326808b2042015c32583c71efa137c26e8df5004e435c819801f1e9633243ca879b21a200c43a8876d011a0afc0738dd080af02d4047902119a2435c7a5829f00ae03146e44057a1ae3d2c18b8dd109be1cc46fa8ce91c7e02340489034809f022c05740498116006a022c075012e40c40888ffe808701747ff804f1b2d010600380ae8073038401c80b502223ba201ccf0d001e3baa014c13f016a036c77b40238c7618f407d40178c7617742f4801701d602f41dc80e501fa11e401184f101e24eb40948028806f01bc14c80aa804703ac1dc80bd08f218ec2ee85e9002e0ee40ff92af03fa02f407284f101e24eb40248022805348a4011c03900964d3200ec20f05dd001e01b8007003a02dc0298023005212ec3758556804700dc003801d0136022c0559353008a020c0458053014a02dc011802b0de20dec00c8e9b008238c47ee805f1fc1010674d837b00821cf45b540418e9a047a01bc01d00de01cc04e85590b1202c43a78146800f0074015808b03a600dc0518041008a010c0fc805700ca38bc7168e330aaa001c0828e3480cb14ec0328ed301a23b62032c0650aaa17f47ec40659db63b54003c551000d015e0158037008607e402080a3008a0074045853b03a6015c2a890a70aaa001c032807100ce01dc05440ad817a1c02054c57711c21e344018f0d0a360cba03bc35101a20a74886878d0f8e3acc098800080cf01c47758ee90fd6019c75640719c1e38340828e0680cb019470d8e1f020a3872032ce971d3e034474e40078c7e01dc9078657024a001c05e83d1198233ec19c4057808a3a640218e09003a015c93d8ee50c1e3abc77b828f0a36054447040578056028c05c4037803a022c05584c30051008e04580c50192142c3748711023602b4055401d8116007406486e924cd0076331808b12b23a6400e808b12b200ac76a401d8046022c4ac8ef9003a008c0458959008e00ac29d81d30c060a7401b927103f212fc09080530ff6015c41780650c5e3f7a01bc08b12b207b42ac8053097e1cc200ec0230116256402381d3201e007471c81ed0ab239fc02984bf24ce0c5c83580711b9a404c01b8f70803b022c4ac8023201e011c015816324e212fc00e90090d2a4042032cf731c463cc488690d30241017e28e835718090076064805f003a014c0328069011607b42ac807300524d4a01bc03707061f9a032c0b70dd6035402f81ed019200749cf93ac80bf02dc02f86f10192035c054806482630e141d84065813600a4041405f80be035c01581f9019202a404580530e6602dc1bd8065008a1bfc2aa8c6a80cb1bac032855680bf035c05b805300be1bac2ab84bb2759017e064809b01ae02a404180d7005607e406480a9098a155437f805f1259035e06480d721be50ac0ff86f7016d035e0ff80d7016d04be00b8338824b184c07b86fc800f331400340838106001a085c10b000d048e0e6800681430284003411ba456001a08acd29000d044e87a800681cb0394003410fa292001a076c0ed000d04368c0800681ab03540034109a28a001a083c455000d014e029800681fb4c2c00340fb86ce001a079c5c3000d03c6816800681df4b6c00340eba2a2001a074d2d7000d033699780068197213400340c98cf2001a062c5a5000d030e27e800681831c8c00340bd8e52001a05bc5cb000d02c62e380068137171400340958b82001a045d321000d022606f902e810f1404003407789ae46ea02fc6110c321bfa01ac555002100a603b8006804b230401293ff1a7100960f181dd1bf900660798060802313240084009a8fe001e00c81d30012001c0588017018200142e74019804e001c0588019000e19d410980b1002e3b2200ac0171da1002e428800d210d00260758007802a009c0048007016e0452004c0070212084c33a811b0422022c07380091b8d001e003811b004a05d411e800a804b046c005841d05e24e7400382ff002a0aac065834702b6077c1ae814904e23d6441c86f30dee50047b187b91ebe022493780951eb5001e061810d017a001408d8015004e007c08a83e7073a472c3ea877520be1f4c3dd8407067a080c00d906f2786341ca018c75048e1e8c334817102ca031400382b30e6a0dfc2ed81b50d9e202a003c77518ea0314a01816502e2417c83786b70d6a168c3dd833d0406017c0ab85470d9e15140034015802a089c06440158052009408d8005003600540d380bc802b030c0148035077a046c002801b01961f5c3b88015010e02f4087840709661b2c876809b01e216a4340868704da14d4299846102250326014811b0015005608d80290016465400281d311f2309c00a8854816f4bac01440ad83da41ea014c11b0e4a0562005c0b10186001400d8029022a0094086800b021d00a605880c30052009c002801b004a04bc087400b86d2341c00540a98c361b9a053c66305d2186c8e84097816a) (ReplayFast.packedGroup 5 0x2604380af1d1234e400780b51cfa3a344258025004d000600480011a7d002605a80c11f85000601a808b0002028c00c4001805600040118077001249bc749802b0116008c93884b5006a13cc084800100ae043c06580c90632114c053801c801300ac011800100123af403a866300f100d601180530002011c01580c30069014e02384bf1d85011e01580010046014c02a8faf1f6200d4067804708d63e942ee811680ab0154011805880ab000403e84dd09be014c000807d022e189c3259179002a07c426880631f7e041402a40639f8e37c47e58f611f1e3f141c2806305ee0a0c3cb88330cb619fa02ac0c11f45014e0008023000e042c238807c8003022c000801b000e11c40298ec3098601b2029c08b09e6006405b8053026d00066538ec51d7e000429d921301763b02000c4c30a76484c05b86eb0276000201acfaf1f363ec47c581e51c4d008e0f68014803b0044073833900aa36ba00ac0c1016e030c00a4017813e405200ac017002a03a446f814722f200ac3804015816e005400b921300360c340424017800e02c42388476802303ac06180230baa0044015801d242601cc00b92688047004400e802b0046051c8bc80ac8047004407788de8023175400e80230022030c08a806900f610dc23e81ff03fa055402885f303a1004601180bd077202b438181ff03fa14b48e68010804702f41dc81250226008c32b401d803a044c05e83b9024a4a6c00e80bd0162162408985fd0aad0076089801d006a00ac05e87030aa6001c2388146806b001c23880c50a1603a490392fd03da1a2a00ec3b903fa07fc00e8113015a1cc401a401d83fa0704062850b003a0a22004c0c5001240da03acec500ea380a03bcec51c063af403acec703ca3afa014c0291a963c3406c8ef880e7184c07b80bd0df901b6760806d1d8901c6064857e80b3022c0ff804724e1015e8a080be80ab049c4f0403b86720d8c0ae402180423c3a016c0e908cd00866a680d91df63534010800f1e1d008602b803b19a2015426b8eed00ce008424080ed00b243c4032806b012a1be2010ccd100ce435c26f84dd0c9615fc005802100be00b202cccd100ce435c26f84d701da0c5c39890f1205e37547218f4f1bf24104745814d03c6090c02c83570b0101be0fe86ef0dee048a02ac05500ae02647fb405580ae00ec668806f00e203b4878902701be0152037c057007601bc038c00b00e100b67a78df9207e3e048208e43005a41a4629406f8b16015c01d8cd100de01c6044902680df43c4425807e80af00ec6688d7f1b321854233846b018a0034428927709ae026a01dccd100ae35fc6ca80811b1e))) (q (q (ReplayFast.packedGroup 4 0x3d347bf9039006218bc17b80028017002c0048007001a003c07c80b501b2405a007c017008a0194007806721ae192c02f8167003602d46ae8da1012634c200dd0451ea2024c723401798ce02d468d400f80ca15fa006c00b001201140458007001e150c00d91870cc6437c18b802119d2003c2a180450e620032007cda3016a411a006c00d016a36846ae8d3103420972006d0451ea2375c72382c504b9002e00480450116001c012921500a2002c06e81dd003603e463380650df1002e0228d972062036c80a86d500421a3c0174009801211c402186150059002604580090016006c22b8016801717f42ae40098256002c006800921cd002e04580070016365c80a84df1bee421c7ff8033001e192c4288f7f09ba40e417b86330007091402d80fd0036038c6e9811d016603d4001875f035a48ca007c0070c7e1d2c29d800f0bfa40f2007d03b0c7e1a7c9c78f7f007a01340f3400ba10e04ac005800f0012001c024854308ae368a005c08b000e002c00d854308ae401a005c0071b020774004c06f004d001e00e8e8501863a240038e8d003a3a1465d8105019e02d473e8e81014234e2003c01d1d0a002c2618ca71cfa3a2405d8e810012001c909400b803a3a140618d3919763a2400780d91cfa3a04878800b018a47e200ec4f3016d) (ReplayFast.packedGroup 3 0x360038009001601c4034400b8056013a004c00900161bb405e80070116025423880410902137c26e8039001a4834035800f87ae00ec660400da30e0172005c08b08e201040458019000e3c0c78080b51a8d00260038009001603a4674400b8202000a004c08b08e2010401c4007800e00ac37b80e921e2034a003c007009e1bdc0968026800f022c03040038116000c00a80ae8007000c00980070012002c81480df1b35002e05a80811b21002600980070206365a003c0f321e1000e0038009008a002c6cb9031000640c406d90151a2a019c37c40039b2e036c80a8d150116137c32380651bee435c325848509ba)) (q (ReplayFast.packedGroup 2 0x22c004802b003e001c00080e3090a17748dc803880030034004802b076e001c01c808b09ba135c00884df0c9615fc000800f018a1652000c08b0afe49bc26e801109be192c29285270002031c097803b00961b54268803e800300440ae801300021e2a009c08b002205743dc8e930002276c71483571f91) (q (ReplayFast.packedGroup 1 0x30c00080d3006e000a003c855020e13840864001800243c467487028003001c000800b005100060048001009e001c01c4009801215fc06280cc8003) (ReplayFast.packedGroup 0 0x6680c5000e022c08680c1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27930 : (runProg 6 (evenMask 217) (s27930,get4 s27930 0) p27930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7758 u64 64),(R u1 Z3 1)⟩,⟨Z618,Z4827,Z618,Z618⟩,⟨(R u93 Z1534 93),Z5610,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z139,Z4032,Z139,Z139⟩,⟨Z960,(R Z4997 u91 91),Z960,Z960⟩,⟨(R u103 Z1808 103),(R (R Z6110 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7369 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z332,(R Z4294 u84 84),Z332,Z332⟩,⟨(R Z1173 u24 24),(R (R Z5160 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2065 103),Z6518,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z496,(R (R Z4596 u38 38) u102 102),Z496,Z496⟩,⟨Z1364,(R (R (R Z5373 u38 38) u84 84) u102 102),Z1364,Z1364⟩,⟨(R u45 Z2301 45),(R Z6847 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3462,Z7618,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7798 u108 108),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4884,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5674 u38 38) u91 91) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2557 113),Z7212,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z180,Z4094,Z180,Z180⟩,⟨Z1009,(R Z5061 u91 91),Z1009,Z1009⟩,⟨Z1831,Z6194,Z1831,Z1831⟩,⟨(R u49 Z2902 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z360,(R (R Z4387 u38 38) u102 102),Z360,Z360⟩,⟨Z1198,(R Z5223 u91 91),Z1198,Z1198⟩,⟨Z2158,(R Z6719 u24 24),Z2158,Z2158⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z515,Z4733,Z515,Z515⟩,⟨Z1416,Z5432,Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z6882 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3517,(R Z7647 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,Z7834,(R u65 Z62 65)⟩,⟨Z830,(R (R Z4928 u38 38) u102 102),Z830,Z830⟩,⟨(R Z1657 u80 80),Z5774,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z4162,Z244,Z244⟩,⟨Z1101,Z5091,Z1101,Z1101⟩,⟨Z1860,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1860,Z1860⟩,⟨Z2982,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z400 u80 80),Z4448,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z6782 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3331,(R (R Z7511 u24 24) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z547,(R (R Z4759 u38 38) u102 102),Z547,Z547⟩,⟨(R u29 Z1473 29),(R (R Z5475 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2475,(R Z6970 u64 64),Z2475,Z2475⟩,⟨Z3577,(R (R Z7670 u24 24) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R Z4967 u91 91),Z927,Z927⟩,⟨Z1752,Z6006,Z1752,Z1752⟩,⟨(R u113 Z2713 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z294,Z4229,Z294,Z294⟩,⟨Z1137,Z5121,Z1137,Z1137⟩,⟨(R u103 Z2013 103),Z6362,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z3037 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z455,(R (R Z4519 u38 38) u102 102),Z455,Z455⟩,⟨Z1333,(R (R (R Z5331 u38 38) u84 84) u102 102),Z1333,Z1333⟩,⟨Z2243,(R Z6811 u108 108),Z2243,Z2243⟩,⟨Z3393,(R Z7572 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z579,(R (R (R Z4790 u38 38) u84 84) u102 102),Z579,Z579⟩,⟨Z1500,(R (R Z5542 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7709,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R Z7769 u108 108),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4838 u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5620 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z160,(R Z4058 u84 84),Z160,Z160⟩,⟨(R Z985 u84 84),Z5007,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,Z6130,Z1819,Z1819⟩,⟨(R u127 Z2831 127),(R (R Z7382 u64 64) u108 108),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u103 Z336 103),Z4318,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1180,(R Z5193 u84 84),Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z6562,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4600 u38 38) u102 102),Z500,Z500⟩,⟨Z1374,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z6855 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R Z7633 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7807 u64 64),(R u65 Z34 65)⟩,⟨Z741,Z4907,Z741,Z741⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5708 u38 38) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7232 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z4100,Z189,Z189⟩,⟨(R Z1015 u24 24),Z5067,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1835,Z6226,Z1835,Z1835⟩,⟨(R u113 Z2928 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4399,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1230,Z5230,Z1230,Z1230⟩,⟨Z2179,Z6737,Z2179,Z2179⟩,⟨(R u124 Z3309 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z524,Z4737,Z524,Z524⟩,⟨Z1424,(R Z5443 u91 91),Z1424,Z1424⟩,⟨(R u109 Z2362 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3527,(R Z7654 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7847 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4938 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7291 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z259,Z4172,Z259,Z259⟩,⟨(R Z1117 u24 24),Z5096,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z6318 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2997 u126 126),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4476 u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1309,Z5272,Z1309,Z1309⟩,⟨Z2209,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2209,Z2209⟩,⟨Z3339,(R Z7546 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z560,Z4769,Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5509 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6981 u24 24) u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3589,(R Z7675 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4973,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1760 u102 102),Z6034,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7320 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4236,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1144,(R Z5132 u91 91),Z1144,Z1144⟩,⟨(R (R u103 Z2024 103) u111 111),Z6386,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u124 Z3082 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z470,Z4531,Z470,Z470⟩,⟨Z1342,(R Z5342 u84 84),Z1342,Z1342⟩,⟨Z2249,(R Z6819 u24 24),Z2249,Z2249⟩,⟨Z3412,(R Z7581 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z588 u16 16),(R Z4801 u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5554 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z7718,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7777 u108 108),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4850 u38 38) u102 102),Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R (R Z5654 u38 38) u91 91) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z4068,Z164,Z164⟩,⟨Z992,(R (R Z5022 u38 38) u102 102),Z992,Z992⟩,⟨Z1823,Z6158,Z1823,Z1823⟩,⟨(R u56 Z2843 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z343,(R (R Z4335 u38 38) u102 102),Z343,Z343⟩,⟨Z1184,(R Z5203 u84 84),Z1184,Z1184⟩,⟨(R u109 Z2121 109),(R Z6638 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3242 127),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z504,(R (R Z4604 u38 38) u102 102),Z504,Z504⟩,⟨Z1382,Z5418,Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z6862 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3496,(R Z7638 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R (R Z7822 u64 64) u108 108),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4911,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1643,(R (R Z5720 u38 38) u102 102),Z1643,Z1643⟩,⟨(R u49 Z2587 49),Z7240,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4132,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1057 29),(R Z5077 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,(R Z6266 u108 108),Z1845,Z1845⟩,⟨Z2946,(R (R Z7415 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z383,(R Z4422 u91 91),Z383,Z383⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5238 u38 38) u102 102),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2184 u108 108),(R Z6763 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z530,Z4741,Z530,Z530⟩,⟨(R Z1437 u60 60),Z5454,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2395 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,(R Z7661 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4200,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1122,(R (R Z5106 u38 38) u102 102),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4486 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,Z5292,Z1321,Z1321⟩,⟨Z2230,(R (R Z6790 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3357,(R Z7556 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z564 u91 91),Z4774,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1487 93),(R Z5521 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z7017 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,(R (R Z7686 u24 24) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4013 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z4981,Z941,Z941⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7332 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z314,(R Z4270 u84 84),Z314,Z314⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨(R (R u103 Z2029 103) u111 111),Z6414,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u124 Z3089 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z476,(R (R Z4556 u38 38) u102 102),Z476,Z476⟩,⟨Z1349,(R (R Z5352 u84 84) u91 91),Z1349,Z1349⟩,⟨Z2257,(R Z6823 u24 24),Z2257,Z2257⟩,⟨Z3434,(R Z7598 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z599,Z4808,Z599,Z599⟩,⟨(R u29 Z1508 29),(R Z5588 u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z7112 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,(R Z7740 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7790 u64 64),(R u65 Z25 65)⟩,⟨Z696,Z4863,Z696,Z696⟩,⟨(R u93 Z1593 93),(R (R (R Z5663 u38 38) u91 91) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,Z4079,Z172,Z172⟩,⟨Z999,Z5037,Z999,Z999⟩,⟨Z1827,Z6182,Z1827,Z1827⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z347,Z4349,Z347,Z347⟩,⟨Z1193,(R (R Z5213 u38 38) u102 102),Z1193,Z1193⟩,⟨Z2150,Z6666,Z2150,Z2150⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7475 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z509,Z4654,Z509,Z509⟩,⟨Z1386,(R (R Z5422 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3503,(R Z7643 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7829 u64 64) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4921 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1653 u80 80),(R (R Z5754 u38 38) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),(R Z7258 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4144 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z5083 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z6286,Z1851,Z1851⟩,⟨(R u62 Z2965 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z391,(R (R Z4436 u38 38) u102 102),Z391,Z391⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5249 u38 38) u91 91) u102 102),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2188 u108 108),(R Z6778 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3325,(R Z7500 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z539,Z4746,Z539,Z539⟩,⟨(R u124 Z1458 124),Z5459,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3570,(R (R Z7666 u24 24) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R (R Z4957 u38 38) u102 102),Z906,Z906⟩,⟨(R Z1734 u38 38),Z5986,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2681,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z284,Z4216,Z284,Z284⟩,⟨Z1133,Z5116,Z1133,Z1133⟩,⟨(R u103 Z2006 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4494 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R (R (R Z5318 u38 38) u84 84) u102 102),Z1328,Z1328⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6799 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3375,(R Z7567 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z569,(R Z4784 u84 84),Z569,Z569⟩,⟨(R u93 Z1493 93),(R (R Z5533 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2504 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3617,Z7699,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z954,(R Z4992 u91 91),Z954,Z954⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7349,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z328,(R Z4286 u84 84),Z328,Z328⟩,⟨(R Z1169 u24 24),Z5151,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2049 56),(R (R Z6466 u24 24) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z488,Z4569,Z488,Z488⟩,⟨Z1356,(R (R Z5358 u84 84) u91 91),Z1356,Z1356⟩,⟨(R Z2267 u60 60),Z6840,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3455,(R Z7611 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4817 u38 38) u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5601,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z7158,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3665,(R Z7747 u64 64),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7762 u64 64),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4829 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),Z5612,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z141,Z4050,Z141,Z141⟩,⟨Z962,(R (R Z5003 u38 38) u102 102),Z962,Z962⟩,⟨(R u103 Z1809 103),Z6114,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u127 Z2828 127),(R Z7370 u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4296 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,Z5172,Z1175,Z1175⟩,⟨Z2074,(R Z6542 u108 108),Z2074,Z2074⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z497,(R (R Z4597 u38 38) u102 102),Z497,Z497⟩,⟨Z1368,(R Z5376 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z6848,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3463,(R Z7622 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7800 u108 108),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4889,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5675 u38 38) u91 91) u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z7218,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z4095,Z182,Z182⟩,⟨(R Z1010 u24 24),Z5063,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1832,(R Z6206 u108 108),Z1832,Z1832⟩,⟨(R u49 Z2908 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z366,(R (R Z4388 u38 38) u102 102),Z366,Z366⟩,⟨Z1199,(R (R Z5226 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2159,(R Z6730 u64 64),Z2159,Z2159⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7483 u16 16) u80 80),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨Z1418,(R (R Z5434 u38 38) u102 102),Z1418,Z1418⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6883 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3521,(R (R Z7651 u24 24) u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R Z7836 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4930,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1658 u80 80),(R (R Z5796 u38 38) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),Z7278,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,⟨Z1105,Z5092,Z1105,Z1105⟩,⟨Z1863,(R (R Z6306 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u124 Z2986 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4450,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R Z6783 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3333,(R Z7521 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z551,Z4761,Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5476 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z6974 u24 24),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3581,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,Z4968,Z928,Z928⟩,⟨Z1753,Z6018,Z1753,Z1753⟩,⟨(R u113 Z2720 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4231,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R u103 Z2015 103),Z6366,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z3042 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z459,(R (R Z4520 u38 38) u102 102),Z459,Z459⟩,⟨Z1335,(R Z5333 u84 84),Z1335,Z1335⟩,⟨Z2244,Z6813,Z2244,Z2244⟩,⟨Z3395,(R Z7575 u24 24),Z3395,Z3395⟩⟩,⟨⟨Z580,(R Z4794 u84 84),Z580,Z580⟩,⟨(R u29 Z1501 29),Z5546,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7711 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7770,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4840 u38 38) u91 91) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5632,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z161,(R Z4060 u84 84),Z161,Z161⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5012 u38 38) u102 102),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1820,(R Z6142 u108 108),Z1820,Z1820⟩,⟨(R u103 Z2832 103),Z7383,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z340,(R Z4322 u91 91),Z340,Z340⟩,⟨Z1181,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z6578,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z501,(R (R Z4601 u38 38) u102 102),Z501,Z501⟩,⟨Z1375,(R (R (R Z5385 u38 38) u84 84) u102 102),Z1375,Z1375⟩,⟨(R u109 Z2315 109),(R Z6856 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R Z7635 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z7811 u64 64),Z35⟩,⟨Z742,Z4908,Z742,Z742⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5712,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4104,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1836,(R (R Z6234 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2934 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4400,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1235,(R Z5235 u91 91),Z1235,Z1235⟩,⟨Z2180,Z6746,Z2180,Z2180⟩,⟨Z3317,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z525,Z4738,Z525,Z525⟩,⟨Z1425,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1425,Z1425⟩,⟨(R (R Z2381 u102 102) u126 126),Z6921,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3528,(R Z7655 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4942 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,(R Z4190 u84 84),Z261,Z261⟩,⟨(R Z1118 u24 24),Z5097,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2999,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4478 u38 38) u91 91) u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1311,(R (R Z5278 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2212,(R (R Z6787 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3351,(R Z7547 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z561 u91 91),Z4771,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z6991 u64 64),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,⟨Z3591,(R Z7676 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4974,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1761 u102 102),(R (R Z6042 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7321,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4258 u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1145,(R Z5133 u91 91),Z1145,Z1145⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6401 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u124 Z3083 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z471,Z4535,Z471,Z471⟩,⟨Z1344,(R (R (R Z5343 u38 38) u84 84) u102 102),Z1344,Z1344⟩,⟨Z2251,(R Z6820 u24 24),Z2251,Z2251⟩,⟨Z3417,Z7583,Z3417,Z3417⟩⟩,⟨⟨(R Z590 u16 16),Z4802,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z7726 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7779 u108 108),(R u65 Z22 65)⟩,⟨(R Z692 u16 16),Z4852,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5656 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z165,Z4070,Z165,Z165⟩,⟨Z993,(R (R Z5023 u38 38) u102 102),Z993,Z993⟩,⟨Z1824,Z6170,Z1824,Z1824⟩,⟨(R u56 Z2846 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4343,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1187,(R Z5210 u91 91),Z1187,Z1187⟩,⟨(R u109 Z2122 109),(R Z6642 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3244 127),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z506,Z4649,Z506,Z506⟩,⟨Z1383,(R Z5419 u91 91),Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z6863 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7639 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z7823 u108 108),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R (R Z4912 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,Z5732,Z1645,Z1645⟩,⟨(R u49 Z2588 49),(R Z7241 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1065,(R Z5078 u84 84),Z1065,Z1065⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u62 Z2952 62),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z385,Z4426,Z385,Z385⟩,⟨(R (R Z1250 u84 84) u120 120),Z5240,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),(R (R Z6764 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3321,(R Z7494 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z531,(R (R Z4742 u38 38) u102 102),Z531,Z531⟩,⟨Z1451,(R (R Z5455 u38 38) u102 102),Z1451,Z1451⟩,⟨Z2435,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2435,Z2435⟩,⟨Z3559,(R Z7662 u24 24),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4952,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z275,Z4202,Z275,Z275⟩,⟨Z1124,Z5108,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7434 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z429,(R Z4490 u91 91),Z429,Z429⟩,⟨Z1322,Z5293,Z1322,Z1322⟩,⟨Z2231,(R (R Z6791 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3359,(R Z7560 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z565,(R (R Z4775 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R (R Z5523 u38 38) u91 91) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,(R (R Z7687 u24 24) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z943,(R (R Z4982 u38 38) u102 102),Z943,Z943⟩,⟨(R Z1786 u39 39),Z6062,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7341 u24 24),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z317,(R Z4275 u84 84),Z317,Z317⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨Z2030,(R Z6422 u108 108),Z2030,Z2030⟩,⟨(R u124 Z3091 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z478,Z4561,Z478,Z478⟩,⟨Z1353,(R (R Z5353 u84 84) u91 91),Z1353,Z1353⟩,⟨Z2260,(R Z6824 u24 24),Z2260,Z2260⟩,⟨Z3451,Z7599,Z3451,Z3451⟩⟩,⟨⟨Z605,Z4813,Z605,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5589 u38 38) u91 91) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2517 113),(R Z7127 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R Z7741 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7795 u64 64),(R u65 Z26 65)⟩,⟨Z715,(R (R Z4869 u38 38) u102 102),Z715,Z715⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5665 u91 91),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2554 113),Z7205,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z174,Z4080,Z174,Z174⟩,⟨Z1003,Z5042,Z1003,Z1003⟩,⟨Z1828,(R Z6185 u24 24),Z1828,Z1828⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7403 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z353,(R Z4373 u91 91),Z353,Z353⟩,⟨Z1195,Z5215,Z1195,Z1195⟩,⟨Z2151,(R Z6670 u64 64),Z2151,Z2151⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z510,Z4656,Z510,Z510⟩,⟨Z1413,Z5424,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6873 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3505,(R Z7644 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7831 u64 64) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4923,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1654,(R (R Z5755 u38 38) u102 102),Z1654,Z1654⟩,⟨(R u113 Z2602 113),(R Z7265 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4154 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R Z6290 u64 64),Z1854,Z1854⟩,⟨(R Z2970 u60 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,Z4442,Z392,Z392⟩,⟨Z1254,(R Z5252 u91 91),Z1254,Z1254⟩,⟨Z2189,(R (R Z6779 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3326,(R Z7501 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z542,Z4751,Z542,Z542⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5464 u38 38) u102 102),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3572,(R (R Z7667 u24 24) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z907,Z4960,Z907,Z907⟩,⟨(R Z1735 u38 38),Z5990,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2682 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,(R (R Z4218 u38 38) u102 102),Z285,Z285⟩,⟨Z1134,Z5117,Z1134,Z1134⟩,⟨(R u103 Z2007 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 (R u124 Z3030 124) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4496 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R Z5320 u84 84),Z1329,Z1329⟩,⟨(R (R Z2238 u108 108) u111 111),Z6801,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3382,(R Z7568 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z573,(R Z4786 u84 84),Z573,Z573⟩,⟨(R u93 Z1494 93),Z5535,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,(R Z7704 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z955,(R (R (R Z4993 u38 38) u91 91) u102 102),Z955,Z955⟩,⟨(R u103 Z1796 103),Z6090,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2787,(R Z7352 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z329,(R Z4288 u84 84),Z329,Z329⟩,⟨(R Z1170 u24 24),Z5152,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2050 56),Z6494,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3100 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨Z1357,(R (R (R Z5364 u38 38) u84 84) u102 102),Z1357,Z1357⟩,⟨(R Z2268 u60 60),(R Z6841 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3456,(R Z7612 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z615 u108 108),Z4819,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1529 93),Z5602,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R (R Z7173 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3668,(R Z7748 u108 108),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R Z7767 u64 64),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4831,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z5618 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z158,Z4055,Z158,Z158⟩,⟨(R (R Z983 u84 84) u91 91),Z5005,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1815,(R Z6122 u24 24),Z1815,Z1815⟩,⟨(R u103 Z2829 103),(R Z7376 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z334,Z4313,Z334,Z334⟩,⟨Z1178,Z5173,Z1178,Z1178⟩,⟨(R (R Z2082 u102 102) u120 120),Z6546,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 Z3175 62),(R (R Z7463 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z498,(R (R Z4598 u38 38) u102 102),Z498,Z498⟩,⟨Z1369,(R Z5377 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R Z6849 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3464,(R Z7626 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R (R Z7802 u64 64) u108 108),(R u65 Z31 65)⟩,⟨Z722,(R Z4905 u84 84),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5688 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,Z7224,Z2574,Z2574⟩⟩,⟨⟨Z185,Z4096,Z185,Z185⟩,⟨(R Z1011 u24 24),(R (R Z5064 u38 38) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1833,Z6210,Z1833,Z1833⟩,⟨(R u49 Z2913 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4393,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1200,Z5228,Z1200,Z1200⟩,⟨Z2170,Z6732,Z2170,Z2170⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7484 u16 16) u80 80),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z519,(R Z4735 u84 84),Z519,Z519⟩,⟨Z1419,Z5437,Z1419,Z1419⟩,⟨(R u109 Z2356 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3524,(R Z7652 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3850,(R Z7841 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z5797 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2614 113),Z7280,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z4165,Z249,Z249⟩,⟨Z1114,(R (R Z5093 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R (R Z6310 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2987 124),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z402,Z4452,Z402,Z402⟩,⟨(R Z1304 u91 91),(R (R Z5268 u38 38) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2205,(R (R Z6784 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3335,(R Z7530 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z556,Z4763,Z556,Z556⟩,⟨(R u29 Z1475 29),Z5489,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z6976 u24 24),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,⟨Z3582,(R Z7673 u24 24),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),(R (R Z4970 u38 38) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,Z6022,Z1754,Z1754⟩,⟨(R Z2731 u125 125),Z7309,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4232,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1142,(R (R (R Z5129 u38 38) u91 91) u102 102),Z1142,Z1142⟩,⟨(R u103 Z2016 103),(R Z6374 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3079 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z465,Z4527,Z465,Z465⟩,⟨Z1336,(R Z5335 u84 84),Z1336,Z1336⟩,⟨Z2246,(R Z6817 u64 64),Z2246,Z2246⟩,⟨Z3397,(R Z7576 u24 24),Z3397,Z3397⟩⟩,⟨⟨Z581,Z4799,Z581,Z581⟩,⟨(R u29 Z1502 29),(R (R Z5552 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R Z7715 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7775 u64 64),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4842 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5633,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z162,Z4062,Z162,Z162⟩,⟨(R Z988 u91 91),Z5014,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1821,Z6146,Z1821,Z1821⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7387 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4333 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1182,(R Z5201 u84 84),Z1182,Z1182⟩,⟨(R u109 Z2115 109),Z6586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z502,(R (R Z4602 u38 38) u102 102),Z502,Z502⟩,⟨Z1380,(R Z5398 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6857,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3493,(R (R Z7636 u24 24) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7816 u64 64),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),(R Z4909 u91 91),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1637,(R (R Z5718 u38 38) u102 102),Z1637,Z1637⟩,⟨(R u49 Z2578 49),Z7238,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4128 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1044 29),(R Z5073 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6238,Z1837,Z1837⟩,⟨(R u113 Z2939 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z380,Z4402,Z380,Z380⟩,⟨Z1241,Z5236,Z1241,Z1241⟩,⟨Z2182,(R (R Z6749 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3318,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z528,(R Z4739 u91 91),Z528,Z528⟩,⟨Z1427,(R Z5447 u91 91),Z1427,Z1427⟩,⟨(R u45 Z2383 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3531,(R (R Z7659 u24 24) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4943 u38 38) u84 84) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R (R Z7294 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z264,Z4194,Z264,Z264⟩,⟨(R Z1119 u24 24),Z5102,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3015,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4479 u38 38) u91 91) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R (R Z5279 u38 38) u102 102),Z1316,Z1316⟩,⟨Z2215,(R (R Z6788 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3352,(R (R Z7551 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z562 u91 91),(R Z4772 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1485 93),(R (R Z5512 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z7002 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3594,(R (R Z7677 u24 24) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R Z4979 u91 91),Z934,Z934⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7325 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z300,(R Z4262 u84 84),Z300,Z300⟩,⟨Z1146,(R (R Z5139 u38 38) u102 102),Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u111 111),Z6406,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u124 Z3085 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z472,(R (R Z4553 u38 38) u102 102),Z472,Z472⟩,⟨Z1347,(R Z5345 u84 84),Z1347,Z1347⟩,⟨Z2253,(R Z6821 u24 24),Z2253,Z2253⟩,⟨Z3418,(R Z7587 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z593,(R (R Z4804 u38 38) u102 102),Z593,Z593⟩,⟨(R u29 Z1506 29),Z5572,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R Z7094 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7729 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R (R Z7781 u64 64) u108 108),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),(R (R Z4859 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5657 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z166,(R Z4075 u91 91),Z166,Z166⟩,⟨Z997,(R (R Z5024 u38 38) u102 102),Z997,Z997⟩,⟨Z1825,(R (R Z6174 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u56 Z2852 56),(R (R Z7400 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4345,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨Z2133,(R (R Z6650 u64 64) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3246 127),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z507,Z4651,Z507,Z507⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6864 u108 108),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3500,(R Z7641 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7824 u108 108),(R u1 Z40 1)⟩,⟨Z767,Z4915,Z767,Z767⟩,⟨Z1647,Z5733,Z1647,Z1647⟩,⟨(R u49 Z2589 49),Z7242,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5079 u38 38) u84 84) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z6278,Z1848,Z1848⟩,⟨(R u62 Z2953 62),(R (R Z7417 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z386,(R (R Z4434 u38 38) u102 102),Z386,Z386⟩,⟨(R Z1251 u120 120),Z5241,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2186 u108 108),Z6768,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩,⟨⟨Z532,Z4744,Z532,Z532⟩,⟨(R u124 Z1452 124),Z5457,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2456 u64 64),(R (R Z6940 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3566,(R Z7664 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z894,Z4953,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5974,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z276,(R Z4208 u91 91),Z276,Z276⟩,⟨Z1125,Z5109,Z1125,Z1125⟩,⟨(R u109 Z1917 109),(R (R Z6341 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z3023 u60 60),(R (R Z7435 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4491 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5298,Z1323,Z1323⟩,⟨Z2235,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2235,Z2235⟩,⟨Z3372,(R Z7563 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z567,Z4777,Z567,Z567⟩,⟨(R u93 Z1490 93),(R Z5526 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2500 49),Z7022,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3615,(R Z7690 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4015 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z944,Z4984,Z944,Z944⟩,⟨(R Z1787 u39 39),(R Z6074 u108 108),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7342 u24 24) u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4278 u38 38) u84 84) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1161,(R (R Z5148 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u56 Z2047 56),Z6426,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3093 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z483,Z4564,Z483,Z483⟩,⟨Z1354,(R (R (R (R Z5354 u38 38) u84 84) u91 91) u102 102),Z1354,Z1354⟩,⟨(R Z2265 u60 60),Z6834,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3452,(R Z7604 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z612 u80 80),(R Z4814 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5593 u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2518 113),(R Z7153 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,Z7742,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7796 u64 64),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),(R (R Z4870 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5667 u91 91),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2555 113),(R Z7208 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,(R (R Z4087 u38 38) u102 102),Z176,Z176⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨Z1829,(R Z6186 u24 24),Z1829,Z1829⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z354,(R Z4374 u91 91),Z354,Z354⟩,⟨Z1196,Z5216,Z1196,Z1196⟩,⟨Z2152,Z6694,Z2152,Z2152⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z511,Z4675,Z511,Z511⟩,⟨Z1414,Z5425,Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z6875,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,(R (R Z7645 u24 24) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R (R Z7832 u64 64) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4924,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1655 u80 80),(R (R Z5756 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z7269,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4155 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z5089,Z1091,Z1091⟩,⟨Z1856,(R (R Z6294 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u124 Z2975 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z395,Z4446,Z395,Z395⟩,⟨(R u29 Z1255 29),(R Z5253 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2195,(R (R Z6780 u16 16) u80 80),Z2195,Z2195⟩,⟨Z3327,(R (R Z7505 u24 24) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z543,Z4754,Z543,Z543⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3574,(R (R Z7668 u24 24) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,Z4961,Z908,Z908⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u49 Z2688 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z287,(R (R Z4219 u38 38) u102 102),Z287,Z287⟩,⟨Z1135,(R (R Z5118 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u103 Z2009 103),Z6350,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u124 Z3031 124) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4517 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R Z5322 u84 84),Z1330,Z1330⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6805 u64 64),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3385,(R Z7570 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z574,(R Z4788 u84 84),Z574,Z574⟩,⟨(R u93 Z1496 93),Z5536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z7057,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R Z7705 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z958,(R Z4995 u91 91),Z958,Z958⟩,⟨(R u103 Z1798 103),Z6094,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2794 56),(R Z7361 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4292 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1171 u24 24),(R (R Z5158 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2061 103),(R Z6506 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z491,(R (R Z4593 u38 38) u102 102),Z491,Z491⟩,⟨Z1358,(R Z5366 u84 84),Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3458,(R Z7613 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4821,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z7187 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3710,(R Z7749 u108 108),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7768 u64 64),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4833,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5619 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z159,Z4056,Z159,Z159⟩,⟨(R (R Z984 u84 84) u91 91),Z5006,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7379 u108 108),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u103 Z335 103),Z4317,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1179,Z5178,Z1179,Z1179⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨(R u62 Z3176 62),(R (R Z7465 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z499,(R (R Z4599 u38 38) u102 102),Z499,Z499⟩,⟨Z1370,(R (R (R Z5383 u38 38) u84 84) u102 102),Z1370,Z1370⟩,⟨(R (R u45 Z2312 45) u61 61),Z6850,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3467,(R Z7631 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7803,(R u65 Z32 65)⟩,⟨Z724,Z4906,Z724,Z724⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5693 u91 91),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z7230 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R Z188 u84 84),Z4099,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1014 u24 24),Z5066,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,Z6222,Z1834,Z1834⟩,⟨(R u113 Z2927 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4398,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1229,Z5229,Z1229,Z1229⟩,⟨Z2171,(R Z6736 u24 24),Z2171,Z2171⟩,⟨(R u127 Z3300 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z522,Z4736,Z522,Z522⟩,⟨Z1421,Z5438,Z1421,Z1421⟩,⟨(R u109 Z2359 109),(R Z6889 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3525,(R (R Z7653 u24 24) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3852,(R Z7842 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5802 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7282 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,Z4168,Z255,Z255⟩,⟨(R Z1116 u24 24),Z5095,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z6314 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2988 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4470 u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨Z2208,(R (R Z6785 u16 16) u80 80),Z2208,Z2208⟩,⟨Z3337,(R Z7538 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z559 u91 91),(R Z4768 u84 84),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1477 29),Z5494,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z6977 u24 24),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,⟨Z3585,(R Z7674 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3938 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4972,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1759 u102 102),(R Z6026 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,(R Z7319 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u102 102),Z4234,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1143,(R Z5131 u91 91),Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z6378,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3080 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z466,Z4530,Z466,Z466⟩,⟨Z1341,(R Z5341 u84 84),Z1341,Z1341⟩,⟨Z2247,(R Z6818 u24 24),Z2247,Z2247⟩,⟨Z3401,(R (R Z7577 u24 24) u64 64),Z3401,Z3401⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨(R u29 Z1503 29),(R (R Z5553 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R (R Z7717 u64 64) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7776 u108 108),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4844 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z163,Z4063,Z163,Z163⟩,⟨Z991,Z5016,Z991,Z991⟩,⟨Z1822,Z6154,Z1822,Z1822⟩,⟨(R u56 Z2841 56),(R Z7391 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4334 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1183,(R Z5202 u84 84),Z1183,Z1183⟩,⟨(R u109 Z2116 109),(R Z6630 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z503,(R (R Z4603 u38 38) u102 102),Z503,Z503⟩,⟨Z1381,(R Z5403 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z7637 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7818 u108 108),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4910,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1641,(R (R Z5719 u38 38) u102 102),Z1641,Z1641⟩,⟨(R u49 Z2579 49),Z7239,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4130,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1056 29),(R Z5075 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,Z6254,Z1838,Z1838⟩,⟨(R Z2942 u125 125),(R (R Z7414 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z382,Z4404,Z382,Z382⟩,⟨(R Z1248 u84 84),Z5237,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2183 u108 108),Z6759,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R Z7489 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z529,Z4740,Z529,Z529⟩,⟨Z1430,(R Z5449 u91 91),Z1430,Z1430⟩,⟨(R u45 Z2386 45),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,(R (R Z7660 u24 24) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4946 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2647 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z269 u38 38),Z4198,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1121 u24 24),(R Z5103 u91 91),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6326 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z3019,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4480 u38 38) u91 91) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1317,(R (R Z5280 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2229,(R (R Z6789 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3355,Z7552,Z3355,Z3355⟩⟩,⟨⟨(R Z563 u91 91),Z4773,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R Z7009 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3595,(R (R Z7681 u24 24) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4004 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨(R Z1763 u102 102),(R Z6054 u24 24),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7331 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z308,(R (R Z4266 u84 84) u91 91),Z308,Z308⟩,⟨Z1147,Z5141,Z1147,Z1147⟩,⟨(R (R u103 Z2028 103) u111 111),Z6410,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 Z3087 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z475,(R (R Z4555 u38 38) u102 102),Z475,Z475⟩,⟨Z1348,(R Z5347 u84 84),Z1348,Z1348⟩,⟨Z2255,(R (R Z6822 u24 24) u108 108),Z2255,Z2255⟩,⟨Z3430,(R Z7596 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z594,Z4806,Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5587 u91 91),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2515 113),(R Z7110 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7731 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4861,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5658 u91 91),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2552 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z167,(R Z4076 u91 91),Z167,Z167⟩,⟨Z998,Z5036,Z998,Z998⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4347,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1192,Z5212,Z1192,Z1192⟩,⟨Z2136,Z6658,Z2136,Z2136⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z508,Z4652,Z508,Z508⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨Z2329,(R (R Z6868 u64 64) u108 108),Z2329,Z2329⟩,⟨Z3501,(R (R Z7642 u24 24) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R (R Z7826 u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4916,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1650,Z5738,Z1650,Z1650⟩,⟨(R u49 Z2590 49),Z7245,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4142 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1076 93),(R Z5081 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6282,Z1850,Z1850⟩,⟨(R u62 Z2964 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z389,(R (R Z4435 u38 38) u102 102),Z389,Z389⟩,⟨(R (R Z1252 u84 84) u120 120),Z5242,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2187,Z6774,Z2187,Z2187⟩,⟨Z3324,Z7496,Z3324,Z3324⟩⟩,⟨⟨Z536,Z4745,Z536,Z536⟩,⟨(R u124 Z1455 124),Z5458,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2457 u16 16),(R (R Z6941 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3568,(R Z7665 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z905,Z4955,Z905,Z905⟩,⟨(R Z1733 u38 38),Z5978,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7299 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z4210,Z281,Z281⟩,⟨Z1132,Z5110,Z1132,Z1132⟩,⟨(R u103 Z2004 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4492 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5316 u84 84),Z1327,Z1327⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6794 u24 24),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3373,(R Z7565 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z568,Z4779,Z568,Z568⟩,⟨(R u93 Z1491 93),(R Z5527 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),(R Z7026 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3616,(R Z7696 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z953,Z4985,Z953,Z953⟩,⟨(R Z1788 u39 39),Z6078,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7344,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z326 u39 39),(R (R (R Z4280 u38 38) u84 84) u102 102),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1167,Z5150,Z1167,Z1167⟩,⟨Z2048,(R Z6458 u24 24),Z2048,Z2048⟩,⟨(R u124 Z3096 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨Z1355,(R (R Z5357 u84 84) u91 91),Z1355,Z1355⟩,⟨(R Z2266 u60 60),(R Z6838 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3454,(R Z7605 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4815,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z5599 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3661,Z7743,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7797 u108 108),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),(R (R Z4871 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,(R (R (R Z5673 u38 38) u91 91) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7209,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z178,(R (R Z4088 u38 38) u102 102),Z178,Z178⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨Z1830,Z6190,Z1830,Z1830⟩,⟨(R u49 Z2895 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R Z4376 u91 91),Z357,Z357⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨Z2156,(R (R Z6716 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1415,Z5426,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6877 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3512,(R Z7646 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3845,Z7833,(R u1 Z45 1)⟩,⟨(R Z776 u111 111),Z4926,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1656 u80 80),Z5768,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7273 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4156 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5090 u91 91),Z1095,Z1095⟩,⟨Z1857,(R (R Z6298 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u124 Z2976 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z398,Z4447,Z398,Z398⟩,⟨Z1278,(R (R Z5259 u38 38) u102 102),Z1278,Z1278⟩,⟨Z2197,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2197,Z2197⟩,⟨Z3328,(R Z7506 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z545,Z4755,Z545,Z545⟩,⟨(R u29 Z1470 29),(R (R Z5474 u38 38) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6958 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3575,(R (R Z7669 u24 24) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z4966,Z926,Z926⟩,⟨(R Z1737 u38 38),(R Z6002 u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,(R (R Z4220 u38 38) u102 102),Z290,Z290⟩,⟨Z1136,Z5120,Z1136,Z1136⟩,⟨(R u103 Z2010 103),Z6358,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3033 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4518 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1332,(R Z5329 u84 84),Z1332,Z1332⟩,⟨(R Z2241 u111 111),(R Z6806 u24 24),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3388,(R (R Z7571 u24 24) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z575,(R Z4789 u84 84),Z575,Z575⟩,⟨(R (R u93 Z1499 93) u125 125),Z5537,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2507 113),(R Z7061 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z959,(R Z4996 u91 91),Z959,Z959⟩,⟨Z1800,Z6102,Z1800,Z1800⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7363 u108 108),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z331,(R Z4293 u84 84),Z331,Z331⟩,⟨(R Z1172 u24 24),(R (R Z5159 u38 38) u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2063 103),Z6510,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z492,(R (R Z4595 u38 38) u102 102),Z492,Z492⟩,⟨Z1359,(R Z5368 u84 84),Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6843,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3460,(R (R Z7617 u64 64) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4826 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5608 u38 38) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3715,(R (R Z7753 u64 64) u108 108),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27930 ok27930)
