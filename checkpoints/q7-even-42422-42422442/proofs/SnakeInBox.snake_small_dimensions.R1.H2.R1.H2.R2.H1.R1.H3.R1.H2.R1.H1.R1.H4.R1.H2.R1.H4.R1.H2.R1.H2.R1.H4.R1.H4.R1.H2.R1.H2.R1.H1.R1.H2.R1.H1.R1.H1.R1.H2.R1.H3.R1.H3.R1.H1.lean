import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 1071957873766367280) (lf 57349)) (node (lf 91277957943850287122169870) (lf 6346436651858344083484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423038629232654) (lf 138550545711156) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 1130538760896692312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 810737553727979550) (lf 9076770962947600744504) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 92369580261406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 9298240000213807661152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980628) (lf 1153049057485979662) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 188437) (lf 12080144436) (lf 1062968273274765400) (lf 188437)) (node (lf 2056381) (lf 774711499716657192) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1107967979960582166) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 1107967979624464406) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682631049378) (lf 5829873768000938803216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 138002669436984) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 936857585150640164) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1543626759) (lf 79169669586960) (lf 1071965570347876400) (lf 1543626759)) (node (lf 26941189333009) (lf 8264925057125391384604) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134419) (lf 12885491776) (lf 14430134419) (lf 14430134419)) (node (lf 131957436235950) (lf 140754334629998) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 8560181070686570725444) (lf 783713206178758790)) (node (lf 101717107957911) (lf 8855220868584682405918) (lf 101717107957911) (lf 101717107957911)) (node (lf 729173) (lf 1130522263255973902) (lf 729173) (lf 729173)) (node (lf 7986913385) (lf 114359141793812) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286173) (lf 12885450816) (lf 140753461969006) (lf 1286173)) (node (lf 8389140541) (lf 7084360464600666636328) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 1062939682415673380) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7969885235038023893014) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707362447522) (lf 7822131135164449013776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 98967723868206) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 114362363895876) (lf 16040927463) (lf 16040927463)) (node (lf 3408215) (lf 1153055656032239652) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11342585991) (lf 878296495806578716) (lf 1062977062656868400) (lf 11342585991)) (node (lf 91882494649641645491191848) (lf 105563585773596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134704470319253) (lf 639048) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363537) (lf 1153012773601722382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704491029) (lf 107213927022636) (lf 1153049061109858372) (lf 5704491029)) (node (lf 3825655861) (lf 7527136360068471586846) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 85222083657748) (lf 1007699) (lf 1007699)) (node (lf 2056435) (lf 1098992668220751892) (lf 2056435) (lf 2056435))) (node (node (lf 253969) (lf 1080976068271767619) (lf 1153056759033544792) (lf 253969)) (node (lf 16980091037) (lf 9298077839840896450600) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1130531060959739942) (lf 876647) (lf 876647)) (node (lf 3391797) (lf 9076843001849941131286) (lf 3391797) (lf 3391797))) (node (node (lf 11342766245) (lf 7822230214356251344912) (lf 11342766245) (lf 11342766245)) (node (lf 12101532535098123534404) (lf 11677532206) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404841) (lf 114362498113606) (lf 132506789404841) (lf 132506789404841)) (node (lf 3514795) (lf 9076626837863919976486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11611119755) (lf 963859940924637212) (lf 936857586492817464) (lf 11611119755)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 138552156323916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 7969885230639977381902) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 918841538044854318) (lf 8707836089169320017990) (lf 5838921751)) (node (lf 106115288719529) (lf 963857187447881758) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 828747553654112278) (lf 2056395) (lf 2056395)) (node (lf 141304224686273) (lf 936838892513165334) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 8855220876281263800364) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 138003205521456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 882795691481890852) (lf 3440961) (lf 3440961))) (node (node (lf 8633859947400709554314) (lf 131951059927056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254456089550916) (lf 8265006135112823734324) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 62129722712109) (lf 138003206504536) (lf 62129722712109) (lf 62129722712109)) (node (lf 3441009) (lf 8781623047872106397734) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 734172510832263184) (lf 891820483057057840) (lf 1335431)) (node (lf 131404458746023) (lf 756690504137375772) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178579089) (lf 105565330604086) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298226494919463764140) (lf 1071984265065775208) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 86866250981406) (lf 9076843020541638803512) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 698140415144149006) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041811574325428) (lf 1153056754067488782) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 729111) (lf 13087719478) (lf 140751985573976) (lf 729111)) (node (lf 2056383) (lf 8264916056523206393896) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 90170355744804) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 7969822184643240591382) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952419553314) (lf 7526974222785304559632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 55531042054213) (lf 1080958476085739564) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 1062950677531951160) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 1062963872275464228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764917767) (lf 1008895936393117712) (lf 127557308317744) (lf 4764917767)) (node (lf 62125695688721) (lf 7822230220953321111580) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972254741) (lf 1135012667535769664) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 936830095883141134) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940559) (lf 878297596123529256) (lf 972891881875374148) (lf 14026940559)) (node (lf 135802102669479) (lf 7822230222052832739358) (lf 135802102669479) (lf 135802102669479)) (node (lf 729161) (lf 1062934733740933134) (lf 729161) (lf 729161)) (node (lf 7986815033) (lf 8560117993903508357140) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302559) (lf 116559171977288) (lf 8707908156658962727000) (lf 1302559)) (node (lf 4094009373) (lf 98967321215016) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 140754334023716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 1044949472826425366) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 6420223621556246741008) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 972885279906660420) (lf 16577847527) (lf 16577847527)) (node (lf 3539287) (lf 114360349753382) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1376390) (lf 878300893853155356) (lf 1099008059235991600) (lf 1376390)) (node (lf 91882494649641645356941328) (lf 9298077833243826683932) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307415701) (lf 1008923970718318664) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419314385) (lf 972855590743572494) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 1153051260133146692) (lf 99516339626131)) (node (lf 3825655849) (lf 8265006123018195828766) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 1130511268542185492) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 8707836061681529323540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509813777) (lf 1135019269370642508) (lf 9076897090125446414440) (lf 6509813777)) (node (lf 4362592287) (lf 116559507521576) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1098969578946330662) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 9076870023447705403414) (lf 3359031) (lf 3359031))) (node (node (lf 12416524453) (lf 100065222246416) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1080959575597367342) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 1044943975603830854) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178857) (lf 9002893904764476096550) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13758734481) (lf 1080949679992627228) (lf 1153030368606601272) (lf 13758734481)) (node (lf 93091568025198314593222676) (lf 131951865233436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 16107044942) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679221) (lf 1153030365788028942) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 1135014320159031342) (lf 8707908146763358076998) (lf 118208171532435)) (node (lf 101717040857256) (lf 116558836432926) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569216) (lf 747680004737122326) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 7822230229749414133804) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 138004547862576) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 1044925280483147812) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 6420178592157042720796) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980293) (lf 12080185396) (lf 13758980293) (lf 13758980293)) (node (lf 68726792233005) (lf 129756331991148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3252619) (lf 1153049059096592422) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 711647910458277904) (lf 1062957271447273520) (lf 1597579)) (node (lf 1071952929991475342) (lf 92369446043676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080987069898653840) (lf 12214452278) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13503521126143666995246) (lf 140753058881640) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938927759) (lf 954849988058832926) (lf 1153051259327840312) (lf 96217938927759)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 85221681004558) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 6789140490831622602772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261056277933637652) (lf 107215269249088) (lf 1108013065641574504) (lf 1261056277933637652)) (node (lf 1400987) (lf 6715398561528040243240) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 7305793441184017317910) (lf 3490079) (lf 3490079))) (node (node (lf 100617059377319) (lf 9297861653864642740240) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 8855401020266358947884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1098979471933243419) (lf 7986815079) (lf 7986815079)) (node (lf 3539279) (lf 140751448342564) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1368199) (lf 10939924496) (lf 135253889826864) (lf 1368199)) (node (lf 35737416605713) (lf 7896026204447548293148) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 116561118134336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171696) (lf 7969669057857863204878) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 1098992671441977412) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163414) (lf 1098963530759962638) (lf 15034163414) (lf 15034163414)) (node (lf 7852466233) (lf 936856484565254164) (lf 7852466233) (lf 7852466233))) (node (node (lf 999886538786652302) (lf 138546787188803) (lf 8781713147352444665944) (lf 999886538786652302)) (node (lf 12953559213) (lf 100066832859176) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1130504672680280102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506477) (lf 1107999867609726998) (lf 3506477) (lf 3506477))) (node (node (lf 31339370061863) (lf 6420241635954756255760) (lf 31339370061863) (lf 31339370061863)) (node (lf 117661100425350) (lf 864786791201767470) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577781927) (lf 1062957274601717828) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 1098969576328527910) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1171595) (lf 878307490923020316) (lf 140753461166128) (lf 1171595)) (node (lf 16308936883) (lf 10469621788) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 16912449608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837136) (lf 1153022669206519822) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 98966516703378) (lf 1135001672419401772) (lf 972891882009591878) (lf 98966516703378)) (node (lf 3825639465) (lf 963857187447832606) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 9003074038853966594068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 794653) (lf 138546787237955) (lf 1153052362329145452) (lf 794653)) (node (lf 12953575607) (lf 123156577386536) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 101165472088112) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 747687701318516772) (lf 3391803) (lf 3391803))) (node (node (lf 1044936279962468516) (lf 954842291477479440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 117659421818926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227)) (node (lf 3195245) (lf 1153030367398641702) (lf 3195245) (lf 3195245)))) (node (node (node (lf 112161729937546) (lf 1135014318951071772) (lf 1071971072872398904) (lf 112161729937546)) (node (lf 134702322573477) (lf 6715371534432717832222) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 9298167936022699835476) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1071971070053826574) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 8781713137456840015942) (lf 118209782210711)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1044920335768289302) (lf 6241820749) (lf 6241820749)) (node (lf 1157563658807279808) (lf 828744798566744086) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88255274414891845003001860) (lf 15033983072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922744) (lf 7896026213243641315372) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 134150821412912) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 1107975676205858852) (lf 3162439) (lf 3162439))) (node (node (lf 15906218149) (lf 7526983236581629083676) (lf 15906218149) (lf 15906218149)) (node (lf 14027432133) (lf 12080234548) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 138005085552756) (lf 139104127639725) (lf 139104127639725)) (node (lf 3449251) (lf 1153055656166457382) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483200005) (lf 810737552788455440) (lf 114362497417264) (lf 2483200005)) (node (lf 35737416622125) (lf 8264916049926136627228) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 131953610063926) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268774) (lf 1130537662727225452) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 711647915559436422) (lf 1134996726899245086) (lf 1153055657374416952) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 7084333437505344225310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1130511268139532302) (lf 6510288981) (lf 6510288981)) (node (lf 135805928128694) (lf 6789149498030877360148) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1286299) (lf 1080969474624847936) (lf 1108015264664830060) (lf 1286299)) (node (lf 1548349) (lf 7895990182247599030312) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 138002669273124) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 9002893895968383074326) (lf 3309861) (lf 3309861))) (node (node (lf 127004935774343) (lf 6420178585559972954128) (lf 127004935774343) (lf 127004935774343)) (node (lf 125358017388738) (lf 123156845821996) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449927719) (lf 140749837656120) (lf 7449927719) (lf 7449927719)) (node (lf 3473749) (lf 1153049058962374692) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355835527) (lf 756694358065217564) (lf 1071975465952673840) (lf 13355835527)) (node (lf 62126769446953) (lf 7822284264148849655836) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400518164) (lf 9298239982621621616704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363565) (lf 936838891976294414) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 9076770969544670511172) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 7969885233938512265236) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 253981) (lf 112163272900684) (lf 9076870059731589120088) (lf 253981)) (node (lf 12685058205) (lf 8855301938875533361192) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 114360350629926) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128485) (lf 7084333429808762830864) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 8855301942174068244526) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 1130538759554515012) (lf 7584161865) (lf 7584161865)) (node (lf 3408225) (lf 7969822193439333613606) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 918841536836894748) (lf 936856486981173304) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 8855446073854818779212) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 8560172033800502018062) (lf 7986913395) (lf 7986913395))) (node (node (lf 116560313417877) (lf 810743601377476654) (lf 1098992671576195142) (lf 116560313417877)) (node (lf 532537) (lf 8855355976573503766558) (lf 532537) (lf 532537)) (node (lf 1826971) (lf 747682760361295894) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 1153055654958497812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794689) (lf 1008922877850550356) (lf 1153055660998295662) (lf 794689)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 108862053597232) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875))) (node (node (lf 11611234443) (lf 9298113855443775946768) (lf 11611234443) (lf 11611234443)) (node (lf 1495245658989871172) (lf 7084369478396991160372) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 15906726059) (lf 140754334302278) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 1071971071664439334) (lf 3285391) (lf 3285391)))) (node (node (node (lf 25840603766799) (lf 756694358199435294) (lf 8560262128882793775160) (lf 25840603766799)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 138552693194836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 8781623034677966864398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851410) (lf 1008905283517022260) (lf 1153052359779008582) (lf 963870386419851410)) (node (lf 1564861) (lf 6420241649148895789096) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1071941933532561430) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1044917583901753366) (lf 3482023) (lf 3482023))) (node (node (lf 810742502202319010) (lf 16107724912) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 8707691955289546227748) (lf 3293511) (lf 3293511))) (node (node (lf 61026184060967) (lf 8264852999531353325596) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480325) (lf 9298167918430513791028) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 1130531064315183192) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375485) (lf 114361557778480) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 1098979471933243440) (lf 90117)) (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339945998) (lf 7896071254737473241142) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 140754334449752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 81604190059559036492267526) (lf 864780749256523806) (lf 1153040264211398712) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 9076861011850404134926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825393685) (lf 864791194952532022) (lf 1071975472529522776) (lf 3825393685)) (node (lf 1564851) (lf 7527046293573482151976) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 140754333909014) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 140747555078166) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 11543314476) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1130522266074546232) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 1153030367264423972) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 107212047974416) (lf 1107994367903711280) (lf 2617368583)) (node (lf 62125695688745) (lf 8855220867485170778140) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 1130538762775740532) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 13087522846) (lf 8707755023276515573828) (lf 1187857)) (node (lf 135802102669491) (lf 95668115193886) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 1044920335231418382) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 972858889278455828) (lf 7986913369) (lf 7986913369))) (node (node (lf 10478164998020038606868) (lf 13087801408) (lf 1108019662711341172) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1130534359360454692) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 8560181045397803286550) (lf 3260711) (lf 3260711))) (node (node (lf 8486285992611741450374) (lf 8264852992934283558928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 7084369475098456277038) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 138002669535300) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 828753594659766310) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11275468934) (lf 783715955829489692) (lf 1071984262045827120) (lf 11275468934)) (node (lf 91882494582086001678942224) (lf 1080949679992668188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705007239381) (lf 1008922871206674504) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419347177) (lf 882783596853985294) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704425477) (lf 918828892922937388) (lf 8781713136357328388164) (lf 5704425477)) (node (lf 3825655861) (lf 864777995108745246) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 137998641790996) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 1107999867475509268) (lf 2056427) (lf 2056427))) (node (node (lf 532511) (lf 1080976073842098252) (lf 9076861061328427384936) (lf 532511)) (node (lf 1564735) (lf 112161460944936) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1062940781927301158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1153049058022850582) (lf 3424565) (lf 3424565))) (node (node (lf 12416524455) (lf 9297969740255699828752) (lf 12416524455) (lf 12416524455)) (node (lf 1477229061188665412) (lf 112161863598126) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 132506789388457) (lf 138002669551686) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539297) (lf 1153022670817132582) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13758603403) (lf 1008895937198424092) (lf 7969885253729721565240) (lf 13758603403)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 14227767374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 8560181040999756775438) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 107214061289518) (lf 8781623065464292442182) (lf 47832447049751)) (node (lf 106115288703145) (lf 10603839518) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 828744803063103510) (lf 1663131) (lf 1663131)) (node (lf 141304224555201) (lf 8707601875600417259542) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 95669054717996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 127553751547952) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 891802890870849572) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 138548129792016) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9298023803242437673012) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 127557308735592) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457393) (lf 9076770953051996094502) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 702640711203520528) (lf 114362363183152) (lf 1597575)) (node (lf 131403384938639) (lf 7527028272577902870556) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 963870381587365942) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007367613317292) (lf 1130534363923857512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387275) (lf 918821190502998046) (lf 1153049060304551992) (lf 96216999387275)) (node (lf 1499191) (lf 7527046288075924013086) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130493675953225742) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 936831195797438484) (lf 2023543) (lf 2023543))) (node (node (lf 466965) (lf 107215269199936) (lf 1062977069367787624) (lf 466965)) (node (lf 1466539) (lf 8855211866882985787432) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 137999715532836) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 8781478923887937257494) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 702640711941718032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 11543363628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 1130533261190987832) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 1071971071530221604) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 1080943082922860560) (lf 129756331606064) (lf 4765048839)) (node (lf 35737416605737) (lf 8264952078723155656732) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 12885540928) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913457) (lf 6124994650483552600078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940559) (lf 810740302842593320) (lf 1044949475913433156) (lf 14026940559)) (node (lf 135802102669463) (lf 7896017198347805163550) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 1130533258372415502) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986683961) (lf 8707691946493453205524) (lf 7986683961) (lf 7986683961))) (node (node (lf 2080563215) (lf 116553870278723) (lf 8781695132953935151192) (lf 2080563215)) (node (lf 8389107757) (lf 7084369471799921393704) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 91269867372582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 1062963871335940118) (lf 3391789) (lf 3391789))) (node (node (lf 26940786663461) (lf 6715371526736136437776) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 100067235512366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1130522266879852612) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 972868784883105830) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11275468934) (lf 819744752848519196) (lf 1108015258624950320) (lf 11275468934)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 14362001480) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818464107210014928) (lf 1071934784022118414) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117108525670547) (lf 1080958479508570156) (lf 1153052359644790852) (lf 117108525670547)) (node (lf 466999) (lf 8855301933377975222302) (lf 466999) (lf 466999)) (node (lf 1810643) (lf 1130512368053829652) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 9002983966861419020308) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6510092319) (lf 13691543628) (lf 1153055660595642472) (lf 6510092319)) (node (lf 4228309039) (lf 8855401018067335692328) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 1153052356557783062) (lf 3408183) (lf 3408183))) (node (node (lf 128105521160357) (lf 8265006115321614434320) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 11677581358) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542568) (lf 1130531063107223622) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211625) (lf 1153029267886997542) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13758734493) (lf 1080971123422527516) (lf 972891881070067768) (lf 13758734493)) (node (lf 101716973740197) (lf 138548935098396) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 16912449614) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 972891878251495438) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145171) (lf 11678277678) (lf 9003056051943247773766) (lf 118209782145171)) (node (lf 105565532897448) (lf 9298122870339612098590) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 6789149499130388987926) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8855247897879028072492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 130852286480432) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 1062939679261065252) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238059478307651620) (lf 6641539521041959993372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480331) (lf 8855355988668131672116) (lf 15906480331) (lf 15906480331)) (node (lf 110016382146554406048989228) (lf 138004548681836) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375481) (lf 9076861025044543668262) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335443) (lf 878288798419763216) (lf 1071964470836232240) (lf 1335443)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131956429430928) (lf 8265105215404137693238) (lf 131956429430928) (lf 131956429430928)) (node (lf 110620845065368920025317422) (lf 140754334580840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 9003083065844430651448) (lf 96217938911371)) (node (lf 65424633258023) (lf 8855211861385427648542) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 137998239137806) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 936838892378947604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 954870336271843392) (lf 140753059315816) (lf 237595)) (node (lf 2056363) (lf 7084333443002902364200) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 114360215437339) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 936856484699471894) (lf 3178789) (lf 3178789))) (node (node (lf 96218610196615) (lf 85771570872336) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 117659287601196) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 1098979474550980664) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 8560262117887677497380) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 9664225296) (lf 17181573168) (lf 1630343)) (node (lf 62126769446957) (lf 100066027552796) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138928) (lf 8781325797102559870990) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013707411) (lf 11275624488) (lf 1107999870696734788) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 98966650126366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034163412) (lf 1130538755930636302) (lf 15034163412) (lf 15034163412)) (node (lf 7047159865) (lf 7969876226739257507860) (lf 7047159865) (lf 7047159865))) (node (node (lf 999903581552459926) (lf 1335368) (lf 9003074076237361938520) (lf 999903581552459926)) (node (lf 12953559197) (lf 7527136365566029725736) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 1130511269750145062) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359023) (lf 140751448227862) (lf 3359023) (lf 3359023))) (node (node (lf 57727649128487) (lf 7084324422609508073488) (lf 57727649128487) (lf 57727649128487)) (node (lf 126457193447558) (lf 7822284274044454305838) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 1107976775717486630) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1400971) (lf 89620667236380) (lf 1108019656671526960) (lf 1400971)) (node (lf 12282388627) (lf 8265096193911231774748) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 13690847308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731804368) (lf 7305793436785970806798) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 116558702747794) (lf 11544059948) (lf 1044949476047650886) (lf 116558702747794)) (node (lf 3825639465) (lf 10603790366) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 141304224719069) (lf 9076861015148939018260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362313745) (lf 138551552344142) (lf 9076897092324469669996) (lf 4362313745)) (node (lf 12953575599) (lf 9298239969427482083368) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 101163324604464) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 6789149506826970382372) (lf 3440955) (lf 3440955))) (node (node (lf 1400875) (lf 9664266256) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939)) (node (lf 3244397) (lf 972891879862108198) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112161730035850) (lf 10940022812) (lf 1098992670636671032) (lf 112161730035850)) (node (lf 134702322573461) (lf 7084306415907579953182) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415255) (lf 123159530176596) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 1107999867072856078) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 9003074066341757288518) (lf 118209782145159)) (node (lf 516139) (lf 9298239963929923944478) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1130531059885998102) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 891795194289455126) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 1135039058432458864) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441906360) (lf 100067101294636) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 138005084799024) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 140748494602276) (lf 3211591) (lf 3211591))) (node (node (lf 1062952877763674276) (lf 711654508266242076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906513101) (lf 8265096207105371308084) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 138005219770486) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506553) (lf 1153056755678101542) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 972886377069330480) (lf 4630683653)) (node (lf 26941189365777) (lf 8855211860285916020764) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309199059) (lf 138550679928886) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 140754334613612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783705509597364358) (lf 1134993975838007326) (lf 1153056756886061112) (lf 783705509597364358)) (node (lf 93696104703966975552176150) (lf 783713201815928862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 1130512367651176462) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 936839991890591764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302683) (lf 1135012670153392192) (lf 140753327751276) (lf 1302683)) (node (lf 4362575925) (lf 8264925063722461151272) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130522264732368932) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 9076680872263355498518) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 6715326490739862650896) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554259650) (lf 131952938975276) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798663) (lf 140754334187576) (lf 7986798663) (lf 7986798663)) (node (lf 3490133) (lf 9076861023945032040484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 878294296783290396) (lf 1098997064119550000) (lf 11208417415)) (node (lf 62125695639569) (lf 7896071240443822080028) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307530437) (lf 131954281152576) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 1153011674090078222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 1153040265016705092) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 738675560972320788) (lf 778323) (lf 778323)) (node (lf 1693417238545760312) (lf 1153030366190682132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080612369) (lf 954875276826345539) (lf 1153052360986968152) (lf 2080612369)) (node (lf 16980091061) (lf 9298023796645367906344) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 138002669289510) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 9076770944255903072278) (lf 3211569) (lf 3211569))) (node (node (lf 57728185999397) (lf 8855220860888101011472) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 105564793733166) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 140750642962500) (lf 7584161833) (lf 7584161833)) (node (lf 3440993) (lf 8560118003799113007142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10537279627) (lf 954852741669879836) (lf 7969876246530466807864) (lf 10537279627)) (node (lf 1482805) (lf 8855401011470265925660) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9298167931624653324364) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 9002893891570336563214) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1107999870830952518) (lf 1237015)) (node (lf 466985) (lf 9298077834343338311710) (lf 466985) (lf 466985)) (node (lf 1728715) (lf 85222217875478) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1153056754470141972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092305) (lf 1080980471888609364) (lf 1153056760509939822) (lf 6510092305)) (node (lf 12819226783) (lf 783720898397323308) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 138001997414448) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935))) (node (node (lf 15772000427) (lf 116557896908816) (lf 15772000427) (lf 15772000427)) (node (lf 1495254455082893380) (lf 8264961099116549947444) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040943819) (lf 118761215164443) (lf 16040943819) (lf 16040943819)) (node (lf 3342703) (lf 1107999868683468838) (lf 3342703) (lf 3342703)))) (node (node (node (lf 43432789811215) (lf 774708756708950046) (lf 8707836081472738623544) (lf 43432789811215)) (node (lf 134702591025301) (lf 8264898036627138740254) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 123159664394326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 9002983963562884136974) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 1080962877555081268) (lf 1153055658313941062) (lf 963870385950048390)) (node (lf 1548467) (lf 6641602578033813061672) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1130534358420930582) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1062931982679670806) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855906) (lf 16912769148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 891813891691561016) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 9002839860469435924516) (lf 3342663) (lf 3342663))) (node (node (lf 61026184060943) (lf 8855148809891132719132) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1130533263338471512) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391869) (lf 972878680487821360) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1107986671322202160) (lf 1138823)) (node (lf 131403384971431) (lf 6641584557038233780252) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 8265006136212335362102) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 1062977065811017832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81605370723237347941498886) (lf 864777994370547742) (lf 8781695115361749106744) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 6641602572536254922782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 1135041812513849524) (lf 1153051256509267982) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972877333) (lf 963870386754863158) (lf 1098997070293794904) (lf 5972877333)) (node (lf 1564843) (lf 774711500119310376) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7305739397988488773654) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 7084252365015470014480) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1044936279022436408) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 972891879727890468) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 918813493921603600) (lf 140750776483888) (lf 4764852231)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 112163071557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 140754334679156) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 774711505823563816) (lf 9002902928456405270596) (lf 3288473615)) (node (lf 135802505339063) (lf 7084360459103108497438) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 1130531059349127182) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 7305739396888977145876) (lf 7986913337) (lf 7986913337))) (node (node (lf 12684861589) (lf 112155286896707) (lf 140753864622196) (lf 12684861589)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1153030366324899862) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 86871082516496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 819750794525327406) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 972885277557686299) (lf 15638257863) (lf 15638257863)) (node (lf 3473751) (lf 882796790993518630) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1179782) (lf 878297595318222876) (lf 1108013059601662000) (lf 1179782)) (node (lf 91882494649641645491191824) (lf 10469572636) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237781) (lf 1135023662652096584) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856721) (lf 891790796242944014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704687637) (lf 918841537910636588) (lf 9003074065242245660740) (lf 5704687637)) (node (lf 4362543159) (lf 7822284265248361283614) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 828747553519894548) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 140751448211476) (lf 2072701) (lf 2072701))) (node (node (lf 794655) (lf 1135019267223158860) (lf 1153051262549065832) (lf 794655)) (node (lf 4362592311) (lf 11274928168) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1071947981182058534) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 9076861016248450646038) (lf 3506485) (lf 3506485))) (node (node (lf 128105521160359) (lf 98965710602256) (lf 128105521160359) (lf 128105521160359)) (node (lf 1477237857281687620) (lf 954858784151945262) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131957033582820) (lf 972886381565771846) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195235) (lf 7305793449980110340134) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11611119761) (lf 1008913529384468508) (lf 8707755016679445807160) (lf 11611119761)) (node (lf 93091568025198314593337380) (lf 123155772080156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 14362001486) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 9002902898769591320590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 1008901984982138926) (lf 9076770970644182138950) (lf 84023517546408279781031942)) (node (lf 864792845495992488) (lf 8855392005370522796062) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303419248833) (lf 9002749780780306956310) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 7084360466799689891884) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 138004279394352) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 114360215535652) (lf 3506497) (lf 3506497))) (node (node (lf 59926403964965) (lf 6198817663272125448220) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432139) (lf 954862082686779444) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930605) (lf 138004280246376) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 1153040263003439142) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 878287698908119056) (lf 972885277557686320) (lf 1204363)) (node (lf 855780147877691534) (lf 7822176177757792567324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131956429430988) (lf 12214403126) (lf 131956429430988) (lf 131956429430988)) (node (lf 1957999) (lf 1130537662458789992) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 918841536971112478) (lf 9003074058645175894072) (lf 87420906365063)) (node (lf 31339772698647) (lf 774706002561171486) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 747682759824424974) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 8707538824106122330132) (lf 7986667575) (lf 7986667575))) (node (node (lf 729109) (lf 918839888039215168) (lf 1071984268622545000) (lf 729109)) (node (lf 1466523) (lf 9297933724652820332584) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 828752501791981604) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 9076626829067826954262) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 7822122127965194256400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9298113870836938735660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1071957876786708536) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 1098992669294493732) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171591) (lf 1134996725959720976) (lf 130855843250224) (lf 1171591)) (node (lf 26941055115281) (lf 9297969746852769595420) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 675618012652552206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1712273) (lf 1008898686447255592) (lf 1062963874422947908) (lf 1712273)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687700) (lf 1071941932995690510) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597337) (lf 8781478922788425629716) (lf 7852597337) (lf 7852597337))) (node (node (lf 86441664369572064459407374) (lf 123156241842248) (lf 9003056061838852423768) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 137999849750566) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 1071971070590697494) (lf 3440941) (lf 3440941))) (node (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 864786790799114286) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 1044942876092203076) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1044926379994775590) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1376400) (lf 878301993364799516) (lf 140753326932016) (lf 1376400)) (node (lf 12282405043) (lf 963856087936253980) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 15033172040) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 140747018207246) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283283) (lf 1080971124496269356) (lf 1153055658179723332) (lf 117110136283283)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1044920335634071572) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 8781695095570539806740) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237585) (lf 13690830915) (lf 1153056760107286632) (lf 237585)) (node (lf 4228309023) (lf 117659019165736) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 9076897045045469675542) (lf 3506487) (lf 3506487))) (node (node (lf 15637749925) (lf 8855301925681393827856) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 8855392014166615818286) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582760) (lf 1062958374113345606) (lf 131957033582760) (lf 131957033582760)) (node (lf 3309929) (lf 936857585284857894) (lf 3309929) (lf 3309929)))) (node (node (node (lf 94568470151306) (lf 1134996726765027356) (lf 1044949475108126776) (lf 94568470151306)) (node (lf 101716973740181) (lf 6346436652957855711262) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 117661971955796) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 1044949472289554446) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488007) (lf 11677491246) (lf 9076843028238220197958) (lf 100615985488007)) (node (lf 105565532881064) (lf 117658348077086) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 7305658333195195957270) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88255274414894044227608610) (lf 15033720928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 9297969755648862617644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 130850138996784) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 1071946878650023972) (lf 3293509) (lf 3293509))) (node (node (lf 11068532865974057410602) (lf 7084261378811794538524) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 121510062301381) (lf 9298077846437966217268) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 130855843618926) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408249) (lf 1153051258119880742) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597587) (lf 774708755769425936) (lf 1098986069003108400) (lf 1597587)) (node (lf 1071961176664227982) (lf 7527046286976412385308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1071986464089030764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 1153052358839484472) (lf 96217938911367)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 828747553117241358) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 8707601874500905631764) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 253979) (lf 1008911880586788928) (lf 1071986467645800556) (lf 253979)) (node (lf 2056347) (lf 783718698971414568) (lf 2056347) (lf 2056347)) (node (lf 6510338127) (lf 114360216412196) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 7969876227838769135638) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 6198817656675055681552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276964839618) (lf 8855446056262632734764) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 9076770951952484466724) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 1044953867785797680) (lf 10134610055)) (node (lf 62125695672337) (lf 7527136358968959959068) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974708232082422267924) (lf 117660629778496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527921200) (lf 9076473702282449567758) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 140751448604740) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 140747018035214) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 1153029266679037972) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 999903581552459918) (lf 589891) (lf 9076861052532334362712) (lf 999903581552459918)) (node (lf 16980123837) (lf 7822284270745919422504) (lf 16980123837) (lf 16980123837)) (node (lf 9445746397716005191888) (lf 891803996086911014) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457327) (lf 8560262110191096102934) (lf 3457327) (lf 3457327))) (node (node (lf 57728185999399) (lf 8855211853688846254096) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1130534361507938372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 140748628820006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1663115) (lf 85766739353628) (lf 140753863868464) (lf 1663115)) (node (lf 16308953267) (lf 8855392004271011168284) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 116561923440716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 936856484162600974) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 116560313360530) (lf 11543273516) (lf 1062963874557165638) (lf 116560313360530)) (node (lf 466997) (lf 7822338308443889827870) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 140754333892628) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 1153051256911921172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 532497) (lf 639043) (lf 1153055660864077932) (lf 532497)) (node (lf 12953575583) (lf 131952670539816) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 138001057775664) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 936839992964333604) (lf 3473723) (lf 3473723))) (node (node (lf 3154485291) (lf 112159850332176) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 131953073193006) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235)) (node (lf 3162479) (lf 1044949473900167206) (lf 3162479) (lf 3162479)))) (node (node (node (lf 112161730035856) (lf 10469531676) (lf 1107999869891428408) (lf 112161730035856)) (node (lf 103916265447573) (lf 7527028273677414498334) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 9298239993616737894484) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 140751448162318) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 819742003734659206) (lf 878307492533633076) (lf 9076861042636729712710) (lf 819742003734659206)) (node (lf 417835) (lf 131951999451166) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1062934734277804054) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 114359276011542) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 16107462768) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 864785691287486508) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 138005219033136) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 936849888569131044) (lf 3227975) (lf 3227975))) (node (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 17181925584) (lf 132507057823917) (lf 132507057823917)) (node (lf 3187075) (lf 882806686598234160) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630814725) (lf 864780748316999696) (lf 1044943972181000240) (lf 4630814725)) (node (lf 62125695688749) (lf 94568469331996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 954868679756546112) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 1130537662861443182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908618) (lf 1135014319085289502) (lf 936857587298123844) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 114359612325902) (lf 5973385289) (lf 5973385289)) (node (lf 135805122822326) (lf 8781397857995132813332) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269907) (lf 1135014321366990912) (lf 1099009164921700462) (lf 1269907)) (node (lf 4362575917) (lf 8855220874082240544808) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1044925283906158628) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 1153029266813255702) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 7084261372214724771856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839618) (lf 138550008840236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631)) (node (lf 3539285) (lf 1153051257985663012) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 774708756574732316) (lf 1108004263508508720) (lf 13355901063)) (node (lf 62126769446929) (lf 8265006121918684200988) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771155) (lf 138551351017536) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363561) (lf 936839991487938574) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 864785697394393132) (lf 8707908145663846449220) (lf 1220629)) (node (lf 1515577) (lf 9297978755151535980574) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1130493676355878932) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1044949472692207636) (lf 1024123) (lf 1024123))) (node (node (lf 4362330141) (lf 1008918477656555596) (lf 9076897081329353392216) (lf 4362330141)) (node (lf 12684992669) (lf 105564391079976) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1130522264866586662) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244337) (lf 1153040261929697302) (lf 3244337) (lf 3244337))) (node (node (lf 57728186064937) (lf 9297942718657935556624) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333745223) (lf 954858784151896110) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 140754334285892) (lf 7047028777) (lf 7047028777)) (node (lf 3473761) (lf 8707691956389057855526) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11611021451) (lf 954848888547205148) (lf 8707746009480191049784) (lf 11611021451)) (node (lf 31339638464533) (lf 9298122869240100470812) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 123158993305676) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 1153029266276384782) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 878307492130979886) (lf 140751448621126) (lf 3691241495)) (node (lf 106115288719541) (lf 112160789856286) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 82471626866710) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 738672805482364950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 1135023665269669972) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 13959913520) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 1153012775078117412) (lf 3375425) (lf 3375425))) (node (node (lf 11745452171) (lf 117657408552976) (lf 11745452171) (lf 11745452171)) (node (lf 1495254456089550922) (lf 864790089333997620) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 9224444023324234301610) (lf 118761215713368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375473) (lf 140751448358950) (lf 3375473) (lf 3375473)))) (node (node (node (lf 43433863553039) (lf 774706001822973982) (lf 8781623057767711047736) (lf 43433863553039)) (node (lf 134702322458773) (lf 8855193846986918133790) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 131955757547606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 9076770939857856561166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851398) (lf 1135006073083625524) (lf 1153056757825585222) (lf 963870386419851398)) (node (lf 1548459) (lf 6715389554328785485864) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 1098963531296833558) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1071939182068629526) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102818) (lf 16912449603) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445)) (node (lf 3375433) (lf 1153022670682914852) (lf 3375433) (lf 3375433))) (node (node (lf 61026049777679) (lf 9297870667660967264284) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 9298239976024551850036) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1130534362850115672) (lf 139104127590573) (lf 139104127590573)) (node (lf 3416479) (lf 1044936275599491120) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1204359) (lf 3383707) (lf 140749836845104) (lf 1204359)) (node (lf 105015105872015) (lf 7084306414808068325404) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556881) (lf 8855301946572114755638) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368015970476) (lf 1130533264412213352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81605370723245044590043142) (lf 878307491057238046) (lf 9003056044246666379320) (lf 81605370723245044590043142)) (node (lf 9002857884217955877012) (lf 6715389548831227346974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 138554572243056) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 1153052356020912142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 466967) (lf 12215148598) (lf 1108004269548552280) (lf 466967)) (node (lf 1564827) (lf 7895981175048344272936) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1130494776941264932) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 936849887629606934) (lf 3424537) (lf 3424537))) (node (node (lf 88858040197222780681601030) (lf 702640711539064848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813)) (node (lf 3440973) (lf 1044949473765949476) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617434119) (lf 954842291477438480) (lf 118761215164464) (lf 2617434119)) (node (lf 62126769446959) (lf 7084360458003596869660) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610181) (lf 1080969471202017344) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 140754334695542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187983) (lf 783718705078321192) (lf 9076689904751377694788) (lf 1187983)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 1062927584632987662) (lf 794713) (lf 794713)) (node (lf 7986815065) (lf 936849887495389204) (lf 7986815065) (lf 7986815065))) (node (node (lf 990895282651873428) (lf 112163272884296) (lf 140753998839926) (lf 990895282651873428)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1130538757407031332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 972891878788366358) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 6346436645261274316816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 819750794927980590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 972885282054144068) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 891803990382477350) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275468934) (lf 810737553593761820) (lf 140753058463792) (lf 11275468934)) (node (lf 91882494649641645491159056) (lf 8855355975473992138780) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134704738771141) (lf 14227767368) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347153) (lf 114358739140622) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801187861) (lf 107213927071788) (lf 9076861041537218084932) (lf 46732801187861)) (node (lf 4362543159) (lf 7896071241543333707806) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1130504671472320532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 8560262109091584475156) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362330129) (lf 1135019264605519939) (lf 1153052362060709992) (lf 4362330129)) (node (lf 4362592303) (lf 9298113868637915480104) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130534359494672422) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 1153051257046138902) (lf 3522869) (lf 3522869))) (node (node (lf 15637749927) (lf 819734302253563920) (lf 15637749927) (lf 15637749927)) (node (lf 1477237858288345156) (lf 963865983540903982) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 1080992019110461608) (lf 1130522267014070342) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342691) (lf 936856485773213734) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13758603409) (lf 1080953531236483100) (lf 9076689898154307928120) (lf 13758603409)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415315) (lf 15033172046) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 9076689875064563744782) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 1080959579020197934) (lf 1153040265150922822) (lf 100615985488019)) (node (lf 105565532897460) (lf 9298113863140357341214) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 882790749182656534) (lf 1810525) (lf 1810525)) (node (lf 141304157569248) (lf 1153011674626949142) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 7527082324569524437036) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 129752774836272) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 972867685371478052) (lf 3547567) (lf 3547567))) (node (node (lf 33538393350181) (lf 6346391615862070296604) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871749) (lf 1135006070465953844) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 129756331606043) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506545) (lf 8781695105466144456742) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335435) (lf 734173610343907344) (lf 1044942872669356080) (lf 1335435)) (node (lf 1071961176664260774) (lf 8264898035527627112476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422757008) (lf 112162400469046) (lf 131955422757008) (lf 131955422757008)) (node (lf 62129856700463) (lf 1130538761970434152) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387271) (lf 107212987547678) (lf 9076861034940148318264) (lf 96216999387271)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1130494775464869902) (lf 6510288983) (lf 6510288983)) (node (lf 65427854778423) (lf 738671705970737172) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 729145) (lf 918841539252813888) (lf 1099005866386817128) (lf 729145)) (node (lf 2056371) (lf 94569274638376) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 1130504672546062372) (lf 16980353181) (lf 16980353181)) (node (lf 3473695) (lf 1153022669743390742) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120685952352403462) (lf 8264843985735028801552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 1107999868549251108) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 1134986279256612880) (lf 134154378182704) (lf 1237127)) (node (lf 62125695672361) (lf 98966515908636) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 9298113881832055013440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171752) (lf 7305586271203111387150) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 1080956280485314600) (lf 1071971073677705284) (lf 1204243)) (node (lf 135801968320663) (lf 8855247890182446678046) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376788) (lf 1130534357884059662) (lf 14564376788) (lf 14564376788)) (node (lf 7852597305) (lf 9002839851673342902292) (lf 7852597305) (lf 7852597305))) (node (node (lf 855771350710796430) (lf 131954482479176) (lf 9076843038133824847960) (lf 855771350710796430)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 828753601303609382) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 1098992668354969622) (lf 3457325) (lf 3457325))) (node (node (lf 57727112241189) (lf 92368640737296) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200121538) (lf 7527136368864564609070) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 1071947978161651750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 864780749122306076) (lf 1108016358136594480) (lf 1138699)) (node (lf 12148170899) (lf 1080949679992717340) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 16107044936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 936849887092736014) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136348821) (lf 1135001675037114412) (lf 1153056757691367492) (lf 117110136348821)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1153049057888632852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 532509) (lf 13691805772) (lf 9076870070726705397868) (lf 532509)) (node (lf 4228243487) (lf 8855446054063609479208) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 140754334040102) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 1153056754604359702) (lf 3359035) (lf 3359035))) (node (node (lf 15637881001) (lf 105562780467216) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 116559910174766) (lf 13758980235) (lf 13758980235)) (node (lf 131957033566376) (lf 1130533262130511942) (lf 131957033566376) (lf 131957033566376)) (node (lf 3342697) (lf 8560181054193896308774) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112160656195722) (lf 1134992876326379548) (lf 1062963873617641528) (lf 112160656195722)) (node (lf 134702591025331) (lf 6420223629252828135454) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 8855446078252865290324) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 1062963870799069198) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532423) (lf 13087653934) (lf 1153049061244076102) (lf 118208171532423)) (node (lf 499739) (lf 8855446048566051340318) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 138002669158422) (lf 6510321693) (lf 6510321693)) (node (lf 141303352131776) (lf 8781397859094644441110) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88255274378863047984037892) (lf 15033172035) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 98967589650476) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 138004682096688) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 1098968476816900132) (lf 3342661) (lf 3342661))) (node (node (lf 15906218155) (lf 711654507863588892) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323589) (lf 112162266251316) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 138004682899566) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424633) (lf 1153052357631524902) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 873787397950750854) (lf 783715955024183312) (lf 140750642249776) (lf 873787397950750854)) (node (lf 26941189365801) (lf 7895981168451274506268) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 1080971123556745246) (lf 9076897063737167347768) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729175) (lf 1130504671069667342) (lf 729175) (lf 729175)) (node (lf 135805928259766) (lf 1153011674492731412) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 221195) (lf 1008913531800387648) (lf 1099008065410072684) (lf 221195)) (node (lf 9224227824150015983770) (lf 783718699374067752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 114360216150052) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 8560172038198548529174) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 6346391609265000529936) (lf 100616656707719) (lf 100616656707719)) (node (lf 116561924366530) (lf 9298167914032467279916) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 1153040262869221412) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 878288799225069596) (lf 1062968266563715120) (lf 11208351879)) (node (lf 35737416572945) (lf 864776895597117468) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726246480931749908) (lf 123158187999296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1153003977508569102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 8707836088069808390212) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 819741998432305182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 140754333843470) (lf 761939) (lf 761939)) (node (lf 1693418338862694456) (lf 936857584076898324) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 8191210140077751713934) (lf 1597512) (lf 1153051261475323992) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 8265006128515753967656) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764496) (lf 1130512369261789222) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522863) (lf 8707836062781040951318) (lf 3522863) (lf 3522863))) (node (node (lf 31339370061861) (lf 94567664025616) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 8265006131814288850990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1130537660042870852) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 936849888703348774) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476787339) (lf 918820090991370268) (lf 140753998102576) (lf 11476787339)) (node (lf 16308920467) (lf 9298113862040845713436) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 117661435084876) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 7969876223440722624526) (lf 1990771) (lf 1990771))) (node (node (lf 954862087519248530) (lf 13087637548) (lf 1071971073811923014) (lf 954862087519248530)) (node (lf 4362543145) (lf 7896125284738862252062) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 738675561106538518) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 9076870022348193775636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 794641) (lf 1597518) (lf 1153056760375722092) (lf 794641)) (node (lf 12819292335) (lf 138549740404776) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 138001863180336) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 7969741127546529169444) (lf 3506491) (lf 3506491))) (node (node (lf 11745468587) (lf 9664315408) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 138550143057966) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 140750777180230) (lf 15906726091) (lf 15906726091)) (node (lf 3244399) (lf 1062963872409681958) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1171471) (lf 13087506460) (lf 140751448506424) (lf 1171471)) (node (lf 101716973625493) (lf 756691604051656734) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 131955623329876) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 8560262105793049591822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963857191810515078) (lf 954862087988478004) (lf 1153051260267364422) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 138549069316126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130533258909286422) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 972859988790083606) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 16107044931) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 17181925424) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 8560118002699601379364) (lf 3260743) (lf 3260743))) (node (node (lf 26941189316623) (lf 7895918118056491204636) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738501) (lf 117659824472116) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 1044953871208480856) (lf 139104396091597) (lf 139104396091597)) (node (lf 3219847) (lf 891813885987192880) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1062958370958917680) (lf 1105927)) (node (lf 35737416622121) (lf 7084333436405832597532) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309215443) (lf 1135012667535720512) (lf 16309215443) (lf 16309215443)) (node (lf 131957436268718) (lf 1130538762373087342) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206245908614) (lf 10940039198) (lf 7969885260326791331908) (lf 783713206245908614)) (node (lf 101717107957927) (lf 8264925058224903012382) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 138002669092878) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 828743699055116308) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 12886237248) (lf 1108016364176457838) (lf 1269899)) (node (lf 4362575901) (lf 95668786282536) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130531060825522212) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 936857584211116054) (lf 3211559) (lf 3211559))) (node (node (lf 6715398561535624495238) (lf 711647911196475408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 1153052357497307172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 774704902311346204) (lf 140751984590896) (lf 13356032135)) (node (lf 91880723694654925561987088) (lf 8855301932278463594524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 13690830920) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 7969741115451901263886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557007381) (lf 878307491996762156) (lf 9076843027138708570180) (lf 3557007381)) (node (lf 35737953558581) (lf 100066161770526) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130494775867523092) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1062963871201722388) (lf 2072827) (lf 2072827))) (node (node (lf 6509813789) (lf 1080976071694614604) (lf 1153055659521900632) (lf 6509813789)) (node (lf 16980091053) (lf 11274879016) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214430691536) (lf 1044926383417786406) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 8781695096670051434518) (lf 3375413) (lf 3375413))) (node (node (lf 101716168335525) (lf 95667175669776) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 1080959575597318190) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 114362497417243) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490145) (lf 9002839861568947552294) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13758505099) (lf 954870333855924252) (lf 1153029269094957112) (lf 13758505099)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 131955086458956) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 936857583674245134) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 918829992434565166) (lf 8560262136579375169606) (lf 5838725143)) (node (lf 101717107974313) (lf 954849988058923038) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 137998776008726) (lf 1728667) (lf 1728667)) (node (lf 141304224686305) (lf 6789140491931134230550) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 319523) (lf 1135023662652096579) (lf 319523) (lf 319523)) (node (lf 4362575921) (lf 8264925065921484406828) (lf 4362575921) (lf 4362575921)) (node (lf 1990819) (lf 16846028848) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 828752495148138532) (lf 3408193) (lf 3408193))) (node (node (lf 15772016811) (lf 123154966773776) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153092) (lf 7822284277342989189172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 118761215451224) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 8560262118987189125158) (lf 3408241) (lf 3408241)))) (node (node (node (lf 43433863536651) (lf 878296495940796446) (lf 9002983986652628320312) (lf 43433863536651)) (node (lf 6936804533563976614036) (lf 9297915704756752678942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 138552827412566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 8781695092272004923406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 1044953874765250648) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7084324435803647606824) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130537656955863062) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 1098960780235505686) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682362613922) (lf 16913031292) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 114361558589496) (lf 16443613413) (lf 16443613413)) (node (lf 3408201) (lf 936856485638996004) (lf 3408201) (lf 3408201))) (node (node (lf 91277957943850287122169894) (lf 86871887822876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879339946054) (lf 131953475846196) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 1130537661385048152) (lf 139104127393965) (lf 139104127393965)) (node (lf 3441021) (lf 1062950674377408560) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p30868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49960a081551595498e1ab82b0a4c302c407b525f8a8a151c30d525da0da41c4313906ea4b7043c0868ea6a4b3164c2ca8fcca4af02c406a52559c8e39bc3168e6ca4a7014404d525180a201c234ec6bf0dd51a6634c85510d39493e815902d0c4e40a291dc14d02ae29928bbc11b22ee1392065c0cb247549360b1924b8b62069a924c3532355491e81790290d5a409a922c141159d490e0a68a40a4830c140f9523f82ae48f60aa8c368a7f055c91e453d8a7e132429e475985ee1d9c3ac439d86fa16141ce8509089a049a91ec141029a27e291dc509024d48e60a0815702aa2b2291bc6970d2a0abc23d5235855611ea919c3530c35479e0ab91e6a463148429b522f82aa05040a689eca45b047c08c806ea457014404c5229841a027a913c16503b2005a912d16101a1488e147818ca4430d4c1b4521f8012158290ec377074d425e84b86af0d5a420284bd0970d6644f290dc5ab0c3148661bb802b0751485e12683168d471a943519078a42b058c2d68560a427070c2d680310345270e90989c30cd62702909c66d0ce22762908c43b24051cf63f4873ca41f16fc0c5861f0f9148363fa8738a417075c10652099b2a09746685207885e48163ff87978fe21e5a8b4c6bd22d1480e1be839a8cc31584360866109c948061bb815f0e3a1dc40c6868d075147fe2d085c6980f0b641658c06a3fb0d1c1b147ef8ffe1adc37bc6f70fdd47ee1ba838ca3f31fd43b8416f82ba05ba364c6bd0d9147de0178044a3eb04ac4ca461d841a1872363c6bd0d8d47ce24184ae999b3334080802f19e147c635e83270d9147be2d085c48cbb1b0432e84e4a3db19f436c51eb8162034a25cc6790cea15821f0c32b0bd21b32099c11b02650f6e1ed84b907c147a60a089fea3cf05340aa8a3c8db7142c36d437382c2161c13c81c902fd0dc61b982f906e1012e017804aa3cb176c1e843b7807a0eda383c7f10e0d0ede1bf84770b5e0eda8f1c57b072947860b182a7038a06928efc56b02dd47161bf91c4a3bb112c2564fc184aa0c5a1dac37f0b4a0ed27dccfb90d4e3f028edc6b30d523f8a8ecc24d0565475e8eb906b20da1a9c83a51d7a3ae43fc3559110a3af1acc3549106a3ab003407b51d3816203ea8e8c37f2391473e0b080168fab1fd43ea4cad995e32b427251cd8b120e623b6c7b50ed91c563fb8714a397196c34d51c988e20ec28e3c5a52379471623883b4a38702cc18b51c1816209f406a471b88de1a6a379c6f30e3546fe1bf83b0a37b0dfc1d945b38b5616cc10751b786fe46da387c6f90e1d46ee2ea8618a37310043c687f8a36f16cc1d951b58b6206928d9c163034d46c605b80f4a35f02c407a51ad8196005a8d5c1d7042546a61bf83b6a34f0dfc2d983b6a34b058c2d981a6a3470ccc1b751a1866a0dba3c6c8070f191f4e3f487d2a33f14042818a488e8f196c34046fd8dfa1d1a8cec6bf0db5460e3fb876a8f3f1edc3c7c8070f3d1be637c878e8e571ff439547a78f821e9a8bec6f70f4545d63d387c10e9912d63b687b50e3111063b587f70f950c7e20384050a5a0c7c2208c4f13a62f04620860f045212d40aa8c20896b274c8c186e318a212d45c1806b029a291237fc66d064e1b2a220c405189e101c18f86ff088245840264c478b7605ac7b444418dfe45f422083331489110627f84070dfe1b8c8be852d080a45d42998a4507ca0fcc5f4812700d604646288b830cda179481b8d69209212842728441188d466e3a187f10ffd45d662789d3046a45d28ccc5a90c31465e0eb820ea32b168c2e251938af21a0c2a885c48b9f151434b45cd8b9a15142e7517d880e45f28c8c5510aae18628c7c5450a8e18628c6c6fb1005462e2d48696a31316ec59f51878b4217323f1c6f90fc527be19489eea2fb05344e9517986620da2192c32522f91bfe18f8407080a14b427f86e90dfe30840a989d28dff30848bc811902361bfa8bcca450d7e458c1a08127230a0f9403184e5016a005c8bc89d3028e2b4a8c2c16502ce0c5a8c1c07700f645b456943cf879e13928c0c2fd041d45fe35f833f0bfe1b72319c5bb0c652f7635e8bdca2fb1af427d866d0d9530761a28c1ca2f71bd41b15179812a04d28bbc0b902651d063fe8740a2c70e041c184e4983f122c20b843293df13ec2f286cc930f09343fdc1d7066e0c5a37fc987028e27ba37ad1670ebd12d635e832b0bca18c43ee87df0dfe1bd43c687fb0d9a12d48b14c1d84960a625eec4fb0d952dd62bc85c48e6f16141cd46218e26187e3fa871c813f187c2a78620813b0274002809e863f101c8bc89d3063e051c610431f863e0d64569431f880a313c18f8c0c8e671bf439b431f880e45e44e9831f1842054c399835b15a51cce1a18c21047a0b1c1b1875d0dfe1ccc1a18c41178201f48bb431f89fe14cc20389d316ea291418f8c2096eb0c2417c812707e62dd418e8323046a0cac5ee8c1f019e1b7460e827b059612847fd4b7580d605545ba517986aa45e44e947358fca1cd28bcc14115a545de114860f040207548baca4500d62e0a8b9c3530dd145c64038732a2df02c400b516d823604d28b5c41908a545a631886cd0fbe459e3fe87faa2cb00b404c470d900e1c32388c7c10e21458e25c8402a2c30b8c8afc32f06d11c2e19b81f28df71bec38541278232049a8aec3cd07f5) (ReplayFast.packedGroup 6 0xfc8d352eb82be07f40c552e986ea0e3a96ac15f03194b460af859525d54b1e19d8316a55b057c90e81fd25594afe31286e8a56f0abc95b524b8076058c157924aa56f000c357869b0cb63e3295ac57f257d4ac63538f8ea55f116c1d4529982be4a627c3c449095d1ebe26387a38f461fc43d747e980aa13923edc5690b1e18ac2df47d785564ad23e2c5b1258d195e001859306ee0ea422b86568e9f1aa47c7470380061894316862b25a23e2232bc0030d5e1aa47c68f8f0cb616c434a45d18afe17543688600890318b42df40039f0e04d400143b3887e13921cdc50508a504d62d2804f86fe00cc1d94003809e007c7c083771f0e00bc018802d1dc23d5471c815f0b3e000c2d085a31f163e3c0fe83fd08be0a5424040039eca000c7c38f81039e49f405185cb0aee3e242e6804f005a38e40188f55005e3b8400f92b103ee167c0af837707fa195c3eb87db0fd21d6c3ba87210e060eac0c780e3010d000e7c0804f00623d542cf802d1c7200bc770801f06ee3e1c7ba8f6503624c24393875b0ef6000c7c285d10b42168c7c58f8f07fa117c1d54003809e00bc770800b1f02000c7c383b91efe15ec09a839a8ba3013c0178ee11eea3d947c385d11efe021495b45d1809e00c47aa802f1dc23dd47c0859f005a38e400f83771f0e06c40fb93090e4e1d6c3bd87db0f8a17447c7845f07560ff47c5874f1f0e4abc2e247c59f0e17342e585771f12195c95845d1809e007c7c0802f1dc200c47aa81b126121c9c3ad87db005a38e40fb859f1f0e17442bb85c31f124b5432bc3fd0ba618a430945d1809e007c7c0802f1dc200c47aa81b126121c9c3ad87db0e3e1fdc3e2802d1c7207dc2cf815f0012002c1bb8f870b8a174432b865b1f1a15c42a18f910c7a190c98945d18c4a15842e892e925611f463fb87d08903063c95283aa809f120402747018fd21f5a240d2ff1f0d091e9068242847f057c97a413582063a4c2268480809f013c7c040858af604d2027d30f1eaa167c015815f1eea0ddc7c38f6503624c3497d854b0a9a15dc7c493191c7207dc983818b0e3e1c7439087f70fea1fa43b587390e024c5c11f82471d2602c400b804f010a0ff496ad18f1f15091e2bd8f7f0ac64b5400d8390847f0d8411f85e7048d4bee987930d1eaa3dd47b281b10b3e00ac0af83771f0e4c6471c81f703161c9c38e87210eb61fd43f4877b0e721c0498393170b8a16847c583fd0756021c22b812924c24bea98cc0a700894c5e312931586c2091a987cf8725f3071c02452b782063a4a3a7c57925f104d622492028107201c3a782f6800704d401981351f0e3e0498780311eaa00b40178ee1003e000c0848f8480073d9471c80a51dc204ac0fb859f02be073c0808e930006063c14582951f1e168c2e585490d2d000e1bb871f0e4e1c843fb875b0fd21dac3bd87010752020c22b8003256e12ba969d2d324063dfa989cf8b0ba63e22988c06b01a54b562bd857925aa3dfa987c02f261b3b840838f74a61715dc2ea86370c094ade96992b6a43b165c1fe921ca6130a3495c530781460112982c65b0d2d04d67c391c702694c0e22584b2a60304ac71c41359f0e04d497fc1cf00914bf60808e92826b3e0409a8048a5f7042c7494135838e3d547b281a91eea01140838ee10b3e00ac0af83771a2a029c71c810b021e07dc7498f85031602c4393875b0ef60ea422b84b124c203ec1ac8134a5f31a947c652f78616083297ac18b048e4836906871ca5e70bf410652f18b964bbe2a48694a5db0d4415882fb06d14bae146818ca59f0df496752e987fa184a969c44908964b4c7bf52e784f6112c343427584f60bb2136c27504da0c5a911c15f24454b962e985eaa5c7028c04d52e1883a139296fc5530aaa005a96ec2a1062d4b6e1bb829525164ae4952d2a50ef14b661fb92d787d2139296ac42d1f194b4e2b88f8ca5a346ec7c552cf87f20e62966c16303494b2e2bd85caa593003403952238b3a488a963c2a903494b1694b8600a58715dc2e252c18b4e171295fc65b0da21a0295ec1df062d035e09280d6a57718f42e252b982be167c0c651e18b4e478295bc42308920e3c7bf52aba5560ea295ac4730d314ace1be857b07354ac67c592af8c7a3e42956c779254a062a955c4570d314aa60058585088e0e6a953c44b04f60352952c7b50e494a8e26a83faa51f057c0c6928f03160a2c7c781f5254316a48c585570c354a7e2d4869f253b155c311446d88da11a4272529ba3f21f2294cc1f903154a5e2ab8680a52b0dd42b88427071d12063588f8c88ff11fc2698480a52700fc8db442988520e3a948c585088e480a39bc37d0e6d4a3e14a927ea51b1acc3568f7504f63e32945c59b08be0ea215cc02f00910ade15b830305714a260539250a50f15e42e5527f82be49fa942c15f03ee062c04192838e424a063f48700a4ff1654013818c875f0dfc1d7527d839e0132144c03907650a1614482fb050949ee27e851f0a6d49e623783aea4ef15ec2e24689808603f6002807081f303f400380f882f305840bc468581620342305c6890a921a12303c60b0a8e181a93ac6df0a7549ce0f688010e5f1f943974c2f8cda19c461752718cb649be2c28682a4db188c327526b85fe0be409ac521026949a615282a3062d069e1ac835b034d499e0a081551105)) (q (ReplayFast.packedGroup 6 0x345e1cc84549a2b18f42e64d1380b6005a60ed18f23dd2f768c8928093df1b941b8480786b21ff6290916c8fef1dec3e7818a8feb1fd47b481b11eb11fd60da81bd1ea11fc62d892368fcb008c94243a78b2a0e9a3ecc565256d1f5e2cb92ac8f9b476c7dc418d86fa06323e3c02b25b51f0601593088d471a8435147bf82ba477a1f0c6bd07c11ed635f91ec8d9f1af4367416d82ba05b20b8c15d02e1048e089812287170dd41c5439186ea0e423d9c2bf183904b608a812c831f057c0c7418782be061a1d4c3770751062e0af818a8313057c0c447678d7a27ba37fc6bd0dfd1b2e35e86ca87570ddc1d546cd8d7a1b32214c3bf08511c263b387088f5b1f043d647b18f821efa3cdc7c10f351e2e3e0878a8ef31ed43bc47898fca1e223c1c7e50f051e063f887808e871fc43a147578ffa1d5a3a8c7fd0ea11e163fe87848f57201c3d54749900e1d222a1c7c70a85131e3d884c68f571eac26347ad8f66131a3abc7ad098d0bde3ab82f68ea71d4c17b47558eaa0bda3a8c75105ed1e8e2ab86028eef16ac1d74775804a48723b9c50324611dc6255927a8ed700ac95c428986fe0a220d3c163034d1d6e1c091e48db71afc36d474f86a645e2393c03d23a11c8e1be91e28e0b00f48e2470389fe467a05dc11d01751996360866483c305940f041a382c6068a0d0c16303410f461c083d0830305840c0417f82c205fa0bdc16102f505f60b0817c833f058c0cf439786fa0e5a2eec6c30bb91b6635f86d88daf1afc36b425982ce0962098c11b026104de08d8136825f046c09746dd8d7e1b72369c32d17b90e661be8398872b0df41ca4657807646d22e8c03b23c10ec601f91a4840f0df48e642038a1645fa0c6c3f1073102be18583050565000e0018f81031a00ac7aa8163004a38e4057802f1a2a34641d885d10cae3dd4153819f0122081c10191b1062e0ba419782ea8caf02bc0018f81031a00ac3818f548c4f005c2a981a28ba302bc01780430763000c7c0818d00563d5405781c30761109620c847887631c0c7ba4003815e00bc1bf800323923e12072c6250c3102be07280af00623b8401491b71f0103960578031236e0632057cee11eaa1094013818d015e3e14001c033237a000c2d792b0815f009c0c68033015e4c6471c40af8006009c0c681a51f1e0a547b281b324fe0ec43508f8d0e461f6438281011d264a9c057812b01c90ec6019837f08ae0ec2212c0031eea10947708f551eea000c013818d034a1d3a240c0a523e910a600d8428874f06cc3d1438f80660e362d591bc834b0dfc93c418d80063e0432b818d077a0eec7c28f7f25223e3435786a1241e3dd20c6c6571f02000c0c68f75034a3e1435386ad1f1e3e343e282ab0cb64aac7aa41a59eca195c0c68f750c4e3a4c96880031f02164c1bb83a71f1e1a847c88f8d25223dfc00d81a51eaa06cc3d192011f161fd43b487c9071a12042df83d31f1218942e8426f8baa18020d2c657031a3dd43138e9300061a847c692911efe006c7c892d1005e3e041bb8d191a2a058c94581c3054e1dcc17582e9033e06943fb836506ce09bc2a885530a8a153c2d6876b062e3e2c1c7838d03ba1dd421183d30d020f44369846c874f06347ba87d70cad063632b80db00063e042c98d171a261acc35786a905b60b2c7c28f8d25a24a447bf87031eaa063495c83a71d251c0e00186b30ee23e1232bcee125fa3d947c080031a32345432b83bd07763e147bf837d252211247c68397096612bc350851f09fe3e3c23392d68caf3b847c080030cae3d540d992db1f1e1c0c2b185670ad24b4c7c68f7f1f0a113432d928d0d0d1c0e7c0800303664b6c7c7859306ee1e8c7c585a90e061d6c39392b901c20ea43bc87b50f9a4a3a32bcee11f02000c01886571eea070c3e2928b00863e3c3bb86a10d4e117c3ec8f8d1f0a1c14953827b015e0ba414580e5014e4c0232bc0031f02164c3598f850cae4a6c96880030d5e1aa495b8f8d1f1e3e447c4844b2569195e7c0865725163dd2909c581259d261e1ab89868413070c0188163242616b41028209260d4a2e3e28f8f038600c40b180031f02164c1bb83a92516115c77082a7034a067c2d687751f154b4600185670ad23e349488f7e8f8b00c40e187c4a51f000c2c981b30f4616fc7c586250b524a3c38187cf8eb61c9a240c1b30901189e001802f01624a9c7c686a11f1e0aac23991d2831b4b4c001859306ee1abc35481b51f1a3e3c7c8844b0cb64ad47c4818d1dc24b44393875b0ef61f3c1d485bf08ae189c9408f8a831b4b4c0018593005e02c4239818d25021fd47c587c925e94ade0de84808ee31aa47c785b108e64ada38ec1b525a106360af83770e3a1dc40c683a90516115c07d5307834a0a7c18b52d38006158c2b492d2a557000c8c58f8b1eca057c2c98377036607e40c587270eb61dec955529d8b524a748c552818b521a52381c0030b261f3c38147a382be1e8a907c7d71f1d1e8e0fc862b241d1dd60fa80f90252010c05180911c7248741fe87752502021a215c059013510963598f84874f006c1bb871f0e4e1fdc3ad876b0ef60e341c783a9074e10ac21285190796131c3d18462a36b058c15791b48e071c0c2df47c582c61f1293cc5af24f14bee3dc87958ffa1e5297ac6270b7d10a61ba856908514abe1bb92aea34f) (ReplayFast.packedGroup 6 0x2a43078081043a392a59fcb83187e0cac27b86cd10021cbc9ce8bc1167e0d4c9d68368967f18942e68b3f045e16ec82053ad857a0b841718c0d26e62fa29d5d3ab15a52ade5698ab7275704e452246d38fde1b4a55bcad3275605044e983330a06049c55b86e30db202b49c44ab7989e0ccc28181270dca102c1b7853d0a760d4428f84af01f22adc067844b0d3230346288be9189619b47a6c68d1e994eae0a28c4ca31b4e648c68122a63b13f498e44bd87ba12f429341eb845e05ac0f582f504c94ea60c8820ea74f0ccc1b653a58dc20dc29d1c4e90932149a0bdc17b2743161c2c186dc8987099c39f874501061e6c2618432a73f1264219539d83aa08740f6539b82d609929ccc5e909ee1b3a9cbc34123394e5627b83e0a71719c4179c31d27161d7c1b182f305e21cb60f682670e861cb29c5c72b0e824e2a9c9c2f104c94e4620b848b08c54e3e257938d8a3e14ea9c5c1ed05ea099a9c4c53b0a7a147c9c3c44b095d4e163cb8432a707066c93145ef8bea17bc2b05347a68e2b4a9b9c66d26e54e061708368a6ff16ec31a537d84960b0c9b2534f867e4d3a9bdc40709fe14da02ec05d002d4de62c092028f5b1eb440147b38e921a343d9517ba2f61b2a0cbc19705614c4e27986b726261b2a9bbc3630dea1b329bad30707ad4dce1259365864e4d929a7c501269d4dc62c28398834316b40d0536f8a06049a9b6c41d01754dae0cd808f04191e763ce86fd04d14d3e36f934ea6d31b7c205853ca6cf1474040812ca6cb099c3a187ff0d954d8e0b993610da207ca9b0c17305014d7e198932ca6bb106423d535b815a14f29acc3cb08054d5e2dd86b4a6ab00dc00b5353881e14f25f2c66b0cda2f929a8c09d1c994d3e2fc919ca693200c3d88526a68f04e49a49346a69b0724024534b89e61bfa9a4c06514894d1e0a089d28e1f1c3c2015345866a4cb2990c35b26414c5e98b8402a337466c133534394d204e457a53418f120f6299fc287267b0c2c0f9533ba4820da299cc4f30cd61b2a99bc3cb07b94cd633586d2a667033c09353318bd2299a997c387091242e2996c35306dd4cae24990e4a6530d4c109443d887a1392993c5031f114c960708298a647134c227531d8a3e4c72990c0910ff94c7e27e8538a63b12ac29c531b8122084a98bc70f02591e462d381a08e671ccc3c853138dee1ffa987c13915254c3616a8bfea61316bc02753078f16200a980c7ff0dee1aea511c13914454bf61e884e4a5eb3464227515f86a20b748af52db8896182a96bc19104194b4e400878907b94b4617085cca59f15f40bd50c58af215ec8625201816248028b7c03522dd4b1e2cf818aa5771a1c340824d258d10de3d58793086d4ae605982588eab148c099473584021cd43aa52b180720e32568c42d15a14aae312809ea5330ccc1b4472981061ca40f652778b12480a8fac63f24ed455e291916c8cbf197c12c514f80760a9c966447588ea46a23adc0550eb5450e39e8242a233078418b50f58aae151c343446b88d6119427250c788920e5a263c3dd0f12131a847c5992531412e15d82e69fd7072c2be8f9b84ee05fa7a2c25f0ae605c2010c02103523d140264021804243d401991568043453c84780210b26167c8a18feb1da7073c741c031009100868a7908f0042450c7a2927c804300848a7908f2096455c0028031005a3fac7418f510e3e1c5488c80ad009a07247cd91f50776431c1f8839700e211240f18ed300321efa8fac0212096455c0188feb005a3a0c7a891190e4a1de400f83a908ae47d4258514fa232453c95592b1015a104a95bc0230c4245fa958d1f500414abe0558044a29f453c7f5803122af44648a9c0ad008911068fd84410b7d453e8a191570042446429986af22a64a44863904b037a3d14022801f006600b487a8e8307761f5c8a7864108254ab60169318a55719248ab529b803609740b8528f804e0a3496a528d8b0e05fa942c545237944d62be817c9ea71c543e585be804300847a2c0ad22311fde2698536804347dc010477b804607dc2ca823e8043008487a844580660112010cf4524fe3a0c89a80211fd600c47a98047088a450a010c45b0042412c0fb859f0fee450c942877b0f9e45fc945c1a900994a1622d83a90772446486392838af606323fbc59f077a06cc3fb83a8888b070c222527f805a011293dc5a1257549e62c4817ea46f16240be521d8e2a05c2907c2bd056e0a345965201889603528fac53322ad1116359908e876711141d951ed80524aba8f2c31703df07bc2ec91d0a3c70d441b551e183be15828efc12b08be2b82226c44d0729476e2a78600a3a3014c0f051cd86aa0dba8e4c44f01a947162d085770c6e171a8dbc5770b8d1b5e28086d6a36b0a8407d471d804e1c728d2c4ff07f5467e06680ba9817196c9404ad18ae24ba255bcab715a203746054ab781c2037c55b517f83ee062a7dcc03125f13e4617c82ba9f1f15ec1cc4f8d89aa14ea7c5c5a30b953e2619981269f0b0d540974f81849e02ea7bbc5a325e12e9e5e380e3174d3d4e0e38031008d1fd63fa8f771ea606cc7af4f7f8a4204c239bc44d0e6d3dd601991be9ecb00cc1da4f59805e46fa7aac05507d21d6a7a8c02303ee16540c54ee18ad216fa749c5ab2351021e01181f703164a0c0434e39a54a1daa68cc5810731))) (q (q (ReplayFast.packedGroup 6 0xeec6d04ca3974e00fa454c03f174e22a46f14c918232047c0f8806c91bb007467047d780561f5a454c03f0aee22a496088a9007e15dc8f788a911ba046408f8ca303c632440364ca3807e2374454801f174e484c6468c9180821732646c373007e046408f806d03e2000c6d089cd0e26187c6514ba7815a2e9a4e6c01d0aea05ba46ec03f115215dc96f85c4875735640158d6b023600b40178c91191a336c1fe81fd0e4a2a6c3bc80df075522a646e85a30b4e00fc31b86430c8a0dcc45484d909a2137c01784830a7612c246ec03f0c6e190c32283731a1222a46978d04915335746cc8311060e083c08e82ff023e4f941b788a9039e273446d88dd002d22a608e811f114e22a400b4d2f86220c1c05381c70426068a684c03f0aee341402085ca9a0b046408f806d0bf717ec0374cf987fa370230ec311060e1872678c00b243d33ae2cb859f1a8933868fd84b502dd33662ba929a997303140608982992b175431c861a991b1664847818b03fa32421b9c373007d32262bb940886e734240198031005a0c1c1b982ff06d233e4a078c95191a322465c83fd1a8a06d47044c899b0a32246a84c959a1200cc26c802d19f233c41838311006208341b9830d19d60ac40d484df023619148db85a3090633646708c951a5e35ec2408d8c99f333c431d83071a1200b4188803124513366684803119d6041c66c4cf19a1200c41b98d391afe06c46ae4bc58232046c5e24ceb83520ae266cccd90362336a65ccd3503623562644c1bd036634ba5e2cbc5110e054c41b4bc58276051c4284ba787e648b2240c1fd07fa2e9c54d437383520c4418384d109be3414684802d006200cc017820d19b2336c6448ceb036606ac0fb8cf119ae471489a8feb06e633e42408cb919fa11541fe8ce7085a2f126a1c139133d348608e811f2819341669080db03520bfc183830d1a1200c468285771f16173415d864306de0baa684c1a9009134166828d631a1234aa690c1a919eb160c0f8817c991b323464844819f1e17ec2e6428983ea120201fc03f1bd20a24a0e403f99ea010401f4cf59bd232a6056804c8903187c0c5428982362adc01f802d006200cc0178ca91a86373467a83bb1c0a0a240e68de9023602b493e8d671b1206c424042899bd20c4417f8119023e505201fcde9015a505c7028de9283e37341c68e150b1e0dfca0d8db10ad2047408c811f25be01b401f80170512078c6a181611952348401181fd003a06bc9ff541fa82e381408d8ab71bd20eeca0ecdb128370fc491654179bd2505ca0cc0ad008d505e18882ff0232047c0e6941583e602b403654058066501201fc11d023e058c01f8016a8270c4417f8119023e07cc03953ffa7fe05baa08c119023e01b28e7c11d023e473aa07c119023637de6fb8a37028627ca6fbc14f02722b0a6e4c9a30272263a651cd5d1bda423c69c476389f60cb4366472f8e5e1d8a646cca3036632326e2d3e90485091e0fc8247211d207e0958998901b046408d880d102604f440f4dad8c5624ba6cecd9d1b920eec1df8dc49b3b36746d683bd1b4d37266fb8dc8a81b152c2a68016a8170ff447153f38b024fca6fbc3b91bed502632185c6a80f047408f837d002d501696f91bc9b330c441838d98912b219409c8894a80704e442853e18aee4f82a00c5a70b8d4f8631b91ee9b33083c9f041c58b4e07124e6c3611b3126ee17f830706d117262e489b5136608744e649b58432089c4da45c9936226ec11989b8838b07142e453ff8c42062a9fec3ef088e0e529fdc5570c110e9e01583a6a7f316b430c52158baa4852684c1af1a114fde1548696a7eb040466d53f387de0e6296fc11d023e4b7a9f8c6450b994fbe2a78608a7db046c55b53eb839e17329f4c7150e754f9e2d381a2a7cb4f940fd81f71a894f9627184d909a2137c64693e383f232b29f0c11f0236028269fc1ab0005347608c811b10f604e441e4d059a3a06e40d98d049a3b34740d58d3ea7bf04fc4644f5383723d4c3df53dd823a047c45b88b5002d1ed6283833b0f694f6e36185db09c94f6607480ef002d085613e8214a7af0df41c083fa8cf713ac99b46778cee19ec2b053d586b2148c0788132a7a7144c61a46878aa2151434353d188021be43d253cf86b203b40974ad38aa2154c2aa86870196005a55bcad302862ada3d6c6bd0f594f362eb83d0a7970d0436c53c98eb613929e3c4f725a64e629cbc50f272d4eee28793baa7170b3c9c553c5863a08649e242158b0e0602108c215060a08421f0c4eb26920f829e2c1d503d94f0e117937ea78317dc1fd53bf882e1eaa3d6c7ad0d99405680a86b120194ef60c880af041d4eee1a08126a7730d041f986da956f2adc61041eb8cda0cac2f286c90ffe20043a1872f03d53116336867118892cfe2808b3ea76f13b437f53b5884202ea9d9c671268d4ec619a919ca75f00dc0cf53ad843a07542f381eca70b4e143ff53ab8dce0dc29c4c5bb0d754d1e191816b05a609a298bc58302f91cce1a7860f0a3a0f2c040931684030204100873308052cfe371919c956f4eac9a38ad3156e05040a28b3ea08313dc3664c47845e311a725c19303360ba259fcb3f13a62e0c0338c418bce30fa59fcc4d13a60ccc2818127017a18940338b831882181c59f8c509883189437186d9265a4e24620809f1782) (ReplayFast.packedGroup 6 0x19b4a2f429f862e0a7c1064bf9896a336232dc65b0d0615148e546638cc631c45fc46638cda529a12cc2e105c60962156c2ad016e198c12c523da47a52ac0a0949b15e152ae0a68a64a95305ac59b46f58dea47f290fc523243d294e05f8a52a94f19ac5f954998bca5262a52c1fd1f690c6e18d8266a337466c36754a381fa0112330c5af0cc152860628c1ea93f0d3460b549d83aa0c8c3a8549b86664732a4cc66d0d911b3e19386ce98b7003406a4c59813e16d25cbc0d527752e568c7826e970b2e1462d8b970bce32025c2cb950bc62e125cacc5917290fd619f83f4a92f0cfc18b5495801e002404b5493801a001c04d429985820a62a48c50509ca0fa422a4c718ce231c2132c24b04c9523e0c8948d86ae465aa45c35b0aaa156c30c9440a913444c3579124a90f15542ad8618a6cb19cc27980c526c95216373935ea7030d449c04a53818a294aa41c3271ea152060b0816303a151cea398bd2a8ff094c15a547d86aa51ee198836ea8f30d1460b547786a64e02337c35105c20daa334c6690cde150aa3ac67104cd51ce9cc8c8281e30d640785471a7aa0ba2a37c3551ab951b669c830b1ad551ae1708370a8d30bf41b4546784a60c5aa32c57d02fd518e05b8258a8c315e4341545f89f64d92946d28d03e551761c1837d089d516e60b94598d1a31eaa2bc3531ab94fe62ea93f88e530cec39486dca8ab1a6484d5453867619f428386dca8a30d6c0218095005e04ba621c4a90942310aa25c5bb28964ce2a27d44f05b23012a27c2c5186d51361979220a8971284335930098b317a462c41e583ca1b22a24c3f30c0d1f163e2820f042207748b2538381da4e0aa23c57f0c0551162d8869aa88700ec108544182ca058c107543f805a48aaa1ec5830c0550ee0ca8210a57b1b0c95e54398a9e180aa0bd417042150de07680e7002d50d6a19803b041909463608250a867084c10685ad259950c660b8b51030a2f4aa0ad4151b1150be32d85cf0d014c963469324a85b1064a15d21308a950a621084e4a3a7143403191b71c61065e1ac8196a083093482047298502160c8e944c586564ce20f6c1ed0e521cc4262878b07b9509e28585f70db9509625f8462a8470d548b654218a0a0fea078c52301e204daa0fc5af0d2d50761a58c16a8371a3420b848b01c6118aa0bc5b10d2d3eb60dd8faca82b09ec9dd540f8a1e4eec13d86dca5934b2416d8b36a81b00b4018820c84e30c2c13881f2a81316ec82354058182307a9ffc5530ab218629fec35506d94fb60e8864306e145fe8a7917f025d4f9612682b0a7c304cc01a916ca7a300bc07a53cb8b461a5a9cfc02d24a538de06f8e36a733183c6335361805e03ea9aac213041a16b4999c03125994c4e1a99160a49b0744018924c832f03b40cb47fb86b61fea96bc0ef02614b2616b82c5165d1b6e2fb86daa38b059c8e252c7860609fa962c6c303b60c5a960c78b07b54a960168046a537047412787faa3db02548f652638cd612849895261a2da014486252298d020a1290fd3d9026547be18582fd062246828f6c093002d4786099917701f5474e0be8280970b17945c251c5849e005a6b3c0311acd46de0648016a36b083c8bf8212a34346148f08316a2ff00dc966425184a20c5a8a1c5490a8a1a6a135c33704d54316099916d006a026a84bc00d01f541fe018819e84d707cc13583169af714246bd504186b20c5a6cec3391b393fae26d83fa9ea3178c8204e318672049a70ac1d703e5185630a86170ac1339e2cf8ce69c1313a49cf477b83661dea46ec14111b922a62b988a8936b08944da4cdb99b6378a0f5c2d303d5381619b93609bd302dc8da4ddd804645fa64ac5a91929373601592c69b8315dc8624ad180362b4223ac5ab08e936c601792609b4f0cac9cc4d9d8a124cca6ccc1b31ea136361aa87fc8c270ff4314859703f6174c309465fa12e1a8435486a720fd0f9e2c183e684e709cc32f444d8b0a113259fc335167d362628793ca9b0b073489a4d7b824e01448d64d6b8322498a6b3c02d0421358e18282f903e5357637091a09ab314846a2c6e50a7534e61ab92d69a6b45b455b4d2f86160bec0b981f29a57083c109805126a9342619093389a0b116471843f58bfe1b6a1f3c1f103010a761f383f509c90a6e14e82f1053518462e98610834f069c09941258a32105c9e8846081af049496480d68cbf02cc32f4ceb805e474a673d1ed254a4a3a624c4a9094e125c6244c918afe4b12646c6d1178b14cc37348dd827205144c748a984c605c230ec58127f917ce01a80a0875717cc05385f311520dcc01f831102320c1c08d93ed11ba00cc0188041041a18741c28d9d27c20eac9f28ba7940604e4537461d807e22a430e8da727e6377230ec03f11524fb446e802f006618749f9810919cd1876454803f2426187246ed2df174e484c8de861d9b8236841dc8ddc87570c1c0188311005a08340198d591a5633ac1d545f3915200fc08c811f174e01b4648921303c617cc96f801f006600c4001861d1b3a1684646461d823e046403681e3245a0f4c1b9861d1b4117ce01f92130be6011230ec57511b917ce916803f023e046403685f303c634145d3801f006200b430e8c8c901b2f1440648a9a80a22a2670c0690c01328e0529142915322a401f811b1946484c55b8cdb9b82)) (q (ReplayFast.packedGroup 6 0x7040e681a906120c3c0728d871a820e2c6e5802b0fae1a2c3e39223056633cc39287792432115c6758ccf0216361a3ebc1cd038206a40e487c901ca35043b4838b1b96167c0158e0f1b16062c39287792432115c3eb921b8b523b823ebcd4106260c241078e0b0fae32946f2802d0156494a770c6c10d2938662a286949b17073470781c11a821b0c0fa81f91c1632362d48622977b1b0c360816106fa16242b0438b839a07046a081c90d860c4c270831509ae0c2426784dd02c20dfc30d8daf191a383c33081a50ac6161c0ba8df9089e3834213838b07a64a241068ca503ee2ef2646c1cd038207241bf8d870d861b04184830f02c21a2c15985650ac2161c3528e0c977f07d431145659a820a3c18983090b56159230dc37f1a82361c361831309c21b0418a84d70612133c18781610b1219842b08e0f056616ac1478565841e382c0fc8ba481cb1b0c270831509ae133c0b080e506fe15942c48661177d159636185651a6235e42ca87db1dc2363c312921a8acb0dfc36184e10d820c5426b84cf02c2159433085610b56186c3548db88c371f6c3548e1e8acb160c2c385650b2a1abc6a545658fb21abc70c40e58d861594a8a8c950c3607d46c58c8d1a66544477085a901c9323635787d92556373c6e986b31b8e37646468dc2a5571b04a5b87250ef2486422b92ab0d524a046dc52ab8d5e1f6477086b30d5218945ee80211c0237cc7138c8d1c45362e64a86c30d7e35e477086250c5a463c6c08d9b1b161b9c18f86008c37325430d8d7925563b8264ac5930b2a34da30dc6c30fb2545c2d4861b0c4a3b846d98c951b79545e35787d90d52008471186b31c0237cc6468e26aa2b1b0c360816106fa16242b085a9177d544e69895118d5235325dfcbbf2a1f1acc3538d96977f2efc6c18d97252236563508d94977f1abc5df950d8d5238025dfd2910d52388a2b2c3130612083c2b28d7d1ba21f6c35786b31b3e374c9488dc68acb164c2b28d8f0fb21abc70b8e1d0d6637f46f78c8d1c4115962c9862b0fb616fc2b185650ace2efca868d791b661acc6d58dbd191a368a5dfc62b2a1e00ac0fc908f0e4a1de490c84572a221acc6fd929107322efc6f88405096154466c593f31b0137ee6fd93f31bc1543e6988d4b0d664a4469e4775a3f2187c6cc8d470eea34daa86c5690ace36daa85c59f0356377431089cca2d70cd48b54075880a102c03a55098062070c023416f83d205baa83c0a50ef5328e6cc81f719461c82a82c1b903d227349f4d3e9049112662c28498aa0704cc55b55018a420d540994ce7835a339aa7dc28b0ed54836a7d90dc848300ac0fc908f241a0902a7dd109073e53eaa7fc02b048d48662cf9218a9fb41841dc9058a9f742d41dc90dc896b007425a54f984be42c2839c00320e6098c75354f782d60b447af54f589a614d2a79c505089d53c600380d2896b12d41c84b0d8bce2c3290fc355243d45ae37186d8893313f4255916a87ab0cd4371836e85df126433584f70d7a105c28993a30f6e1ee43ca9167085e1b2c36382ef07aa1eaaa77c7e30f795106119836289df13bc4c95385866a1b8436d47f38f4e1fca9a5d34b0ce64e12a0dc51b283532363238c8ca7fb0ccc9fe48a9803222a223ac03d08e92b4e2a28ad29a57510469547ad86421eb29b1c33726c5483e06d920ea9db06e40d58fd4a9d705140a88836a9d305444ff54e7828a05444f254dfa9be01caa72c347068a2eaaa71c145110d52ce140873704fd39e65378e3f1cf207e47244a6fa96629bc7d554e186561b2aa6fc00d01a5537600280728c4f058c31354db90be19ac43854d98a2e144c57654d7889250824e8c4470505129625289d0a9ab0cec36e54d38d4a40baa68c30305f20a02a67c00d00e1533605a80d2a9870584a6154cb8a1e1b7246ec52511b9467e20e919ea083046c82054c9a36e049aa63c3830aba154ca62c6970905530e0b281f2a983177c1d552978afe4a5c30454bf8af215f414054bd8676503aa13c27b284d260617186ea91bb2374292853f02a22602a5dc145134909c619b82708cef0cec33b86dca7f715249fd54b986724714141828102c246da925c1190dd61a7428784e484f309dc13c41a78b62492c0d34279840e09e28cfc24f233d52c62a6855b0c114fbe2a293ee84f309e422a4443a46e114413e844e887b110c21e53e58cd64f1a494c4a3093224a299fc30301752c4e19b933e93db05140ac815113d92bfe2c08394937326a4a5d49858a4a05648f38151130926b6a5c89ac806f00d401b93e4934f0c7419088ce845b269c11649ad95122a6410d899c845b08b4a5889ad15fd08b65ac8b13045a26e2a59c1fb03ee3f824d3d4b3134d29be0fe9038932b15442a28680846f2654a5e8225046e29ba4cac999133a087c4ca54bd9532088453954bb94e62a6410b8a88a97352e45418225132d52e610c8231133152de0d98dcc90ff223443f9395113926b610b821b135952d62929239028a05644ce49a9935229bc10c8a6c9353087c1158a82934f269c4d8822b135152ce1188225046e2be24e8c49b13a1425e0029096a78f17a419593c6934f086410f89a6a963088410b89b2a95f0cac93141ff842e07540ff54ada8b24112a55c68b082a120aa53c1391521517e1a8836ea397141c25c86d899b32bc409c8a6498e3) (ReplayFast.packedGroup 6 0x11ec34c461b9b060ef46be4429834a10a42c49277034a10a422492910c3606346c0461b8d5e33440818cfe88530c3c18482b108520eec6748d790d821afc35786971b6e1514340810308963322214c30f06120ac436086bf1afa33b40818ccb0d5e1a5c6e985450753112c340431581ca00040e483150752186c33084290d5235f2214c3bb085119866ea83bb1b71186e94885878b0e365c3578e228b0f1aa46ca43a98752543c6e34583877e368a18ac0e503920c542b2cdf30d523602214cdb90d5235e218ac033008a072418a80e4884f27b42138143027228f2213cac9029e27e218ac30106120da418a840b0d3a0a0a18ac30106120da435f86e90507366c3548e2682ef05dc39382828313543c0c44283839205dc1db80e5031205dc0e483b72a1e03920bbc0e5000207240e081a902ee109c2c4828308520c546e144298382072400080e5035205dc213858903190a0e0bb842724ee47dc2248282884f00bc184830f071611dc8fb847308520acc8d78427077635f40858cca884f35e40858cc882ef0c241878177056633ac21391f701f20a0c21484779b860eec6d1442989ae0c24055916c85070c04187858907324a4414180690301109e1c58589075206346e143a9877a0626a868d8282ef05dc1c5818917790e2e1c583bb077a36aa1c5cdc7077e367a0c4c54503120c561dd83bd1bc206346d541899afa1acc6e34177992a47dc05181771afa356c69b8ee10b52374431581f90d320a2c0c487210e7a4c520bbc6c107761a548fb80a306020c3c2a285a9096212bc18a81770e8e34ec6f78da30c564a4422482470506078c0c04177a3ee028c29980ab080e05dc1038d331af232641b0877a862b355c6af8407073105de3158e2081cb00040e481c1039a06a46c38d4101ca372c0bb831505160a3c707838b0a8a1a642398df9077237940c68dae87171b045de838b0d3d0c566b28d8706020c2418a836906c2302218acd411b96167c0158309061e0acc1d485a91c1635946c3830106120da41b08315014647da1d4c6c1177a1a541c5cdaf08e60ee46fc43158d7e07e411f86250dd2384a0bbc1cd039233cc0838d8681cb07346b281c11a8207240bb80e51a82361c679828d061e0c24158831307164ac41078314871735046c38cf3051a0c3c18482b106260ea20bbc1cd038235040e48d8706260c2418783b71c1e0acc147817707160ea610683159aca361c180830906290e2e0bb81cd038235040e48d87076e383c147830f06120acc6b2831306024ac4107831586d20d845d14177839a35940e08d4101cb07e40fb8e0b25623292000c1c9038207340d48309061e0e2c30f80011b0e35046b280e519e60c546e58177034a383c15985650e090c5600081cd03520e2c30f81c91b0e07046a08d6501ca33cc8fc802b0b3e37343b59219211e37740fa828b0852115c94f8e0a82ef00040e681a90716187c0e48d87038235046b280e519e61b040bb8ca503ee008c6ee81872446163414584771c1d05de0e681c1039200046b2861b06fe06a41c5861f1b0e35040728cf30d860c4c270831509ae0c2426781612562083c70587690b3207e40c48177051e198470741779c1636bc6fc8d65099e13742c185871c0e383422784270c52193c5e640e58d86009c947828d211e16340c38bbf1c150006000802589ae0c24a814001835207040e4838b0e3a03943e59183000216342ca8025192900060d481c103920e2c38e861f0d8200040bb8d9925aa0a2c21483a90b5e11de23b869e875347e40d4861f211e4b54145818b03ea1a64361845707521f32214c28b03520e2c30f908f23f207241808309099e10a464b8d8f25620da46be921908ae33ac0938c210e4b053c522442983520e2c30f908f23f2488c6598e1f2562375490c845719d6042c6694177800206a40e081c907161c748fc81771a6e0ea422b8725243610a2392c02f0eea323c9578d3a885307040e4951282ef07040e48d31076e5442012c30f061207040e483b705660dfc36186c1099e13740b08bbd0ac234cc2c381771a962b4465f8ceb016211c48e440018e4a0edc3928001035207040e4838b0e3a03943e591830c3e1b0c012802b08521de40fc87cd991a37423bcc77906020c241b487c986c22eb2214c3130d820c240fa820f031216a41458bbd0d3e367c239856925d2371c2118429252a332c8e08dd2804b07040e481a907161c740b087c91a6e00946478779005e0c04184836906c22adc4858045011250da3e4cd37004a323c3bc830106120da41b087cc8e4b07040e487250ef21f24a8847cd805e042c65f8ceb235e242c022808927b11f2601586a91ba91de66be802b1a611d1e69d802b1b851c960e081c90e8e1c9c3e687270ef21c946cb47798e4e0a3c3598e008ed300bc9574747861e0c240e081c9056606a41c5871d0c3e1b0c1898747041a2e943bc8d9903f21da465747798d86323c0fd87691a8d1d1e18783090382072415983130e8e2e94958820e8e8f06a40e081c907161c7436181f50e8e35340fc8e1f0ed316ac311474783921c9c392c6a90d4e360a38ec61f1a5a355438e8cdf0d5235d43598d61034a11cc6ad94fb0d310e2e0e481cd0d7e1da41c58d651aaa1abc6b985870d5235d43598d612522355c3a3856908464ba4225801b19850e2e3e487690392)))) (q (q (q (ReplayFast.packedGroup 6 0x2448b6489780f2086c716488d85fa0a9c106486b90d604e444b487f913a13b429387b922ce223443f83e1029622fa426cd8908964eea41bd1f3109a20da484c9090d1a259a8bdc00103e542161bf837d216a43741dd911284133b84104874e923b1ee48b391c912fd23a60008313060207ca470c8e10bc623a2487c15929c5204e0a2815710252236487814b1119227644e814b12393f2e3c487bc9c231e1433d4bbd8966062a0ddc1bb1779252627684eb129138167d0905503563fc26ebc37d0706141422a4dbb8dc236242a5855d27760dc497391569a5f0f2c969487180ce01944384c1f81b604424b5c671183d25660b5822b1ebd245e285920a922717e403848958dc217e49d848938b764212443c2e306e121c6302939690cb0b748f1485f8cd6214242cc6ef24792146190917a90931afc08c850f22c521066978e049077093416e8351056110b66c5801501a610b4420891310762122426d1f3029e221a424c89502a2053ca3e8916908310b400a80d3108220ec44a886502b221441aa94db1b760dba420c01501a6210441d8151108a142c335896a908b0044039484182a2256441dc52f1d8910b6449842d002201cc27f81511bad10b62ac854b06fa217c420842d0216031482f8849107621440ac88650a0213fc438860910b217a4864483b8aa6002c1be832f265a0b8c16e884510764b3442681851f95224e449891392262254432947d02b22142489c50129b5224e060885f029e04e4489947d1125375e06089589b77142c008833f00e5362e90d916306fa36ec1bf8dd70232046c2a9854b0016225429d8ab7077638446c58044a437002c90cd1531be948363dc8526a4170e041be93c0a3f320d40a98876a3e7050ca014db989b214e2406c5010d7e0e041c18db8813300440058099101a255a8e4c94f272a235a8e0c06b0c052036307880d249223ba6dcc11b1b71203641a892307020e0c406814709ca148445151af914601e447748c592fe23144a185e9119923162f185e511893f7e0dc81ab1fbd2fe65fc901aa2d7147c23d5157831624da866c4a312e13e2e1aa91569def1afc3744dc986624cea0c5cdc903153b861a9920a9b2b0f4c1c8418b83160dfc7708d9507720efc8694ee18316363c0e7837d06fe043ca7e4e3980160112707c1cf0b9536ae29085030a7105be2b7816e9b2b0dfc1be909d077a42aa0c5c37d1b92062c8544249866a0cbca30418b86fa36ac6e48d950aa6152c2e28dab1b92062c880837d1b2a0dfc321920c831736ac6e48d9f06fa36540e38fd30b3e00ac0e7906b039a000c81381a9001600440f48de11ba61c4c38b8e6b0c3e1cf40c581f506c2351c31292e3049137860f489cc9ba707a4a854dc98016454a6dcc52109c936de00592ae912b53ac44a4dab86fe002c8a990d0836306c47e94d9f801601226cad0a9077643fa6c7c5530a96172a6c5c40b0b89360e1ad916c9afb13fc9eb4d798c423d126a3c5530a961712678c4fb26ea1d8a317c7e30c5d33b616a86d299d3088c3194cd3a16214cc8664cd18a6214ac8b14ccb865e0dba664ccf1013532fe315824697f340f422f8ef68037006c2ba81b717f20e42659c5d50bb2084a2f5c5450a9e18122a0cddd0a8217aa657c3612a0d283606280bf1419281659180c114093286199932c8d9b0cac2f284ed0d99325e1998d7a8ae715cc12f836127d205b264ac5bd0b7229f2647c45126e2114a0ddc1b903752f361038069246d2f1e5e3812b1cda39ac1de8e5e978f3ca478f83bd1e4d2f1627e8536977f0dc41b483350dcd06ee5de81bb1ff12ef683681b720512eb600e92e8863f14048b541bd863e14e20dac1bd1a5a06d46aa41bd836606f46984ba58a4a1b9a141c2831c252e8e01a922a95a31a843568df308de3782023c0a7008d2b2636183130612186404f85ad041916c62d6862284f31b042d893f6800309e400089d189ae0c244e5c2b92a05263e35f8bc491bb14cc35f86490dcd14fe29f88dd1b912616323836e8faf52d491c89cb0286268a3a3d1e7130a272c0a7898e84f3000413c927928ca1f5c654854388ee379213cc7d715a2370c5648ba501461f5c5688ba308ee27440178031005a002c00086c30d82135c26784dd02c237946c2857d03c615842a180690c4a2eb413c8746975b15147c591f28e8f11dc3a34ba5800201325d1c001246e081c034804c8a870c24189820d013e150c67784d706120c4c106809f026e0c3c26e8ba31aca324c6968d6f0b460aec2418480974734ec26b8309026e327c04f8def03ee135c26e83fd1536037c5e38de51f16120a2a1cd5f193e34ec2a18dee95a300046544ac9800201224f6c28d06c22caa3a3cde51abe360469d87470b4206c41238dee93a3368c6f083b91b851f5e00087cd8066012232cc0a31bc237f40558ca11ac234f42a1c62b0366008c123418f80664a120afc15f0cb20a542a187cf031d1de60fd8b608e371b042d7871a8eeb11244e8476986020c2438ec53306d21a72157c6c10b620abc34f446f8d8211ba382c6a11a951ace360941e88df16bc23786948d5318a412346618d821a5434b8457051638e490c442988e61a5218ac4470d0105de18083090d7e0da437440e58d824f2a000c1c1039200040728177062a4c2421445838b063782214c429061e0c2415884d709ba) (ReplayFast.packedGroup 6 0x1aea008c011015a026401f8bbd12e2055c411437d8dce526a04cc5091b3a0df42a58481007e25c44a481190132458c288855d0d065174242891d0a4d1206008837d007e36ec206437d802214246ce80670a9615741be83830c4e062c22788230d0636ec240462780ce142408c809922c600fc4b884b10a46204a240c0a3090106b63fa81ad036e06e40d58fba835b48e40d68fac8b2f13b437f848f2691156611a8634890300fc209437f82ae20d207fc15110ed004649b800b008a00440c5803f12e2019c05394eb1f1612c2008c5530a9603fc2e580ff038e0044240889d222a0dfc86a8fd7205607e49448e6f0422502a240c5590a96182430293a501fe073c6c780ff8ab2152c24080ff0c091206008889d06fe0df486a9115215a442c1dd80ff1b5a40aa008c69f0b2e177c44e80110c5a493a008cd9f03521a7c44e85df108a192c313859706ba152c1bf837d0022250c8f98481000606040e0945324b2256c1c390af213a3f1c01581f900e2028c11f464b8dc2192a422c69f01fe231234fc8d7129e351c2ef889d0ca217a4370897e8b2f03fc44e910d06fa42ac2cb90288c4f230449385e7125d165e46285df0a9618a44a1892f119a0e1c0f4895b0006514c0c0448183d218b446640ff913a15642a586530c9e1b843044099a2ae02646db80fe81331afc24085590a96182400085970c4e026442283fd19161a7c6494845800222746918d6f0d3f07a446b4627913a0c4c18482131c2e32ac6b483fd03f6238a2cbc37f0c4d12061bf85970902189e6e7837f0002344464d889d1ba20c4c18482131ab607a40fd88b68b2f03fc3138597131e32da2cbc383113a0e0426b84cf195a165c1be8c9907a632dc3128001191623746528c9307761102313c0ff0d3e189c4ab469f86020c24204898f06dd189e1be889d07fa36d418083090c4e0eec705927d06d1189e26b83091a69120607f830106121afc2ac854b130a180a07fc89d06fe37bc6e180ff193e0ff44ab40ff81fe029c1bf8dc3113a37bc2cb837d1b46000400186bf0ab2152c267838107f6180c31283d30602154c2ae801119924cb43218d5f1bca150c22040ff802201c42ac86bf0a9618246f580ff01310db6000800303d2357a07fc89d06fe37bc6e183fd014e327a04cc953127217a4463403f8ab2152c8ab80990dca1b8c298852b0a6603fc3018d7d118a00fc6f5916281ff03fc71c41c58386453a07fc33122ae026437186e50ab2152c034860102fe334408d830701fe0da20bfc31322f503fe04c83650dca1b8c2ac854b22ae01a43008533113a0dfc1be80ff11d2465c66881c519b62ada07fc37f22ae02642958015001603fc02482e124a503fe8ab80990a66002c008852b06ca1b9437185590a9614c4034860100ca0cc42a980150aba1a5407b886b01fe242417082dd0c4e05fc99e82ba81ff154c2ae86950016004444e80a10ab2152c300802111c2255c48b860f1c3e458a04cc55306fe0054005855d0706026426480ff066251f41b783510d2e03d424188ee81ff026428184ff1089026634f851f06da242400a8099101a002c07f85530aba1a549a2848086db026419a800b06a20db417080488d3f14ec04c8b3f0bbe1afc8ab85290756458a04cc0991146102c34f8011080a01ba451c0991ab21a7c43b81391145248e4918def07fa327a491c37f1b85245e44e837f193a33e46f64099a2ae375c34f80150016004429d84d70a3e148407b809900e623be2a9855d0d2a0cc49af836f06a2259a04cc86b113a15642a58d7d0c0601a404c91208d3f15642a58333024e245c477869f2382180234fc9231092147c00a880d0016152c8ab855d063e4b9c9d3835101fe154c34f89669247455c2ac854b0aba0d4c9af93a70c064b9c18f48ef9246455c0088e891246245c4bc80110016026c6c6883511de255c8d7860f113a3a1a744d35f00e2375c6be4923922e019c03285590a96181459f88c50232154c2ae91a306120d448b1851f0d3e242401049178232455c44e85590a9636ec48b91630a52248c03280670c1219424b3c9090901248e08c891722c6455c294889d0ca649f41b844818016154c8d98011014222741bf915b21fa3d3c74484811fe5245e199830906dd22762ac855327fe22744b8891712461b944b34923924622744b889170a060464916916323f2362c44e897106024904000831327fe0044320863903e635f4038522d913a25c4290892323f3050c45151c989e6105c062934a9baf14a46c54917a3f222744b891c927fe101448b8d7d0c7213fc2a985590c464cb4197801501a2375c29d851f095e455a6ebc54b0aba1a0c6eb51c9a3f247249ff889d12e21b948ab840b0a5e14a4916916306120c041b751c9a3924ffc44e897123f21b942ac85530a96188c9af83710c12383c32a525381ea531a8e4d3ff113a25c48fc86e50ab2154c19a91c8a3f3248c8fc8837248322744b885590aa64c8431152399f4606bc7fe522ba0ee0d84819420986620822078c09101e10ea61d4827e913b056449b818b124614942ac8553001601140a288a306aa188c25885231139482e8369059077641828f9c37f06fa40a480583bb2031478e19791cc90cb0cbc43251c9a65a188a7aecf9903663d726c1d24128f5259e6508622888315a400e81b9088122fe0488d82913b)) (q (ReplayFast.packedGroup 6 0x368c2ba801d06120c3c23b858308de00cc326817104b6011402480a3014e070c64f8d3b1eea1dec238835d2095193600080030aea007436186c10d7e1c643b68ad11be215fc3408609084636522cac62b0002000c0dc8da3003a078c3df87170e2a1cf43e587db08ee00cc2c980451a76028c0fc82428b2318e42c89319159116460168ac88adb135c18492ad1a6910a60e1820c84f3368c6f5856d085216442ca8df304f234ea2b6c2471bc910a626784e107f60004189830103e610a423b800306da00740dc87bf00661c4c30f9289193e01246ee81c31a7510a600080030c5a15b400e81e91ea5091e7698246876b00c49f34247826a091a1d4c64927d50e9e1878309057634ec0d583a707520a546f943a9835633ec1da8cf6874f2c4457e81f90d5d091e0128429074e23740e785cd0c4a18f4321927d014606946af83a91bde34ec015824703d237aa1d3c025074e10a40e7864c8cc331945e8860f18f9193626e84d708f2000418983010612173431e86430c92083c0f98d5f1a76193433086af03f22c5458b83a116311abe0008d2303d2385a330c0011a7d193600085bf0356346c6918d2708b207e45ae45bf960a2c041d08b068853073c69b80011a220c4c18083090b9a356c31e86430356083c6e881f31b9e0ed60fc81e915f10e9e26b84dd01ca0e9c155847b11ba370c46e80e50516168c1da8d3b0ed61c7c38a81cf11ba32249658d5f034a368c6f08dea876b23746af81a5075306ac69d41a58002000a012c823034a384c01280011a520c4c18081cf1bea4fc46bb81f31c3607a458743a78d82168c34a41a5876a380c0d2802504f2353c1d48dd9085238841da8e03077a0004694856b074d10a61d48dd9076a380c36084d709ba10a46a787f10b7d10a60d280011a5206bc1de8834876b0ea46ec80011a5215ac2db802506261b0418086bf085216fc13c8d4f0cc20eec6de8df525224fcc7128d771c3607cc31681e90c9a462c145876b0e3e1c541da816d19aa19b43388449171919360008d291aee386c0f48313060207cc6a783091c42083c32681f916c1198601285bf04f2353c21480011a5215ac1d48dd90cc216a471083a7874e35da2dfc4290b7e00bc90c45bf9c4e0ea46ec80011a520c4c18084d706120c3c26e8d030906117c2df8d4f05761f1c14a83bb1b7a37d49f98d7703e6386c0f48b708b7f00942c9c1c31d0510a60008d29037235da1dac0011a52006436086bf02e222a412d926f1c490ea66fa82838066454a0d2c6a71c4d00966cd80011a520c4c26b8309061e13746bb81b7004a00b40188033005e32dc1068d4f1bb2340c15881f7051a21ac713848308be2ea2012c025034a0a0c97c836b8d820c2418782b30562168c21442af80021b0418086bf061e0aba141c1a5004a000418086c10d7e0c3c14182af8af20ea4a30428381ca389c6cd86a51c4906966cd8025034a000469486bf04b6097c12e8e2525b633520d2ce13004a0a0c0d28dd90b260004694856b1b3635dc0db86bf055e4a446de801d077605c438c87150eda1f2c5d691fb0b7e1f6421183d30c4a324470d42af9c26366c3578e24804b0dac6a792930d82135c26e80250fe211e2012ce031bb20ed40128d9b055e21121dac00b02c61b0c36083bd0772384c6de85a70af615821b5ce03000234a46cd836b1a060ed46ec887719cd0ed6184830f03060ac43598d030306380c0008d291b3635dc0db84d709ba389c23e845d076a0744907436b9c06366c1b583b710890dae6cd8d771c06060c180830906d60c4c6ec8849106e388410781f90f9221de1de83b91bea384c9418dbc90d700043608b1127964932424ce031b3621163558e26906f00046948d77036e16a433085a9077a0ee46fa8e1323ea36f241ac5a90cc1208e6bb81a9000234a40d58e831a9d20366228be517cd1fd605a917705f2049a227c4190956113a34fc32d2319192e18582fd04fd1576005805f002d154e0058d128a970b5416c8b208a5f2834502442d8016473a1c1c6a5222d0e060a2815113cd062e3cb87868017002c71c40ff81220d6c8d5401586b64c6a008c523117d002e49b801512e2455c008800b0d7e203441b81191092334429488348017002c2a9854b0b8a00544b8838122ae03fc257851f03150e0600886e88317455c6c5852f210903fe00a897122ae154c2a5800b0b8a004437480ff0a52421207fc4fd1b15005600580110a4a00540c58bbd0962243c07f85230a121a7c6c5401580220564485400b926e002c4b8818b219a2ef4258801501fe062c008811900ce0194284884d2436458c288852310fd0056005818b096225c40088381070600549258523121d0056325800b801600548ab8011106e046c6688309014e1ff200ad1570a562274205811919a20c24053916d0fe9002e205889d0016012432981cf038e07348ab854b002a157441a8845099213f4281868101a610b41428823213121162a980150016157429d851f0a421a5407b9127056e242241ad15700221404406853b106e147c9dd93871b111fd649187f49047004416c82d511e9204e26784d70a751fd600889110286223a34fc0110ddd120616e91d886ff3934a529050807f0d4c8cb4011807e25c41bf801100ca1202325c0ff12e1189e253852680230044240c877007e05444b8409985aa) (ReplayFast.packedGroup 6 0xae434e82b10b0e1a5c34c85450ee2480a0dac56d036a00940c6808502960c04184871d0b6e4a4c2a18177036e484c32741b78d8616c20dac025031a052c042830106121da40da83690d3a06dc0188044836f4c8455b41b5801616dc9498543006205dc0b186c30d8206d4105864f0b0215840ca8048836b4a4c18485b70a864a446af81770c4a00041898213193e18e474181a9014a36040018df106da15ca0c4c41709e64d2a0a5c14b010a06340da86c109ae13743f88188836b4a4c0a5c18d000202142db81d1004a06dc11f82b906120c041b480010b6e07440da84d7061e0ac4099814b045a186c01994191b0108b6130822d1a760a34677422d80020c4c18083090c82191c10781f3015a08b2130cd2d051a337a0a5c4d7099e2cac538814b028e2cbc4d5840b0a6d08fe184818d000202142db81d109ae272a0dbc18d02ee0092072c0e5036e2d9c2f18b6a836f17a42f28bea81cb2fb45b685e717f902160db818d004a00041808309061e0da40428281055e0e02042c00b004a06340db808506120c041b486c30d8203941c588dd1dee190c11f82610ac2170c15c42618b820ae2072c025031a0c241808369070200940c680e4834b0b6493140e586120c041b48ef7010a3ee41b580e500160c4c184863d041e190c46e8001060207cc36086c3047e09842b085c10349098631e88dd06260c2410780010602190c0f985c3034b357c1d381a4847f0004189830103e60db445c408586120c041b480010626138436084cf0d7e096ca308261070a0e2c0428fb911ba3bdc375836b0c7a190c072820f03e60fec220823f000a000c0388041074d08fe12d82611f720dac22086250002012402281a90146029c001823f19ca34c46cb82950b062eaa11fc25f19fe352c7118361004e16742c1823e888300bc05880fb0ee203521c5c30906020da41c0438580023554685825f1ae50e0626b84cf0d7e1ba434e86490a6d098600083811a1e34941308cbc8703482412f8263198d09e62d381c7266509763218602836f06340128001036e074401891531bc906de0db8daf070227420dbc0011a3e361c6b281b706020c3c12e94b304f109760008d1f04be09747068737199d0e061c08dcb06020c241c283b90a861c746fc43818002347c6c38d65036e0c04184830f057233cc94983691a820ac44f642799aca000468f844115f607a41c042479576179455e418d848e09e40c6846f015a35941c58ca506260c2402681c31a8208340fb86ad194a135c1848cf3026e207a1c5c0a519490e069098e06831b06341418278862b0e04a538a18831b009413c85950b220e2c2df864d00020c4c18483150d5e0ef4382820f031a35346938e011c3e1de401581f90a6618ac65f8b5f02b609020c6c02504f20c542c885950b7e19341c586af077a1c141dd86c10b1e1a5c34c8545031a11cc359865923ed06361898309041e135c26e813308f6263c299864709661f1c3df802b211e1c84056818d0e0202746d9861319311efe18084cf0f7e34ca3e3c301099e36d43dfc4490732049c204853e8b1f009413c83150b2216542df864d07161abc1de87050b1e14cc34e82e11951163e1898309041e0ef43268d3d0d6637f40fc858f15f11c1636084d709ba19044c78e01231648d494046af8d82135c26e8dd50d5e19048c59281131e48d2357c7051a6e0c4c184820f1ba207e457c858f0d32135c18484a91b8e14cc2398b5f02660514541458f89ae0c2415582e10266163c5ac4315804a09e42ca8591071616fc18983090d5e0c5438287bf0c82083c6e881f916c51efe4c786a71b8d1c160008d110d7e07a46e7864728910c56345859504f2009426b84dd077a0c5438286b38002346c0f486b287170c040bf84410c8e263c1c5477989ae13740f486b30e0b14cc25886ad09051ace6fd838a862b0eec1de802504f216542df86af0c9a16e435086b3131e14cc320869d06ba090470e83151b691ace1c58dff0b0a0632357cd37077a0eec69e8d33062a1c122c8c59104f11ab601791528c9b00040dc81b31a0d16fe2df82788b2b09e42ca80248b7f070c01894188b2b16442df85950c9a358425884b30506356c1dd8d57062a11246b98cc30d4235d4239810119bd193635f83bd077e1a9c3568d5b1aae35d46b986b305ba49c22dfc69d0b2b14cc6b083bd0d4e356c9848d748b23135c1848d3508df00b48a943158d821afc2c2831484f3357c13c9213048e09e4220831309ae0c242c88031005e00b469d8137041a11bc64f81f706da2d6c4d8807b150511be0d28033006234ec0d58313061200b410684d7005e110426e804108de0db423d8af90b7e07dc64d446f80820c4c0188309005a0834017844100021b0c180830f255211bc31185450b52480c15d8449050e0ba22c8c2471bca091c13c84410092070c0228d3b08de028c18984d70612029c106916d1592189464f81f70ef60db42c7c143150511be1898309041e3794053846e88ef029ca11446f8c9e11bc23b458389c2135c26784dd03ee4f8a23bc36d1bde1de464f446f8c5a37aa1b6c36d1bd51106180921302fd09e61238de504f2009400086c30d7e000c6d1801d0aea06e42c88def0b1e18ac2ca846f0fb611043e583d323061c543048bad02e215fc2118c451be111be0008003037216446f785950c56))) (q (q (ReplayFast.packedGroup 6 0x79c3838752851f061406e8ee8851b1c44146828f1de10a3614a828d1f451c46802828d1e010bde004801301e9099e0368351120d025e0368351120e1cfc3888115012e1af417b806d06a60d0c47f88d311d60c9c12581d504360b0c3ac8753106220143a18da704ce252c05f877980ce21ca39fc0970d8a0bdc036835106aa15542a6855f0d2e1a0c82981631f620024009829501ea3bfa388c06d06aa227a04bc06d06aa227c4bd806d06a623ac46981d511fe0c8c1a8890705ee0d54004801301ea037404b871106a623ac469821d12ea004c0a2813912da21cc0428b968e230d4448382c101ba004c004835501ea092c08a834319ba020c39f8267027202f49dd8872812f23ac004800f012e225c41845178c1a0dfc0fd81f91c810bde46987cb0abe01b41a885550d2e199c17c82f70db2141c47f867112c10bde1aa835106a6199c18f896d0686156c2aa81630dc20d9491988ff120e25d444f88eb0646092c161821d022a145c0ea90051f4640046a982f703fa0a54388812c84bb10ec96c406d804a01b204cc847119e232c2f188c280db0024036833501321f241b4409980da1f6c0b28167066a0c5c1d585df167e046c04c883d27be21ea09fc83910f204fc4564099866a0da43ed886302c221841d5406d8a9a157c12e80990ef22054197833306ce1a0c43185550a9a003c429806d015a383c2ef86551db21f6405f882310cd214e2ef80090ed2214c2f2887f10da454c32a486d8aaa1534707485390da214c27e814d027220b444c8d8d0a4202ac29d48158ef2026412e816502ce0c5c40a81610232218c430c0090236004c44080f510c1220617087c690c321840f48cbb0202335a430d3f51981205600487c985c601223bcc16502ce1de41978d1d062d1de604c825d0a9a058c0b280090abe059c3bc8317113a1a0c053820d27ba1f246b88d4903ee32c23bcc5df0a9a157c1998367107a1de434187c910c222940e78655029a02b440a486380260342430c16302c238123bcc367119615340b1855f02c21a0c3e490551fe23e8431681ab2296073c452409991a60da404c816102c606b40d4877890b705840b181ad035215542a685c690a721b40a88968908f211c4b985e71289211e2f485e5127d0266197833312f622cca4080990aaa15342e240998abe5204a3085b713de216c423886310a6228c25184ed29c21ffc37b809890b723fc00980d102a221dc16a80bf1d5d1de62aa854d0b951da63bc866d0ed11416048820c84bb0eac8c28333065e15542a6825d1c1e14143e3484b9eae06cc7c947c780120122282c3ab230a0cbc199825d06ce22ac15e801305c2489428288808e03029c6c645058756461418c8505107a233c3e388bb09f6092c336919a8a0b003c28288a300e604e40a888770e0219b444c45058a9a157c341855b0a0a412430194b1081240ba282c54d0abe1a0c0b18165001e02b40538073041a3b642aa80090026157c05f80c50202212c421885b043a14144338655285a03ec430869b1e9922ae007806c84bb003c03683710ab61534009855f02c222e4455948104ba5184068908d1ef23aac1318881908e04e40a880a71102363447c48ab86e222ac2ad854d02c605840d6825d1ef23ef40d58ffe91570dc42ad854d02c605942af88ab11621a0c3368fbf200642343018639041e424c0fc88a69173058c0b088b9290206b416a88aa91730dc42ad854d0abe0974a3085550a9a004c0b080d1021622e442381510b8a27bc47c48b99d563b4412f8e94916f002402248a38cda21b244ec00f023201b2447c16502ce0cc4a6194c1062d21fe47d866d12e521de47c866d12d121ae416866d1031213e1aa8335230917ee198800f0bf6530a424c91f108b053c439483782aa053442748358ab61534035833d0c02530a411c86d0bca20f21a4c349113d1b6e007934f0db601c240fc81f027a051c404481f909e04ec40e47f185820b1447947db82321afc1a091848f971f2c47f47d991fa179447d47cb8cda25ea3e4c8b90cda233a3e3c8b9017e20f23dfc5170a3a319a3bcc8fd0ce225723b4c66b11ed0a6612582988e6f084c1b6820c82ff0c4c0bf863907011c86002806e8e3b0d541ea471b87424caa382c3d9097e10c2380c5210b291ace1ad87fc8d5f0d6c048812e8d5b02c4093429186b60a4233bc21923f9186e19985030c36049a32cd16d27c20e12326c6710865186ea8085d71b190a4629087fd001604ca146c291051a3eca147cf01051e3ba230ac67d285a514a2f7c5010a420d0409387fd0266175e028800a8b7f00e48df44258a3e10922cac4ff080e14ea2c8c6490b99163e9bc83950b0a1b722c3c5d70b0701541e8400b801645ba2c0c00b192d15ce005921e8adb002ca644565801652e22b0c00b0ced150e00591c489c3002c8e544dd801646da25cc00b286d11be00591d287f7002c8f643a7801646821c5c00b23dd0e160058d7a8703002c695436d801648521b5c00b0bdd0abe00586148503002c9ec4261801646b202ec00b00b908fe0059226836f002c25c41b58016158200bc00b002d06368de814b8a9e0f42042c6df109a4da2012c025031a02140a581b50ada1da40db422d8892495a0dbc1b70e4e06dc184830f05621c6c2b2420b889203520dbc001061e0c042db854325221b0418481d106d2) (ReplayFast.packedGroup 6 0x1b407a8013123e086423b40f588ee04fc4948ff91b3a03d209fc1630aa9003e4598149012e03ec3ed835b06b24eec09f806d02c6003c2fb8071103a0d94a4087f105ce029c6c48d9d0c7212cc17b896d125211dc2aaca6f1c910bde459813f001e052404b85f700e203ec3ed835906b62074036836529020b9c6ce84b327761fc46c48639014e15542af86970aca0bdc48a456582c624a423b8a6f1cf639dc3508e7c88ef056446d4365827e003c04b85f700e201b40b186430c6e191405390330a2e236c0ac88e482cb36742b240fb91660524036891f0286227a04bc0970fb501b62a6806d027e157c2fc816505c61a0c170806503c6004c1b290550ed221ac07d815710ed0d962a6855f0d0601b403286e506ca1f2c6b9887702ae21aa0b2c06d0662530c0b1816127d905264228149027e20520a4c8b7109222cc0b1816502c201b419881f302924fb4459806d0662052401286db06ca11dc0fa855b0aaa073c05686230ca5207e27e84ae902b01b448f4349923e0d2440a828d10612076290881b8a02102c93a481782b2205a40cc8bd123617a4486481792d223242f4893c901f13b48b4480991b622f448d890d03aa0cac2f4927327291f2e08c833d230915962a680090abe003c34085650f951fee1ad87d88ef305d470a47598a161b722eac6530baa195239fc6d119211cae12993b48d93155c302469f8a8a0e620b7c16f03d2371234dc4ed0cda1fbc37f425585aa19b4980825487db0d04a6543e387da0f8c21d84e48c77047402e46158c2a27940a78a728c2b04e40a18a06837706ec00145fb86ae075c106819b0d7e0cfc02e811d28cd17e609f88348bdf141c30a458789f21a7a149c4fd0525109625584248adb1f6c2f7448186a21202227c4fd089d05fe182817e87170fac2c34339a7c2478214fc357053d0c6e84b8070857f0ce42b6425586465262110c2cb264905fe189838a82cf0d446ae415b84aa1992009c8d3002604fe0ad8220802704fc469831b00260cc419e8848802717e400980650ef223aa009c5f900ca004c46d8155102d004e2fc80650a9a157c1af8503024e02f4009868302ce207448d88f324ce19b40bf416782aa059a0bfc35b0bf5059e2a6855f0d06530c2ef882d103221ac15f85fb06ae206a009c35f2986177c1d5816302ca004c0b3869b103a050c407835b0a421fec107817f0c7614ea34dd4c30bbe0eac0b39267004a1fea1afc73f103a055c48a42bf86be1b243ff8743057d17eea6185df0756004c8c2817f1c4917e64248477802623ac996835302fe208a18dc13f11a620d42fc8149063611dc421814d102d11de41a872a86370c6c23b45f9906a058c0b282f906621a6c23b431ba9160c6a23bc84511b5088619f87590441056e19f85f8827f234c0ad813f044a20c209fc13f123d0c6e40f8845110508860b28167012e1f620adc065109204fe19894c30bbe0eac0ad822100ca0c6c3728643027e0d5436d84d708ed04fe0b1816502ce0584012831706ca52040d6813e86370cc4a61815b04420194a3e831a844320c40fa8163044202942fd8355292a2024414864306ca5202414c5170c7639d2404c14110f117ee0b186db06de18e43238def03f234ea0adc33102b6052441a85fb029a20c228bc5171d0e07dc7f745fb901217ec11488668fb31afca4b4779904623a40b1803f0bf618e4650472b82c600fc2fd94868293156c2a68ce12985025e0ad891f10520be40ad81490ab61534395884500ca019c04b88390c0a0d5c3ec472b90520be40a4872b051a0d5c422815b0292156c2a6806500ce18143bc87d9907a1f623bcc14310f11cae0a7882911661f6415e81490e560194439472b82921de417c8829108e234c4a5831d23fa1d7c39593c50bce25d2423c1490ab6153447388a7029e210c28793bb00ca019c05e87d9116a181446f82bd0dba503c2f3866705e6236241ed40f05cd20e64578233114920de0d581b91fd120a60d482f902b605242ad854d10b620a403280670c0a503c17648299092056e2aa854d02c605840ad88290352171c41b8365035920de35f86da90531afc36d815b06ca22cc3ecc5550a9a1714a4046db911e01b20adc15b0fb20c6e44f813910e5056e0a4855b0a9a21c20a4c83102b6052448f415b8db6056c4b642bf857e092c18d45f98bf2530a0a4c6db0fb225b40a4889e90470d4c44746db82aa1b6c371891e8fe309ec17346db8fe236241a080a300261b6c48f932700da0dc403592a726a520561a388ea900b18ec10847f18fe2227c09d88728fe320dc3ecc11b0d7e213a36dc6df0db51f2e2a680130abe058406992288f9313446dc4759a982530a34dd487041d079e290813281f7058c7da85550012004c2af931d01f61a6c781905723520a540f390248ea72f1427e93228e7f05540ac88288e23092c9b24535892e1a3435b42f79192086447242938a3e12ac29a428f83fa07ec7d4428d82c605941ad850484cf11cc25841e788be241207ac7f111e20b344814097812e22d446d823311cd025e04b88bd044e232a04bc219043a2462036c267012e01b41a9835106aa0d0c17c85550012004c2af869711a6227c47581e701ea058c14682e3051e22ca0f3c89f022a07540b1816702c2085c45982e304fe0bdc49980bd01ba0b2c2548eeb1dbe3c3467181110526)) (q (ReplayFast.packedGroup 6 0x10d61fa87990f060f5c30d81bd090a147c1ba837710ae215440583c10b2a16e4372886887eb0f5c30d81bd0956121428f83f510ae21743c3880b0dc616521fac3d7037a12ac1fa893b00ce209a1fac61b0a063e2405e83d7037a12141ba837b086210d42798667063e0f6e4a38067105d0f5e30d81bd095612141ba83d70c5e0f6c49d86590efe1e5421b894707ea1c0c18f88571f12199c05e843487b718bc30d81bd095612141ba83790f0219643bf878507b20f6c27b85df167e257a3c0c61b037a12141ba837b0bf213c43c08799086202f499383f50f0f10dc43747818c5e06f424287830cb118be1eb81bd095612141ba8379124a24ac27885f9126210dc9a087988bf313c430d81bd090a0dd41bd8379167e0c7c2ef86670f950f5e0de84ab07ae186c0a6885d06be050444845d78dca1566202853a87af05341eb43f589ea06f4242837506f6030421843d787ae0f4c30d81bd090a215432c877f0f021e543f0843710de1b8c59f85f907ea177c2dc8559107d10de1ba837b0bad0f5e1eb861b09fe3e2405e835f037a12141ba8437086a199c18f8141113510de051861b037a12143c987990f1a1e0c21b86e30cb224c221bc61b06be13fc28f853b2772254444d851d0c5d0f5e30d84ff1f1202f41af81bd090a0dd41bd84f308621e643c18659156d06f628f81bd086e140c29c861b0fb625341af897d10120f1627b8ab70bc616e41ba837706f20f5c3c38781078910de21b85fb1242147c0de8815129a21d43d687db12f9205630d880926b620ca404c6e512ed1f6e28086e30a7106f628f84ff0a6e101c0de8833086f053443a41bd8a3e13fc29b87db086e06f430dc5fb124106f627f85370a720d7c0de806b0bf60dd4442887d0dc6226c1f883f30952179485b44378a3e13fc29c85370bf6186c49081150232009427f851f0dc63e241f280bd09ca106421b897c8fb710144bb455d86f60ddc2ae45fb8bf6053c43a45fb8bf6253403388088efb0dec1bc87db0a321eac3be41bd89fe06f429b47db86ea0ddc2dc83c08f8f009427245fb8bf61f1c3ed89770dbe14f43ed87c712ee1b7c2fd8817081636ac41147db902a1f6c3e38977114225f440b86bd09ee1dc43228964902f22842058147106520563e389770a421f6c2fd8bc5081620223edc7db12c50a4619e80610522049a3edc8150f8e206440b88150fb520662fd83d31031208e419815310e920661ba83972175205e36f8976902b258c3fac49d126917ee3fa85fb095d1fd63fa880982aa20ca3fac14f10ea050c4508d9d12020b643e38977010a0194990897d11aa23b427b866d04320d1c428465986ea0ddc1e145fb8fea12ac242837506ee0de449a896309e2053c2fd83c310ea25f43bf86df0cb24e5a3fac7c712ed1f6e2fd897c8f8f050c3e347cb87ae062c21747c7829e21d43e388a10ada0d6c31283d30f9601942078625013e255447682270c1e40b23e5c37511da23542f3831d273a4b0439847c792fa0dd41bc85e309ee0c849ba8f508f5b178c3d646598bbe19623d6c37506f233c23b2c7a70ec915762ae87a108c11dce27d837506f64cd43b4c66b240d1b6e36d88a08ec31b94a3d47578a42140c29d46db86be21d232cc78507ad191608a837b06f2146c24b87570f42160231dc5030a6d10de4b186bd06ea0dec1bc84f30cd610da31bc5e30f5918be1bb8379080201ec419461b8a3a2552304c5e30ec517ee1ba837b0cd613cc9038d088bf30dd418f8667086a02f49938857270a21a22ebc66b09e610ba2c0c37b06ee037c23045738cce0c7a21cc32f242d10d621a84b7087115967ef884a826f058c09b45618cce1aea0cbc24d05be065c009455f84a6004a2a5c2db0a9515761bc837b0ead156e28086dc8aab14840da81328aa70c74a20454d86ae0b849de44e182321fd427244dd88ba116478244b980260184068447781220842237c62f10010fee7828f0d08b23c220c3c1f70046061a0e0c1c11d05002600485fa870b002431d436b8012175a148c00905210d96004865886bf002430d43498012154a17bc0090ab9002e004800a857f00242c042af801215ca146c009057d0a06004856084c3002427041b7801213720dac00909710596004846e82c700241fd416180120e120a4c00906d504fe00482ae81f70024a0340f580120a0204cc00904c10176004805c80db00240db4017801206d2009c017001300240d487c6801f132409940099166052407d8099002600244598149001e0264292806d00ca156c2a680f500ce18248268817103103d6292806d0dd50266007852511660524036835e801f003c07d88b3029222dc009c06d051a004c48f821911d5025e1d984ae801f002407d88b30292003c45b80fb012e029c9354097829203ec00480970a06102c08c812701ea0d6404c81650882029c7bf40f5804a461204cc8b3029201b407d8009012e140c051834900ca0a340338809134e0af41b187610e0e049c05e840b0ee612140538c1f1efd025e459814901f6002403685f90a42140c374854d0ab6180c29d904d0132101c45b400f80da245416c854d0abe003c25984b11b3a4f54341887705ce400a007c92d09521bac81f400981f622cc0a4806d02c600240b087db06824eec04b835906b6003c9cb883d07da1b7c0e8863d0c92011498180a712da) (q (ReplayFast.packedGroup 6 0xdfe28b837e8d231a4434987c28e571cac23f486fa9da3ea40d7902890db0cc46c1455f8336157c216831690d7075c19892491dc218e40df81f290d319c457347c385461f0a433c4c9254506c681381b120d5218e17483688b9f15242e748618a921514a62485d8d260ada395c41f0d2d1776022802f00664d722b2c5070fd21b742ee806c80fb107c03e415b8c52440a075c0eb0e5501f6348815a80f715947b38fab035e40d203cc07d00f201ea03ecae300fa2a8a42dcfb5208e06bc7b9405986aa148c08d8133055e016423648578a8a476a42ad24f10aa442c315911490ab18a4316910c90a704748e148518e4201122eac6530baa188a427c07d15bd01ee03d8bca8f874b1400b46fd8dfa1f0a425c84f10962b0a427c07b00fa2a6233fc4cb1fd50eb633f83ac844b0894551484b80f22ec2424c66d17e91fee0eb87fa908f0474a1448459972263405f89c090874a4c7e9483f867a049a41ed0f507d9176e2ed805907a120d616c82cb106920e607980eb002520d616a8bd8906730bc5f1866b17bd20c628a89d6905f13b427489d8905b107c241482b8cd610ca09bc35b026d0eb61c994f283330eb40cc85b49053003421092fc904f0184009482389d2208a3ecc2530fb1209602291f7005a04c240cc5231031208e2758c548c6713b428a860f0a4e53bc3194817902e20860ab94ba902f148c40b881986b645b4099809301e9205e40a852306aa498240ac15702b2273a388c2c10e21204623d930908f90f6e1ed867a8d93055c0a8899284e709cc95c83ed0a921b22405c00701a9202600680b322311fd612982ba8c8b128432247f38ce2031470447e98bfa17c400b47cb86a61eb637391a28f47516460947998a921e8a3bec6c11f810a46281829082bf1df40aa89dc824b04940af4669824a19a23bec77d0f311e962dc86b88f430d4c19881d725ba1d3a3ccc9dd029a297a3c9c32f26591df63be878793ba0504576477d8efa0d7c61a4347868e2f423bec77d18f51e0e0658063036a0f0a3c0c4a70d370b5434d477d82ae27723b9c4a10cd64c0499a4703a75e067c01d8f848deb0d642aa80510ff91b6e1a882e12531196628788948c9b50541b84645818a1932317c4ff080a356230dc6e51941062e371935e824b04940a8818a8bf707740da45f985ba51321bac3d922d90496092837512dd0dae1aa852306d63e2a2ebc45d214d16062ae85c68ae7018c009455d8af215dc1f64375894e0dd2184c5230832142408c813122da03d418487e88913148c21bc3d9091204c21bcc4190a1219f4a2980cf28550dd6092896f06ea21d421b8378892b148c7c5835527760dae1b58132886f05140ab88a1086e20ca244c05b01e90dd61ba896488c314541f044378a460d5409993e101d20d2221ad39504321bd2218c42101d203247c043db8f0a48321ecc08d0112004a1e1c35b02c604ba1cec37706b204bc1bdc0e706910dde04693ce86eb21d41bb818b07860dd41bcc15912410dd606f851306ea0de41bd806707b2222c275839d0a4d0f6606d8f85005a0afc4b1437b81b6037c1bd8f8502ae20421cecfcb07b10dee01682bf02ae209a1bbc18b10ea0ddc1bd851308c245f43dd815707b60e740338832873b25349dd83410a1e0ddc1bd851308c21e843c28457024a0dd41bc84eb07be177c36e839d23ba36a46d2855c87b7144c29384eb09da0f6a200c33306aa0d921fac3410a1e163a1ebc1b519d50f161aa800f1f110f0e092896f06ea0dec1bb851309d2149c3db87b90f1e1e542308101086106f60c2829a831725bc092c1bd12ca0f5c1e1861b078a0ddc1bc88750db6140c7c480bd031625340338955106601ec06f812483170dd41bd837903150f5e3fa83c487870f0c1eb851b07ea037c1e284f50226186c1ba837b06ee11842ae87a10d7a1e544be8573085d0fd624583c487af0f141fa888909160f5a1fac3c5091222841ebc61b078a0ddc1bc8d8d2a0201dc06d812512a90f162fd8921078a258c43a83d712fa1c7409c88a087af13f41eb8401090a044c49a81bd12ca1af427d8645114235641fa89768803044c49a81bd12ca14f4371880912aa25f424986bd09f61df21fac77d12a90f5e056814d10650f161e18963024236741e286e3101225f436d89351202124c16a85b90cda146c2c087f30d750f16199850302420ddc1bc83c50a721b6c49a8511092a16044aa87a50df21004040932d11d90f166ce85031f1204840de837506ee112c42684490db624044be80df0cda3c647ac90a4878706f44b243c1880e48c20dec1bd0956258c30d83d7078a51f41e083c307ea03044be88d50cd6161a1ebc1bd0956258c1e081bd090a0fd41eb877311350fd62fc83c287af04e41e043c38786147c1e2859512990f160de84ab12c60f040de861b0dc612143b9897c87870f5c41943c1837a12ac242837506ee0f041e2885d10aa17e43c387990f060f0a1e2c3d70c3606f4255848506ea0dec1bc85031f1202f41e28827031713c41ec818b08610f1630d83d3037a12ac1cb835f06ea01941fa85330dc61b9430390ad12ee0f142f388d087eb140c28f80ad0a750f061eb861b037a121428f837506ee0fd43cc8783086a140c21b8925104a0f042dc8941015a351221bc61b0a060f5c0de84850a3e0dd41bb806710420f042dc85d71055) (ReplayFast.packedGroup 6 0x14d633d85df07da199c29a48bb80ca2e042308c3d0d7e17b62f686f980b606d43574591828a0dec567450986f612f60a88a4086f7233c199814500da12f4032945724420af41bd85090b22231c57b8abf152e2324574459189220dec199932d28ae01940a2852522be1b6c0bc86f9156229fc54a816b0006164455b84b10b7a3e4a37cc065092222ec54b437b917e1abc264837b0ac333ac7c44509a8ae01940a28a8f15d6129c2308ae0897b051427586f90a261244284946f00ca12f42b08bd718360384346834b0a4e1edc3a4878f05324e446008d9d18f115861aa9299057a019424885611b3a234c23082ef171d234e6088c631716232634694ae8ac301942b044bd892214948af86db06ee232c256860b0ac22f5c5ce8c0118f22d5c33884bc8ac3124428984eb26922322284c491028a13ac29285610d3203e455f80e10d1a0b2c79d8f4f095a1b842848af68ac31244289814506a2357457b806522be13ac29383e10f72459c2b046f995da51bc03286f891a30244a1a86ae919f05140a8806d119e515c4688491115a02cc45b48d193ee297405984a7149a118450b48cf82a213ac45e8513092222b4a378355144a22dc535833106d2149c15e87b70f721d248b393b7145e457c8b08a331422038434681bc917b054452f437b86ee0dea404d257277517b602d93bb0682143c08c835906ee0d2404c828d101217b441e46f99726319437c8c7e90d71a3455f461781c2037c55f40b38d5e22fc26b809106b6046ca3e874f1dc246ac3d0886b0076185c966406d80da02cc0ab88bd0022275245ec0b3028a2b72451c5e7187102ce059881900d92206165832304960314a3a4817845e05ac7b546fd908e2e5a349ca930bd22bca059c0b3102d158654a86ff1509157e1ab92168a2306740ca82e881670564059888087b74c2c30281df041d0de6045808f002503ce2ef862d0ac20fb2000c0010abd02ce0368353115a4a640a28693094e02cca5e85df09d62b8c28a83da8167051403688ad117a0194079869304d2129c9dd83530666046406a80b3257a143c35f811909d620a428888a30a4e1ee43c28ae30cf6179c54b426986a64a641bc88cd05d103ce036806506a64a6415e91a30db6457c5d293bb017a03cc2538439172e077c28786bf023213ac414851104d2149c3dc87bb0e821e1437b86fd0cf6177c2f383ed14da199c9c446fd954e2b7c53b93b3151909a65578a9314fa2b94191816b274619c437e826881e703cc03648cd8082232a349c52500da22b445e87ca8337179c9e140f386a6232c0cd80f3011e0834108830b03be0aec3498618917b01b44569457028a019445e48cb8666032c1a448c9a72a1bfc5b748c786a64a6444ec3331b3a2272462d15f145d230e336937c91734c0437f47e7a9de149a37cc4a708c10f261e484368c4f088c9bf44378cda4f1a0ffc34b03fd01b6036843702a205140ab8a4b15ba275424a84310a464f546308bef0802303c3888c5483ff06140ff44bd842e40ea036c43700da05440a28157144a2a8c4df84950862148c9ea8bd7174210045d58711179d080610e81d5069e0f2c307820080db10dc03688b1102d01b60a28157297601b457a862700ca2a5c2f384a7097a1f9c4478ae2897b13ac3d8878b097910e69dd86bf066604641a8843910a62e5a313c06d086e05440a289ff1f1601dc5288a690a2a183c9ac86f90f7a294428a84eb0c4d01b603688b91183055c4df48b9886e22c40a2806d154512960a88a2480db10dc252946f00d90dfe0ab899280db055ca5d8437094a1b846ae837106a222b49cb8d89277650542f6805b113e1a1c036880b0c4602841bf48b5828a27fa252c437117222d40ab88c10a46100445884a513c626dc23089d69183051445a88bd952e129c57b88bb88c22b8a284c5091b3a3e2455980bd26e522e645a8151094e22de5358a5108c22872251c4a30a4d22d640b8065086e205c459c8ad11630d542918133115f3e2c07483d8915b0514a7448ab828a05449ea89fe914f179c99848a58bd2321a451c49515e922864058048913f0ccc8d1835106e2227606582e900820d2243acbd7272a2d8a147c875051e391c0fc8e3c9137178c2f38a9490f305145514875a05a3f640fb8e70824b01e443a4027804e0492118c879014608c221cc351087115561ac8554891b12348e44047805a011a44cc1d71a711676171860a824b1674092426b91d209aa29ac2cb0a69225e0d98cbe912b18b4a824891868a30620edc1d903b60f42447c60f1105222e0608bde9107179c441469d81ea04ca33bc31d0ced10de0ac869c861302a41844435864210d2218c523086210da444c0f5026122060a28ace8d3b22040a2815110fa2b3c292869d1481220643e8881184a054461584a71482221661e851507c201945c0488190fa05140a88881159d220e10e863091032904270c5230d7e4e5c287838b09c2122234ec52302321bac34e850f06824eec24480c901961384414887f871620f243ec157139d21ee5cd85e317391b3662f86cd18c121e643c8bb9046a2d6243cc22904362dfa118c23d136a08c45b04877a1ae44341dd90ae8abf075c2af4875937e269404089d688f3169423c48738cbe44b2438d03f1fca06ac7cb486f90de000a3e1c331270101b68d9806d1015145e103921303e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283a1edc2f3066a4e040f683530f722fec5a88c5d065208bc0b585e70aba50041ed8f6a86532fec6238b5083db2e641798751065207b4179875106aa0cd4431432988722f4c5328c5d0652319a0f6cb9905e60cd49c0874d013e1e2c5e9821d03aa50746b68bfb182e299462e8323049613e42f381ec8f170bcc19a875106aa4e0408d86bf277609cc02d831703de47441f690f50133010404c475195e22e64398cbd318ce080462e43298bce0ca427c87310f164cda194c3292759118e11781bc869b0d3408a851b0646092c231474da7322f4a231c68d01c2125c110874b0e9a1d443d384c108c51f7e07382f68f4b3ff49678f5e85e730dc17984e08f47077c8cc45d989261e92179c06705e631722afc5b90c690bce17984e1829e2992179c35d0dde0f4c1798143272e36242f593051b120d74a278af109c24eec8ee87f12136420c24b87a285e72e6464185e706ba1bbc0a183d305b2053c53282330d7e04641a093971b124eec333857f017a181439182f30aae17643ef8a9f0abe2ab23efc35902c24aea391c31d0e451f6697b82ba8f730d0428793a10301068e0d182ba85931d043af8676837b05ac7b640e38d1a0b24071941b22ea06f23dbc2330bce4e2a2eac995250e17523d5c5010dc614ea3d0c417105503be7bf80ef0f3f03a402e472f8a324efa394d3070d8d1c8e391939c893b0e1c24e90170a664032391c72f0ced1c1e169939a8d3b148c34e42018a3a080237fc6e528f91b3627b93728d370b844f741a18342194a33dc1dd00e10ffe1ff83ae8c632bfc39186548bf738c406483488bdb093414345c98dc64d1223fc47b08fe107c8c594168b230cfc36e9453251909c6138928c8ac30cfc2fe85790db91426176855f05d50ffe2df83fe891b075c1ab87d887ff16ac9498210841308249244365867a0d9203fc07f07fe056461243ff80fe0ffc0368c570a2612440a28add02ae27540a88a4b091a303c07085091b3a208c62a868d0a4e1e7c9c8450980fe01b40ab89d502a2292c0a28add07fe12340328b8717de303c62b8513092214249dd80bd066614d49d18c5501960f649b08f848a6b0b0407084910f761c1c088450998c21b342769348891b314c62f843900ca1b6c37c8c61170e2d0c5e1832b0bca08bc307880e8873143c032816106ee1be402d843903de4744146883c88c31b8444f43ff80fe0ffc0ac8145184a51bc56e44118d7e01942f643ff82b20ffc03f806d18ae3094630833308222fbc0a281571b3a2b744ea8c5506aa01948af8369170e303c15e88c8882301b403f8c5709220ffc2468c550d3605140ab868d15ba27540b08c0e87ff01fc0a88a4a87c3038406f8ab482c30ddc1ce808902c2026417d8349036a4db21bec2d11d210dee33994a0846308c42e442ef954208cc541429b81c2037c4cd41bf83ba157a03fc15900fd03ce2fd904080ff01fc079887c8337214c06a40f380fe055c0cd89e101e626dc2f3806d02be144c24884eb0a4e1ee43c281be833703cc4db806d0d92057c2488513028a066c1f089e281e7055c03686c902be124428984eb0a4a0bbc29387b701e627146ce89db095a105c4eb84110796377c6ed87aa81e7057c289849109d6149c3dd86f70f72459c3c289e10a4a1bfc16a89e3053626bc36d89d70822272434c867b0d1a03cc81842ef82ae01b4364815f09d619644f1837b138a367417789da86f7124428993490dfd0a863468b3085371eec37b87b90f0a12442dd86bb0cce0fb42ef81bf8cf6275a0cdc33300e2014ca6780fd24a24eec35f806d02be046429286e11b1247740cd83551f0a4ff418b82a1212d066e370849101ee059c79e80e1133501fe036837b00fe066c9e98c351876124461584eb0a4e1ee43c280651702179c33d419b80da066c0df80650536144c24884eb07fe149c3dd86f70f721e143db878f06fa11842f3867b07ba304425f849b81c21a342314461971614d45b9437d8a4a0df21ffc4910a2613ac60c8c69173611842938c870f721eec3c286f70a690a6e032829b117e1abc1d2c4c90ac10a6e63e8b930bce31945e8888f1c221f7a0dfc0650db60ddc37c88cb037e144c24883a5053613ac29387bd0fc61ee48b3887507fe223c1f08c6a87ff2e2c587887b0c1e088c31843a58922144c465806509d631a45cd8c7708c2105c2938c870f724eec3ca805b036e1fcc5ff41bf89d631f4632866117262f4463685151106126c3f3419b89d601b4a6c819b037e0e9424885270f6e1ee43c7878500ca051455f8a9701c2179c1ee868d2849066e03286db037e536427583a50922149c3de87e3028a2a5c0cd8a80874b0514576436d85ba0934394429ba77610e402d81e103de06dc41e41bf828a2bd203fc37b115a0db425e84910a2604a4275806d06aa054453485270f6e1ef43c687490fc6142451980e100fe1abc0df909700e501fe52883cb14d2028c512809f111e183c50e935907fe0cc403f83a506d20af451986990d1a33a482787e5053514265288355023616442848a248b23223c3078a1d06620da41708ce91421142645f86af09ae1e8450e88b70bce0cd41b482e1278628421b6c06d117906fe04883550662075c3a792491dc223448c8918f06da06fc70a437b80da0dec2848c350b2230ac24893d309d6149c3dc87bb0f0a1bdc45d8c09110a) (ReplayFast.packedGroup 6 0x3e2a3c2c11d10511d7e512860f14a11d769c28a6a8ea302ac9aa472b89d2144c39543f587ea2a8a3a5c2d302d616ec7bd92cf210d1d169fd857f0d051c162f488a28bb31e143ca87048a4f1794630437f945e05ac50842ef86fe0bba28ac5150a4d0b0e161868d0bb11d06798910708b6436a39ad06f03d23fe221bc3cb086d1cc63d9875c8e57149c97d896a8e370b4c9ab44878d1a28ca0c4c4870311087e10f8a130456280a10fc219043e280225ec3db102a01fc1ed806702b212f2381c5df27850f6e12d83ff0e060f6c357931305711c0e1ed825b07fe4c4ca2846818fde5382325c5df07560a72322c87b170d18ce37590828be710ec14e45ef806a510a0dfc11f037d174641686808b23457430c455d90b615747ae45818bc64cda2aec83710b5142e8848f3308b64372283c211041a16840bf44e19e4e117c86844c39e6641dc0818ec489830b7ca364411a34e104410844a399d6192a240d0b908be3c5223dc72b08f5118611789b6882308348c8918f0b5605fa1ffc16507b7051403f815107b620821facae30c1e2bd21edc06713fd0f5e0ab89a486ff0dfc113821915250dfe565821d15110db60b2887880af524c02b436b8dce332a0b2c16506d601fc03384a486d70594460434d8d3245020b2c165069e09c41a6434f82a228ba1a6c16502ae2712194c3d705e74e7c7c242c982f206b202bc057002507fe34689c882cb05640a8816504e209941aa916100fe294450884a705b60b24534860f044616ec67486330fba1f8453591710dee142c03486bb143a199c0ff836d14650b261aa9161142210248af8a330e0606140348a1d042e3ea2138c06700fd099603f8067148105960a8815910fa09941bf807f270a14946ce8495094e12b40b2815f013e09c434c815713ae27244f0860f0d1a44e2157c68d182109b63078c2a84cb099443e406d84da01b2138c35505ba00dc9e7426584ca01fc138826d06fd09c628a807f02be09c41bf850d1f1202f4248815713c620bc4ed852725f61e82138cd9d06fd09b6286836b1f1109960ab89d684a31454251424f8182276a0f2c007009106e61a79366833f092c191875f033e1d04132419f8d7a1d743af808322ce07920bdc2fb1f2104de01a91d50be5026604c833f0d7e0b24179811b02f6075c00a809106b61fec128820d253601742d6819300761fa409b8271099253520bdc2f3059202640bd946f28fa093c8af819f037217bc19441b98e0651cc04f94311d3a04342598fe0833f026419f817b05e60d541b482c922be51f4127946f00ca046c35f826d04ee07640cf80cd07b20abc6758f84833f51cc04f94f1033e0d34a188f5b16a206e42e68fe6869b51cc04f94311f5d093e1a6824f06850d361719363060a45821a1c04100b90b2604c817b0592515c17981d70236005404887fb0d5e46440049462859305ec1a1809900ca0b221a1cbfb068602640bd8065116233621a1c3430132019404f86991906299460b8c7b0e9a02fca2c80e11dae1a147a44343813205ec1a883430dc251ea1a1c17b01320cfc17993d527020ca604f8c8317a631ec5a8874d092e088c258903885e702640328cd883b7076c272417b986e05ec2704273882e1ebca0d42698a0e16420bdc065013305ec04c9385186e019c2704099813209a40bd86e10c9a0b22134cc3704d2053c04c817b18ba299420884311b3a305c34c8c7b28b231cc25683f5265e31320dbc1b72775059e42382f681332e640b3817b013209cc164d46f19b109ce9c286e12346143c7c48ca11b1211841b88343017a199c15e8bfb17a631cc62e83230496075444084f1094213020b3c167182d026661b84e11732059c9dd82690132206467586ae8133059c3dc82e7289e02645fd827312b22d4204ccbfb00b64eec04c8c3702ce513c6398bd3182e0b24440426984d230da14fc523111109ce5db8b37042e53da0b3c17b02ce30dc270817b082209a20f6c09106ee1abc0f68d3884d3050c578422186b20ddc3ef812e82f705ec64141bd8b760b4c3d2417b85e60cd40bd822106aa45840de922100221abc8af826916a21a645cc8c17045e16eca564269a30e174423b41bd85e605ec110835522c20cd404f874d037a0da45cc8b51286208bc2dd8faf2086169c8bf41bd85e608840bd835522c20cd416e81bd0e9a027c1348b5084433364179822102f6457c98983352442019c9dd80c9297a17ac2c08b9915e22d4460b80dd045e16ec9e88ef884432e6466c8067044109a616d889284431cc457841bd85ba0934a5f85c72802168c240417b837a05ec008822109620ffc34c8c1718ce31ec62694590e3508860bd86af0122046c179833524421afc1bb829f03db039c0ee801282f72e640f682f302f606f404f8bfb0e9a019c1918c1717a62994125821d03aa50740898d6d293a1cd43a5807704423e2c63d41bd84d207b20bdc2f303da142c19a938102f6027c5fd874d17a62d4410e81bc84d3019c66c41ed973207b413480110d5e09cc84b807319d64eea139c1ed04d222fc26486af05e60cd49109381054e05ec23b918f23fe0ca2134ccd917f61afc179833503da0d4c08c93bb07b609cc18b81d3017a488415e8c5d06462bc460b949f04960d3463d826918e613c444084a10ce213063a284c30f36130432243db87b6336221cca7b0272)) (q (ReplayFast.packedGroup 6 0xd7e3498ad88653286c4538a468637037c0708aba85e7029c08f811b22c90afe5408141135d068e372932c815310b418882ff0756177c0f9941080770d7c054803b0195058e160824b0ce6466a01dc8b1007502de98086c681530d7c1aa803b0a46028c20093e1092a4f540c482c30fe61c440ce91610085025613b8178807702dc1aa803b0152068c84b8095218902de01d80a905e5025626483291f1100ee04a81d700c202dc1e1882702c600ea0f0c3db019502560d180a903c233ac7c28095008907860d180a91f120f14286831a8347068c7c280a90db64a920d1c3550666046407681a32846135c0da8053062e37a41b441a381ce03b42b98827251102a60d181e101523e120f0c0a9074a508a054c08d057e02a41af84ad1892133a0d1c3770df20ccc9c083550692019402d81b5016e094c0f085570a9e1a540d144cf86be054434c9106816f0d541998119109e508c09980b700160c5c2678f88909f0d5419984c909ae214c7c4483d85b201b23fdc995250d1c2638481850ff520de1f6834123c920c6056840e80c7018c529474d80c61d3204cc0630131198e0318662905f018c5c2482d80c651e2415c063289d20a603192c89047018c5af482180c62a7a40cc063190120560318a62901f018c5ed47fb80c630123fac06318591fce0318c728fdf018c61947eb80c631ea3f4c06313f11f9e0318ab88fc3018c55647df80c62bba3eec06313451ef60318bf28f77018c5f047b980c62a423d9c06316f91ec60318b248f53018c58d478f80c62c223c1c063166d1e060318a3c8ecb018c515475980c6283a3a5c063169d1cae0318a208e13018c5db470380c62982364c06318dd1b0e0318c828d83018c62e46bb932a2dd2351c08b10722f722d6c9c30b591a46758865f9d7a0eec75b4093812615522faca3f028627ea2d6c8451db103ae06c80eb095d14d6917865e8003226402885ad02320cf42fa85350ef200022fac5ad00ca226402885f5036a2e8a2fac5ad0db601942fa8899291e06441ab869102c62f743fa46918cbe0554922465f939e050c4d245f98dd24c9c37345f5a7aa16b444c8065287d16b644c806f80a2029c0374597987a050c0a789fc8a6b177c2fa83ab000114961d090d68a2b05fc10940178d821b0c00b45138a0638c21e0c4ff078113be0318a6489d713ac554866b156113ae3368868848f091c54344e989d221cc32f90870d564522274c6670d46197c89786b1211113166208b82897b179c56044b780aa01c2252c3f1072d12460318b7d29522f82247c0631899122e2458b470cda2c8a245c66b0ce22c9a1ffcf3f025639fa1edc06324790d8e3b28362838b122c0e284c487af31dc5a4874b171d0d3e1ab81d728190b0e0318c8484e3018c5a8426580c62bc2128c0631731080e24581c5a40a1a420cec06317f506260318c1682cb01ac20741598bce1c8a0abc06310b10546031945a828b17942f18b768223018c5e940cb80c6277a03fc06318cd01b661b806382b20544031806d00fe032c36488b504ca024435783530d8a14943738bbf265a0bf400a820d0b5a0712065c14504a205941a7407f948201b60318203019609c40ab84bd138a044403f850d1f1202f4138806d02be06240ab89db033a07fc3c0403b80763b82101c0cb04e2018c0ab811100da057c418859702c904460a2827107ad032e138887c807b00e401e8f8480c7055c03180cb07fe01fc13893851481032e065806380c6123c1388a411166297a031c1110a26018c101827114d2124452884bd145e0f6c28a84b709361e3c3f582c287b709c45348a2f0f761bdc161c2c31489044628980630406278c4c993bb017a124407084bd138a275c16a85350a2a12dc24d87a90e120442031c06304ca032e4f189cf270a01fa031c5f908ae032c031807f04e20514a748a5107b61292031c4e909d6278c27789cf13aa276c9dd8063028a26940ce83288bf3123c13888ab14bd123e4c989cf13ba01b4a5d4203939209c451940cb8196080c1ffc27114d5080e03f8271148229a419a84912702284416d85bb14a214543de87bb0fc61bdc35d866704061d643818a1c8197278c4c989cf019627142fc83fe8197123c9dd80bd06821cac4ed80cb00fe05142b989a5005a4f3a37ec6bf0df9067619987828003075c1ab877d027e075c1ab877d232e0674000814903e51ebe8e3864e8f4b1e944d040b5816a03523d3c2e906e1121e2438a5e8f4b213c54e4755805e03da1bfc3550ea90df606c8a5914220dfc062837c8f4313b4445479b8d1a30223aed1bf1eb200e409744ed817e031451c44a584ca027c276815902a21244292875d094a29aa3aec4570d3228943078487096244e2252c265013e13b40a884910a4a0ddc252860f14820cd49c0875c86ff0dfc50e475d88ae12c48df85cd21c644ac1d085bb141113b6132815114d10f6e0488220869f149421383db13d5099603f8265097a019c1a7426584e209940a8825189da4edc40187b114a20944522426582a201fc13280670eb909960a8815904c91e56046802f1f091e2e2a2854724d9126e24b849a859306a41644439a9ce10e2348c4f30f41110e221817889eb13d4a0243658a420d921bdc4f306f5129e2538c42891b0474246436d86da2e7a1ffc25b07fd0a9615286908acb0cfc2b2405980b2) (ReplayFast.packedGroup 6 0x13b63d084ed144d1cce7fc810b1d41079e5ff80bf03cd09fe171827e8cbf053c0a689ce821f043c085810d20b641e41dd9062821f043c75c8ec707763aca087c10f1d4a0ef47544425a1b644441dd90b2820712542128eb102063c4a212c3bb0cbe040c78f42ad89561094156935c8e630b14166880e8e5f03043de472b8d7a0b0a391cfbf212607e48014711a0b241ac1df906c8e1f0264161440d89f61032381c1830a0911be23787628dfb2b5c1498ad48ddb053c27746c989d6050c41945f5958a053c4fa45258a4a053c2dd85f488af115c36489f08947050c09c84a31476287c51b80df0e651b260a78ac086db0db461d46978cb61a4e1fa814306da128a32dc65b021e041c79c465ba0fa042478545ed89961fda19bc3370bd918de143824d05d517be22491ea89bb1374833459188b2116c7a045738a0215822b6ca410aa704e456745258b76128a283c143029e27fa150c2a11699128e2518a3e89eb17d4251c14f02722b2a24dc49b0989115e0a184568937053c243447584c62ffa22bc1391469105e3c1814f0eb110362f18d2f0c110ede2c2855a86db09b45dd41b987b23dfa040c0810e1e06e21b5c09f06d5076e18881da86d72b1c1fa852515850d8e2668f8c868b28fc09e8a5a839729543358a66827b0d14534813d15ea028c0a781ca868b028c09081cb02862bd218ed3db07a1079e5ff80c514a9072e4f081cb03ce0c741ac856d14d10c764f081cb03ce0c7460c8a69058a125c63b868d08ae1a641ae8d9d05ce4204426853320e9079e1ae86e905b2125c0e5845706ba079c1a28c190d1a450484d82e714d23674257434588ae29a41b18daa83cf115c34c835903ce0edc155906921060d141b1c161095d0d1652783a11485072e18e845706ba1c0c3648099107a1bc46ce816110322ffc60c82e70cda072a18ec6c30dea4c8420b8c19112229a45ea806517360c7410c82c518d214641b1849a83971a3484d865b213105fe20c842101a903fe0da947f002500f607f83550132189401e80910d5e00bc02486e7177e0dbc0e192f281e71abc048835501321b9c5df888d06dd00f631280990dce189404f874d01fe03cc04c84bb28fa0dc4828803d21f205fc8a3834522a20dac0e58f9f03d209421b5d2cf0aa60db21a2c4cf258505fe1dd862d219644849f99150807b189401e91bd238e133c8a3862d22a103fe04c86250dda03fc3a6817e81ff189404c835b012203fc8c79191068a075c39b80690c4a1bb41618625081a446c2f186c0868b026431286ed06d611d4277805f01320b0c35781b506890dae04c806500ce11d207fc62501321bb407f84a2868b13ec1a240f381321894079860d0e9a03fc1b586ed094711d4033846288eb189427a446388c613ba1a2c25100da0d140c44463829e01b21b5c35b01320daa079c0990c4a03cc1aa836a81e7026431286ed01e605fe04f846300ce189404f80990dda05fc82844638c4a1034890417f80da089c0a7872a81e703cc048821106b6084c35780110bde070402481910386128a079c6af0c4a12ec01780490d5e22fc23a80112322463c048835b0132009437684630a0e03cc1068d39038651144158151213503ce17e817f01e616a40a88559a1fa45041de914c8a0f071c2834463802212c21b6c8230f52118c1b64553844608743c744f5905e181c206911a898b1e6c61a44bb897613d425d872500ce2e0c2a98c0d0976123c08984c5058e1c8a2a9c6f5091d13d603287248977123c3808c20868b1794195834504660b149bb44338b724622201c5bb1699063666587a6822712740898025080613f46c68089011a148408d93d50ee2106420384e507a206342ab854f0d2e1092201c49d06aa1d74990871d0806101c5e58bd10c4a2f5c5e083a10b72434c2e691611742464c33690d88807127438e8d8d00ee00ec9908bd717962f445e08519074228945e18609079646e2089c5530d7a127401d83552642100c2c884bb086613cc5e18a2517560f2c304811327aa1fe43978bd089772f3c3888ba10596458458f8a250b761dca201c4330806127401d932101822892219d321179d100e9908bcb093a00ec9908a250aa64c8431293350cd6100c3ff879709ea19849ea8bab17820b2c2dc87728807154c27983c1090a12746c68077266a19ac3fc87ff0f1a1e5c21984bf0976100a2a9c49d0e3a4c845eb449da64212745e793210ab2154ca7281610ae5154e2ac863726422f442b982d9264201940b08d9d16c62eac5d0855301c21cc231bc559093a4c8431b8bcf061215ca31bc771179d127624e8559264215ca24ec49d0c6e4f542119321086219145d58bd70e222e82322c4310a06148435f8067172e1bf443f87848c6f4c845e8449d893a16469908bca893b15642c8863707a6108c9908bc1029e2894032839716c608cc24e46378b220f4c1e584f12642189428c84170ab2053c512864500ca1b142f186370c0e379a322c5590b22053c22b8645000e0ddc04693611efd19169908bd7144a14049dd80650bf602f45b187b7174116462ac93211786019c2b9c14f144915669908bba8a4f147c37284ff0ab1143638181eb0ec9135e01d84ee899f1514a1c44959e5241b40818ebc885b46ec2c844018c8a0f161e285e70a4d0f164528c5e878728542f28a48874b226c54585e515b5))) (q (q (ReplayFast.packedGroup 6 0x1ee34c90df1e6a01ec8978e7723be0e845a6408b831a1b941a99321007e022c04784070a661d44a0680ab056a083410981c70386463c1cc810f156d023e1518771011613f40c686e506a60f54990803f01f2023c8cf841d26da0bec12b836905d2070c107918f0d06345a047c771007e0a8c0458353031a1b9404782a5264203e41bc820d0426071c8d3918f07322adc081920a811f00fc1518353011e029ca1942a3807e1dc41a99321054603e48cf82f085470d4c15182f1a81a0bda155c04100250a8e3b8803f264203e4045835326da0bec1b482ab05d106563b8848702722acc05f82a28117022c02f8353281a004c06684070ee200fc0c6869909fa1b941ea80250092214c1b380a7041a084c0ca81c7231e46442168683089213a2169c021223e18a4818408b86a600fc04788cb00e60034045943326260342047c353011e53741068d9d1c964a6215ac5b3237906361a9837106de0bf401f818d0557029c21442a994b2031451742a586f210a2151cabf049631c457b420590d62bb20d1c4eb027219b4096c67114ad041606c83b3263d03962a48e18807f041401f89ef055502be336867118e900fe08280af06a60aa401f83310ec2465c7708bdd231e0bcc152403f857a041401f812d01ca0d4c1ea9321015e1a2c0d18a1d173a19b4369848526b61b9498741a3820a0b8405682bd025a0394057868b034619b415184ff05561b94102853d090a1b4c50842ab820a00fc096932126850a8e07281a30cda00fc09682a318be06f453442a381ca068c33682e1057a0414056812d015e1a2c372853d090a1b4c34084e709ee081450541a381ca457c08282e1007e05e405782ab025a0d4c1ea8b5702d6321c37281a31dce03640808e96840b041437281a30631031e257853c807f04b4082835307aa4c8401f8af7027229aa01fc12d01ca041499080af0d160c9c336803f018e0b84102871b0fda459c1928f511495081650881eb82722a02063c03f01ca19b4312810506a60f54057868b0e9e0da420082fb05fa47c43ff86f70e36031c0f58d6a818f04141a983d5025a081201fc0e50c4a04b4082835307aa02bc8af8407056a00fc3a78179018e2f7421940c7880e19b43b8860b01b20df41eb80c71d8100fe31282b5020a101c27f80e5064e04b41a983d5015e0af415482a3062a0bcc1d3803f078a0b4c3b882f114b2512c50843c58c4a0f12219c2d3078b168c267885485a7189416943a786a616a45ee918f23224e3400b8367074d0c5610687a304210b4e34a85490f32171c42a42b5815e0d4c0c882e127024bb417e81eb9a721a8c9d441bd817e161a096c0e506a604141ea80af0d16186c03392990db6019415e812d037a19b420091f10ffe1bdc21986b4837b04b436d8065020a457c0bc80670c3603941a983d50c0e2e745ab83c5102d04b6082835325320af403391a30c3603941ea80af0d1602b462f82b5064e19b427b86cb0ffe1bdc35b8485092e18ec28f8c7c81cb457c1a9810507aa30048af81bd17fe0d4c08283d5015e1a2c096806725321b6c032860701ca0af41558b290b762dbc169822f0ffe3bec37b81090d7104b609688c4837b04b4082915f0c3628ba0d1c0af05520b84082915f06a6102c3b086e5034605e43b885a925e21572096d15f020a4c8409c8ab2820b02cc08280f384ca04e427740b3820a03cc28880af06a602cca3486af0cae1412082c511037a1c3c057868b22be0d4c033929900ca05e4155827104a20674360812d09ee4e5433687ff0d021d0c082934681e702641a987ad01e60c5438740f38a2209c4288870f22be10e4079870f22be07aa21cc4390a1a2872288d46b05c2064404c80af22be0d4c1b4874f25da0bf428841bd813202bc8af8353057a0dc41b4874f05f60bf40de81911ad6144669c93a9011616a428881d1030220e497745118c7a1b9a0ded15f05aa0b6c3d841a386a6102c0d140af815e0b84024802f0379068e0d186e50ca20bf43298577041e14442e5454d8a020262059c0910a9a02cc11081dd00e507ae09081390e9607ac3ef43158d8a52120f5c12103d60c522a6c35701223e14153850486334e3c29e42f1a642457c362860b02420364178813915d10bc633580c11d810b4e5f7939516dd06f6057915f1c96023c3a6412d8d8a067413882510d8219b40b585e91dca1d1477140afa2be0d5c94c80af0a9a0dc4910874f066a04b450e81bd09de1b945348a2f03d628420dec815145a1b940de8a66825b488419a83710eba04b415ac2c30dca321a096c75d0abe02bc91082fd265201dc1ab82fb056a036c00a831906e21d3c2a682d304ca19b419287f90ffe1c343a1812d05e21c1a096c7bf02591c1e138870704a10b4e3728c6916aa2e6c57a816b05a6147433683250ff21ffc3868743272604b23aed15f015e15343a79221066a0bf400a855f037a04e454081eb152d06f65ce8b5702d608bc0de455fa4420cd48af8c0122be1d3c5b7915f06e21d743728bff015e15342f2876710021f8c594822f0abe2fa23aed15f03391d2e3f081390ec910e63a5803d08711036206875d161a2d023aec5e50bc62c0a206cc5f161617a45a9420594222d0c5ab840d168902be057820524420bec1ab82b303220122102c35726d502be10280ae8eb318e4303474d86ae1f6239bc59925d5) (ReplayFast.packedGroup 6 0x1a4c886422b8022075c2848615048e149483640ef858208ac07784ae858f0d4417440ef813201949a7851f0f5613d405380ee853b1e1402e422b80d202649a7854d067e0a747c7822b0dba1b643a982cd0b9a07b41a1422b80d20a7409a854d0ac20264032934f0146078c33e82c108964fac2e685c5049a06a40e385a104564c3474c8ead1d3e53fc75242c181324d3c032854d246214f437184f4853b02643b88065269e153419f86bf053a1b8c16086dd0bfa0b1c295808f1eea0b3416e9211083a0bc4115869085e302642a6833f0dba1b8c0f8805d050a0cdc02082ea85bb076c28b8454859b026429585df07561afc1c583b2858f153419f8099269e019414e86e305821b742f692f4858302643b8854d0cfa08ac15a923109e90ad6948844b011e3dd4348429d81321dc4032934f0a9a0cfc36c853d0f6a4a442258bff011e3dd434880bf14d10a5e81390ff038e073414e4239813201949a7854d0a7a17b4371845105820b1c25082b5052e030411c8a10858f31dc5a482398b7608e481442c19862128415a80c114810ad676385250c290a760018e6b21a23f4ca8590a885330fd406f8660852f31dc06083448143003400380a0849b0264371837084973fe43159070848f0b6c30a422b97fe079c05f8771068907b620e845483ab34641db8398806f1534280803683a707342e641bf8742023a0dac0bf01822da20d3c66b1091045e1c687ae81e31b940c640b383fe2772048c03b2476032a041c48702a6131202bc6c50155005614e8d1880234c8404c86af0022015c05981510d32005404184ad0572129c171859d0cc644f2041d321007a015c059801101221b0c34c815106b645b426484d30d5e33ac04784b108a611442c283990812020a00ad32100ae02cc008803d0d861a640a8835b06d20dc417e80150c8203b604784b1010712a4883405780ae03c4357932101061be40f680ed01ce1a1412381170f761e0405f805d02f212447484117a642020c37c86ec81074c8403693210e6200f4055832108c6019c03282510d82020c11581a681e34c8401e82bd01e206a40f680ab00ae06d4033806503aa01b4128808381224c84416803d0156026439586af01b600440518129033a1fac0c486c10496069c2f493950ff21d2414c81d3052e1a3c0418183022e11dc3f28cb50eb2329a0dad32108c503c617593210df203c202bc0110d5e4c8404c81b503da023c7ac80571302073c25881510d32156202bc6eb1056015a0dac2b90d5d015e0a89454806f1b1406580370156189402b8157025f00ec91d40578196014e0a08264806f00dc8af87d6806f093419d86bf006e06fc0299383036e457c3a3405382361afc01b89870676410406582dd23ce4eec0ab94270cf500de1ac811b049a032c35f803705ba479c9dd827b106d00de35f833b20820d6401b812f00a606d201bc03700ad0a961c3808e827b12a4047c08f184204f455b83550a46540c0748f8b054a29140a683d913a50a9e37193b90f550a96153808f8e4a2adc247808f26420ad44e9408f827a2adc247835d27aa303416382c100ca0a94218864505ce182c4068d9117822fa45c1808f18a10b060aa89d2854b0c243b8413d891e2adc09e8a45029e053461089d30976313c05686e51ab2207c29e413d854a30342478c4b05962adc15a803b0a42274c61088bf097601945e0813d1706206c628843500ce30fa15acab702aa00ec61042a7984200ec55b42a5891e1bd455b42a3899653d212cc0df01ba2cb212bc4d50a71091e12382d705a21eea123c783059a1ec2031c0630e5e1d9210dcac7027228ea109cf291e260eec78f4209a4ee52ca0f5c65f1325077e1cc8499072d03c604c803f0dd620f41ab8427012203c42588c492106105c0978377054e4d3443840af815e2ffa0eec0ab08c6067c36284311b3a312425686eb02a20d320eac32106561eca0e9c1d305ea0754088829706b61c0a0d3c4f7105a4ddc2f48250833f48fc06540ab85860654055923e82fb148c0d383b10905043e291808d25ad02ae36180ab0586043c0be86c2832b0264065417d8132032c0be819f066a4cb40a691cd0f721fa43f087e71042075410d8323272e36249dd824b0582177c33380bd0e5905f60be814d0329067e04c865928fa14fa0cac4d70c9a1fa20bec09923c61f72087c70f0207050406540ab8dc20b0a047c34b033e19da045c02506a60f540c686e50662022c3a780690206023c2a485df0756075c18b8259000e02aa081c74f0116075c19881c903e5023e30080a71965022e012808a80f7009403d808f008202ae1c280a70411023e012807b01171d3c0eb803f06a60ba494d940d00b901ee990808b00f62ada045c35301160bf41b4803f113901ee05687711eea0634372835301160bf41b4807b27d614ac0568771007e4c8434c82bd03ba0c4c18883d5011e01cc2c98211231e02ac212848702064c4c0ca410382fa21bc0f540aba4224b62047d3eb057a0c2c99083790ee203e434c919f26da11240ca842480f702b42f684fd0ee200fc99080f9031a1a641a9808b05fa0da415e81dd03be1b941ea807b2626010446581951e620424883407b81f20ba42218d9d233e0de40098073082200c42e683ad0c062adc34c8bc7192a01ec0478fcf21da43a47918295048d023e2c8886f14f1)) (q (ReplayFast.packedGroup 6 0x182c03180d91d950ee618a91128337075c1ab898703350d0e93289e082d7085c0b5433f86860cfc18a832720350ede17c92f2876308bc0b5c16b04cd0eb63a084e108ba116478f43a987520eb422e845f1cc10eb66828e2e8753399c73e845b1c690e9e59a866b16750e967358e6d062e397a130c2611cae398418a8e7684c3098472983271cc5098618983171cb1054e0ce866d0585051e130814702a50dee1bd8317062642fa1bdd12f062a42e2195c68d1831054e0a989fa82bb05742cc80230ba61c7c3e786692439099e1338f6706f63d8c18b8f6900060cac1338f6706f63d8c00183171ed23dcc1d283a91ebd0e961338f6706f63d8c18b8f6906263d842bd91950d563dc21bdc04f04ce3d9c2d285af1ed21a9c7b842a3854645aa01ac09d013600d4a80426784ce3da41d2837b1dba11c42398f631ee20c547b092910d423dba1bdc00306f60e9c7b0844902023a3a1d3c2671ed2000c18a82831ec50dee1bd84b2874b000c1bd84b084cf000c1bd800304ce02b493e42679ebe042c7478267020e3b72133c4b308963dbc35282671ee10dee2998f72865719247b941ef818207ba168c32b02d60b4406286730f3a0dea0fec1fd074a07ec0fb8eee874b38ac0fc8e3283fb3ba477e81fd1c590e8e1fd83a320c6117c84043a388b613721d0c13913250e5691b8cf523490e260a691e8870f3d3c0808eda870b18942e681bf05ba434a101d0d5062642b20f7c2032671023e152808f03de1dfa1bec7691a110dae201823f16950d9e371935286bf13f4647434d862a42c21a5d045207a0c5c8114257899a095a1a2c23f05ba29f21a1d00f203a0c4c81a433fa01a0c5c804433b8902427a19bcfa706263e92047c3c7011d0c9e1df808e864b0e2404743198926023a18bc3bd011d0c561dd808e86270ee4047430b8746023a11fc5bd011d045628d8114844708fc111424b849641b2184c03b04c9076e18981da81ff0d6407f40818a3a020217ec1d70cf50bbe1ae82ee855b147c156427f865e09fa17ac4f70b01024e04986b28047008c39b42f3893a00f2140c81b013102160428098806f00dc14042f18e0200f2089c11300790b362e480988583207404c4273806e535208ac11504e50ad6080810b1e0d034600380d0853b07940684297843a08cc5da4269893e023a130ca3f02762b2a02bc6ef0dd6189402b424797f2116c22c8f00847f164479a845f225d08e60f4856f03ee090c39d87390fa2187c2a0422b9de62fe422e902284473c8c86f845d21d9084e1b68155036306c44f041ef89e217620ecc3a506bd075608c811b0a6906c64eb860f137d04de315836d01ef053c53440ef805e4d8440380f681170de4108406fa1ea0f42004c0ad0116002403781d70d7e0cfc09b82690bbe0eac04c8065269e1734115406f81324d3c04f8009011604dc3b8806901de019404785cd0446044c2dc82f28013022c04c81370ee201a40778065269e153419f81d5001248c429e85ed08a21d4c6d886d100de027c0d893eb10a906c604f869680df026403280090bda153409b833f00d2075422887530cfa034433c853d0ee23dd4047808b0582123493d82e7106a1c42004c33f013201a40ea81370ee23dd4020838501160194004806f00220174160848d01f2467c41a9077083a153404c86bf0a564f22037c13700de002419f809900d20754020934f0a9a027c0ec81b10a4207bc29d41b1801204dc0378099269e027c0ec833f00d20754020854d036207be36882cd03da01720ecc099026e1dc4077934f067e156c0f981d324ba042c15a41b181324d3c0048069026e1dc47ba808f0116019422b84a324560daa037c04100d2153404c833f0d7e075c11f841d03b614ac0f7919c80130cfc04c806903aa04dc3b88f75011e022c032934f27d600240eb81d9013e0a742aa82968013070c020934d01324d3c9f581370ee23dd41c2808b00d201942a6833f0d7e07cc2f8838b00de017420e84e50a561ed413082e7001249a462c408b813204dc3b8934f01161b8c18f824d07aa027c1b187b50cea4fac18283510aca0ba434c8f75038616d209bc54d013204dc3718318826f0264032934f0a9a0cfc35f8213246214dc26c851f026e08e40eb8509045618541238561280206c492d81091b623c1a11cc13704720264109854d0a6e147c918806901de01949a7822388ae185434984a3205a088c2838a98826f08e404c854d042614dc28f923100d201949a7833f011e163c7ba82c1026e0a5e3498876826f0cfc04c934f00ca01a42a682130a6e147c11c858f1eea0b0491881e30b6e15848ca93eb038e0bc415b8db1026e496c14b42f181f21a5a160c08f291e0a740e3806f04210a7634c829c847302649a780690426153429b851f0a7a01948c78bdd013e0e5411c80411d260174047927b091a0a7624d8424847302649a78069231e0e541098065230e08e4a788048847302642a692310a6e147c11c421380d20264032854d067e1afc257851f0b1e0a7416082f103ca023c02482b901a600cc10981010d210bc6020838500ba1e1421093da853b026428f8069269e153435f85610b9a1714020854f05390b062a6833f00d2026435f934f01de12bc28f806505e221542f887850686378c11582c102260bce8869029044e0db2178c0ef05bb16e404742c1813e) (q (ReplayFast.packedGroup 6 0x1460ae80350a8a013c02840239f8e42bc0118e5480a315f400181cf0af615dc2bc81a904521c7c38a8051201508a60e7857b0352085e7fc900b1f524064189802b0f821dac81392231dea0a2c8188473228505762be80350006073c2bd85770af2170c2a28563009e085c051918f046a06a40f4815d0e26187c1148fb71b9a4182114c0a3035207a40ae87170fa61c4c3ea861f0452373486c90d704be008c31492e51cbe2ffc1e9884124a108a60518fcd1fb2184c93f8e3c842f06a42b185790aee15ec0e780350afa000c0f4815d0e2e1cf4389861f0a8a013c2e18229231e085c11ad27f051d08a60d485630af215dc2bd81cf006a15f400181e902ba1c5c39e87130c3e151402785c3231e085c053828e842f090c31490d71b9a3f620aec05102da53e482c414783ea497c88a4051803a273439a8f45205e07a488b40358afa15ec2bb85c30a8a01440e3804f028e02b406589e1006a05746b182170a5247dc0998c1d232e027411481b120a108a631490f91fde3e7c8658dd31d0d085e0e7803500a202b42e189e1028e1514027857b0af2085c314918f22764254358915882bb01440e380ad006a170c0a381cf0afa15ec2bb85790ac606a460e89e106e208a4133927f02ba3ed2114c629212a3e7c1b081e91365085e80b9025062640fa01ac051015a032c2e18545009e071c0e7857d0af615dc2bc8533006a08d411485c30aee15f40e78051015a032c01a8217046b37244db403580a202b406585330b8627840a38545009e071c0e7857b0aee15e42f2823505420c7c1268035183a39e44de42a183c6032c29981c70453032c60e82a1036208a211ac0cb04d20c640af844f13b508a611883908403076409c8328828f15140278051039e15dc2bc85c3028e08048798dc1062644cc29991548403170c2bb857b039e01440e38545009e051c10080ad06e214cc1268c1d036244c48788313218508062e185790aee15ec0e78051038e1514027814704021b5c2b98533054208a405682308403170c2bb857b039e01442a2804f028e0804832905d062641ec29990908403170c2bb81c70dd208047f6904d03ea07e492f91508453404480f8313206d08062bb857b0afa071c2a2804f03523fb486490f71f3a0c8c6e64147819602640a386f1107a42420a3c0992755026e25a8de0806b093401a405181360b1402881c71f6a0294720409b858a01442e180a3082615ec2a28533038e013c04d8337014a051a04dce3f014a3eaa028c5c305e20d1c10085770146104c02881830af200b4150809a84030bc42e180a3082614cc100857b0a8a08d40278228846b170c2bc85770146104c17882cd046a0d1c0c182a0846b0d1c2e180a308260bc42998201039e15f42bd85790a8a158c0d4925f1096102c011871f0e2a013c1338235059e05c400e90148817013c1c843478b86028c20982f10a6608040c181cf0aee15e41268035059a0d1a1c8d02120260c4c81c43478146170c0e78183049a00d42bd8545009e01e4114403580a200d2178c2c50b8608040d482f0864700746bc42f1983a15dc2bc857d0af6158c133815d9c9a413480b905520a200740ae4241803a0e4211acff51fee0c4c7fd42299c92390c1898e448403060c2e181cf0afa15dc2a280a5028e013c0d48c1d058a39a47428e3b1d0e39440f4862906c209020a3c545039e013c2e180a30826103c2bb85790a6614b416282cd22a600bc0a392ed0b9e11ec1d4815e828f170c0a3926500d608f411a81411511051e2bb85c3028e08a411e823505e20804544813b14390bc654c813b143d0b366c6926b0ab61ba2162c0a324fd0a8660e86e90ab60be48c0424d86a60da460e9180842f15cc3744201876e1de206bc00901ae156a0b1c13d018f19b445c408580ca0214312806702b2058c5c980c71b3a315c6328c7f18da0f2c9f241638a063e2403286e3167e0c7c126857f0c0a155c973935a818f140c0ac8f89017a0214178806718ae31945fb8aed0bce08041918bd100f60b3401f8c6d18fe031c60a4159986a050c0ac40db854a42d2063c4f102c502160428c7d0816140c03282c5018e036c34c8c350dca03c46ac888701f23c0c7a78b9317a2085c15040db858a02141a340c78a060b1471880c91b3a021463e80db0372031c1a3d15f1869031e20583470dca031a1a3cac701ba300a162c08518fa30d420589ef0dca0ccc1b7853d06a20ba446684ae810b021463e4159810a019463e8b9315da044c37a8067182a315c1628158810b01940908b9302862bb400882c1068e2f4463f8219010a31b427982d910bd02160428a5f0286019c6ce80650dbe2bb45c98c5718fe2fdc00882cf086a2f42042c0850846102c52f80650eae3674033814315d62a3c555866d0dfa17a48928745223502160428a5e8437086c0a1814f13ed100e22b85e7143a053c09c8402884b18dc17644119672050c53e44099666050c53a44078a0617ea096c12d1459100e54484bd159510061dd90bc878715bc2ba90ac86570cac63e43938a8e0e4c1e84329865228742f383c2828b30f40a28b7f0bca1c1462f43fba18e077c8d441b5836a2872190cae90272050c51c41a582860c840d285f487af129c2598632878f1fbc0f787f4878b015c80343bfa0da0ef682c831520c10eee193831321d1055e0ab80ca80c7) (ReplayFast.packedGroup 6 0xcc005812680c33c4c78f83151e5100f641a80fe8017003c18180070016000401e80d5041612ac21f844b106a0b9c34c866500c200d409f8c1c80c307440ba813f22e603fa02bc3151e4100fe007803f0522019419e943f04221ddc030806b0016000401e80ab1c2a072402b40ab801e2e5440286390a790186007803f000200f4032829105ca010c0198057906a015a01fc00f000200fc28f806102fe2042030c00f067a4dba01fc00f067a0a4428186ad27a1002e0078001052200fc005806127a202c49dd400b801e0194255800b00890186007803f0a3e0194222927f08fd00fe0078065007a0b9c41a934f0522057c07c8699007e1a6407c80611e1a40141f0823d0635018607c84c50656185c11e8ef080af057c07c8699074500fe0ff829b1e19002e0038b968003003c19e8503024e000401e82ed001e0cf4030811903ae0d5c3be820f041a002c15b82b1061e094c0cd84b900720ab4940403d801e0cf40eb932706a6186c3a7806b07aa00f436d803f291a463c1378f9b03e500fe3a780652a1100f6007829100d64c9c05e835307aa1d3c15e803d15ee2acc56e86cd157d00f60a0800f06a60f5403289e300ca2714007806500d6275427b9327017a1d3c15e861b13c2520c400878905ea4dcc4e3400f801e03cc0ad80cb00ca03a40ad8195007a015c3e5803e80ff040475f403f822200f43618251043a00f4361803f02b6065416e86e7208d01b62d38228807f00fc0e7803d02b60654373837100ad00fe2e6803d801e01b4277803f02b6032c0338625015601fc4008065007901fe01f86250156056c065806502b6032c03386c100fe0f2c3c484f704a217a41ee403f80ae457c01f80e989de003c036c13904c900fe0ad8057019600fc088806d0db605e40ce827102d60942036c00f04ca056c09c84ef00ca032a02bc00f00da050c132403d825e0942007c00f02b6032c076819706fe3e2c07480890555003e007815b019600f402b81dd05cd015e41e815b032a0f5c0768419001e20f40ad80cb078a043c008811100ae03a4036821900ba094202bc15b0196003c07680110222062441e83c500ae043c0be8f0f03160a540fc909b253a4252076c00f02b6032c34c8151015a03b20cbc19702b6032c3ca8048834334fc7eb41978096105c02584ef029e003c175882902b6032c01e86c3015a0044384819700ae06840c54197801e056c06580110e1220a417587910317015c7e1415ba4760504184923e800301ac00040c78b76031a029c053014607840299397071600ec051833306de0d4c1a88371282a143c36c93bb0afe062c2258c5b02b6065a0c5c053014600ec199836f06a602741a8818b0fb614f428f93b902be03e407e8699237e06f20c5c053272e143c19986d90afe028c01d83db0cb217fc993818b06e20f54a0a83510716065c1b341bd845602941d44197813e028c08c920125ce197428f815f032e067e0a083f4832f185c7a5416da4924fe477040538dc600ec0294163a21e42c4193910482a74a4c42e91bc8247173401a9194824304844f089d50c12200c37d832d09f2093c09141218242275406586e502a6055c1aa86ff199626dc42289c30b0d054e4ea815302af04e44d24153819613f4372852106aa1bfc1b78ccb263a26dc180833907922712094c2d502c504960a08103820604a4056816d02ae054c30d812482db040c20281390dca02b41a8915f0ec20dbc1ea8333132226244c58983086e28720abc139015a264c08184050dca02b4993861b0102055c98e8161901601120abc129013a277407c8e3682a702b41d04103815a040a097d3950d8103fe845905f062a41a204cd025062a405a048c56b02d9018e7fd93eb2069003e00780cb025e067c007c063001e0584231406380c60b841bb804880c70264007816109de4f548af835922f21c3c03180910d1631240ce815319d90246110808906ee03fa031c19d04a21b040a981bc801f018c00786c3007a055a031c00f0d8600f4048400f832e003c12186c527aa018a0cbc243001e13bc8af93d5065a053c1e3400f86b2012c01d819f073a0ddc04482470bf6065c073800e848f00ec9ea82430d8a182c3758663189212b489f42438486028c097819e8487032c16082c282b717dc48940638cc612b46248062822b345401a927a8193056c299815c8103032c99380cf13aa276c4eb84f101021b9437189e113c60bd42f1866b0e51020606589d513ae032499380cf13b613c41e5803b134a140c43289c901ba04549c68081081e186c4df411582be03e434c80b31a020452064c0c90362032c372837105c60132064c60d01964c9c06482fd06a60e0211ac143139d08ae123822a809708d412185130192012c21883d901de06e2121c243009608d2121c2350a06090c37a8127015a011c2208f7e848708d4023926a846b08d4121824d00ce004404c82c304a209c408886c105ae10d2126c24302aa032a11ac03b046a01940cf4243807601b211ac06500971484023804b0261080e10191008453173401a85c4842f0fdc0b3415da15a442c18a90d482b7056c1dd8401062e428a0add0b722520c54870414782b6409a028c1f702dd00d60e38545009e073c01a857700a241bc2bc91170afa000c0d4857b215a00747a287130c3e3f5c2e190d50056373410b908f028d))))) (q (q (q (ReplayFast.packedGroup 6 0x940a1814903e200340dc8ae900b6115c2cb84f1054a0694a55837c8293050c0ee85df075600b40188041021e08441c58ae909ca119c20f85b5029226e480582a515b907c6012838b0027211c00941998bbe0eac012838b08d5049e0b1820b003e05f40ba819b0c86067c31c8d1901fa029c093417b879e3af2093c4af0bbe0eac012813103324fec9f78695075e0e2c27283b3082a10740f882110512016c093830f055605ec41a83e705da3fe40d68f0704b226e2144c4570436165c6fb86bd09ee0f2c0df85191b7e131a0f8c593056906662578025033200c41bf419983e221bc03284af004a1854020837e81fb177c00f83ab0c72190c0cd8163041605d40128289009a011400293cd09ca025c233841f0332052407e4289851220fca5142898a6a084e93f824282db000c1ad8593020e41b209bd019062a402a048d10f069a436200fc13724fe007a01cd0db22220c54859401f826e058c0be801f022a08a42e6943b10ae065c1098f2d27d6041c838401f82c6082c0988137007205d40be80251a3201340d48045003e00c417794a303c61c8408c81f100060d6c92c83850716010c12d80910e260a240b643859f9a0c547e3435ba156434c8148fd52a1639b2177c163041604dc022813105de181c0cb93bb0a690bbe0b18175107e1c820b6c0ab013e435c8868315215d04de0b1820b02ea05f42ef802502220f1c1d5838b026e211c0ee816d0086034c244806500b60d9430380a7055600c40cb9317237608441ad814305de0fd41a2904286b721bc59e416d82c604dc0ee8175041600940be838b108e0f1c68c811106b6029c098816d032e46ec303924900ba07c4018804107090f5e09c83f515d20d140608ecc870b21bc1478ba682db0c8422b82a51d620404789413782c60e2c2ef83ab0416009404b835b078e00e40b1817d1a3204440ba816d0c0e065c36891bb078a12bc6fb84f5043607b415a8385037e070c80c90d321ae022c09b43c5814e090a0b6c16d02c6082c0ba8025095e0dfe2ef83ab07164b8402e416d878e058c0be85df075604441058025000a001c016803100824f340dc8cf5095e0ecc1ad94dd10de18540b691bb051e2c7a1adc0652776181a01cc37f02c6082c0ba802500720d6c1d791bf0a9e215c00283d1032e1b541e2853502320ecc093435b804a058c0ba820b007200cc0b1820b02ea00948de854f10ae17ac3c28197104e14d201cc11b048604cc01c85bf06b610ac23543c5895e058a14ac2a505290eee79481011d790e5605781e71d81058e1ca81630336065c42b804e872b058c0cd819710ae08a468c8831062d058e1e283db02c615dc8ca822907ae169442b831b02a20e5410c815f075a14d46d893ba82c70f6c1dd873f07ba34641f0930902c50f861ed83c5081d0eee1ee83db078a103c1dd43dd87b60f1468c840f062d0f6e1e28d190c8e190c2228316878b34641ed8643033e02b418b803307760c6c0278f7526124fbc107847d00ca1e7c19083c508ad0f6e68c8111078e02b4027831687af0f1c20743d59e423c5418a8f3486770cec1ea845908b63c6a1eac5d71e210ad624a82b5079f3adc18a8eb0879343fc8138e6b1b323f4a0b1c163027a441c35090fe878f190c0888228878b0a9413490a88783083c2ee4377863206fc8684317862e0dda1c8c391204d0eee10e8f74828b07640a18144847b05549214083810602ca113c23d044e26621d4c4f30d8d0e861d090a10ae243aa1d0c5690ace429218bc317074242aa1d1ceb91d660c5476343a18626434a18bc377062e0c9c84e439d825e047c1e74395841e08a4091847887234064189900a87034434881831721ad0dfe088804e86ef42a4868831521fd003e1fd800e81af035c00743678dae003a064c0c9001d05660ac800e810b02140074365880e003a151c2a3001d0d8e1ca800e86bf45ac007434786be003a153c2a7001d03c6078800e867b149c00740ef81de003a12bc257001d0ce63e4800e83bf077c0074105820a003a03dc07b001d0cde38e800e86534e3400743238c8a003a0dcc1b9001d0c7e1b1800e863717b4007430f8a26003a049c093001d0c269bd800e86030f0400742fd8d36003a17ac365001d0bc63d5800e85cb18bc00742d78ec2003a167c6f5001d0b3630d800e858b1d5c00742c38fb6003a160c55b001d0a4e149800e8563165400742ad9026003a150c441001d0a56669800e80eb01d40074291a64e003a138d501001d09be18f800e84cf0f5400742659b1a003a12fcd59001d094e59f800e84a34d3c007424f8ffa003a126d31d001d091e9a9800e84873dfc007422b93de003a10ec771001d0866918800e841f147c007420b8a56003a0f0c529001d0776255800e837b13f4007419f8dbe003a0cec521001d066e372800e832f1b8c0074195880a003a0c9c53d001d062e29d800e831314e4007417f8a6e003a0bec533001d05d6298800e82d714b4007415b8a06003a0a8c501001d04be27f800e822317ac004885681e717cc9bc40ed9cde442c86a83fd022a4452074ce47203240a41fe81152059032e009869d01ea4cfa05ac00f09fe168421640ab833e06c2021c4e5076602d2005c0ab00ca010c018800a8157002c0c98065008900fe9b7800e80170194026800f007e019419e81d70a0649fc0228211041a) (ReplayFast.packedGroup 6 0x3ab209bc253045a01040568855030e18b41c68136830f02b442a8253045a01040d490ab205209249a6859305ce000c7ea828b1bc21c4c30f876b030e434c9588e6c849341b4093810724ae3ca2116c625015a1734176854b1ff218b4836421d815a0bb42a58ff8836b13b40f382330369086e1f890c6835f1884454410d80fe11240ee81091eea0572084c1dd1eca16dc79590d5020e41bc0e7927d25fe07940c6802d03723ddc0768e6f23be008203fc10d1d1a01fc0848ec902fa3b52086c10d020201fc0be8f46821b04340808f3680ff01fc795400f8066003a01cc1af0072069e09e81af0436069c0be90cf062a43f210dc37b21c906be0d3813d035e018c026804524fe06a401780311cfa441c79d8fe327e6008410d81c906963e5431681e91945086e09e8107210106be10e937900420e5c1e992770436069c001822d20ea06bc9568e72845b042c0838ec31e6217bc116802f06ca47da0d7c5931fb606bc81880a5047b18b411c421d834e086c2248ec30202042c948907522463cc415c8593039247dc0d48fdb000640c445487130c3e36640538e72843702b48fb84a502fa11241c34203841606320d3d111027a44bc0be914c830702b407bc137205102be07b8c3a80db182c057809080c701b40c1839900c6069c04280ad072e06f410c831b068e36c47ba80e50759018e09e80ad00da060c1cb81bd0432069c7ba806303f24342031c0ad00da060c1cb81bd0326086468c8399034e3dd4031819b00f6463c1c0885514d204e41fa4183827a069c7ba80ad21a2018c05681a7014e019c034806d2426064c18081f906ba066c87f8063015a069c7ba83a50146409c880862d0ef63f4c0e0800303d22e241bb8b90828f51b4646946d0b620ada070c0e11461018e0318c1d015a0962031c06d1f723e3c03180a70422080c18081a71eca02b40a3831906ee39e454d81431761051e0368f8f00c6080c18081a702b1018e0368f8f0602069c0318db125664fac32d8147010a198403d821a828f01b40918f8f0602069c0318db11eca02b41d64063847a018c10180a7028e09d40d38f65015a060a101c0ad0336064a0a3c06d1f7239e47c78301034e019c0a34063847a01b49598f8f043a134c1cd83011f72069c9f58289014e01a40338d8516ea154410180631cf2051e18c821a80c701b49598f8f043a134c1cd93eb051201a46c28b750aa2080c11e8275034e3d9409e814700c5080e129824906d24b1ca304147834e02b45ea81470405018e2db806302163a8a144c06d07f23e3a0a3c147052d09d67dc80a7042108f6056823d04b318f40c9423d8b4201b49598f8f043a134c5ba839a843b01b41848f8e8407051c5ae41a780da083c0d38309072d069e056821c83072f440a3c377179501de08e841d25b101b609e80ad00da029c735406d827a01b40c18077034e02b4854902703ee08f4101854f0b4a16842d190d10422440c88383fd1792051c884910103a64fac001906b0d4a542c88281e30da2511a101c203047b01b4056813d2152069c18b804f015a060c03b83c90e3e1c5481390ff036607dc2d585af0422440c3158b1d23ae07240018de104b2440409781108407069c114406d80da080c0568fc7064e0c4c7ea81351f99080e0568fb925260c5a036c0ad108602b418b81a700da3f4a0d3c23d015a064c321813d040504b60d3812c847b02b418b823d04b302b40bf820f1ee908f60568193062e00cc0978013022d080e056819303360c6c312863d026a02b41018d85039a01940f282b903720d7c6fb83770435080e05380ad0722080c11e81e500920ae401881b9042239e400181e904b206ac7e942598c2a019457c423d815a0e4410180a30352071c73c800302de0074854421598a60a9463141f38b2e19ac19041eba1ee0c5486441a5841e06f420c87c6828b0514032845709ea178c2cb403d85ce00f20ccc11905fe0c4469081f329b9038607080dd13ed06361498199031a2bb4042813914bd06361498199042a2b8c14981eb01be08540cc81a5031a0dc411e835105c20dbc17d8b45047e3d0c7bb83b5057508f61498699055e0a4c0cc81eb034a3cc210ac1bf05263dd486e41eb852606647ba81eb03e107e610d81bf1bed07c6615814315c507ae86e81b7837e05660ac821a834b03e41b882e1057106660ce8193031606f4257406f80b600240a886bf0896029c257820f06520c8c14082f10332069402082ab06ca01bc42341a580260854226804904ea0ae40198031019206b420484110bce4954030812b14d9066611485cd0d0e01040db416387a2010a007c69f001d052620e84ae8173139423680b901f9049e75e810b20d902267ea902903f24432009c01302c605d42ef8025075602241c5846c8113177c1d5801302c6082c0ba8025011203f405c838b09c903f607783d90ea9039e6d88ceb011b0d640738374811347dc009401f847a07aa009cd19003e18e40cf86430336058c105817502fa03f409381dd0332052461e8013184619ac048857f256a1742009c0fd003e066c0cf816302fa05d410586430c7234640938149187a06640ee84850bbe00940f881a5048602341c58089002507c60329297012220cc1b28031008233d443783a6834b13dc190866b07520a943ff88010f2e1e2421784bf07bd05260cc81dd090a)) (q (ReplayFast.packedGroup 6 0x1f32104c063009902a608e82f7015107c60e782ec807707c40a0814d149600ec56e41f1847606a431292bf0b9a50220cad4f1008906167368e55062a397a0bfc32f041104ee0598487027608120b9c12f02fd038e0b981f104a2318c0ca8bf110ca30440c28c6506e2332c3c982e306aa2f2c5a280e315c50616111820f03e205cc0ca8bf110ca30441288c6300ea0dc419e82f10f260b8c10a8c6b1796175483f8b450cd606147e4419583e205cc03a825b032a097c632821d14a204e41b8947115c5097e0ca825b03e205cc12f82c706e1097e0ca8b4504a2318c0f882d704ce2e2c1688c6a832b09440f8819500ea12bc10e8a5104be1c9c138813915c5097e128825b03e201d40ca84af043a036463180c505aa05cc12f81cf1d4d088e0f88075032a0944257821d041e05cc31882e50562088a12fc0750caa4de40bd425183e201d40b981bd04be063457182378282275a0f8c17300ea08dc16281f0846f29440a78c2a844b04bc1944223844627cc0a0898a844705346a1421380ea0632042c08502bd06560b98075032505ce0cd8173185605540a1814f05b2275c5718a5100ca019c0088b8b18a610d45e54173833e31aa0b0c045006201340e8927704d2057a0a4c0b302822afa092c83100eb01d40568103a3ee084a077c19d24fe0114098800701dd033e20f841b095d01e693f826480eb01e414382cd03364d7c03a409d8842052202bc69904460cec30b805680f3049413b8103044a065409e80ad04ee0a240228031006601e404e8ac31532033c7308e79037e18fc0af827504c1033e14480ad024a09dc4d68251159a2b0c0ca8ac1027a098c0ad8045006200cc003823700f202740be883f017a086c0678ac502c20a94047866b02e616dc72d92a703a1033e067824d08962a940af866d037e3992144c0ad009a098c199819b06de0c141b88079015a02740ca80ad2946073c22285171d0239a418a8e5c80f301e4081412584c60a1c0568289024a0a440cd8371207e086c0268445039e0a2e04c904685130a1c0cd80ad26a10a1e13b8acf02aa040a13bc141020702b413b8103046909de05689a484eb0e5c134c1dd0781098e0ca80ad10a10976257806284b302b40c6425781be2692124c3fd1c9d0916245852f1d8108760ad819b06510836030810102f5078e0e3927f0421076e0da80b101f906ee7ba8107077d06d6085817a8267309c61485e516f102361ac808d026506960b08290824b12140cd819304ae0ce4092831904d21e940d2815e83571d7c53441a3866207340e7933b00260dc20abc4eb034604e4514866b1459052e04b84ae822b055c4c9404b857e05340258a10812f025c026410d837a046441f84b709c9025e1018097004a029c0da825d03ba01a40338199029602b40f280ef03720124018818d021a045489a8211000602b430a815903f240644dc81ab01be3bb2086c0ad03ca03bc0dc814b009200c40868182829702b40f280ef0372063403d819b013e17340dd814b053244320ddc0ad00c106d605680a703ca077407781b9009200c404b8069031a0c3418382ff0622138c1d5820d06c6177c001942129ae111c0dd8287084a0ba40cd92d1013e333442a814b17fe3a2c1318cfc83671314167856c833307747ba409783ba3dd4056818d002607740cc80970b9a060c0ae81e500920ae40538031037201840a590ab21a639b47ea81b31ba636740328179000506ce04b85cd015a066415c8061020e07740f281b9029641b40808ebd014e0124a6e81e302da09dc14e414b86d6037c1a24097815a06340cd819903ba025c0c181e500920ae401881b900c2056406f810d1b3a019417682c915010436122861503f206cc8694097815a063400981990336076c6ce814b022a07742db8625012e15f489a85cb03c616342d381e5014e0ae4045828f0372043410e81b501d237da122c1f91f9908760fc90d6836b028c10e8739036a091210ec7d50c21025e6ce80ad031a004c012820303ba0124a0994dd087a025c58941db815a076a0a5c0ad031a066c0cc80130492052c0edd46505da152c10e80a71f72000c82c906f1f6e393c6e99060829709241018d9d015a063402a84db002606f4039814b03b61c2a0a5c0550afa052c2e54249815a0634009822d8eb6193a0ccc0ad031a004c1038025037a080c21d83990a8e06642c184e48377080c124822d089210ec2238025179a4b6403482850756152c6628d511b2634340dd826303d22d92124c203087626ec01292d8840702b4101422d845a009412e422d8892111c18682ff07561dd493c854b045a343466284751b2506ee03380ad00060d741768d7f031a082c012806903ba092483681bb1eea0ef4223844901e641cc39a8afa849302b43218735030d087e0a7821e836b053c0a189e8830f053c50e4137815a056c0c540218c4a02b409b8187036a4fac091822920de00843438382836b02b40ae838f10a9061e0568186826f02b409b8187a56621549018625231d04de09b860b030e02b40da862d10aa092412c802f10160eea12cc0ad269a000c0f4838f0b26029c1ad41b5815a21541c78182830f189405693eb0246307416981870c52534c7fc4187a0e21a9488e41378c4a02b41298009026e4fac7dc8123183a08a434382c107da0bec17c80d905661ccc41a8629036a) (ReplayFast.packedGroup 6 0xac74091451e86009c052812b0bc2265a015c62d03d5009e860914b1e863fa42b88026803f0e2408a4015800a018c0af8001048e0fbc03183190a6a4e5c03590e7226e06fc099814300850016257801f040600140128001087600ac01e83ab002a13d416e910a807b00ac27a800503f2434c3169018805b13d42018009028900ae00f8001095e080c0de80250876046403384e50732016c1c9401f895e009400084490876057c29a801f041647dc01581bf046e010a015cebb02023c9200fc11925b20432002c4af004a0004056853503c202b4224843b02320f8c0864001805602b4016814b095e07840128057007a007c02881910a6a04646ce8001008a49fc00283b7007e01c2028c05100ae00ac03a80ad0462007c0b28534803f00f402b802b005a12bc0288075015a0d64049823105ea007a01ec03d00ae00ac0568699010600e201ec057005600b40be84af1b3a00f202bc02b005a00940f084af00ea02b402b811905220ecc1f2840e80af00ac0568079005a052c015817d06e20b8434c802d029600ac0be837105c202b409d8038805b00ac056815f005a00ac0568319074604048fb83d4805b01440158075015a01148fb807b005a09840af831900ae040c1ea80df014a278414d86db133a089c119834f132d015e01580ad008a00c40af831923ee034407785351076015a043ceb5062a3b3a01fc03f07ca0eca028c02b067e05f4823802b067e05f404c402b805603da021c99f02aa2b0a015c14700520c5c012820b095e00ac0ae83ab008a0e2c01783b3041900ae014927f0052057c0218317029606a401580a9014a2784028862d037e0c2c0228031005e3f5403080df010d02a672f83151cd900ae8558e550c5a02944f04029828e009418b820b095e06f40a581a90146060c054801302ba05641df81c3039200a407380fd02f607b408e843d000607a408d8019213a42ac7e3862d00561aa40b790af03ee176c72a4029862e051c1068061029605641df81c9038602a4009815d0306028c012820b095e000c0f4811b1b4242748558fc7076600a444b875b215d049e083806082370c5c0a581470146060c054801302ba082c0538051062a05a40f4835b02da070c03080e7024d014672f81a921a618b408d8003112a01441b081c3077d046e0e481c1077e32bc1c240a9862e052c0208183028e009410584af084606a41e980a90236072400181870aea026c0a74187862e052c08d81c90006070c02080a907a6060c0518147004a082c0d484af21560e1405380cd1caa08f40ae414f819a057208dc3bf0376046a066c1bd05ee0fac9704043808603340db4043829e040c021414f828e004c0ae8317029e18940a581a90146060c0c38209077e397c0e181c90006014684e8fcd003a0142021c14700260c5c0cd8025041612bc0de853503aa47dc6ce820d008a10fc0218005063a193a0a3d0dd077242d2066c075029e082472f807b008202a41e98317095e080c0c180a3037a108c0d48625031a00940cd82f7083a13941e6838b02ba193c0d9844b019a039c1d081ad028e070c0e480030472026c7e241b380ea0c5c257818d041206f403d80410152080c01282f7083a13941c5864f0336019c0a781ed1816436c0d9849b0442141a104c0a7036d076e05c820c836f01140168075029e06dc72f80a5203106de03a8045005e040c030825702bd06b603a81a1906a0b9c1df414f806a084c0af40c984b2097201ac25d00c6025c1018041019210ec223844901f6053c01a85c11f1e005ca48414f84ba018c04b8041019203ec21d8203029e009400a414f80ea19540cd81a100ce038c0df8c35029e297a0d0c25d037a018c10180970082032407d843b00ea1954012820909c9032606480e2830f01d40acc1070237076c03040c9814e09740de80630406056408d80c9035a009404b81a1083a13940cd81bf073e01d4127838b0c9e16dc0e680ed01d2000c6b181e9030d05660d6819b036d03260df839f035a09740318097037a080c03a819b0c7a18e401281830192056408d81a1001a10749ed84e5014e0f44121806901ce05ec0c381e90006072408583be830f02140c38b7a842706fc071420980ea004c7c7822c835b084c12e408d833a0232023c1a9008e01320d0c0fd0371043e0f282b90371011e0d48ca9025e011c10c814b021e0122023c1a9008e01ea0b9ca23154101ee0a58208808f06a40b985b7041e01ec6548215025e01342e6806701c601a46c2833d0316345432180471f7203a40d4821f051e000c0d081e916b105ce0b981ad00f606a404b804d00ce07940698ca905720854111820d04774de43c59202844706a404b81e501a60ae410693792406497c42a84f4835b05cc03d81a9012e013403381e501a632a415c8215067a027c106937910aa012404f81a9005a0f5c4fd81ab047e0ffa0b9c20f035232a40b940b59dea3ca43158f2c80f74a2c03d8223035202d402480f100622f340d640f183ca018c024859306f2025c9548067076e034c93b842480f7088c0d4928b00f603c49018049231e359a111c1a9009a018c04b8215016a32a415c804900ce53c410640b5995202d4959804d012e018a05ac223016a011c10882790b4e0d5c28a4223825e15dc4338047009200c41088d15031502d609f80b4843b08ec23042158352))) (q (q (ReplayFast.packedGroup 6 0xa40ee8011001e00bc8f581b5077e014417882e30c16009a017c01100c602b4002800702ea003c020802900b60a3441c82a105220682008c063015a00140038175001e010401481dd002e0834008805b051a00bc036802100ce004a017c06300b6003c0208175051a02b4033806f0026035a008c0ad000a003c031800700c2041c1df820d008200a40ee80d905c609ec0488035002200bc00e8272806b0014056801700c6018408383bf001e00a40ee820d01b20b8c01a83c509e900d600b8051000a02b40148063000e083400781dd299a120c0308107077e036416f92a10082007442a401780c6005c0568005000e00a400780a7006a017c14f819b00ce067c02082f7003a05d48ae867f02ba193c0ee80f70c4a06a402880a3005e0c8404889950c4607d401b80b1036a05ec1df80c3039205bc00140378c16120c260942e806b02b40028017000e00940318175001e010401481dd00a200d442382ab00ba0d2408f94df03b500d600b80ad000a00a4003800f008208b400ec02500c605d4028801307d6059a00bc037006a001c321863d0c4a02b486a90d7002e0014056909d2032003c0d480a3003a05bc0fd80a71cbd00de00b800f039e071c03181dd000e066c321863d0b6e18940d48485015a028c0538211007a0a3c07180ed01d20d840f4816f17662d6400c808f00d22eba00bc00f039a02b4001400f80c6003c2e68097000a014414087fb000e066c08780171b0a019403481f306420a5422b401780c6003c2e68017014e00dc04b805105021fec0f280070c8600e40718fb90c7a022c087819b0b6e02b40748003051e26e40a18b5903d203b201cc06501a62c4a01bc007033618f405681f10a9600f2017c6c906ca07ca00bc135001f02b415c8005001e1f34080810700c6001c0f280ad0572052c04b800501ee05ec1df80d3254e164c45081b900ce019404a8091002621bc0ae94bd0b1610340cd864f05d60e9c03e8143027e26a2007c7cd00c10016031802f006e010c0028063005e431c00b81df0732039400780388087010c0178017015a34641cc918f10a900160218063005e431c00b8051000e077c1cb800f008205d4195843b01f6009404684e5000a0a443e1805500e5010e0178063218e005c02880ad000e077c1cb8d1902ea052c21d864f004a010407d8f5509c900de04b8396805f018c0178051004a02b426f80f3013a017c15580cf008e005c01b864f10aa2d5201bc02f015a018c21d805100ce533404e805f055648442c485470a8a033c02392910562463c3118281033603c41428244805f018c0128051015a005c02184af005e08ec1f492d9042e0c1c188940c805f01440128049073a018c02184af240600dc033802e806f01449ea80f510c100be00b802500a2012405680632522192c0219277240600bc2a3854500ae008401b81f305ba443a02bc017004a014402480632522192c0219277240613d4017c549008e151c2a28063095e01441ce812f015a016417880670c32215401784830b9e457c07582ab16a900be03184af015a00bc15c91eb107246c413f839480870144012839d00c6010c04b405180c6083c101825c8093018c0cc818f2405005e2bd805100c64acc04b85c1002e10ec101804880a34acc03185cd040610ec01280499f1e0e74021c077055500fe3748006807b038c830824920e100ce0ab8f2f02023b02013c0d9015a083404888af02ad00562cf859b1fb5001e0568193015a001c01e90b4800f02b4000800721ba0c548898259095e083c09b802f25fe47ac83b810b1d89001e23880c88003010c01f8033002a00ac0248001050604040438eba8003013403a8045088a001c000820f04d2065406a82e304f6009c988840e8093010c01980150056111408380fe808700cc02681cf039a00fc222927f1f7201d400a802b0486041c1b890691f86417c8038f7d1ca20d0ca85812b014a08cc4ce403f8066013400a802b020e41dc0e78445041a0004149832902b60652019c0a7007e00cc03180ad002a01240c68243095e083c09b82b1008602b4031818d095e083c1948151026e0dc4443859d02ae449201fc0c9015a0054015820f056204040838329007e1344012831f026e05ec082829329e2012407f82e3078a010e22b80db064100fe1078137015a0a4c762907729e24bfa00ac015007b02b4064820f05260ac41cb4015807a0054945804d088a011493f80310086073c01f805700a2431c1128f86807f01142228015255200fa02bc0571f063aec7e88e6921f643bc038902480af015c73a8ec51fba4494001903300e306bc6cc4057a2963a047f48f991d9e411c454859f256d010e02180150985014600a81928087111400a805104ea431c0214051802a04bc1948445002a057c7c3850a807f0a8c884831902bd00f601f803c8087142c0af403f8392013201ec04d039a058422280150a164a44a449076802b005403a83f1048d00569f9807500564a440f0844504360d9c41283f104ea3e3c103815f002a01fc06f886d03b100ae0158f431e6632a40e78f0f1e0601d40568c1d06e23d2c1b081e306d900ae799802b007a3c9418a83f11e3900f61418f328057049479940278002056c0c48119031604dca5183e50f8e119c8fb81a702b604dc081834303160114a51927f00620fcc145823103ea) (ReplayFast.packedGroup 6 0x144ea84f7001a0a4404080bd11862712008c00b0006278400289d509ee003416e812900210016001810300260d7400240138006004c4e7800900060d440978017003a062401082db05aa26bc8b089c4803b005c9ea81dd22be002400189db138a0b5400e40178012000c00b89e3032e0cd4161866f0295005e00189dd0046276c00b8993052201ac05e81c5136d008e005800313c2277424b82dd0046264c27d812922be2712011c00b0006278416e806b1b3a26dc12a89c48027004c0118025803609c2011c009000627241658019004209344ed801d803a278c153801e8043000c0cb89e3003a09a44ed401d8016000c09e89e105ba19ac2798773016e264c2f2806b136d006e00191f68033000c0598014802f0cb40f7400f80061112005c009000600340cd80070456002c03a818b037a167415684d102b60b8c18f81050b5a05340048075001a066c0c581bd000e08ac171800b02b60ab4268831f020a167409682a91d810036001800f0286040c006400f8026000c0a08103159d002e004807502a2067c0c540098006067400f8003009a000c004833305220074007801b002e002c107819d05c251dc33781b1041636c432d400f800600741078009033a003c00a8351092e007c199938100060024199801906de05ac1058021014a4a9473540218006005c005819d207240f43e280aa801f000c0048141002e00740ce84970d1a007c57a8abf00a60ccc1a886db22be003c00c8af700962acc01d82bd09ee031a00bc01d041e00240ce800705fa006c00a814110d5002e001819d0042045400180090666008404f8353231e464400e801b28ee005c8ff800b136e000c004826706de1a0c0b5820b135e000c4f0822f248d0086001801d041e067401080150d1a0522010c0030012027c0108333028246440ce9477002e2a0400580470d110086001819d003d0076001820f033a1e1a00dc003041e06740ff801480330da40044017a2be0022007c009033a01ac199938122be2a5c0bc8a8107622aca004c009033a003a00ac0150c2e000c04289dd029a038200ac69901f23cc407c8699027a3cec0be802a800b001400182348027000c4e7401190ca2712007cacf001b000c0aa89a48013000c0a18141139d001e001804c800b2694001c007004a018c0ba800f0082000c0288f75009e119496f84e5000a0154155400580c6001c001804f0a9e3dd4012817500a21e140348063000e05d401280ad00063dd4028804f0a9e1e14033800d0a8a11940ee800f00820e349498727238e00140e881810a8602ec13e800903360bc41389313287a028442a801102e61c8c0e5813915d219ac5794011801e0104001838d2526018c393810703fa05ca004c003001e010405680631eea1c9c0a9838d238e00240088c07020e02d2008c009015a000c0078041238e019c1c6824b002213d2004c0ad00c6001c001804f001e01048e38f75004a05d402892df08ca13941c683eb0c9d0016031800702ea00940018f7500a2013c2a78785001a003c02092df08ca1394393800505c6150c16f80bb0fe20fac004401180ce02bc179800f0082000c1c69293238e02b416e80888013003c0208003015a001c08b82730dd10016031800702ea009405680031eea0144027854f0f0a019c006846503ba003c020872701d61a1c06c82e701960bc40194003801e005c0088229000604440098041002a001400481510d7e029c0398021048500560a885fb06820fb402d8ad2800b004400b93eb0022005c0098229000604441298c1d015a13d4016906f000a4452009c011001e073c0018011001e00540d1804100c60dc40ba89bb015a009400b822902220144053826500260804039906f00aa041c05c8f2a8027018c0ba80250006005c00882290a9e01440094015802e00fa009c5fb00b6058c2fc400585b209b452081130aa5000e0318015015a000c00b801100ce017c0098019004a04bc1e982290b4e003c00280510082029c15592df013a13941f5801b01623adc7588e9b1d7e374c714401b800a02b41e18063002e004460e82290b4e0a3c1088123001e06a40288483026209740b98423021218a404d90ae8033004400b800f015a4fac1558ff90e66041c0588ef48027004400b80ad0026042c9f58ff8802b004400b81d28027004400b81d307a6004400b82290b4e307400781a9000a02b400180190026030405f8015078605c438987190c3e1db412080a700450056012805f025e003c02880630bbe0fac1d584e5013a0aaa009c0ad000601a40338063002e004460e812f0452169c0028051143a07a41d58013215e368c85683eb09ca027404581aa80270eac0568003003202f41e98011002e08a400781a900a215d4009824100361dbc3798171000e4fac020825b20e605dc83780cd0d0d004e00c801100c6005c11485a7183a003c0d480ad0846031425781710e26187c0038041014e007414790d51b9a3f5a008c017001e06a40028063015a00a407b81dd000e05d4012801108e600bc8f581b502f60efc0e481c3004e004c12d802101ea0c8427a82dd0186434c00190ab1faa005419281710e26029c30f8ddd030900860288063023e015405c4013804e0014056806300520774008802f23d605ec2348007004a005c02881e70342008441c839d0025009e00280ad00c6)) (q (ReplayFast.packedGroup 3 0x144ea800d0012065c4f184f713c2178c00889c50cda1b3c4008789266e275a008c003001600144ea89e1001a00240cb89e30bc602048af89930c1220043f18011135e16ec1b986350c4e11bc10e89bf0c1a0d4c3a781d7236a215c135401180060034002808122c20d5400f40098006003400889e3066a517c004800b0006003400889e3066e269400289c901ba00644f0826f04a6275416182f1049a18744ed82dd054a004c34381390452264c4048f168027000c002800d0102007a008c00b0012000c4f0800513aa00444e48013132618243ff86f70d8a003409081bd05960624126848505ba02cc35c40138006) (q (ReplayFast.packedGroup 2 0x4c003801f001a000c002802100364584989800f05c60004181817f0016005c004865b02fa049c1df400b80160064a6840038006007e012800c8007000c00f40218006069200ec00304d1001602980048017002c0e9401980161aea00bc00b07e9004e0a080048023000c02240098016027a002c00b0006) (ReplayFast.packedGroup 0 0x7c000801d0006006c003800d05c24bb401880108007005400982048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30868 : (runProg 6 (evenMask 217) (s30868,get4 s30868 0) p30868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h63 h64 h68 h70 h76 h80 h88 h100 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R Z7639 u88 88),(R u1 Z3 1)⟩,⟨Z1172,Z5073,Z1172,Z1172⟩,⟨(R Z1999 u40 40),(R (R Z5652 u63 63) u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2781,Z6648,Z2781,Z2781⟩⟩,⟨⟨Z320,Z4202,Z7716,Z320⟩,⟨Z1355,(R (R Z5207 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R Z2993 u124 124),(R Z7162 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4467 u63 63) u127 127),(R Z7798 u40 40),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1488 93),(R Z5317 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6287,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,(R Z7341 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z934 u66 66),Z4751,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5463 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6504 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3654,(R Z7531 u40 40),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4011 u100 100),(R Z7656 u88 88),(R u1 Z99 1)⟩,⟨Z1207,Z5110,Z1207,Z1207⟩,⟨(R u109 Z2122 109),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6700 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4251 u63 63) u127 127),Z7735,(R Z352 u103 103)⟩,⟨Z1389,Z5231,Z1389,Z1389⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6144,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3054 60),(R (R Z7230 u40 40) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z671,(R (R Z4551 u63 63) u127 127),(R (R Z7814 u40 40) u64 64),Z671⟩,⟨(R u29 Z1504 29),Z5341,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6382,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,Z7363,Z3501,Z3501⟩⟩,⟨⟨Z984,Z4777,Z984,Z984⟩,⟨Z1770,(R (R Z5520 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R Z6538 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3718,(R Z7565 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4132,(R Z7673 u88 88),(R u68 Z173 68)⟩,⟨Z1223,(R (R Z5147 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2172,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2172,Z2172⟩,⟨Z2874,(R Z7106 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u12 Z472 12),(R Z4332 u100 100),(R Z7758 u64 64),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z5259,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2307 45),(R Z6186 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7269 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4607,(R Z7832 u64 64),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1536 93),Z5388,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),Z6428,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3564,Z7386,Z3564,Z3564⟩⟩,⟨⟨(R u68 Z1018 68),Z4831,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1839 u40 40),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2661,(R Z6570 u40 40),Z2661,Z2661⟩,⟨Z3763,Z7586,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4166,(R Z7697 u40 40),(R u70 Z281 70)⟩,⟨Z1323,Z5183,Z1323,Z1323⟩,⟨Z2211,(R (R Z5816 u63 63) u127 127),Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7138,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4388,Z7777,(R u12 Z522 12)⟩,⟨Z1444,(R Z5286 u103 103),Z1444,Z1444⟩,⟨(R u109 Z2325 109),Z6250,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3305,(R Z7312 u40 40),Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4670 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),Z5427,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2521 113),(R Z6468 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,(R Z7502 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1091,(R (R Z4900 u63 63) u127 127),Z1091,Z1091⟩,⟨(R (R Z1950 u6 6) u40 40),Z5603,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨Z2738,(R Z6604 u40 40),Z2738,Z2738⟩,⟨Z3828,Z7614,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R Z7643 u88 88),(R u65 Z26 65)⟩,⟨Z1192,(R Z5078 u100 100),Z1192,Z1192⟩,⟨Z2072,(R (R Z5662 u63 63) u127 127),Z2072,Z2072⟩,⟨Z2785,Z6658,Z2785,Z2785⟩⟩,⟨⟨Z328,(R Z4215 u100 100),Z7721,Z328⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨Z2244,Z6106,Z2244,Z2244⟩,⟨(R Z2998 u124 124),(R Z7172 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4512 u63 63) u127 127),(R (R Z7802 u40 40) u64 64),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1492 93),Z5322,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R Z6354 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3439,Z7346,Z3439,Z3439⟩⟩,⟨⟨Z958,Z4759,Z958,Z958⟩,⟨Z1726,(R Z5484 u103 103),Z1726,Z1726⟩,⟨(R u113 Z2558 113),Z6514,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,(R Z7541 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R (R Z7661 u40 40) u88 88),(R u1 Z103 1)⟩,⟨Z1211,Z5120,Z1211,Z1211⟩,⟨Z2151,(R Z5730 u103 103),Z2151,Z2151⟩,⟨Z2844,(R Z7045 u40 40),Z2844,Z2844⟩⟩,⟨⟨(R u70 Z383 70),Z4260,(R Z7741 u40 40),(R u70 Z383 70)⟩,⟨Z1395,Z5240,Z1395,Z1395⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6150,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3061 60),Z7242,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z724,(R Z4562 u100 100),Z7818,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2466,(R Z6400 u64 64),Z2466,Z2466⟩,⟨Z3527,(R Z7371 u40 40),Z3527,Z3527⟩⟩,⟨⟨Z989,Z4785,Z989,Z989⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6543,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3724,(R (R Z7570 u40 40) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),Z4140,(R Z7679 u88 88),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1227,Z5163,Z1227,Z1227⟩,⟨Z2177,(R Z5774 u100 100),Z2177,Z2177⟩,⟨Z2883,(R Z7111 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z491,Z4350,(R Z7762 u64 64),Z491⟩,⟨(R u60 Z1422 60),Z5263,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),Z6196,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),Z7273,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z786 16),Z4616,Z7840,(R u16 Z786 16)⟩,⟨(R u29 Z1556 29),(R (R Z5402 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7393,Z3572,Z3572⟩⟩,⟨⟨(R u68 Z1029 68),(R (R Z4848 u63 63) u127 127),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1871,(R Z5562 u103 103),Z1871,Z1871⟩,⟨(R Z2677 u100 100),Z6578,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3793,Z7594,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4175,(R Z7704 u64 64),(R u70 Z289 70)⟩,⟨Z1333,(R (R Z5189 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2219,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2219,Z2219⟩,⟨(R u60 Z2950 60),(R Z7144 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,Z4416,Z7782,Z551⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5297 u63 63) u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7320 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z5436,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6476 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R Z7506 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z1108,Z5059,Z1108,Z1108⟩,⟨(R u70 Z1957 70),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2754,(R Z6610 u40 40),Z2754,Z2754⟩,⟨Z3854,(R Z7622 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3983,(R Z7647 u88 88),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2080 u103 103),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2809 u63 63),(R Z6670 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z334,Z4227,(R Z7726 u64 64),Z334⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R u12 Z2249 12),(R Z6122 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3041,Z7204,Z3041,Z3041⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),(R Z4524 u103 103),(R Z7806 u40 40),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u93 Z1496 93),Z5328,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨Z3465,Z7353,Z3465,Z3465⟩⟩,⟨⟨Z967,Z4766,Z967,Z967⟩,⟨Z1737,Z5495,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6521,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3688,(R (R Z7545 u40 40) u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4046 u63 63) u127 127),(R (R Z7665 u40 40) u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1215,Z5132,Z1215,Z1215⟩,⟨Z2158,(R (R Z5737 u63 63) u127 127),Z2158,Z2158⟩,⟨(R (R Z2864 u40 40) u64 64),Z7061,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R Z7745 u40 40),(R u65 Z434 65)⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6158,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u60 Z3068 60),(R Z7249 u40 40),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4583 u100 100),Z7823,(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6408,Z2473,Z2473⟩,⟨Z3533,(R Z7375 u40 40),Z3533,Z3533⟩⟩,⟨⟨Z994,Z4799,Z994,Z994⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5534 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),Z6550,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3738,(R Z7575 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4148,(R (R Z7684 u64 64) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u93 Z1287 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2184,Z2184⟩,⟨(R Z2890 u88 88),(R Z7127 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4363,(R Z7769 u40 40),(R (R Z506 u66 66) u76 76)⟩,⟨(R u12 Z1427 12),(R Z5271 u100 100),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z7284,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4643 u103 103),(R Z7845 u64 64),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6450 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7489 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4861 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5576 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6588,Z2681,Z2681⟩,⟨Z3811,(R Z7604 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4184,(R Z7708 u40 40),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1342,Z5196,Z1342,Z1342⟩,⟨Z2224,Z5845,Z2224,Z2224⟩,⟨(R u60 Z2962 60),(R Z7148 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,Z4422,Z7787,Z557⟩,⟨(R u29 Z1473 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6270,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3316 u124 124),(R Z7332 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z907,(R (R Z4708 u63 63) u127 127),Z907,Z907⟩,⟨(R (R Z1657 u80 80) u88 88),Z5448,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6482 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,(R Z7510 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u70 Z1140 70),Z5064,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1963 70),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2769,(R Z6620 u40 40),Z2769,Z2769⟩,⟨Z3861,(R Z7631 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3998,(R (R Z7652 u40 40) u88 88),(R u1 Z43 1)⟩,⟨Z1203,Z5097,Z1203,Z1203⟩,⟨(R u109 Z2110 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6680,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z4246,(R Z7731 u64 64),(R Z348 u103 103)⟩,⟨Z1383,Z5224,Z1383,Z1383⟩,⟨(R u60 Z2254 60),Z6132,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7216,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4538,(R Z7810 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5334,Z1500,Z1500⟩,⟨(R u45 Z2393 45),(R Z6372 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,Z7359,Z3495,Z3495⟩⟩,⟨⟨Z972,Z4770,Z972,Z972⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5502 u63 63) u127 127),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u49 Z2588 49),(R Z6530 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3712,(R Z7556 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R Z7669 u88 88),(R u65 Z127 65)⟩,⟨Z1219,Z5141,Z1219,Z1219⟩,⟨Z2162,Z5748,Z2162,Z2162⟩,⟨Z2868,(R Z7087 u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7752,(R u65 Z447 65)⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7258,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4592 u103 103),Z7828,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1532 93),Z5369,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),(R Z6418 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,Z7379,Z3545,Z3545⟩⟩,⟨⟨Z1002,Z4815,Z1002,Z1002⟩,⟨Z1820,Z5538,Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z6564,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3759,Z7581,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R Z7689 u40 40),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5177 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2197,Z5807,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z7131,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4370,(R Z7773 u40 40),(R (R Z511 u66 66) u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5281,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2321 109),Z6242,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R Z7291 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4656,(R Z7850 u64 64),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R Z6458 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1076 93),Z4887,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1946 u6 6) u40 40),Z5587,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u113 Z2714 113),(R Z6600 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,(R Z7608 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z308,Z4190,Z7712,Z308⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨Z2236,(R (R Z5852 u63 63) u127 127),Z2236,Z2236⟩,⟨Z2989,Z7154,Z2989,Z2989⟩⟩,⟨⟨(R Z561 u76 76),Z4450,(R Z7793 u64 64),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),Z5313,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6278,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,(R Z7337 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z930 u66 66),(R (R Z4720 u63 63) u127 127),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,Z7517,Z3649,Z3649⟩⟩,⟨⟨Z1155,Z5068,Z1155,Z1155⟩,⟨(R u70 Z1969 70),Z5645,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2775,Z6632,Z2775,Z2775⟩,⟨Z3873,(R (R Z7635 u40 40) u88 88),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7640 u88 88),(R u1 Z4 1)⟩,⟨Z1186,Z5074,Z1186,Z1186⟩,⟨(R Z2001 u40 40),Z5657,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2782,(R Z6652 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z321,Z4210,(R Z7717 u64 64),Z321⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨Z2241,(R (R Z5865 u63 63) u127 127),Z2241,Z2241⟩,⟨(R Z2994 u124 124),Z7165,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4470,(R Z7799 u40 40),(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),Z5318,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R Z6292 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,(R (R Z7342 u64 64) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z936,Z4755,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6508,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7538 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u100 100),(R Z7658 u88 88),(R u1 Z100 1)⟩,⟨Z1208,Z5111,Z1208,Z1208⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),Z6704,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z353,(R (R Z4252 u63 63) u127 127),Z7736,Z353⟩,⟨Z1390,(R (R Z5234 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u60 Z2259 60),Z6146,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3055 60),(R Z7231 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4552 u63 63) u127 127),(R Z7815 u40 40),(R Z696 u6 6)⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6388,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨Z985,Z4779,Z985,Z985⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R Z6540 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3719,(R Z7567 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),Z4134,(R Z7674 u88 88),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1224,(R Z5153 u100 100),Z1224,Z1224⟩,⟨Z2174,(R Z5769 u100 100),Z2174,Z2174⟩,⟨Z2877,(R Z7108 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z474 12),Z4334,Z7759,(R u12 Z474 12)⟩,⟨(R u60 Z1417 60),(R Z5260 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2308 45),(R Z6188 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7270 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4608,Z7835,(R u16 (R u12 Z783 12) 16)⟩,⟨Z1553,(R (R Z5389 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7387 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1023 68),Z4836,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5558 u63 63) u127 127),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2667,(R Z6572 u40 40),Z2667,Z2667⟩,⟨Z3764,(R Z7587 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4170,Z7698,(R u70 Z282 70)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2212,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z7139,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z4392 u103 103),Z7778,Z531⟩,⟨Z1450,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6251,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3306,Z7315,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4671 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),(R (R Z5430 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,(R Z6470 u88 88),Z2522,Z2522⟩,⟨Z3617,(R Z7503 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z1095,(R (R Z4903 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨Z2748,(R Z6606 u40 40),Z2748,Z2748⟩,⟨Z3829,Z7616,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R (R Z7644 u40 40) u88 88),(R u65 Z27 65)⟩,⟨Z1193,Z5079,Z1193,Z1193⟩,⟨Z2076,(R Z5666 u100 100),Z2076,Z2076⟩,⟨Z2786,Z6660,Z2786,Z2786⟩⟩,⟨⟨Z329,Z4219,(R Z7722 u64 64),Z329⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨(R u60 Z2245 60),Z6116,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2999,(R Z7180 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4516 u100 100),(R Z7803 u40 40),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1493 93),Z5323,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6356 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,Z7349,Z3456,Z3456⟩⟩,⟨⟨Z959,(R Z4760 u103 103),Z959,Z959⟩,⟨Z1733,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1733,Z1733⟩,⟨Z2574,Z6516,Z2574,Z2574⟩,⟨Z3677,(R Z7542 u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R (R Z7662 u40 40) u88 88),(R u1 Z104 1)⟩,⟨Z1212,Z5122,Z1212,Z1212⟩,⟨Z2154,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2154,Z2154⟩,⟨Z2847,Z7055,Z2847,Z2847⟩⟩,⟨⟨(R u68 Z386 68),Z4262,(R Z7742 u40 40),(R u68 Z386 68)⟩,⟨Z1396,Z5241,Z1396,Z1396⟩,⟨Z2269,Z6152,Z2269,Z2269⟩,⟨(R u60 Z3062 60),Z7243,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4563 u100 100),Z7819,(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),Z5352,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z6402 u88 88),Z2467,Z2467⟩,⟨Z3528,(R Z7372 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z990,Z4787,Z990,Z990⟩,⟨Z1791,(R (R Z5531 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u113 Z2613 113),Z6544,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,(R Z7571 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4142,(R Z7680 u88 88),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u29 Z1255 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2178,Z2178⟩,⟨Z2887,(R Z7114 u88 88),Z2887,Z2887⟩⟩,⟨⟨Z492,Z4354,(R Z7765 u64 64),Z492⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5264,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2314 109),Z6200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),Z7275,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4618 u63 63) u127 127),(R Z7841 u64 64),(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),Z5404,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,(R Z7394 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1030,Z4854,Z1030,Z1030⟩,⟨(R u45 Z1873 45),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6580,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3794,(R Z7596 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4176,(R Z7705 u40 40),(R u70 Z293 70)⟩,⟨Z1335,(R (R Z5192 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2220,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2220,Z2220⟩,⟨(R u60 Z2958 60),(R Z7145 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z554,(R (R Z4418 u63 63) u127 127),Z7784,Z554⟩,⟨(R (R Z1464 u76 76) u124 124),Z5301,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7321,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨(R Z1654 u88 88),Z5439,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R Z6478 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R Z7507 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1117,Z5060,Z1117,Z1117⟩,⟨(R u70 Z1960 70),Z5621,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2757,(R Z6612 u40 40),Z2757,Z2757⟩,⟨Z3858,Z7625,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R Z7648 u88 88),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),Z5088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5693,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2810,(R Z6672 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z340,Z4228,Z7727,Z340⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨(R u60 Z2250 60),(R Z6124 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3045,(R Z7207 u40 40),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4528,(R (R Z7807 u40 40) u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5329,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6369 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R Z7354 u40 40),Z3488,Z3488⟩⟩,⟨⟨Z968,(R (R Z4767 u63 63) u127 127),Z968,Z968⟩,⟨Z1755,(R (R Z5498 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z6522,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,Z7546,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4047 u63 63) u127 127),(R (R (R Z7666 u40 40) u64 64) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1216,(R (R Z5137 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R (R Z2865 u40 40) u64 64),Z7064,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4310 u63 63) u127 127),(R Z7746 u40 40),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5246 u63 63) u127 127),Z1408,Z1408⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6164,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u60 Z3072 60),Z7250,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4586 u63 63) u100 100) u127 127),Z7824,(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),Z5364,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2478,Z6412,Z2478,Z2478⟩,⟨Z3536,(R (R Z7376 u40 40) u64 64),Z3536,Z3536⟩⟩,⟨⟨Z996,Z4802,Z996,Z996⟩,⟨(R (R Z1814 u100 100) u103 103),Z5535,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3739,(R Z7576 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4150 u100 100),(R Z7685 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u93 Z1292 93),Z5173,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2185,Z2185⟩,⟨(R Z2891 u88 88),Z7128,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R Z4366 u63 63) u127 127),(R Z7770 u40 40),(R (R Z507 u66 66) u76 76)⟩,⟨(R u60 Z1428 60),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3196,Z7285,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z791 16),(R Z4644 u103 103),Z7846,(R u16 Z791 16)⟩,⟨(R u93 Z1581 93),Z5413,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6451 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3593,Z7490,Z3593,Z3593⟩⟩,⟨⟨Z1042,(R (R (R Z4867 u63 63) u100 100) u127 127),Z1042,Z1042⟩,⟨Z1924,(R (R Z5580 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3813,(R Z7605 u40 40),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),(R (R Z4186 u63 63) u127 127),(R Z7709 u40 40),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1343,Z5197,Z1343,Z1343⟩,⟨Z2225,(R (R Z5846 u63 63) u127 127),Z2225,Z2225⟩,⟨Z2965,(R Z7150 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z558,Z4426,Z7788,Z558⟩,⟨(R u29 Z1474 29),Z5308,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6272,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R Z7334 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z920,Z4714,Z920,Z920⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5453 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6484 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R (R Z7511 u64 64) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5065 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u70 Z1966 70),Z5633,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2770,(R Z6624 u40 40),Z2770,Z2770⟩,⟨Z3863,(R Z7632 u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R Z7653 u88 88),(R u1 Z44 1)⟩,⟨Z1204,Z5098,Z1204,Z1204⟩,⟨(R u109 Z2115 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2835 u127 127),(R Z6688 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4247,(R Z7732 u64 64),(R Z349 u103 103)⟩,⟨Z1384,(R Z5227 u103 103),Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z6136,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3049 u124 124),(R Z7219 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4546,(R (R Z7811 u40 40) u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5335,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,Z7360,Z3496,Z3496⟩⟩,⟨⟨Z979,Z4772,Z979,Z979⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5505 u63 63) u127 127),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2589 49),(R Z6532 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3713,Z7559,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R Z7670 u88 88),(R u65 Z128 65)⟩,⟨Z1220,Z5142,Z1220,Z1220⟩,⟨Z2164,(R (R Z5749 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2869,(R Z7094 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z455,Z4322,(R Z7753 u64 64),Z455⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6178,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7264 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z779 16),Z4595,(R Z7829 u64 64),(R u16 Z779 16)⟩,⟨(R u93 Z1533 93),Z5371,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),(R Z6420 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3546,Z7381,Z3546,Z3546⟩⟩,⟨⟨Z1004,Z4822,Z1004,Z1004⟩,⟨Z1821,(R (R Z5541 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u60 Z2646 60),(R Z6566 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3760,Z7582,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4162,Z7690,(R u70 Z275 70)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7134,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4378,(R Z7774 u40 40),Z512⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5283,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2322 109),(R Z6246 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z7292 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z797 16),Z4660,(R Z7851 u64 64),(R u16 Z797 16)⟩,⟨(R u93 Z1593 93),(R Z5423 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6460 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7497,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4888 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1947 u6 6) u40 40),Z5593,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u113 Z2719 113),(R Z6601 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3825,(R Z7610 u40 40),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z309,Z4194,Z7713,Z309⟩,⟨Z1349,Z5203,Z1349,Z1349⟩,⟨Z2237,(R (R Z5856 u63 63) u127 127),Z2237,Z2237⟩,⟨Z2990,Z7155,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),Z4454,(R Z7795 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z5314,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6280,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,(R Z7338 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z931,(R (R Z4730 u63 63) u127 127),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6498,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,Z7519,Z3651,Z3651⟩⟩,⟨⟨Z1158,Z5069,Z1158,Z1158⟩,⟨Z1971,(R (R Z5646 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2776,Z6636,Z2776,Z2776⟩,⟨Z3874,(R Z7636 u88 88),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7641 u88 88),(R u65 Z24 65)⟩,⟨Z1187,Z5075,Z1187,Z1187⟩,⟨Z2070,Z5658,Z2070,Z2070⟩,⟨Z2783,Z6654,Z2783,Z2783⟩⟩,⟨⟨Z323,Z4211,Z7719,Z323⟩,⟨Z1357,Z5209,Z1357,Z1357⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨(R Z2995 u124 124),(R Z7166 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4490,(R Z7800 u40 40),(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),(R Z5319 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3427,Z7344,Z3427,Z3427⟩⟩,⟨⟨Z941,Z4757,Z941,Z941⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6510,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,(R Z7539 u40 40),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4015,(R (R Z7659 u64 64) u88 88),(R u1 Z101 1)⟩,⟨Z1209,(R (R Z5114 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2145,(R (R Z5724 u63 63) u127 127),Z2145,Z2145⟩,⟨Z2840,(R Z6708 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z361 16),Z4254,Z7738,(R u16 Z361 16)⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨(R u12 Z2260 12),Z6148,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3056 60),Z7239,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4555 u100 100),(R (R Z7816 u40 40) u64 64),(R u70 Z714 70)⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3505,(R Z7369 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z986,(R (R Z4783 u63 63) u127 127),Z986,Z986⟩,⟨Z1782,(R Z5522 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z6541,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3721,(R Z7568 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),Z4136,(R Z7676 u88 88),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1225,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1225,Z1225⟩,⟨Z2175,(R Z5772 u100 100),Z2175,Z2175⟩,⟨Z2878,(R Z7109 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z475 12),Z4336,Z7760,(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z5261,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2310 45),Z6190,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R (R Z7271 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4614,(R Z7836 u64 64),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z7390,Z3569,Z3569⟩⟩,⟨⟨Z1024,(R (R Z4837 u63 63) u127 127),Z1024,Z1024⟩,⟨(R (R Z1841 u4 4) u40 40),(R Z5559 u103 103),(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6574,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3767,Z7588,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4172,Z7700,(R u70 Z287 70)⟩,⟨Z1329,(R (R Z5186 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2217,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2217,Z2217⟩,⟨Z2942,Z7142,Z2942,Z2942⟩⟩,⟨⟨Z538,Z4402,Z7780,Z538⟩,⟨(R Z1460 u76 76),Z5294,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3310,Z7317,Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4691 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5432,Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R Z6472 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R (R Z7504 u40 40) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z1102,Z5057,Z1102,Z1102⟩,⟨(R u70 Z1954 70),(R Z5610 u100 100),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2749,(R Z6608 u40 40),Z2749,Z2749⟩,⟨Z3830,(R Z7617 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3980,(R Z7645 u88 88),(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),Z5081,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨Z331,Z4220,Z7724,Z331⟩,⟨Z1368,(R Z5214 u103 103),Z1368,Z1368⟩,⟨(R u12 Z2246 12),Z6118,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3009 60),Z7183,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4518,(R Z7804 u40 40),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1494 93),Z5325,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6358,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,Z7351,Z3460,Z3460⟩⟩,⟨⟨Z960,Z4761,Z960,Z960⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨Z2575,Z6518,Z2575,Z2575⟩,⟨Z3680,(R Z7543 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4042,(R (R Z7663 u40 40) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1213,Z5125,Z1213,Z1213⟩,⟨Z2156,Z5733,Z2156,Z2156⟩,⟨Z2853,(R Z7056 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4294,(R Z7743 u40 40),(R u70 (R u68 Z392 68) 70)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R (R Z2291 u76 76) u124 124),Z6154,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),Z7244,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z750,(R Z4570 u100 100),Z7820,Z750⟩,⟨(R u29 Z1510 29),Z5357,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,(R Z6404 u88 88),Z2469,Z2469⟩,⟨Z3530,(R Z7373 u40 40),Z3530,Z3530⟩⟩,⟨⟨Z991,Z4788,Z991,Z991⟩,⟨Z1811,(R Z5532 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6546,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7572 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),Z4144,(R (R Z7681 u64 64) u88 88),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨(R u93 Z1281 93),(R Z5166 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2182,Z2182⟩,⟨(R Z2888 u88 88),(R (R Z7117 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z495,Z4356,(R Z7767 u64 64),Z495⟩,⟨(R u12 Z1425 12),Z5266,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),Z6210,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),Z7279,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4619 u63 63) u127 127),(R Z7842 u64 64),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,Z7395,Z3578,Z3578⟩⟩,⟨⟨(R u68 Z1031 68),Z4855,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u109 Z1905 109),Z5568,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u100 100) u124 124),Z6582,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,⟨Z3799,(R Z7597 u40 40),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4182,(R Z7706 u40 40),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1336,Z5193,Z1336,Z1336⟩,⟨Z2222,(R (R Z5842 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u60 Z2959 60),(R Z7146 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z555,(R (R Z4419 u63 63) u127 127),Z7785,Z555⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5302 u63 63) u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),Z7323,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z905,(R (R Z4706 u63 63) u127 127),Z905,Z905⟩,⟨(R Z1655 u80 80),Z5441,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6479 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R Z7508 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R Z1119 u6 6),Z5062,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨Z2762,(R Z6614 u40 40),Z2762,Z2762⟩,⟨Z3859,(R Z7626 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R Z7649 u88 88),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z5093,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R (R Z5697 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2817,Z6674,Z2817,Z2817⟩⟩,⟨⟨Z343,Z4236,(R Z7729 u64 64),Z343⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z6126,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7210,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R Z7808 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5330 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2384 45),(R Z6370 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3489,Z7355,Z3489,Z3489⟩⟩,⟨⟨Z969,Z4768,Z969,Z969⟩,⟨(R Z1759 u100 100),Z5499,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,Z7550,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4048 u63 63) u127 127),(R Z7667 u88 88),(R u65 Z125 65)⟩,⟨Z1217,Z5139,Z1217,Z1217⟩,⟨Z2160,(R (R Z5742 u63 63) u127 127),Z2160,Z2160⟩,⟨(R (R Z2866 u40 40) u64 64),Z7066,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R (R Z7747 u40 40) u64 64),(R u65 Z441 65)⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u45 Z2297 45),(R Z6165 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7256 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),Z7825,(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),Z5366,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2482,Z6414,Z2482,Z2482⟩,⟨Z3540,Z7377,Z3540,Z3540⟩⟩,⟨⟨Z998,Z4809,Z998,Z998⟩,⟨(R Z1815 u100 100),Z5536,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2626,Z6556,Z2626,Z2626⟩,⟨Z3756,(R (R Z7577 u64 64) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4151 u100 100),(R (R Z7686 u64 64) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u93 Z1293 93),Z5174,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R Z5801 u63 63) u127 127),Z2187,Z2187⟩,⟨(R Z2892 u88 88),(R Z7129 u40 40),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z4367 u63 63) u127 127),(R Z7771 u40 40),(R (R Z509 u66 66) u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5278,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2319 109),(R Z6232 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R Z7286 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7847 u64 64),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6452 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,(R Z7493 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4875 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R (R Z5583 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3818,(R Z7606 u40 40),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),(R (R Z4187 u63 63) u127 127),(R Z7710 u40 40),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1345,Z5199,Z1345,Z1345⟩,⟨Z2233,Z5848,Z2233,Z2233⟩,⟨Z2978,(R (R Z7151 u40 40) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z559 u76 76),Z4428,Z7789,(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6274,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,(R (R Z7335 u40 40) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z922,(R (R Z4718 u63 63) u127 127),Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5454 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6488 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,(R Z7514 u40 40),Z3645,Z3645⟩⟩,⟨⟨Z1148,Z5066,Z1148,Z1148⟩,⟨Z1967,(R (R Z5637 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2773,(R (R Z6628 u40 40) u64 64),Z2773,Z2773⟩,⟨Z3866,(R Z7633 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4006,(R Z7654 u88 88),(R u1 Z45 1)⟩,⟨Z1205,(R (R Z5101 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u109 Z2116 109),(R Z5710 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z6692,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z350 u103 103),Z4248,(R Z7733 u40 40),(R Z350 u103 103)⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨(R u60 Z2256 60),(R Z6138 u40 40),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7223,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4548,(R Z7812 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5336,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z6378,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,(R Z7361 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z980,Z4773,Z980,Z980⟩,⟨(R Z1763 u66 66),(R (R Z5508 u63 63) u127 127),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3715,(R Z7560 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R Z7671 u88 88),(R u65 Z129 65)⟩,⟨Z1221,Z5143,Z1221,Z1221⟩,⟨Z2165,(R (R Z5752 u63 63) u127 127),Z2165,Z2165⟩,⟨Z2871,(R Z7099 u40 40),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4326,Z7754,Z459⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6180,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7266 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z780 16),Z4602,Z7830,(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2486 u80 80),Z6424,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3547,(R Z7382 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1007,Z4824,Z1007,Z1007⟩,⟨Z1826,(R Z5544 u100 100),Z1826,Z1826⟩,⟨(R u60 Z2648 60),(R Z6568 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3761,Z7583,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4163,Z7692,(R u70 Z276 70)⟩,⟨Z1321,Z5181,Z1321,Z1321⟩,⟨Z2199,(R (R Z5810 u63 63) u127 127),Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R Z7136 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4380,(R (R Z7775 u40 40) u64 64),(R u12 Z518 12)⟩,⟨Z1440,(R (R Z5284 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z6247 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7308 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4666,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z6462 u40 40) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R Z7500 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5598 u100 100),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨Z2731,(R Z6602 u40 40),Z2731,Z2731⟩,⟨Z3826,(R (R Z7611 u40 40) u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z310,Z4195,Z7714,Z310⟩,⟨Z1353,Z5204,Z1353,Z1353⟩,⟨Z2238,(R (R Z5859 u63 63) u127 127),Z2238,Z2238⟩,⟨Z2991,Z7156,Z2991,Z2991⟩⟩,⟨⟨(R Z563 u76 76),Z4462,(R Z7796 u64 64),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5315,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6282,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,(R Z7339 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z932 u66 66),(R (R Z4731 u63 63) u127 127),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3652,(R Z7521 u64 64),Z3652,Z3652⟩⟩,⟨⟨Z1167,Z5071,Z1167,Z1167⟩,⟨Z1996,Z5648,Z1996,Z1996⟩,⟨Z2778,Z6640,Z2778,Z2778⟩,⟨Z3875,(R Z7637 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R (R Z7642 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1191,Z5077,Z1191,Z1191⟩,⟨Z2071,Z5659,Z2071,Z2071⟩,⟨Z2784,Z6656,Z2784,Z2784⟩⟩,⟨⟨Z325,Z4212,Z7720,Z325⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨Z2243,(R (R Z5871 u63 63) u127 127),Z2243,Z2243⟩,⟨(R Z2996 u124 124),(R Z7169 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4510 u63 63) u127 127),(R Z7801 u40 40),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1491 93),Z5321,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6352,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,(R Z7345 u40 40),Z3434,Z3434⟩⟩,⟨⟨Z957,(R Z4758 u100 100),Z957,Z957⟩,⟨Z1723,(R (R Z5480 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3674,(R Z7540 u40 40),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R (R Z7660 u40 40) u88 88),(R u1 Z102 1)⟩,⟨Z1210,Z5116,Z1210,Z1210⟩,⟨Z2150,(R Z5728 u103 103),Z2150,Z2150⟩,⟨Z2841,(R Z6712 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4258,Z7739,(R u70 (R u68 Z380 68) 70)⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6149,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3060 60),(R Z7240 u40 40),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4556 u100 100),(R (R Z7817 u40 40) u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6396,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3506,(R Z7370 u40 40),Z3506,Z3506⟩⟩,⟨⟨Z988,Z4784,Z988,Z988⟩,⟨Z1788,(R Z5524 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2605 113),Z6542,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3722,(R Z7569 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z4138,(R (R Z7677 u64 64) u88 88),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1226,Z5161,Z1226,Z1226⟩,⟨Z2176,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2176,Z2176⟩,⟨Z2880,(R (R Z7110 u40 40) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z478,(R Z4340 u103 103),Z7761,Z478⟩,⟨(R u60 Z1420 60),Z5262,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2312 45),Z6192,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),Z7272,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z785 16),Z4615,(R Z7839 u64 64),(R u16 Z785 16)⟩,⟨(R u29 Z1555 29),Z5401,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,(R Z7391 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1025 68),(R Z4841 u103 103),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z5560 u103 103),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R Z2676 u124 124),Z6576,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3774,(R Z7589 u40 40),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4174,Z7703,(R u70 Z288 70)⟩,⟨Z1330,Z5188,Z1330,Z1330⟩,⟨Z2218,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2218,Z2218⟩,⟨Z2946,Z7143,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4406,(R Z7781 u64 64),Z550⟩,⟨(R (R Z1462 u76 76) u124 124),Z5296,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7319 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4692 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,Z5434,Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R Z6474 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z7505 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1106,Z5058,Z1106,Z1106⟩,⟨Z1956,(R Z5615 u100 100),Z1956,Z1956⟩,⟨Z2750,(R Z6609 u40 40),Z2750,Z2750⟩,⟨Z3831,Z7619,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R Z7646 u88 88),(R u65 Z29 65)⟩,⟨(R Z1196 u88 88),Z5083,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5679 u63 63) u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2797,Z6668,Z2797,Z2797⟩⟩,⟨⟨Z332,(R Z4224 u103 103),Z7725,Z332⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u60 Z2248 60),Z6120,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3019,(R Z7203 u88 88),Z3019,Z3019⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4520,(R Z7805 u40 40),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1495 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6360,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3464,(R Z7352 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z962,Z4763,Z962,Z962⟩,⟨Z1736,(R (R Z5493 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,(R Z7544 u40 40),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4043,(R (R Z7664 u40 40) u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1214,(R (R Z5126 u63 63) u127 127),Z1214,Z1214⟩,⟨Z2157,Z5736,Z2157,Z2157⟩,⟨(R (R Z2861 u40 40) u64 64),Z7059,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z406,Z4298,(R Z7744 u40 40),Z406⟩,⟨Z1406,Z5243,Z1406,Z1406⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6156,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u60 Z3067 60),Z7245,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4576 u100 100),Z7821,(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z6406,Z2472,Z2472⟩,⟨Z3531,(R Z7374 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z993,(R (R Z4798 u63 63) u127 127),Z993,Z993⟩,⟨(R (R Z1812 u100 100) u103 103),Z5533,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,(R Z7574 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4146,(R Z7683 u88 88),Z194⟩,⟨(R u93 Z1286 93),(R Z5168 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2183,Z2183⟩,⟨(R Z2889 u88 88),(R Z7120 u40 40),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z504,Z4362,(R Z7768 u64 64),Z504⟩,⟨(R u60 Z1426 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7282 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z4620 u63 63) u127 127),Z7844,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1567 29),Z5408,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R Z7397 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1035 68),(R (R Z4858 u63 63) u127 127),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u109 Z1906 109),(R (R Z5571 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u100 100) u124 124),Z6584,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,⟨Z3800,Z7599,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4183,(R Z7707 u40 40),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1337,Z5194,Z1337,Z1337⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R u60 Z2961 60),(R Z7147 u40 40),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z556,(R (R Z4420 u63 63) u127 127),(R Z7786 u64 64),Z556⟩,⟨(R u29 Z1471 29),Z5303,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),(R Z6264 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7328,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z906,(R (R Z4707 u63 63) u127 127),Z906,Z906⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5442 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6480 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R Z7509 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u70 Z1131 70),(R Z5063 u100 100),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1962,(R (R Z5624 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2764,(R Z6616 u40 40),Z2764,Z2764⟩,⟨Z3860,(R Z7629 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3994,(R (R Z7651 u64 64) u88 88),(R (R u65 Z34 65) u66 66)⟩,⟨Z1202,Z5096,Z1202,Z1202⟩,⟨(R u45 Z2084 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,Z6676,Z2820,Z2820⟩⟩,⟨⟨Z347,Z4240,Z7730,Z347⟩,⟨Z1381,(R (R Z5221 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6128,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7214 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4536,(R Z7809 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5332 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z6371 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,Z7356,Z3491,Z3491⟩⟩,⟨⟨Z970,Z4769,Z970,Z970⟩,⟨(R (R Z1760 u66 66) u100 100),Z5501,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,(R Z7551 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R Z7668 u88 88),(R u65 Z126 65)⟩,⟨Z1218,(R Z5140 u103 103),Z1218,Z1218⟩,⟨Z2161,(R (R Z5746 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2867,(R Z7067 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4316,Z7749,(R u65 Z446 65)⟩,⟨Z1410,(R Z5248 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7257 u40 40),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z776,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7826 u64 64),Z776⟩,⟨(R u93 Z1531 93),Z5368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2483 u80 80),Z6416,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3543,Z7378,Z3543,Z3543⟩⟩,⟨⟨Z1000,(R (R Z4812 u63 63) u127 127),Z1000,Z1000⟩,⟨(R Z1817 u103 103),Z5537,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,Z6560,Z2628,Z2628⟩,⟨Z3758,(R Z7580 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R (R Z7687 u64 64) u88 88),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z5176,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R (R Z5806 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2893,Z7130,Z2893,Z2893⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z4368 u63 63) u127 127),(R Z7772 u40 40),(R Z510 u66 66)⟩,⟨(R u12 Z1430 12),Z5279,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2320 109),Z6238,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z7288,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7848 u64 64),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6456 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7494,Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),(R (R Z5586 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6598 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3821,(R Z7607 u40 40),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4188 u63 63) u127 127),(R (R Z7711 u40 40) u64 64),Z300⟩,⟨Z1347,(R Z5200 u103 103),Z1347,Z1347⟩,⟨Z2235,(R (R Z5849 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2979,Z7152,Z2979,Z2979⟩⟩,⟨⟨(R Z560 u76 76),Z4442,(R Z7790 u64 64),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6276,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R Z7336 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z924,(R (R Z4719 u63 63) u127 127),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,Z7516,Z3647,Z3647⟩⟩,⟨⟨Z1154,Z5067,Z1154,Z1154⟩,⟨(R u70 Z1968 70),(R (R Z5642 u63 63) u127 127),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2774,Z6630,Z2774,Z2774⟩,⟨Z3868,(R Z7634 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z4008,(R Z7655 u88 88),Z88⟩,⟨Z1206,Z5104,Z1206,Z1206⟩,⟨(R u109 Z2121 109),(R Z5715 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6696,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4250 u63 63) u127 127),Z7734,(R Z351 u103 103)⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨(R u12 Z2257 12),(R Z6140 u40 40),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3051 u127 127),(R Z7227 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4550 u63 63) u127 127),(R Z7813 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6380,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7362 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z983,(R Z4776 u103 103),Z983,Z983⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,(R Z7563 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R (R Z7672 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1222,Z5144,Z1222,Z1222⟩,⟨Z2166,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2166,Z2166⟩,⟨Z2872,Z7100,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z471 12),Z4328,Z7757,(R u12 Z471 12)⟩,⟨Z1414,(R (R Z5257 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6184,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7267 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z4606,(R Z7831 u64 64),(R u16 Z781 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2487 u80 80),Z6426,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3563,Z7384,Z3563,Z3563⟩⟩,⟨⟨Z1017,(R (R Z4825 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1832,(R Z5547 u100 100),Z1832,Z1832⟩,⟨Z2651,(R Z6569 u40 40),Z2651,Z2651⟩,⟨Z3762,Z7585,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4164,(R Z7696 u64 64),(R u70 Z277 70)⟩,⟨Z1322,(R (R Z5182 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2209,(R (R Z5813 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R Z7137 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4386,Z7776,(R u12 Z519 12)⟩,⟨Z1441,(R Z5285 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R Z6248 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3304,Z7309,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4667,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1620 16),Z5426,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2519 113),(R (R Z6464 u40 40) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,(R Z7501 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4897 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u6 6),Z5601,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2734,(R Z6603 u40 40),Z2734,Z2734⟩,⟨Z3827,Z7612,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z316,Z4196,Z7715,Z316⟩,⟨Z1354,Z5206,Z1354,Z1354⟩,⟨Z2239,(R (R Z5862 u63 63) u127 127),Z2239,Z2239⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨Z564,(R (R Z4466 u63 63) u127 127),(R Z7797 u40 40),Z564⟩,⟨(R u93 Z1487 93),Z5316,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6284,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3341,(R Z7340 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z933 u66 66),(R (R Z4732 u63 63) u127 127),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6502 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3653,(R Z7523 u40 40),Z3653,Z3653⟩⟩,⟨⟨Z1170,(R (R Z5072 u63 63) u127 127),Z1170,Z1170⟩,⟨(R Z1998 u40 40),(R (R Z5649 u63 63) u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2780,Z6644,Z2780,Z2780⟩,⟨Z3876,(R Z7638 u88 88),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30868 ok30868)
