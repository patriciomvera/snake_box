import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398899224) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 864774696976515096) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 108860778528776) (lf 57730333745161) (lf 57730333745161)) (lf 7584194665)) (node (node (lf 84122371432581) (lf 864785690951942188) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856010252) (lf 8855301932278463594524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511432038939215151126) (lf 129752305074196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640521278)) (node (node (lf 11745353871) (lf 123156241842260) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 783718699776720936) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 134151559610406) (lf 15101304989) (lf 15101304989)) (lf 3326259)) (node (node (lf 118208171548823) (lf 8265042144118633463824) (lf 118208171548823) (lf 118208171548823)) (node (lf 516151) (lf 1008901980485746734) (lf 516151) (lf 516151)) (lf 16040927463) (lf 3178861))) (node (node (node (lf 1335443) (lf 878297595318222876) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 6641539521041959993372) (lf 56628003282983) (lf 56628003282983)) (node (lf 1486246156182241290) (lf 107761266884616) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1108019665060905138)) (node (node (lf 5033287691) (lf 864790088797028387) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852366) (lf 7895963155152276619294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 127554355527716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211)) (node (node (lf 3422724115) (lf 684626313834856464) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 1008898681950863400) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348696) (lf 130855172161606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497)) (node (node (lf 48929945329673) (lf 8855139800492854706200) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624304824) (lf 963869282075836468) (lf 106115624304824) (lf 106115624304824)) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 11074117765) (lf 1008895937198424092) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 6641602571436743295004) (lf 57727112241161) (lf 57727112241161)) (node (lf 130856783495310) (lf 8560262102494514708488) (lf 130856783495310) (lf 130856783495310)) (lf 974963)) (node (node (lf 10537246859) (lf 105557613084726) (lf 10537246859) (lf 10537246859)) (node (lf 1089970077883973778) (lf 7895990176750040891422) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287332377) (lf 118759604551736) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 29139004465157) (lf 6641539514444890226704) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371881738282) (lf 900814488306368556) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925315) (lf 8707908145663846449220) (lf 1925315) (lf 1925315)) (lf 3244369)) (node (node (lf 972878684850651272) (lf 756688305919426584) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15369543813) (lf 131948912214070) (lf 15369543813) (lf 15369543813)) (lf 16040943787) (lf 711647910458277904))) (node (node (node (lf 13355835527) (lf 107212987596830) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7084360458003596869660) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 108861181181966) (lf 48933972254741) (lf 48933972254741)) (lf 7986683961)) (node (node (lf 25840603750411) (lf 963875879145463872) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 864777995511398430) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 6789149506826970382372) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 810733704834072708) (lf 8264925050528321617936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 8855446056262632734764) (lf 4094009373) (lf 4094009373)) (lf 15638241445) (lf 3318163)) (node (node (lf 1288081174635470870) (lf 7895990173451506008088) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 40136939708425) (lf 1008923970718318676) (lf 40136939708425) (lf 40136939708425)) (lf 1080994218402152620) (lf 702645109250031640)))) (node (node (node (node (lf 1106053) (lf 1008895936929988632) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 7896107267041817853976) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 134149546344456) (lf 128107668906183) (lf 128107668906183)) (lf 16175194345)) (node (node (lf 110512261111941) (lf 963877534184423468) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 963856087936303132) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415315) (lf 9076843000750429503508) (lf 135804250415315) (lf 135804250415315)) (lf 1966304)) (node (node (lf 1140973577) (lf 131948912214083) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558569) (lf 7896017203845363302440) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 9003056034351061729318) (lf 794719) (lf 794719)) (lf 3522869)) (node (node (lf 711652314142883974) (lf 8855446040869469945872) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575599) (lf 98961684086836) (lf 12953575599) (lf 12953575599)) (lf 16577847527) (lf 3309935))) (node (node (node (lf 2483101701) (lf 107212853133340) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 711654508668895260) (lf 127005338427527) (lf 127005338427527)) (node (lf 15839494340) (lf 134149546344456) (lf 15839494340) (lf 15839494340)) (lf 958565)) (node (node (lf 93468018966667) (lf 900818886352986164) (lf 93468018966667) (lf 93468018966667)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 127554489745446) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 14161191059) (lf 6198808649475800924176) (lf 14161191059) (lf 14161191059)) (node (lf 101716973658265) (lf 6641611587432091074604) (lf 101716973658265) (lf 101716973658265)) (node (lf 843877) (lf 135255500439656) (lf 843877) (lf 843877)) (lf 3195205)) (node (node (lf 84122774184073) (lf 6641539518842936737816) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 8855401024664405458996) (lf 680003) (lf 680003)) (lf 132506789388457) (lf 3539325))) (node (node (node (lf 13221798021) (lf 756694358199435294) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 774704903452196892) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096273) (lf 9076842994153359736840) (lf 7584096273) (lf 7584096273)) (lf 7986667575)) (node (node (lf 9731940485) (lf 117653516083254) (lf 9731940485) (lf 9731940485)) (node (lf 64324987412501) (lf 7084360459103108497438) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 108864805060676) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 83418980840614172431630340) (lf 711647911599128592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564851) (lf 1080958476085542956) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 8707908146763358076998) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)) (node (node (lf 1279072875734867988) (lf 6641602569237720039448) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742765) (lf 878296495001272336))) (node (node (node (lf 1122313) (lf 1008893184392585246) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8264952078723155656732) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 91268994875406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7047159865)) (node (node (lf 9731956875) (lf 1080969471201927232) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 7896107270340352737310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 101166076067876) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 17044108140551) (lf 810727103401459728) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (lf 16443547845) (lf 3490145)) (node (node (lf 122058542669974) (lf 7379508360984463310872) (lf 122058542669974) (lf 122058542669974)) (node (lf 57730333745223) (lf 81372987424776) (lf 57730333745223) (lf 57730333745223)) (lf 7449960495) (lf 756694357796782104)))) (node (node (node (node (lf 1597573) (lf 1080971123154092056) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1008889885857841176) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 7969732104954111623176) (lf 119310502109321) (lf 119310502109321)) (lf 7852679219)) (node (node (lf 110512261243017) (lf 810743601377476654) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 8855401011470265925660) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415303) (lf 129752439291926) (lf 135804250415303) (lf 135804250415303)) (lf 16107962560)) (node (node (lf 79724123619464) (lf 5756068777307456864272) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655833) (lf 1080956277062287400) (lf 3825655833) (lf 3825655833)) (node (lf 778271) (lf 134152767569976) (lf 778271) (lf 778271)) (lf 3359035)) (node (node (lf 963857191877664902) (lf 6420169582758764707864) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1441187619047702584) (lf 7379562419573154644020) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781927) (lf 3375481))) (node (node (node (lf 4630683653) (lf 900805692213452828) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 6420223628153316507676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129757137633420) (lf 8707745983091911983112) (lf 129757137633420) (lf 129757137633420)) (lf 7852433461)) (node (node (lf 24740957888517) (lf 107214463991860) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 774706002963824670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106603545) (lf 1622086) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 1220629) (lf 702640710331105296) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 7895990184446622285868) (lf 101716906541208) (lf 101716906541208)) (node (lf 1990885) (lf 9002893914660080746552) (lf 1990885) (lf 1990885)) (lf 3211591)) (node (node (lf 119309428007063) (lf 7895918115857467949080) (lf 119309428007063) (lf 119309428007063)) (node (lf 1613893) (lf 963875879145439286) (lf 1613893) (lf 1613893)) (lf 1080992019110461608) (lf 3441023))) (node (node (node (lf 4764852231) (lf 89620801306654) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 6641611578635998052380) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728595) (lf 101164465455116) (lf 1728595) (lf 1728595)) (lf 135805928259798)) (node (node (lf 95118293049477) (lf 123151745310774) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 8264952079822667284510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 118760544075846) (lf 123709622509769) (lf 123709622509769)) (lf 3490073)) (node (node (lf 86321931657349) (lf 7084306408210998558736) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (lf 7852630117) (lf 3408215)) (node (node (lf 103364630315148) (lf 7895981166252251250712) (lf 103364630315148) (lf 103364630315148)) (node (lf 118210990497927) (lf 1008911876090396736) (lf 118210990497927) (lf 118210990497927)) (lf 13429734148749317144620) (lf 864770297789153296))) (node (node (node (lf 79791760605869320014209030) (lf 810740302842593320) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 85767544553500) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 1212436) (lf 1761367) (lf 1761367)) (lf 1693417238545760312)) (node (node (lf 10671497359) (lf 109964249694280) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 1080950779504394270) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 30238650327059) (lf 900799095143579664) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992669) (lf 95663149203502) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3195235)) (node (node (lf 319523) (lf 8855247886883911794712) (lf 319523) (lf 319523)) (node (lf 7047028805) (lf 9002677715489687502856) (lf 7047028805) (lf 7047028805)) (lf 16175194343) (lf 810737553325326360)))) (node (node (node (node (lf 1597575) (lf 774708756574732316) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 8855446045267516456984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 972888033719779464) (lf 7969741112153366380552) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443662515)) (node (node (lf 7379454317793297612932) (lf 864786790463569966) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810471) (lf 756691602441043998) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 9002839852772854530070) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 9731948680) (lf 6641512492847125954576) (lf 9731948680) (lf 9731948680)) (node (lf 31339638497305) (lf 900812290088566824) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827031) (lf 129755526299716) (lf 1827031) (lf 1827031)) (lf 3375425)) (node (node (lf 31337759301653) (lf 7379400274593406222360) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028280) (lf 8855301945472603127860) (lf 175926223028280) (lf 175926223028280)) (lf 7584161833) (lf 3187075))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 7895963154052764991516) (lf 22542605918217) (lf 22542605918217)) (node (lf 15973728454) (lf 8560181037701221892104) (lf 15973728454) (lf 15973728454)) (lf 134706416615604)) (node (node (lf 86321394720907) (lf 1008905279020490804) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 6641611579735509680158) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973401673) (lf 1949806) (lf 5973401673) (lf 5973401673)) (lf 3162383)) (node (node (lf 15944596496389) (lf 8855139796094808195088) (lf 15944596496389) (lf 15944596496389)) (node (lf 499763) (lf 7379508371979579588652) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 8707755023276515573828) (lf 1990887) (lf 1990887)) (lf 3293515)) (node (node (lf 119309428007049) (lf 6641584554839210524696) (lf 119309428007049) (lf 119309428007049)) (node (lf 11953940565910645915652) (lf 1008916274136809526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449976939) (lf 734170311808974864))) (node (node (node (lf 11208302727) (lf 900806791725080606) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 7895990175650529263644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 82472901722126) (lf 16309215443) (lf 16309215443)) (lf 16577773782)) (node (node (lf 6346382602072256233604) (lf 900825483422752832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 963857187447685150) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 134154915053656) (lf 123159866687688) (lf 123159866687688)) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 774698306382430224) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532541) (lf 1008900880974118956) (lf 532541) (lf 532541)) (lf 6778560549) (lf 3391835)) (node (node (lf 990895282651824268) (lf 783709901670432792) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (lf 16175177957) (lf 1008885487810928656))) (node (node (node (lf 110510650499207) (lf 810742501865848876) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316684945203691532) (lf 7379562406379015110684) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426781003799) (lf 134150351650836) (lf 65426781003799) (lf 65426781003799)) (lf 208914994659388)) (node (node (lf 11745222795) (lf 1008916274136809539) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 774711500521963560) (lf 65424633258007) (lf 65424633258007)) (node (lf 761941) (lf 9076897052742051069988) (lf 761941) (lf 761941)) (lf 3359023)) (node (node (lf 84023517546404981246148614) (lf 1080943082922754064) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592287) (lf 864786791604420654) (lf 4362592287) (lf 4362592287)) (lf 7986798663) (lf 3342691)) (node (node (lf 1368227) (lf 963853888912801816) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913796782) (lf 864780748853870616))))) (node (node (node (node (node (lf 90117) (lf 83568521404440) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 7896071238244798824472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 118756383326216) (lf 119310502125765) (lf 119310502125765)) (lf 1657386792662171752)) (node (node (lf 92918464454789) (lf 900814488306475052) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 900805693018800156) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215052822) (lf 9002839851673342902292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 210014103650366)) (node (node (lf 6420178585566483398790) (lf 123151745450051) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953558581) (lf 8264925063722461151272) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810589) (lf 135251071254566) (lf 1810589) (lf 1810589)) (lf 3375413)) (node (node (lf 118207768879239) (lf 963849490866536464) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228243487) (lf 1080959575597416494) (lf 4228243487) (lf 4228243487)) (lf 16577798375) (lf 3244397))) (node (node (node (lf 1597587) (lf 810737553593761820) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 711654506655629340) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832672909) (lf 118756383326216) (lf 14832672909) (lf 14832672909)) (lf 2007157)) (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 8264898036627138740254) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 1359910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375365)) (node (node (lf 3422740499) (lf 8264825971336519286800) (lf 3422740499) (lf 3422740499)) (node (lf 3825541145) (lf 1080956277062533160) (lf 3825541145) (lf 3825541145)) (node (lf 15101321433) (lf 127557845188696) (lf 15101321433) (lf 15101321433)) (lf 3522881)) (node (node (lf 48932092846101) (lf 6198817661073102192664) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 1008905279020630068) (lf 565315) (lf 565315)) (lf 132506789404841) (lf 3441021))) (node (node (node (lf 13221601413) (lf 1008892084880957468) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 774704901438930972) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096329) (lf 8707836055084459556872) (lf 7584096329) (lf 7584096329)) (lf 974951)) (node (node (lf 11610988683) (lf 10939433014) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 127555697705016) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 46731190509573) (lf 711647909585862672) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 94563637575724) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 9076843027138708570180) (lf 1925283) (lf 1925283)) (lf 3342675)) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 1008923970718318646) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130857723322538) (lf 878288798419763216))) (node (node (node (lf 11208417415) (lf 963857187447529502) (lf 11208417415) (lf 11208417415)) (node (lf 7181017131) (lf 7379508363183486566428) (lf 7181017131) (lf 7181017131)) (node (lf 64327403610133) (lf 118756785979406) (lf 64327403610133) (lf 64327403610133)) (lf 7852597337)) (node (node (lf 25840603750407) (lf 1008911880586788928) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 7969741127546529169444) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 810733705035423876) (lf 810727101388193808) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 499757) (lf 810743594062610478) (lf 499757) (lf 499757)) (lf 16443613413) (lf 3375457)) (node (node (lf 1288081174635470862) (lf 8264925054926368129048) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5973286983) (lf 1080981565829988436) (lf 5973286983) (lf 5973286983)) (lf 1957999) (lf 878287699444989976)))) (node (node (node (node (lf 1138821) (lf 1008889885857701912) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 8265042148516679974936) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 6125057697579801018376) (lf 119310502125705) (lf 119310502125705)) (lf 16175177961)) (node (node (lf 92919001391241) (lf 1008900885470511148) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 1008892084881096732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441748119) (lf 1228822) (lf 119311441748119) (lf 119311441748119)) (lf 1966272)) (node (node (lf 1140957193) (lf 1008923970718318659) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 864783491727278120) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 9076897053841562697766) (lf 6510338079) (lf 6510338079)) (lf 3359031)) (node (node (lf 7895918115861830975622) (lf 5829873772398985314328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575583) (lf 963869282075590708) (lf 12953575583) (lf 12953575583)) (lf 16040911047) (lf 3457393))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 7895918118056491204636) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14765555852) (lf 7305739390291907379208) (lf 14765555852) (lf 14765555852)) (lf 958549)) (node (node (lf 1155085) (lf 98961684070435) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 774706000950558750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 134151559610406) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 12013723795) (lf 6346382602065745772560) (lf 12013723795) (lf 12013723795)) (node (lf 106115288604825) (lf 783720896786710572) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 134156257230956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 101715094462613) (lf 711652307632373784) (lf 101715094462613) (lf 101715094462613)) (node (lf 1614019) (lf 8855446060660679245876) (lf 1614019) (lf 1614019)) (lf 128108474212521) (lf 3359103))) (node (node (node (lf 4764803079) (lf 878296495940796446) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 7895981168451274506268) (lf 128104447402149) (lf 128104447402149)) (node (lf 184725470445640) (lf 9076897037348888281096) (lf 184725470445640) (lf 184725470445640)) (lf 7986896983)) (node (node (lf 95118293082253) (lf 117660831105078) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 7379508364282998194206) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287234073) (lf 118760409858116) (lf 53332287234073) (lf 53332287234073)) (lf 3375385)) (node (node (lf 86321931657363) (lf 8264852992934283558928) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 8707908156658962727000) (lf 7315726437) (lf 7315726437)) (lf 3490133)) (node (node (lf 1279072875734867980) (lf 774702702415675416) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 14430052551) (lf 7896107289032050409536) (lf 14430052551) (lf 14430052551)) (lf 7584194661) (lf 810737552788455440))) (node (node (node (lf 22541666230281) (lf 1080971123556745246) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772016811) (lf 8855247889082935050268) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632852) (lf 127552879132686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825560)) (node (node (lf 87420906365063) (lf 109956800512035) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 8265042151815214858270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 118758262374436) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 30238650343447) (lf 8264952072126085890064) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 8264952088618760306734) (lf 12953559197) (lf 12953559197)) (lf 16443547813) (lf 3514795)) (node (node (lf 122058542669966) (lf 810731501447970840) (lf 122058542669966) (lf 122058542669966)) (node (lf 48933166964745) (lf 81372987424776) (lf 48933166964745) (lf 48933166964745)) (lf 7449927727) (lf 878296495538143256)))) (node (node (node (node (lf 1138823) (lf 711654507528044572) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1080947480969510936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (lf 7986896947)) (node (node (lf 6198790635083801870468) (lf 95661135872035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763625100) (lf 8855446047466539712540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441649815) (lf 134150485868566) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 79724123619464) (lf 5829855753602429288464) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 864783493069537320) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321431) (lf 135252279214136) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 963857191810515078) (lf 6641530511643681980440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047702584) (lf 864790090139303988) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959) (lf 3408249))) (node (node (node (lf 4630814725) (lf 900827138327379996) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 7084306414808068325404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966907023) (lf 9002893888271801679880) (lf 14966907023) (lf 14966907023)) (lf 16443654372)) (node (node (lf 9887652990688889487364) (lf 963869282075574307) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 7895981169550786134046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348809) (lf 1769560) (lf 53332287348809) (lf 53332287348809)) (lf 3326217)) (node (node (lf 15944596496403) (lf 7084252365015470014480) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532782744) (lf 8264925065921484406828) (lf 105565532782744) (lf 105565532782744)) (node (lf 1876163) (lf 8560181064089500958776) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 101715094446217) (lf 8264852997332330070040) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565910847266882) (lf 1008911876090232886) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1049465172316979368) (lf 3473791))) (node (node (node (lf 4765048839) (lf 86865915330590) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 783712100693688348) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 129751768203276) (lf 5839167571) (lf 5839167571)) (lf 16577872102)) (node (node (lf 10537246853) (lf 123158389325878) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 8855247890182446678046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 127556637229126) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 99516339658901) (lf 756683907872915472) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575925) (lf 900814489111822380) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3424599)) (node (node (lf 120956816359564) (lf 8264916047727113371672) (lf 120956816359564) (lf 120956816359564)) (node (lf 15503909063) (lf 1080969471202066496) (lf 15503909063) (lf 15503909063)) (lf 16175177963) (lf 79170474893328))) (node (node (node (lf 79791760605869320014209028) (lf 92369915920424) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 963856087936057372) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106587159) (lf 101165002326036) (lf 48934106587159) (lf 48934106587159)) (lf 7852630077)) (node (node (lf 11745239183) (lf 963880277192015939) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 8265105202209998159902) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 9002839860469435924516) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 47830836371475) (lf 79170474786832) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 963865983540707374) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3228003)) (node (node (lf 352291) (lf 864774695634255896) (lf 352291) (lf 352291)) (node (lf 4899512329) (lf 82472499068936) (lf 4899512329) (lf 4899512329)) (lf 16175194287) (lf 810731500307120152)))) (node (node (node (node (lf 1204363) (lf 878296495806578716) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 6198817663272125448220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 8560036922513145774088) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880275)) (node (node (lf 7379454317793767399558) (lf 107214061338670) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 7084306415907579953182) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804653068439) (lf 91270471270436) (lf 135804653068439) (lf 135804653068439)) (lf 3227907)) (node (node (lf 9731932296) (lf 684626311821590544) (lf 9731932296) (lf 9731932296)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 130855037943876) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 48929945346069) (lf 702645110390882328) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223011896) (lf 900818887158333492) (lf 175926223011896) (lf 175926223011896)) (lf 62129453998121) (lf 3219847))) (node (node (node (lf 11074084997) (lf 963856087935901724) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 8264898035527627112476) (lf 57727112241189) (lf 57727112241189)) (node (lf 14899789966) (lf 8707754990291166740488) (lf 14899789966) (lf 14899789966)) (lf 134706416615604)) (node (node (lf 95117487743115) (lf 1008913530995081268) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 783713200205316126) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 1998964) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 29139004497941) (lf 6198817656675055681552) (lf 29139004497941) (lf 29139004497941)) (node (lf 499755) (lf 810742496564248620) (lf 499755) (lf 499755)) (node (lf 1892547) (lf 9002902928456405270596) (lf 1892547) (lf 1892547)) (lf 3342667)) (node (node (lf 828746454143238280) (lf 756688303906160664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369576645) (lf 1080973869248479286) (lf 15369576645) (lf 15369576645)) (lf 7449960523) (lf 684626312694005776))) (node (node (node (lf 13355786375) (lf 86867056025630) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 8264925057125391384604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430134419) (lf 82472901722126) (lf 14430134419) (lf 14430134419)) (lf 7986913369)) (node (node (lf 1171471) (lf 105564055699520) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 1008893184392478750) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687640) (lf 134155988795496) (lf 123159866687640) (lf 123159866687640)) (lf 3490077)) (node (node (lf 702645114753925252) (lf 8264916043329066860560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094074925) (lf 1080958476085788716) (lf 4094074925) (lf 4094074925)) (lf 15906709733) (lf 3440987)) (node (node (lf 1302559) (lf 7084333434206809341976) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 1008916274136907848) (lf 4899528773) (lf 4899528773)) (lf 132507057823917) (lf 1008885487811190800))) (node (node (node (lf 92919001325703) (lf 878300894926897196) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856059428) (lf 864776895999770652) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65426780905495) (lf 107762072190996) (lf 65426780905495) (lf 65426780905495)) (lf 208914457788476)) (node (node (lf 96217938911367) (lf 1008916280780783688) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 8264916056523206393896) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 101166210285606) (lf 6241820701) (lf 6241820701)) (lf 3408175)) (node (node (lf 87421443301523) (lf 864770298930003984) (lf 87421443301523) (lf 87421443301523)) (node (lf 532543) (lf 7896071250339426730030) (lf 532543) (lf 532543)) (lf 7986798631) (lf 3424615)) (node (node (lf 1400995) (lf 1008889885857595416) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 1114120) (lf 7047159881) (lf 7047159881)) (lf 1974385) (lf 864774695835664408))))) (node (node (node (node (node (lf 155659) (lf 963859940656201752) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 8265006119719660945432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (lf 132507192107241)) (node (node (lf 92919001325701) (lf 900827139401121836) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125925) (lf 7896107269240841109532) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038389123694614) (lf 8560181044298291658772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1720439936224313406)) (node (node (lf 1187857) (lf 123158389325908) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 7084360464600666636328) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 8560118003799113007142) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 118208171532435) (lf 1008885487811330064) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (lf 15638257863) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 89620667088924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 7084261378811794538524) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906414733) (lf 127552476479496) (lf 15906414733) (lf 15906414733)) (lf 958579)) (node (node (lf 11476770955) (lf 900818886352863267) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 8855193846986918133790) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 101166210285606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 10134659219) (lf 8855121781696298680336) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 8265105207707556298792) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305049) (lf 129757942218856) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 6346391613663047041048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 581699) (lf 1080962874132299828) (lf 581699) (lf 581699)) (lf 128108608430249) (lf 3473789))) (node (node (node (lf 11074183301) (lf 1080953531236483100) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510157841) (lf 8707908112678497615880) (lf 6510157841) (lf 6510157841)) (lf 974935)) (node (node (lf 86321394720901) (lf 5637693494) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 8855220868584682405918) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 129754720993336) (lf 48933972287513) (lf 48933972287513)) (lf 3162391)) (node (node (lf 46732801187861) (lf 7084261372214724771856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 963864884029079596) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 8560262136579375169606) (lf 1990851) (lf 1990851)) (lf 3375445)) (node (node (lf 1279055281468375052) (lf 8264898033328603856920) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1630279) (lf 1080981565829988406) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 756694357259911184))) (node (node (node (lf 13355901063) (lf 963857187447791646) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 810733700471226396) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 127552879132686) (lf 64327135043605) (lf 64327135043605)) (lf 7852597305)) (node (node (lf 9961448974183116652550) (lf 1008911876090257472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 8560036937906308562980) (lf 778323) (lf 778323)) (lf 3473695)) (node (node (lf 1237015) (lf 7084360451406527102992) (lf 1237015) (lf 1237015)) (node (lf 499741) (lf 7084360467899201519662) (lf 499741) (lf 499741)) (lf 15906676933) (lf 3408225)) (node (node (lf 104464276177038) (lf 8855220865286147522584) (lf 104464276177038) (lf 104464276177038)) (node (lf 7047028807) (lf 1080987063388209236) (lf 7047028807) (lf 7047028807)) (lf 7584211047) (lf 734173610880778264)))) (node (node (node (node (lf 1204357) (lf 1008913529116033048) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 8855337958876459368472) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 6789140484234552836104) (lf 128106595147913) (lf 128106595147913)) (lf 132507124990184)) (node (node (lf 110511187435657) (lf 1080958476085649452) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 1080949679992766492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122610110881991) (lf 101165136543766) (lf 122610110881991) (lf 122610110881991)) (lf 1835200)) (node (node (lf 1224988445433233416) (lf 1008923977362178134) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 963862685005824040) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 107764488110136) (lf 778327) (lf 778327)) (lf 3408183)) (node (node (lf 963857191877664914) (lf 6198808653873847435288) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226783) (lf 1008905279020384308) (lf 12819226783) (lf 12819226783)) (lf 16040911015) (lf 3482023))) (node (node (node (lf 1409392645) (lf 864776894858919964) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583082487970) (lf 8264852999531353325596) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15839297676) (lf 8560117987306438590472) (lf 15839297676) (lf 15839297676)) (lf 958517)) (node (node (lf 24740957888523) (lf 98966985932852) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 7084324430306089467934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603593) (lf 1507384) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 105565532881064) (lf 7084333445201925619756) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892581) (lf 134156391448686) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 101715094462601) (lf 7379409281792660979736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 900825483422728246) (lf 1630403) (lf 1630403)) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 1543626759) (lf 783715955963707422) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 8264916049926136627228) (lf 128104447402121) (lf 128104447402121)) (node (lf 184725470248976) (lf 90169349013516) (lf 184725470248976) (lf 184725470248976)) (lf 7986798679)) (node (node (lf 10537279629) (lf 123151745204259) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864341) (lf 810734799982854174) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 127556503011396) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 99516071190675) (lf 8855148803294062952464) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466539) (lf 864785692092792876) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 9076843038133824847960) (lf 7047258181) (lf 7047258181)) (lf 3539285)) (node (node (lf 10478164998020038557708) (lf 7379472332187444281368) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (lf 7584194605) (lf 89619861782544))) (node (node (node (lf 40133852274697) (lf 774711505823563816) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 864776894657511452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974708232082422267924) (lf 129751902421006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693418338862694456)) (node (node (lf 9731956871) (lf 109962102210632) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 963857187447930910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 127554355527716) (lf 1827027) (lf 1827027)) (lf 3195173)) (node (node (lf 47830836387863) (lf 8855247882485865283600) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 864786790262161454) (lf 12685058221) (lf 12685058221)) (lf 15369543845) (lf 3539297)) (node (node (lf 999903581552427150) (lf 7896017195049270280216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729259986953) (lf 7305577260705321746440) (lf 57729259986953) (lf 57729259986953)) (lf 13503521126143666995246) (lf 783715955561054232)))) (node (node (node (node (lf 1204359) (lf 878288799225069596) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 8265105198911463276568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906121) (lf 9002749773083725561864) (lf 128107668906121) (lf 128107668906121)) (lf 16577896691)) (node (node (lf 7379382255801213173892) (lf 95668450803758) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 129752439291926) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 79724123619464) (lf 6198790635077291409424) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542169) (lf 8265006128515753967656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 118760409858116) (lf 1843423) (lf 1843423)) (lf 3522875)) (node (node (lf 1253401) (lf 702645108377616408) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 7896071253637961613364) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908841) (lf 3424633))) (node (node (node (lf 78582687194285503361908741) (lf 89620667334684) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1384489) (lf 7379454319987958022172) (lf 1384489) (lf 1384489)) (node (lf 16040648847) (lf 9076680864566774104072) (lf 16040648847) (lf 16040648847)) (lf 134706416615604)) (node (node (lf 9887652997286160605194) (lf 963877534721294388) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1900648) (lf 6510288983) (lf 6510288983)) (lf 3178765)) (node (node (lf 29139004465171) (lf 702640712344371216) (lf 29139004465171) (lf 29139004465171)) (node (lf 864792845361676440) (lf 810742494550982700) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1876131) (lf 9003056044246666379320) (lf 1876131) (lf 1876131)) (lf 3244363)) (node (node (lf 119307280490633) (lf 8855148807692109463576) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940559313576148996) (lf 109956800512054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080992019110232232) (lf 3506559))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 7084333436405832597532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7718215763) (lf 134149814779916) (lf 7718215763) (lf 7718215763)) (lf 16577872086)) (node (node (lf 11610988677) (lf 131952334995510) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 900806791724974110) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441666201) (lf 127557845188696) (lf 119311441666201) (lf 119311441666201)) (lf 3391773)) (node (node (lf 99516071190661) (lf 6641602564839673528336) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575917) (lf 8265042159511796252716) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3490135)) (node (node (lf 120958896808084) (lf 8855211858086892765208) (lf 120958896808084) (lf 120958896808084)) (node (lf 14430036103) (lf 8265105220901695832128) (lf 14430036103) (lf 14430036103)) (lf 132507057873069) (lf 963859940119330832))) (node (node (node (lf 84122371432583) (lf 1008913530189774888) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 1008892084880850972) (lf 59927477723173) (lf 59927477723173)) (node (lf 48934106488855) (lf 118757188632596) (lf 48934106488855) (lf 48934106488855)) (lf 208914994790492)) (node (node (lf 96217938911371) (lf 963880284506996808) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 8855401012569777553438) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 8560262117887677497380) (lf 794717) (lf 794717)) (lf 3391789)) (node (node (lf 47830836371463) (lf 963849490866290704) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362592311) (lf 1008901980485500974) (lf 4362592311) (lf 4362592311)) (lf 7986864231) (lf 3260771)) (node (node (lf 417827) (lf 900803493190090776) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 7305586267904576503816) (lf 57730333745221) (lf 57730333745221)) (lf 16040943791) (lf 89620398653464)))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 6346391615862070296604) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 9002758780282980319240) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16577880243)) (node (node (lf 7379454317793767399556) (lf 1008913530592428078) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142112669538808283150) (lf 7379454321087469649950) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571270) (lf 1343524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 1204243) (lf 7084234350616960499728) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 8265042157312772997160) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 127556637229126) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 48932092846103) (lf 7895909108658213191704) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575609) (lf 8265042163909842763828) (lf 12953575609) (lf 12953575609)) (lf 7047028777) (lf 3375485))) (node (node (node (lf 13221568645) (lf 963856087936163868) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 8855193845887406506012) (lf 31338833174537) (lf 31338833174537)) (node (lf 15973531790) (lf 9002902895471056437256) (lf 15973531790) (lf 15973531790)) (lf 16443539636)) (node (node (lf 9731940491) (lf 1080962877555081268) (lf 9731940491) (lf 9731940491)) (node (lf 16308936883) (lf 7084333437505344225310) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332425) (lf 2015350) (lf 53332287332425) (lf 53332287332425)) (lf 3375377)) (node (node (lf 46731190542357) (lf 6346391609265000529936) (lf 46731190542357) (lf 46731190542357)) (node (lf 516139) (lf 7896017206044386557996) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 9076689904751377694788) (lf 1892515) (lf 1892515)) (lf 3178833)) (node (node (lf 972878684850667668) (lf 7084306412609045069848) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 13490495621) (lf 117653516222518) (lf 13490495621) (lf 13490495621)) (lf 16040960235) (lf 878285499884830736))) (node (node (node (lf 10134610055) (lf 89620801552414) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 8855220867485170778140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16309182611) (lf 1163278) (lf 16309182611) (lf 16309182611)) (lf 7986913337)) (node (node (lf 17043571204107) (lf 105558753960000) (lf 17043571204107) (lf 17043571204107)) (node (lf 103916265447589) (lf 1080950779504148510) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 135256305746036) (lf 119311374549144) (lf 119311374549144)) (lf 3522845)) (node (node (lf 810733705035423890) (lf 783705503623921680) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094074909) (lf 8265105209906579554348) (lf 4094074909) (lf 4094074909)) (lf 16443580645) (lf 3490139)) (node (node (lf 1288063580368977934) (lf 7379481339386699038744) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 48933166964805) (lf 1080973869248577608) (lf 48933166964805) (lf 48933166964805)) (lf 16175177901) (lf 1008913528579162128))) (node (node (node (lf 110511187370119) (lf 94568939175980) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532857727317475340) (lf 7896071240443822080028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 108861583835156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711431637323710524)) (node (node (lf 10671480967) (lf 117653516222531) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761885) (lf 107763280150566) (lf 761885) (lf 761885)) (lf 3457327)) (node (node (lf 118207768879251) (lf 8265006115321614434320) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (lf 6912794663) (lf 3211625)) (node (node (lf 1466531) (lf 1080947480969265176) (lf 1466531) (lf 1466531)) (node (lf 5973286921) (lf 101164197019656) (lf 5973286921) (lf 5973286921)) (lf 7584211053) (lf 900803493190197272))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912908312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 900803493995544600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (lf 16175194349)) (node (node (lf 110511187370117) (lf 107213927120940) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 8265042150715703230492) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748167) (lf 9076689878363098628116) (lf 119311441748167) (lf 119311441748167)) (lf 16175079617)) (node (node (lf 1140973581) (lf 131948912214051) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 810740297540993064) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 8560262118987189125158) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 118208171532423) (lf 1080943082922999824) (lf 118208171532423) (lf 118208171532423)) (node (lf 516127) (lf 8855401021365870575662) (lf 516127) (lf 516127)) (lf 15638257831) (lf 3285391))) (node (node (node (lf 1089541) (lf 85766403702812) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7379409283991684235292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611341) (lf 130851011411976) (lf 15906611341) (lf 15906611341)) (lf 7852679221)) (node (node (lf 11476787339) (lf 900818892459933748) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 6420241643651337650206) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 118758396592166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 12013707411) (lf 5829873768000938803216) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703129) (lf 8855401018067335692328) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095064) (lf 130857453863016) (lf 123709958095064) (lf 123709958095064)) (lf 3178821)) (node (node (lf 10330573028832560971784) (lf 6420178589958019465240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (lf 132506789388489) (lf 3506557))) (node (node (node (lf 13221666949) (lf 1080949679992627228) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583899665) (lf 9003056017858387312648) (lf 7583899665) (lf 7583899665)) (lf 974903)) (node (node (lf 95117487743109) (lf 117658683621430) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 810734797969588254) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 134152767569976) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 46732801122309) (lf 7379409277394614468624) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548459) (lf 1008900880973873196) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 9002983994349209714758) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 1279072873654419468) (lf 6420241640352802766872) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12027736542807803314182) (lf 1080987063388209206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7584194667) (lf 774708755769425936))) (node (node (node (lf 13356032135) (lf 963877533244899358) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 7896017197248293535772) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 135249460641806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852466233)) (node (node (lf 87420906365067) (lf 1008913531800387648) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 900806792530427934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154291384394) (lf 9002758795676143108132) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3490079)) (node (node (lf 17044108140563) (lf 7379508356586416799760) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559221) (lf 810743596075876398) (lf 12953559221) (lf 12953559221)) (lf 15906676901) (lf 3440993)) (node (node (lf 122056462221454) (lf 7084360455804573614104) (lf 122056462221454) (lf 122056462221454)) (node (lf 4899528713) (lf 78074452492296) (lf 4899528713) (lf 4899528713)) (lf 7584210991) (lf 711652308504789016)))) (node (node (node (node (lf 1335429) (lf 1080947480969371672) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 963853888913047576) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 7305649318299359805448) (lf 128107668906181) (lf 128107668906181)) (lf 7986913395)) (node (node (lf 110512261177481) (lf 1080971124496269356) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 8265105201110486532124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 118757322850326) (lf 122610110881943) (lf 122610110881943)) (lf 16107962560)) (node (node (lf 79724190736521) (lf 1080981571400237142) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 1008898681950617640) (lf 3825655849) (lf 3825655849)) (node (lf 6376054815) (lf 127555697705016) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 963853893275631750) (lf 6346382606463792283672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581121) (lf 1080962874132054068) (lf 1581121) (lf 1581121)) (lf 16577781959) (lf 3252619))) (node (node (node (lf 4630618117) (lf 900809546141335580) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 8855148809891132719132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15839494284) (lf 7969876220142187741192) (lf 15839494284) (lf 15839494284)) (lf 7852433461)) (node (node (lf 24740957921293) (lf 98961684193332) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 7379472335485979164702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401685) (lf 1605700) (lf 5973401685) (lf 5973401685)) (lf 3383707)) (node (node (lf 945853788350218387) (lf 6641530507245635469328) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532881048) (lf 783720898799976492) (lf 105565532881048) (lf 105565532881048)) (node (lf 1925349) (lf 135256305746036) (lf 1925349) (lf 1925349)) (lf 3162439)) (node (node (lf 119307280507017) (lf 711652309645639704) (lf 119307280507017) (lf 119307280507017)) (node (lf 1728707) (lf 105558753935414) (lf 1728707) (lf 1728707)) (lf 1080992019110461640) (lf 3408255))) (node (node (node (lf 2617368583) (lf 878300893987373086) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 8855211860285916020764) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890682896) (lf 1146892) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 7986667575)) (node (node (lf 11611021453) (lf 123156241842230) (lf 11611021453) (lf 11611021453)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 134153572876356) (lf 5973286937) (lf 5973286937)) (lf 3424537)) (node (node (lf 99516339626131) (lf 756683905859649552) (lf 99516339626131) (lf 99516339626131)) (node (lf 104466222563498) (lf 7896071249239915102252) (lf 104466222563498) (lf 104466222563498)) (lf 7047258149) (lf 3359063)) (node (node (lf 121506572181645) (lf 774702704428941336) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512007) (lf 963875879145603136) (lf 13490512007) (lf 13490512007)) (lf 7315693613) (lf 864780748316999696))) (node (node (node (lf 79791760605864921497911300) (lf 783718705078321192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 900805692213346332) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 135249460641806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693418338057388088)) (node (node (lf 96217938927759) (lf 109956800512067) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 1008893184392724510) (lf 31339772796967) (lf 31339772796967)) (node (lf 14899970258) (lf 134151425392676) (lf 14899970258) (lf 14899970258)) (lf 3309863)) (node (node (lf 47832447000599) (lf 864770297587744784) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 900815587817996334) (lf 12685058205) (lf 12685058205)) (lf 7449944167) (lf 3162467)) (node (node (lf 303139) (lf 8264952076524132401176) (lf 303139) (lf 303139)) (node (lf 5973286981) (lf 8559955857719852957704) (lf 5973286981) (lf 5973286981)) (lf 16175194347) (lf 810731499300347928)))) (node (node (node (node (lf 1335431) (lf 756694358065217564) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 8855401009271242670104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874296258756) (lf 6789149491433807593480) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16443662547)) (node (node (lf 7379454313395251101828) (lf 107214061092910) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 6420223629252828135454) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 135249997512726) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 9731948684) (lf 6420151563962208682000) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 8855301938875533361192) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375)) (lf 3350935)) (node (node (lf 13745439023113) (lf 7084252369413516525592) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028284) (lf 8265006135112823734324) (lf 175926223028284) (lf 175926223028284)) (lf 7584161865) (lf 3449251))) (node (node (node (lf 9463472261) (lf 85767544659996) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 756690504942682140) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040845455) (lf 7969885227341442498568) (lf 16040845455) (lf 16040845455)) (lf 16443654324)) (node (node (lf 9887652997286160605188) (lf 1008905283517022260) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691421747) (lf 8855211861385427648542) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1933420) (lf 53332287348761) (lf 53332287348761)) (lf 3326221)) (node (node (lf 46731190509587) (lf 8264843985735028801552) (lf 46731190509587) (lf 46731190509587)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 7969885260326791331908) (lf 1925351) (lf 1925351)) (lf 3260747)) (node (node (lf 119309428007061) (lf 6420223625954293252120) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115941660810297348) (lf 963880277192015926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080992018976014504) (lf 3539327))) (node (node (node (lf 10134560903) (lf 864777994370547742) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 783712102706954268) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438002440724053245970) (lf 9002839847275296391180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 135805928259798)) (node (node (lf 11611119757) (lf 900825489529700416) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 86867056181278) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622395033) (lf 129756868477016) (lf 123709622395033) (lf 123709622395033)) (lf 3440925)) (node (node (lf 99516339626117) (lf 7084324422609508073488) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 963864884029325356) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 3359067)) (node (node (lf 120958896808076) (lf 6641611576436974796824) (lf 120958896808076) (lf 120958896808076)) (node (lf 8486466154191170060422) (lf 8855401031261475225664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726061) (lf 963877532305375248))) (node (node (node (lf 92918464454791) (lf 783720904101576748) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403915789) (lf 1080949679992520732) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254295) (lf 129752305074196) (lf 65426915254295) (lf 65426915254295)) (lf 208914994790460)) (node (node (lf 10671480971) (lf 1008916274136809507) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 8855446048566051340318) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 9003056033251550101540) (lf 6510321693) (lf 6510321693)) (lf 3457325)) (node (node (lf 47832447049751) (lf 1008885487811084304) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 1080959575597170734) (lf 4362592303) (lf 4362592303)) (lf 7449927719) (lf 3309923)) (node (node (lf 1351843) (lf 83568521297944) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 90169080578056) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 83567380447256)))) (node (node (node (node (lf 1597579) (lf 783712101566103580) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 6420178592157042720796) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296242312) (lf 101164197019656) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16309182643)) (node (node (lf 1006739467) (lf 98966985687092) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 756691604454309918) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 118758262374436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443)) (node (node (lf 1543675923) (lf 7379382255796850196496) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 963862685006069800) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 129755660517446) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 31337759285257) (lf 8264843990133075312664) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559225) (lf 8855337974269622157364) (lf 12953559225) (lf 12953559225)) (lf 108807456308923179341512744) (lf 3391869))) (node (node (node (lf 10000375941) (lf 963877533110681628) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 6420241642551826022428) (lf 57728185999399) (lf 57728185999399)) (node (lf 15973728398) (lf 9076689871766028861448) (lf 15973728398) (lf 15973728398)) (lf 2023543)) (node (node (lf 95118293049483) (lf 105564055535670) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 783713202218582046) (lf 16308920467) (lf 16308920467)) (node (lf 6510288981) (lf 107764488110136) (lf 6510288981) (lf 6510288981)) (lf 3457297)) (node (node (lf 46732801155093) (lf 6420178585559972954128) (lf 46732801155093) (lf 46732801155093)) (node (lf 417835) (lf 8855247897879028072492) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 8560262135479863541828) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 972878684850667656) (lf 7379454317788934766616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125907571875973) (lf 123151745450038) (lf 125907571875973) (lf 125907571875973)) (lf 15906726059) (lf 702640711203520528))) (node (node (node (lf 11208351879) (lf 86867056287774) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 810733698457960476) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 101164599672846) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986815033)) (node (node (lf 25840603766799) (lf 963875884313002048) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 7379562407478526738462) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866572952) (lf 91270471270436) (lf 123159866572952) (lf 123159866572952)) (lf 3359007)) (node (node (lf 810731505810817156) (lf 783705505637187600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499765) (lf 8855401020266358947884) (lf 499765) (lf 499765)) (lf 15638241477) (lf 3539291)) (node (node (lf 1288081172555022350) (lf 783709903683698712) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729259987013) (lf 8265105225299742343240) (lf 57729259987013) (lf 57729259987013)) (lf 15906676909) (lf 734172511369134104))) (node (node (node (lf 110512261111943) (lf 864785697394393132) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973856059404) (lf 8265006121918684200988) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103366625961301253300994070) (lf 127553281785876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 210014640652350)) (node (node (lf 11745222791) (lf 117660831105108) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 127554489745446) (lf 1843421) (lf 1843421)) (lf 3277107)) (node (node (lf 87421443301511) (lf 900799095949033488) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309023) (lf 963865983540953134) (lf 4228309023) (lf 4228309023)) (lf 108203214782563847118569510) (lf 3342697)) (node (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 107761266884616) (lf 7047028745) (lf 7047028745)) (lf 7584211049) (lf 83568521142296))))))
set_option maxRecDepth 524288 in
private def p25377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c01a40078d3a001a34dc69b000d1a4e34980068d3f1a7c00346a18d42001a70bc5631c2d3a362808e369cab07dc72a4e29875e38a2716c0531c5936a61c48da884db07ec136422f83f208ba116c1f90459086e0fb821a843307dc10c421583ee085210bc1f7042d08ae0fc822a87af0eb41eb42c183fa0b0222fc3af08bd084e0fb82129aeb0d946ba4dd180ce3742745c64712610a4e0bd8024851f0a3c1a382929d1317cc3064e87826206f26b9c0311ae53a16274843a846301640fc858d04611bc638b86f0876b00bc1da4e8383f216441164e818a3a10e272cc5031cb1377e0fc8dde8e8f1e843a34d73874615346b943919b360e4273fc12909dd0ede1d183b6844f07c41134e7d80c608ca1e3c571078d39ee07c80249cf311f43a9c4e70ea61e5c3ad477f8d661dfc2cf479b823e066c0bc4785886613ba3b8c5ed0a561e143cd8770800b001407246b98f321ae2733c55f1ccd0f0e1d5804307851c463d68711068139de06b815a9ceb0b3423281488a5314a41e34e73836a00e404a4dcb83f2372a6f4c1f91bd139c61b4828a8e670eac1e146c58f321b122e8c5b90ba11bbe30e86528afb38f472243c9874a0bec1e4857d0dde1cca30cc619069d01ce0fc823080e31614202855f0b650006038800100e5399e1d58e669cdf03cc08c4e6d8daa1b82735c4350231399e0238e668afb07c42be82269cd30eac2af8e67881e0f0a732c7290e611bbe3b086ee9cc716246d8853f8a7e17e2247c48f0917122c2774e178bc214fc31944a5875a101c70b44a3894613b42524d7388c20eda2bcc4df0796136a23dc3ab1ae50f262bc847b07911aee3c786ba8d930034004818885db1e1c36442e985da0d141744e618a320f2c24e4dcb80ce372a0c8c35906c62cda0c6c191002a063272fc3130c7939760fb80410425396e1bc850b1bdd18f6191831f13cd18de31e85310c6d396600d80c11af9395e3d286f78f1a1bda72ac56d0435394e05180d89ca30d0c727c51703d5393607b8024831704940c54e4b8a5a14be29785f89adb35b41504e49897e266a6f9cdf31c791dfe38b877e9c8f18546d84e458146040a32cc51909dd195632a85390cb1364e6c984ee846707e42c882329c8713fc6fc4dd78712375a720c4e9087138fe28a84389c7b14740f44e3b8a0237e238ac7b706821c9438a470f8f2e1c3a6e9c38d1ba538e61c485f89c6f145c2934e3583f6099c0124e3387120e82718c0ed023138be00b85489c5b15f41e3c3a5078d38ae023815a9c5304b4245845e9c4f145421d4e2580aa37d2711c62d0c5625a2710c72f0e791eae3d587ad0e89387e13282aa960f18b43158b069c3b119c70dc7a30e931e5c3a44e198756104470bc03d0785385602383c29c2716042d84e118c3218ca707c31106422eb2706c37707251e7e27e8e0d0d4b1e7c35287650a41383627e86749c170d5c1ca4e098c921e563d1866d0d4f1a9c3ca4e0789ea19d2702c3a307691cbe3cc872e9c07327465a823b1945380602b80949bff016c21d4dfd9bee18ca6fdc3a30a9a0fc41da4df98a2a149a6fbc61709dd37d613280a7020537ce092815a9bdf37bc2904df186fe05ac0f04de786ee379a6f7c3970d331da43b5872082c712046e186e282bb148423181c8813b0574006816281370274004809a8d2f001c34c86969bdb1a0c6f5cd610ec51b3e3cb86ce9bd3161c1184de786b20e5a6f2c125031d1bb63cd86ec9bc711845034127824e0d3a6ecc20b00491b7e6ec86de9bc3178c1584ddf8b2208c26eec1f90465376e09581889bb31eb43b14dd784ca0ac26eac32b1b51374e28e810103d537460fc85930465373e39686c38f0e1b0a3c1c78f0f05373630a86328e1313fc21546ad8d5a1c22394c79b0e51372e2c982308e9f1eb43a74dc98daa1d9237ac7a10de9371e6b487649b8b1d3c3d6879c8eab1dac3aa4dc38d4e1d4a6e0c5031b7f0dac0eb4dbd86d2367a6a9c5031aa536ee316835f0cf136e62de85e09b6f1c1c3cb87a299bb09941564cc18b0616ba332c64719b9198e29686528b6f16dc3318665198116de661866719a916d62da852d0b6d19a66638cd90cd2336a6dac39b0f4d36ce05585c51b3d36c62c486528f1701ac5fd46a98d521e2a6c4c3611b1136be6b0879c9b5b1ebc6d5cd691b3936a61b483a09b3b0d746ce4da786560e826d2c3271ab5368e06981d69b4307ec0fe834e9b3f099414846af8d5e1c2c17f4d9d89fa18b433c4d7786ea35da6cdc71b0dab1e8436a4d999b020e4a6cbc32f19593656104836d0515364e09681e88e0b1e843824d91875e13ba6c7c4af08a611aa6c6c4530901362e2e6827e9b1313f42e6867a9b0f09941b6834e9b0b13f40e44d83862e18b41c986771b0335a438d4d7f86de054c0ea4d7d83ae074c1b7815e9af70ddc1ba8b6e9af3087c6514d77856e0bfa6bac4fd0cf135ce2b483c29ae3037c62e4d6f8f6e1dbe1c987238d5a1c8a34ac6950ede14aa6b6c6830f661bf63c686fc8df31eb437c4d6b824a00926b4c7a10f3d359e38c8d658f5a1b7a6b1c7b50dcf1dac3734d618f5a1eaa6afc0ab052135761928d5b86ce0e826acc36d0519355e1cb8d558f561eb438c4d5381ae0dc40eb46db86ae0e5c05787210d57072c1cdc6ab0db50e661cd83370731354627b83570391353e285837903c1) (q (ReplayFast.packedGroup 6 0x6040f34f9d8a3606040f44f9b89ee3e4a7ccc4f71f26372429046df81a6076219dc1e305031b7c290427d85020cec13e4f979ac235941c38f6903c6178c06d84409f2b14642204f9386c202bc0e5407780ee04627c8c48d08753e3e38d83929f1b0d5413f4db79b6e0b52159c08b02350abe159834b055d3d961b78f649f1702ac0894f8989a638ea7c3c56104353c463408ee7062e3c427c2c6451ea13e0e3a88f819ad23bb27bfc5011afd3d5631683630b9a19dc3d187a50e0e1bdc7aa4f7d9aaa1a027bdc0cd03a53de62f1821d07120ab27bbc4f51b753dd631882d29ee7116c0974f718712369a7b7c3d508753db602f822a9ed7372c21e4f4f9e9e1e8a7b4c3870a221a0a7b3c70705a13d960a981d09ec7159c10b460389fa1734301867a9e1f04c47874f618712369229fc5390a7d1c5632382b70e2a1a027afc61b08bd3d7625f8a069eb71e546ba4f598cda3b9c3404de181b6378210ac56704293d5e3d887a31dba138433d4f55840209ec19f82d08d53179c33f460384c21e743d286f90dee1aa414f827b0476180a7a9c0cd1b8109fe130827e9ea3114c25784809e9f1d242354f4d8d3e1d5a2eac5db0baa15227a5c08102353c862868f209e9319147a3c37b0d013d163d48eec9e871d542404f418a123b7278cc371019607440a5815100ea022c71a8f188f57114c257864508d61eac3404ed78a1e0e1c3228ed71dd93cfe27f85269e77031c79d431386260e4a79ec5e70d053cee05d80249e7303a40544f3788563cd62b287328e9b366433c46ad8d5a1d32799c2b71e6318c478b4f2f8a223b7276ac4f90cda3b5433c4f2d9b0219ea795c0cf02353ca62cc866e9e4f087417e4f1786be3c5a792c58d04593c7e1b88f1e9e471b743a64f218c8a1a0278fc5011da13c7625f8a829e33032c78c4f1b8f3a36ea78cc1d105220a2c0a8856704313c5e16987071e2b1e8c33c4f1386ca13f42e2867a9e2318bc3364f0f8c460b9a786c21f05f93c2e09881d4976f191c5db4f0989a637e2783c05f0049073e22f81ce9e0b35d43158a069e073b7431587af1ad2381a780c3110c8e3b7431584c71dd13bfe2ee80cf05213bf627c8dba9db30e3476c4efb870e1a0477ccd6303c53bde09d81c89deb1ebc779cd691b753bc62f18b7701b6375a777c4f90c5619e2776c62b1ae93bae6d786789dd319b4773c6a70f613b9639a87b49dc71d242334ee18a023a4276fc64f0d013b761c086470d013b6e0a281cc9db303bc7274ed79b5e1a0276ac6a70f451d563aa87b49da71e8c35386709da3032c0eb4ecf8daa1b32766c04504253b2e2808dbe9d9314040eb4da3881a368a0e7c03f02c2073c2774d6b80ba35aa154c05f05513b1e020811a876f11941db45bf80be16fa762c041042d15c628d81ea8497092c10c454f8ae20fb4014854f0efd17062e0826c8eff1dfc037456d8ada0124399448d891a121c2774ec385060d3a6f4c04708f51df61258de88d6b15742d746938ab238122c9c4090b6508be2c9822e81671a4c35a80b2840b08143be4d9f86da367a760c0cf08593afe0be812e9d7b0e246ae4ce98b0233a275dc56d04313ae61b483a106960a4275bc7150cfd3ad62b682169d67015c0d680929d63146421f4eaf8a321272102c6ed04093ab60a98eab86de3aa628181d48d23147c3484ea58bba18323b9ce4108550aa6154858d1bb916fe1548772850f0a1c2df8ea48e5f148438987648a53113439f873d0e521cbc2944ea78b823a96052826c805f3a84017476987161da2751c5810ab618142d84983896a12fc4c14ea18e82113274fc6d51aa13a761a381d69d370674179847713f13a663978e2c9d2f13fc2144dfb813200dc08b402f805e37ea1dbc557076d3a564df8b1b02da2a7234dc69b01c93a4e2af8e189d230dac0ea4e8f8716079272fc2bb025d33a630485ae8eef1ddc67446bb8a06074a34dc6bb0d351d063a0872a9c43145c0f34697813e1a5a70ac565085d1e6601e805b0f31368e02d875e9b17157c3994d77861e0c6c5634d738a3a079a294c5291c0933b602b818e8f5b1c641ca454d8f5a1534018877d0e520eda66fc4b5099a28223d6c54d0b3d1e862c583d68f330f5c29687328f2f3884227478f89da10ea3c6c0b900491e1e280836f03ad1dee28081d28ef318242da477799da08fc66f47758a2a10fa3b9c58d045d1dae36180068ed314740f547618b260f5a3afc58507ad057627b815c8cd30eac70a45918b22194a1dac3a3076916de1b18d8a879316dc334405380a60f223aec38f1cbd1d6e2818da2840f07bc103420383de080a102c1ef04090ece1d183b287730e8c1dc4759860635da392c3f51ae51ba639286e88dbb1c9436e47358ed61cd23a5c76b0ed11c5e3b5874a8da31dac36842b98e2e0ae2350c7170d411ade38b86b68d671c5c35946a38ec21a8a34fc7610d3d1afe3c686be8aff1e5c2bf47078f2e1c1a389c7a10e250d063d083408e6f1eb439b470b8f5a1c2a34ec7870d391bfe3c786fe8e831e3c3a046938f321a4a2bfc77b0afd14ae3bc852a8eaf1ddc29547438eea14aa39dc7730a55139e3af84e68e731d6c27347378eae139a39ac75d09cd1c4e3ac84e688af1d0c22b44218e761082380c73708411bfe39a84208d471ce421043418e260d0215cc70105711a7637f82b8806b) (ReplayFast.packedGroup 6 0x1ec8718ae5205235c2871c8e311ce424a870c36d07422c546bc8bb2a1bf18cc17550dd8a3210e2867cf95219d436e02a90d50125436609882e29e8b0d946c286dd1e89435e02a809721ab002c08150bfa17e2b0a869c6c900ae024a868c45f09dd433e5ba8b851586433628783871dbe05dc84150cba19608fc11e8c04a19732a41248bf89d6f0e1479042f186fa0bc414b8eb6a17f087c85f50938a3a07a484981eaa16f0e0c85b50c986222812863c03705151a1631f86849ac709941558cdd01b6178c6b18fc4a18b0c3c82d46cd8e8e1b32861c38b074108c61588231055543061158f6d00c6079285fc30f194942f612e82570467016411950bb871e1a3285cc13105d542de2f390211ac7358c7b450b588c619e2859c6e70f6a3cba858c6c91d6542be0b582fea15b36541a682e2a15714446f850a99e4a37447b68f94a14f035c852c503085d428e3c7849ea1430dd41858394a13f05ac64541c58262071284ec2bb024a0b8a84dc3590cf1426655a90211665425e1a482bb212b39340f5508b8bc6422a0e2c0ab038939b673690208d53191c3544299853219fa849c17b1c993e362ee828e84d709ac2e1471f8e3e3e32848c3cb0831077606f81dca11f02bc6274b59826207240e284fb015e2d62846c0710859422e06d843ea1132c0c06f8aa2a10f06c40f44af7956a2bdc8048a2ca10b0f2c21e5075a0ea2d1a1e8c18307a2128a841cd6303c1420628e85f321012d765ae8a8ea103040421f507f83fa0bd26f0cf691bc23f1283ecdb51f95367e6b486d509fa3f2c33d80ab0b8a367a83dc4e9085d41e631186791aea138476e8a74a0ef09a41a741dd9aca1be40ee8710a0eb3cbc55a50218a224082839cfed053d41c62f1860ca0df3fdc3b7429382fe0a4a819c35920660e5a836c055012d41ae06b81d0a0d328b406f8a5a96bb402c5ae5067956a402c51650659666402c52d5055a0aa2d1a726c0fd1c99418e1048256a0c313f433d4299867e0a6417e505f8706078a82ecd690cf539ee07f8e7a9b0f0aec6c340fb89fa0d9482c81c881eb03ec07a4ed58c56131c76a46df82ae1b7a82dcc5f1eda329282ccdb51ae9415e37b86d8a0ab402c53a50538c660b92828c63305cd413e0a781570049413631982e8a0970c8418689fa9b37366c1cb50499ace0e5a2b7cd6703c515362b784650a99411e7d481e89cef00fc73b40f581ea0092822c14d0049410e0f48d93031d011617282e7008a085a368c6d10e410bd615d802483bb0a7417a81dca07b40f43695041a0161b743d48eed17a140fe1b184fd201636d433d503d9aca078a81dc14f004940e62288480a06f0ab481782b0a06b010472950338e3640c66b48fe29bbf017c6ef502f80be01ca816cd9b073140ae627810718b940a66fa8e451b29409e0518d94a04b0af41a7502387560eb420b502181be078a80fc17703b9195e298852d0cad40561b690149f833f046f8461b8c36152280ec21f20372fec651901980b208aa80bc33f053d09b6053826ca02b0a34809c2d7069d404613485c2a01f0dc406b8290a01b05dc28781e0868b0db4104834505d5402e27e8f92a013362427e8db51f25401e2f785f10a913ff61b781d49e330f2c2514de39fe63c622cfc3f71bc515ce2b9859e9e0714247814e598016396279ec3851e7936362838d8c9eab0c6c7aa4ef786ba3bda2a7c2470a9d337e2648cde88af0ea422b42b983ea0ae234ec1f50d391bfe1d386fe88430e9c21046a3874e1a8a380c3a70e013f862888ffc9dbf0e0476f4fcb86ca3f82349c4ff085d00ce01986928b1316247e543b780620eda768c3711da1092e2b0824a9c9f0e2c7274d8386b2360a0f6c51d03d9086e2b3821a9d6b012475a476180ce1d8272ac0491ca9400e1c38d651ac2400a802c38b1f39400e2888ffd03c218fc0b284a0a00313dc1ae84cd0a4237247d54fff8f521c8c6f34ffd870e1a02787c36509fa1b546b481c91e1e35d27fdc4f9027a0d940e44edf8a1a3b7a7fcc50d06f619147be8fee9fef14446b28d6103c20bcc34041ed871a04040f6458f8b1e125c1eb4ff58a12148270ace1508553fce0658f649fe3141c27b85209fdf0c841cc416382c607827f6cd610cfe0bdc3884feb86960d0c146476b813e00b43b54fe98a1e05b40f04fe78a3a3f9607881ea9bd714846f586809b1b12ac6c64345869a0d14104828c9e0f0ab415880a31e0d3f8e1ac8eee9fc313f40e54fdf8bba0a42144c289087d3f760238f349fb7140c0eb4fd98ada10b27ebc4bf17910a2672280610871086e0208289043506a602b81250352063a7eac32b04a93f4e04a80970372095a717c0191c5d3f4630285f89bc706846f14fcf8c16385a7e6cfcd123204f44974fcd828a04fc4884fcb8b7a181c2fc4fc980823f227ddc55b1f75001600281789f93159c14482169f8f010c2144fc58a22078a2cfc54b0482167a7e1c4fd06ca19ea7e0cd67072908be033822e8e3f1bdc38f4fbf8a223cbc6b18df08ed71dac0a44fbd875a10e27ddc60b0b613ee601e842a9df7144477d454f8096153a7dbc20f05153ed62c284389d433a847024fb38a160cea7d8c08f0b5a106a7d7c37907293eb62e985d90a913eae27b8ef69f5306140c380249f4f142427b87129f4b137c2514fa3875610a27d0c5091e8237ac2904f9f8a36))) (q (q (ReplayFast.packedGroup 6 0x7741b38a5b21862bda0eec36721862d640ee899f145a3efc53a41dd86ce430c5ac8a5b070a0d9c0138a4d06c609840ee8a2d20d2408437086e50dea0d0437e82b5053a0b9410e81ff04f209ec05585c5085a3ad42b680910b5a096a5acd0bb16b139b636a871b044b0dec1cb4223844a088c7a64e2d80ba062236cc6d30db21bdc13c81ff05ca0ad41c287109b0f0c8c03581a685330df46b0870b05321c425acc02716b241045a84b5986ce38b486181dd070a39b41308b59056a09841b087110da6402a5acc0af06c2009c17282e703fe361c5ac4e6d804e358a716c02720ca1b743d48eed170107760ee868c9c1336041cb4d9f9c8a00247294d5b870a179c1504c67827a3d1260dc38b1ab512063248453095e05dc24041dd86ce430c0ee4b6187361ed257bc02716c20e1457b8c1b216e2a4a5b0cab5216e2d8260bd059201507766338623004e0e146328d6303ba305c51641dd86c609840ee90210f3a1b9c3da90789b0f415c13c4d63a1321b9c3da907498cf188c0138c6699ff0e2c6d24c6b843e4312122c24519fd319e52d905920c9306e736900a982f41648334c0b982e302c1228c1a97fb432c661905b04822ff2632d05515b61b4c1c28c639aca4082630d0cb17fa32941208cc298bf13943a3846a82c7143c0b14bf39d9e069a58ec4fb16392f9e0bf8d72964b13ec1ab8b1d827a0722581c0df11c52b966b08f2e91cf191c33646a986fa1aa2101cbfb040601ac4f1428586da0b5c14242df86da083c8634229861e0c8c4fd4027804e08a485d8389071a2b945d98f2f05be1eba3c5c0bf01511afe2f982ae8b1b0d946c242298d1a009c1ce8228845b2dd45618fbf13c508a634480270b1a37441c5834b06da04141168209051a182c303825d045210f2116c0270b1a0e2c80c822c8b1b009c1a5836d0d121634104828d0c16095a2c6c689004e0e2c1b9834b06da16345ba8b0f15b6037c81086e10dca1b5435f88e70f16054c0e88cad194602ac11e810c8f172c3c1a5836d13f601ac3c5810c91cf29d43c58fca8b1b009c1c5858c8bab175443ac5c30a911e2e0558fde8b1b1634844830f1959163647388e3217d08a602a9028804f009c2c685f3004e42ec1148bb3164a2b94288838704ca0ac406d90b303c51bae22981628b1b08a434742df90ea354c53f4233870e14448418f68845308a41198b0303f2009c132836d04de2f9c29d858d1b0e3c1c14582df03a108a65928233064a0c9c581802704ca04145f3858d0452375c37580db0dda1e2c58e89b297cf009c119832504ca2a8c81b4b259ba6009a375c36d05e61baa590c64517852c761c38fc50dc21b9c3da88751e5e29d2581c02719ba2a8e2f98688913b0e1c6b1487586ca367a375cfb7012508ce6d480278466009c346821d064e0c9480c822b1eda018c86086eb16051bb655189c51f7e2c3a375d01b18ba422406f806b1365009e013868c850b0a141a7402784660c9419380270dd61bb443a8b7513c6427c5614875913a015462e908901be35e456d46ed80ae017437646eb86da0c94193810510ea2c74375828b1bea40aa375c1051c8a0bcc3758b0396062dd44f18ac300d605ac5f94b1d864e0c9443a8105041e024c5f3889d84062714587909f154521d608286c90312024c00d81030ddb2f9c375c20321123172013c0270afb14740d042039af21e2c4fd41a183d201740f5402784660c9443a836d064e041444e8027040609bc6d0834f1c6a053c0e8857d04de21d40d0426f86da055c06881d08343099c082836d040e38d47d4814f09b6328c5fd8c9d18e232cc11c81a11389081e04982f300720742101c36d04660b7c76181d0804f38f4590889d04660c9443a836d064e0c0413782c3040e36841a786ed001a009c101818e8b0f191c2c3420399462fec64e823904062714375806d1d322c741e58cb08ddb099c1b68e351f52049417586230dd91cc63ce8d611dbd1bb66518bfb18e2327411c89c5161e28ec59281a11c1235d2103c26f0586041404d809307b20034013803d031e0f2c6518c9d195e32c471685590e621bb41034c599946317414d8cb897cf2c0c3c589e2964304141198325064e083c049889d06da0d3c141810b97f6042c627489d84660c941b68327020a07f41a682bb05ae0a2c44e857d8afa079244ec875031e146c0f580a3164121d644e88d31af221d2590c0d50049161e76a8b2085e700dc049422d845e08741168f251d0608ac7b6858700c6433c1798be701be2b6c7ca830f15e6192468942f3961e422462d905b05e631ba5f3cbe720b609246354b7d80ae0622178cdf51c8a0a42177c2ef05e12c56587908911cf2a8c471c6471df509361e590dc846742ec58a820921c20db41d08b7d046609742c38ddd00be018c0f28d7115c908ce1b683a117662c5410490e116fa238c473810500b208cc502824d15ca40a406f816b18b242740c4424d9c7a317c104836d213a33b428d824d03d5317e104836d007200dc856424d9f5238d48134233a1c201641198b15049a37441b683a117662df4082808501222f348718ae52052037c6308c6718ca317c17983e918b206bc6314b15a1c20db41d08b15195a0874116901b0b0e092465a50e186da0e845d9836d0742438450283111959439601b8094a1c30db41d08b7d21c2082412a8105010a) (ReplayFast.packedGroup 6 0x3c6e8518f1a8af7140c0a8857a9dcf35bc76f466f8d523b9c33750ad830601540df50478a36411a835c37120d542ae0318dda9c7b0e2c71e5021870a4082832c13b20c942662e690988eb305943ac457b81a6074a2bbc5770af619fa851c35f20cd427e22c84ee97cf39345f38024a13b09841ad8340a13318b433b500f8bba403a6dcc2b7060a42ba5acc38716b23c822fccdb90b7a17e2783c51d1b42140c3ad8d931e0d36ae1ae8daaa12f007400b8102a12b18dc65d508f8b8a0a3a844c62b1745187e30f845b0581420e1818e829eeb0e241b48f74a0f33554797501ba0f2406c5cb5079862e0c1c5d94b5d870e2d72168c2b705a141d6274843e8b830dec2e0507388ba18823b7c76f0d0537866b28d611bc13c5e31884f9027e3c5a834c35320a9419e15b82989f8f0d5c7e35065827e2a2a6daceb31b6a3bf23b7c3650edd416e105808504b91dbe3d787b7054e1dba82cc1f703f2095a82bc20b01aa0a3a2fcc52d0bf1369e1c58da69b0b1e74369835d1b0a0b246ba42998c8e0a62599c4fd16653ee67dc8718a0ab0dec166504b8e3241066b08f209e4f191c793427384e61c42793c381060e0adc2888fe11df61c543d880db04be1c3c79382aaa077036c77d501d8f5e3c8280dc30d171940666b08f3ca01b02746384ff789c241727e3c37b1b5736ac38d82cd862e0e52153c3650599029615380a49f8b0de41cb42198ac208627dccd6500ad3dd61328db30f5e1b846f04f6b8dba1ea46dd4f319b3a36bc7904ef98bfa19ea769c5c508592cce5998d9c859b1b546b48d85059a35d275dc1451ee93ace1ae84fb028a072274dc4fd028a3cc2741c375072936ce1b284fd0daa35a46d94de1870e3782336c2b70f5e1ec4382870f0d4e0b4c17f819b0cd9395e1bf900c9c6718b460b4db39f9636cc33d4e0189fa358e77a8f2e98cb1b540e44bf980923aea5bac55d0c692cce3d3839b1ded0106020803f05c52c863238b20821304245fd4b0f95ee1c6213dc35504f5271600f801101b11bb6288838703c11afe1c38ff680af0e1c7e2402780ae374c01343b597f22dd216dc44b00760b8a13ac3d9006508b60a9820d1ec908a611484cf098e2f6a114ca110986282a103cae50f39009e3468b330602009c1938325040e08a45a38bc7161e27ec5df83630b322714777422984522cca103c325064e0d9c02b8027020a0ed4114827517f608b4103805900aa1afa116c27517f6041453a82db211d08a6013832700ae0ed41b1832507120c0411689b304522bba116c6ed18ca28441168e9a98cb04140b5806b191642c45fd4bf9a09643225fbc6c91c012dd68258bb296bb0e546b390aa96671a3402b8b1586ce38ca57dc5f3087d2716263862b1da509c613886768dd7146485142af8bc6036c15745f59ed60aba2e0cd6f0d05161e22d81888a9b0d8c2e685b71cae19da29bcf69070e144477c444b85c615ac10b43b593a62ad47df8b4685f317d42fb8548856b14dc2f0422d9ac208b4158c5e31ed108b61bf8d651ac23f1410180db0e22097c1584203870214447f082f903c1077601f804105d104366028bf904762fda02bc05706ce1a3202bc0570d19029605385c080af015c01381dd06020c9c19280a50716043427481a1045608b40348202845b015c052802703ba0c9c192810d09d2313c1c581e9020a2fec344809b1d6617ec1ec803b007a32746578559076a1d04225410d989e075c08682b5015e267c0358a3a821b0e2c0828bfb1c7a3ee475940a583ba0c9c013810d1ac608b40578e831b8231947df8a2c80af02ac58a80a50d1a13a480c802703ba0c0408283250716015c0d0822b04072fec10182b5138a2c3c1b18586814b029434642db85e600dc00980d8814b02ac58a80a51ffa055c0a7838b1b423c1a15ac9d300d62bea052c10501562c5480c81dd064a0e2c02b8bfb014a09d64fd806b161d029601381dd020a02ac58a9019064a0e2c02b8bfb16662dd413086890bf636841c280a505b20b6c16b8c711976327413a86070c16109465c8cb5195e0fcc123854c84eb009c0ee82d7193a0ad465b86eb0a3609d432a8711197a1b4c3248b5c814b009c082834f014a0364004803f008208ac1758ca30c46406a02bce3d00ae0bca5bac38b168e2bec8608d789667077418080271666278c5ba83630c8e3b545c046eb9b223f1c3754b158d1a04360ee8327064a08b458a8e8300d6043480e8adaa04f131c5f0471f8e3e3b1236fc50306de1b7a6b1cd631665406e10f8c17147540660ee8fdf864e1a327dbca0509762f523aac75508f93d3622d84ee9e0f14746c890949d8b0d541cb46cf8dc61b3c0d24e5986de140c756875b1cb23b12767c2e70ad637f2762d03b1ff908362b58ec505c507760ee820d0d1a0dbc861420d8d1208343464ec381b6178c7584e9b8f3a3bba114c6471da9083676181dd020a32b41148b151d3614642818dc11b220a2476784ef0be2116435e81f7041a401a74dc655031a136c65e8c8b1d3632ca6b1c3851ac53b3e30482889d873ab40ee456b85c615ac17346eb8a3a425a258c50f09621baa74cc2730681159e17285670089318e1b18eee8d7b095c12e80591bb9043606f838518c62c5435e806b02193a0e4fd8b0313652d663da86e71fd12bde6b08fe083bb077434646e5870a1be483941dd96b2)) (q (ReplayFast.packedGroup 6 0x335465383ff0492090410240a78092147c05381dd06521a341b38da71ee23ab46ae8d9f001643d4306825b1e6a37343b94a1b88b633c23cfc3550449077605380490a3e1a343cf81dc9307142429087630eca359436a8a1b00ae07241b08a9483bb13d4193836701b636940ee837307160e2408589831f6631aa4c1d0e321ba260a608c42f19c2390250dc0571435253e25f89528f3f0c9c6bf815321ce390236fcc112166111410240458c660112053c0a70092147c36f868d06ce35741a4838b0712002c00d879f03ba056c87a856b04b614e402f8ddc8f3f002c6e085031c8a09ac02f825a8dbf029c28f86df0d1a0d9c1d0834907160e24005801b21ed1b7e053851f0092137c1b786df0a0609ac0eb860d1f92109434683a107160e241448e2d1eda14642198c8e83bb0774729455d8aba1584172459f89e63e822c3c51900be377c854849d094604042c340a78f3e146421c80a70092147c26f8cb321c6042c7298043007e31c45fd859f195d029e3cf8519014e10e2476c9531e06253a053d0c5073a029c051879f00c214647de851f0092137c65988ed209e3aaa3cfc0490e2f337c2e9c51f0ae7137c659426b8c16362c21440498a3e01242d6826b04121e7a2a5c54b140212dc5e7454b898212ac501450586f63822151cdc70cf1081666a8c0319ae329c64f854b0ae600a4102426d8e2e1c82135c0490b5a18342e2851f04da390420d841d095243141b38325084a10e4126850509b635fc27a8da502160d2413585211e1e1d92136c0490b5a18341d683cd218a0d9c1928c0d04b6174c7d68dcd204a0a8c1364dcd871237423cfc25d064a1a32024c0491d4a4314024836d0f3e39043058e811b9a0e741c482f100ba0934214840f037e39f26e6c51f1b4a373287ec64714e541b625a84bf15d9071e29087630eca359436a8057038e37ae7d08a229463129c31f8a3085eb0db407e838b1c6a0bd2518c5091bd63bec1c28381157501263cf851f20da012420d841d1d6a12a427a868d06ce43f412684db064e36941a483890ace3db451850fd8c1a0126024906d1ca61e7c720860b085d0aee22581bb0576064a836c79f1c82147c6bf8dcd849a169e26d8e7c8b43380c859426b926a3c0c49840498f3e01241de841a8093147c3cf800f0022182c2d085a720da09ac2a482bd0d1a0d9c87e840f008e012417582e30c2e37341938e611cf943f628f879f20da1a341c484191b4a43ee12684daa0db3a040054a318c4608fc51850459f42253a518c5090a421d8c3b28d611ad235d45188eb7147130662848dea8f3f41148368433218a0c9c60c85c50c1636941c583890512042c6e58c610f3d30661b3832721aa0f2c03083ad0c1a102419381c11832317287cc4f709e624d287bc15b0895423615d908ca1a341cc2a450c58a3e1a32750c5531d4142ce494891518ce254a846c2bd21a141b6030851f06de41140a981d10d1a36941c583891c89411628f85791d7d3c761b7907f05ce0b940fb904e9d7f0f2c73ec9bb19650b662818428814f0dbc03083ad03a20b641a78da1014e413a683c3871f65341673e849c981b07dc6064cf581920092678c2bb1d7d33966598cb517f6328c12089be8017002c004810299c713344cc4ce1a11a183262ec1c1037e05340c948ed899212fc4764c1389923c72605c08f0231170e01f90448b470d2c1a183490c1a170c2d185a90ebe116c22c8549001e431460590d4981b07e412a49bb899a26ea49dc05b0076025a084c10918b91e7e871893b12a61e7c49442818a160a040f04c0b8652056a4ddc4b521650b7601d906c84930b74809424393760c344de423f848608fc606823b048e302a11fc243049208fc6054c0d981a090467042439826338c11b82431815338e68282391859304e6788ce5047a304a60cc155029a3932608ccf5182208ec1238c18982330441208ce299eb33d462082391a0d26fe26684c9137d43d630585a90e6610b2879c3d70a72117a878c18109aa127a3cfc50b0c561e7a877c237193943b627a909aa1d7395c4b750e986de0bd66d082f5069d439e0e081bb09261362831c32920c5438e4c18e11879625fe25f84c912fd077602081dd1c22158c2ae860ca1c314e42968632a1ab07dc867c1fd20a5432e2ee90a6a193133425f89ae9c130d64704909a98d724fc4a18c6b12753f6e0668fdaa0a7151c29a9052a18b07dc2a3853521bd430e7f183591b31430625f89489d2b133474a50bf87063eca7ebc4c91fad323e66f8c8ea177085c86f4e95897e2802647cc8f199633547018cd107be3a5230ac2e70c2a15aa859c4bf141d4146186891a8ad715ac82850b1862225ba847c363165941861b18ed49f3f03c47cf501986f635bc79046398a8a14cc31c46f38de609fa709c08b0231180e2f383610c05085675a82151cba10b2379d0190de514be70985810a5d36e61b286d51ad23f2c83080ab211d1c366dc82b7213a1c327f2c51d07163f92857cdaf0cf5428e15b909ca12f397476681d0a11318b4844401fa12e007c2a44ca580aa435404a4c8d994a0bec6464e2d803638b2717c0d102a207420d6c1ad03d1024e01d80928037006c00a81028c37364430d84ee803f38bc00f8102a02f10d420b42c184ae095404885ae825704ac30e82c09db70d7427d8eda9e1b087c18790171e19) (ReplayFast.packedGroup 6 0x280220fc38116d909ae1ab8568838f147c34680230236033c0e342698eca3fd20e3c26904d618240e383250046046407480ed023602ac7f280410192107c12689ba883f12a466f85190ad63ef429a855f004a116c33442698046046408d80db01563f9413484f50eca341c36a891f0e2e37aa135c1c7064a008c08c80f31eda036c08d839d1fca0d9c020826b0c1a10d475390131c0610ca19dc41b09bd09ae7e48e0309ea0cec212826a841b03c408c41c78046071c067820c84d712a420f89be838f071c304826b04b60aa436f426b838e17cc30480410046157408c80f1086a10dc2df8c6109ea09ac2b945638a1237b4290455d838e17cc304804100463f9408c80db086a16fc5fe843389ea0cec135c4a9083a26fa0e3d0c500460d9c36f826b0c16071c219811b07420d246e6825b0ace158c2138dfc838f09ac30580230dbe03cc06d8fe510ea010420e811b084a10e428c8cdf038e2a52135c8750082253c75f80231ea618344a785850dbe10cc1d680e901da3f941b3887500820f5c13580ab01920e8483f855d0b66168c39986699966432480186d31f96338c1fe83ef17fd09ae3068c11085a30342d4866904d615b4171494f90ea010421c85191cf923d61728de905c523b61b1867890eb010428f88748677142469f8387067521d687d84de8e2f0d840e545738a1214843b1876d1f2e1c8c2b9420d8236008a024cb611aa1010602486090dbe010419480458552096a020c51f1fbe012401186070a3e010434680cf1d71010636f802301d203b428f868d06ce369408d8349008208340a690d5004a151429980448dbf046401144b3896623d425588f08c2f0d6482e44b3896612f447f4615897e28a2024c51f00921a322b5c5191f6a16ca2b4c39103950aee0a68a1a8093008c1b383271fca046c08c80a301da01240e08c5d21aa33842e1404986ce008c08d832707420d24020811901da0d2c0518fe51ec2147c77f90d50092377415d851909aa3ef421c85c321cd0aee26c85690c16109412d841b05760eb42e145698c1a103c2048e41085109a6284823d89ea1482117cc2119fa08f46864049a1aa14e429d85c30ad5008e11785f304d2012401185e3095213d408485090a421d8c6b085688bab142c29087631ac23da22e9c0df217d168633d87a70e963fd22c3c3791fd10d367878fcb069a357a117c22f04d2008c28f8579087908be28f8fdf045d0af61bc8e0a845f147c34682bd045e096c01183670742373421e422f8a3e1a3415e82690952008c58a843d045e318427a8109208915ce54b8de71535101606f905e857b09a4011851f09da102475884d884d3008c1348609021215cc659426984d2101415e457392fe438c20e42698046161c2b984ed04d217cc8628325064e3c946724587804604248718cb28ae71074276c6090879110628c849e880b06fc0248023087a01947588c5c85eb13b422042e780ca0f5a16bc0130012036215eccb300463ac44dd428392a20c8448a426b869a0af443a4269804610f4134860b218a0c9c1928dcb1d7e3392134c26900464314193843f0a32337c2b942698c1a1014011843f09d210a2108c54904d217520e3cc6b185e323c62040f78a123d1a052c34906860b92024c51d0046147c0f5838b0d19008e052836d009210dc2f785f1086a17cc304860701b617ec86290a709ea008c1d08eb906920d2c1c580ab051a006c178821100ba007c07b81bb037e04c42548509038d03de1b68e7705ce185476786170846129c20d87168047429c1b68437086a036c28f8327073a0c9415480231c5a03dc26f85d30b0e0b5c108810b003e0a0c81240f789ea0db4102851f083a077425484db08b228c2011c325064e0b0c28f80fd03d203dc26f802304d6380c4df86de8047008c476818e81ef03dc20e841b09b60eac1de818505e915a67b48683089724fc1be8942840b07dc66b40a5814a012421b85f30c12181c06d90c506ce0e8415483490716096c630800b089604c410284f51b3e260c085894e840b0b642818eb505ca15a46fe41dd88360eac1dd8548814b081402480a50bde17c421a85f30c12181c2fd90c506ce0c9c1ce83250552409400f81dd1b3e042c2168eb50b41077628f82d91d6a0eec26f81dc840b03f407b8049014a10d430486070bf6147c8628367064e0e74192902505523c1c6d384df040a07762c381dc9b4f106c1d583bd077637cc83f90ba9a7f3e8454c4a9589ea2a5485f8fa115a9338628c8fbc923f3e84555458799be26fc2c38e0285c33e844a142d78992133448f426b842209aa142cbfb196a0904651426b86da03dc0fb820f05ae0b847d48e4d20ee195486840a79c823e8a024c0a706da01248628ce1050a03fc1354ce19d4a177428e80f701fa0e2c0f48fbd0872357469f80d519c109ae75285dd00160bc413580611c8123b61d785450a76194c24e45738a3e0c9c2b94285814e4314024851f050a36a41c48cdd064e0c946e584df0b0e1c5a142c0a71bea43141b682f1205239142e2860b1eda042c14588ed18c20e741424d3f8ebe16147d485350b6534de1d785450a76194c2534cf186ae072a635cc6b1a7e0f846a24cd783f60a32653c6d50e36327e1bd8394991f0f7c61b4c6b87da0fe469b4a959f422dba112c359044908162b682d9206a10b20eec2c31806)))) (q (q (ReplayFast.packedGroup 6 0x10f216cc8fb09ea234a122c8fb11a60044218824484d313347d0424589ea1f8c2668fa108c220a211bc31d0ce1085e3bb8cfb046e0912053c4b51f31004629d8533075a00442a283ab014e09a416c808d083213541f787dd0c66194410b82eb11960ebe6f68d2e85d70d9c41c82ea85b309a405388210a8214ec29983ad0a8a0eac16c8ed30a060dac0ea8867036a106c2d88f71084d0b6641083ab075a0b644e2877285b3029c13488fb11a60ebc1d5850306d60b646bf81d5026220841d68ded082e22c41268e8109ea22d442783870acd105e6f685c510420d6c20b84f50cfa09343d388ff0e961eaa20bcded0a66151431d83ad075612fc66c860b036a106a1d7c269014e23ec469882109ea118440d850306d635fc44381d510f63bf409886310f461d246c7824d111109a647d88d304d2105c3e483af0892223a1d7c41704d2029c47d88d3075613d428484611036140c16c842b0b8a0ebc25485210eca35a4703862b110d105e47d88d304d23d4c40d84f70fd6029c41083ad049a3a0421e88891096036c25b8d06875f0eb400c83ab082e10642d682f284d320841d68e41075610a42e280a704d223ec46983af1f2212a427a83630b410ebe41083ad1d02029c126881084d309a43f1826911f6234c48284490f7909a605388fb11a620841d6844904d224141268e810fae2d643e142698bf60ebc0538ed3015620841d683ab04d212cc20c426991f6234c41083ad09520934740843d01b609a427b883f16b22052134c2690e2e341c40a42698daa09a2213cd5f08790fbe2a0853307560fbc2f0842887df20841d68e40875f0eac792842c814f20841d680a7093623ec1d783ef084e364428c84d88967043c21e449b90420eb41d58772875f23ec46983ab110a142427a836308c220cc16c8ea70b8a19ec3d3874b09ea0eb41d78521095212cc486849b08813e5e26685209f23182c8114d0f89f2114c09f871499f733ec11d8d0e904320844354f7b870a0e0444b483986923692410c3ab1ef610a416c84f11de6178c2308839097e17cc6f988209efb42bc7b44f7b8c0e3bca7a7c0ab022d3d161bc8ec49e4b150429985e0921f0ddc1cb486b91f6234a408c86b10222d6448748cb8c8e232a788c08d0231219e1d683ab10cd3c0e19b8b1c9de723ec3444ed38a8214cc1d589c50bc210b2767c36b0741219e20c853b0a660eb41d58417012216c2430c3151b311f8e23087e2909f219c430884f0956114c38a4bf3963a04f45f946998d320e5275fc8151b3a213a757cef30ec93a9e2818d909d4b13ec3178d8e994f329c0e44e7d9d663c8c2354431875617742184e778c5a32ea482c3ab0a06033421548d391a6241429d85330a8a18cc73b4e1f86f6387a73bc6530c561992729c5031ef50f861f08c049c3f0d4c82590549b5b19146d68fe08e9b0d643a64d9986be366477e4e0b8a3643c26fec08d038137b63158dec9beb0d648504df3870a158a6f6c62d11610bae17581b705c937ae3ce8efc8863140c06b84309bd31d946d3cd691df9286e6d78fe28ae30e2c2b849bf8712387a1f7c9bf07c60eac1f783ad199126fe1d589bf1435345627481d494370eb466849bf87b6345221bc53b086d24361d683af1d5d23ee27f83af1177145427743ef875a0fbc1ed8cd088c311841d688bb07b632c245dc3ab195d20360f981f506811f761d683ab1f61118623087dd101a23ec45d89050a4a148c6c848bb8a66151431988ba91e31b5c3a4846891770eac3158cce901b23ec27e88bb0eca203245dc3ab137d1f7623088fb09fa0eac3ee88bb120a286c406c4a91fe91f7623088f10eca1e4c45d88fb095213f463387dd09aa3fd440647dd8c5623ec25484fd075a0eac7fa87dd121a106c2ca86450cd523ee45d83ab075a23ec20c89050fbb36d463387dd011a203245dc4ff1b4d1f763ee8027117523ee1d58509143623ec27e8521097e12d447f48fb8a8a0ebc7308db1049923c636a8d690b1a11946ba446191f614cc2a283ab11e218cc3158f4508c233626efc623026203ea47dc4a91bbe369c27f850911f5377e27e83ab1b4e13fc47d8a1b0a41369e1d58fa3085617140558d9fa0fa3f0a6afce81003d0ee623283b888c70d8c2e684f50cf511862318461199d34fe1b28d991f850f1e28f868880a301441e34cfd8436046a1dbc3df076d339670789f5061a27fa671c64516e5232e32288ca99c3188c2e2867499bf0dac0e84c9b821a091c1208c9a93070dec27a898299af12fc2798ff4991f1c6c3908c6b8daa35a43a5815d82ba35d262ec30d1d0530be09e858d1b922ff2610c517071607a2393c0550129179639385e50d2930466cd8d5097fb12ac7f84b6d86f614347be822496c3284c50c84bd14192a561c59046946305ac1bf828094371d944dfc6d51ad23f2c7e180ab1da50e667dc839893070d647fa8c190eca1db46b48723213619741ca494f8f2a426a48fc3590b9a3cb47624875870e3c82166c35305991eae28384b50a411c5677e86311e9d120e32284828dbf0e1460c402380464312240c50f090119a61bf901e8b470d747d542bf857e41ca2b9c3811fd915ae28c8f908ad314447cb45678a1a1eaa2aec3810e2914a61ed8528838f0dec7884023838e3d4c01144378a6616ca19dc579067510ce2198bc9098227fa219c4cb097a) (q (ReplayFast.packedGroup 6 0x30342a282c10b5e023c08145458d0e233c2d8879d1a22359418e90210fea15143e6455d994e15722d8c4f511d916566538159071621442aec53d0a6a151c32986350cc9040e0108159002e0e2c0c48389003a040c1b9853d0a8e194c2ae8d710f9915760fc855d01be31a463782fb18b515763e587c70f72191c38645458116357a1cfc62d113d0ab63168647113d08de130855c82b305640fd81fd073e0d3a0acc7c50a8a171429e8535001e00741d0836b02b20ab411b85af18aa16c2165c5fd0d0508de1b3887906d608dc40c42ad83f207dc62c42378d0e222c6ce879d1ac23d0443e41598742327c3e285450a6a151c0fb835106ce0dac0ac881710e213f431a8cf51b3a1aac13b41598b9a151c82c8b7502b214f429a800f03ee007445e85af04ee023c06c41598a8e41645ba859503f2003c0fd81f7003a16b43438609055a05644118841105e18b426484f504ee23b406c87a301161a9c11b87de82b307dc27e8159116e229c264850919ba14846e48fca82b3003c0fb801d02b234dc06c8277194202bc1654159801e00840ac8c291952202418e813b190530a661485090fda09842ae87f498ab023c20980d9085909de62a827719dd30a609d8c708f8b07ec0fe834f06d6359c1cf836703f2151c0fb87c5042e2dd40fb81f9194e0aaa3e2c39f181a0dac1b38351102e21c43e284fd02363674355c0ab0d561e9a155ccef1a0208e461440ef81de0aaa2a2cda11ad607dc0fc8e030a8615126b5c3670a6a151c6b588711aff18d473b4d6b873e150c82c85458a8a32da6b3c00f003a041406c810a9abf07e40fb8fd49aab07ec0fe8369069d22f631688bc995318b445b4ca18c5a1f2a3f8c7f1028a1f7a64dc13b1069043664d810d195208e46504d378116303241cc6d51ad220e2697c37b10c1341e09e813f104531461a08f8e989b313418283030ff131363f8830b11450b2e62682cb18a1329e3168ca699f71c641124c9f993e32b267ac62d10e1337613b8c9c994f18ac4564c9f83f207dc8778ca2810b0214105825498bb191c4bb4981804e260262cc257042e21b25fec4f90e252f9e1bc904908092f1e2e2842e96bb05b425b8280969303c46b94b1d871a03bc0f24add8dd610f4486c1650bc608ca47dcfe30f521c8c7f7486b90d61a2a46ac37b208121ae48688fb1782235456e836b070e21ac5e3850103aa3dfc0988b8f09f218c42b38bc5152b134c721486b91aa2b745e0851110d6271625f884a90d7235456e851111f60dac3b18d651ac210144358b7716923dc45888ead171e425c4dcc201193923ee47d85010d1123ee47d890d9ea625e247dc8d515ba27f448688fb178d24366df88d515ba2f0427c862b01ae2d2447688290f3923ee1c3850b088a2eec47d81e31fd2036c5e289058a320f2c21d48fb8a16359437387630f6a3da42f1824d178a23ec47fc4b70a4123ee2798bc091ab235434488b186d6140476488b103a9234e283884a919712dc7f848b59aaa0912458cc210022393a44dc50b0809225e1ac8f2d072d223e28484f30d4a3bf2444c3cb0881221e1bd83ac910b1d8c6b088748da30d5c65341a7834e1b441ca487b9aca353a435c05720423bc47b446cf8d9e07820e0c08b03810e461c88b1c896313ec0a28e7c810f05b4258407d810e01f40124011814600fc008486783d6213e1a181d68b1716f42c58548909713cc290476b8b1a1dac7e548298a2220a241fc6d30f3a20e2419c4fd04d620cc69f43bd877a034c21548399f963f0c419c0ab0b8a1a4a414c3871aca358402b868301b6178c3ba482186b23bbc6c08df4802300446b5481b80222a5240ac0111e39084600882109023004487445c38022170a3f5c011209d1f8e0088be68527004414942f980220be23eec0111cb11f5e00890068f93004484947c3802239ea3dec0111c9903d600880f48f2f00447d4478d80223eb23bbc0111e751dce0088de28e2b004471a454980221522012c011004919f61f2879700a10a8e27a85091832148419b82a28b4313d42d0466989f21c52328cdaf1fc118ee1c7868a8c730c2c5ae45e18c1610a22a2c55b0c1617820ecc095007207622a0c1291b260d0c0ea448b8a023a3424581e88a770de41ab84f71b36072a299c42f1fba10aa26ccde71ace4082148c01105220a340518dd8817b004405e8cf489670044062878c8937126c4de83171371126e18e8321160911862a58fb6886f27b45fe89ee886314247a4431386a60c4a213c35718b9105e32281c687df18ac27c8566802321ac00890c4875f3a7c3b243ad86a60c541ca42d99b922c72122c357193d077e31585668083036c62c401180223bca00fc5091e7900661c48cdc802314ec2a282450ca6077c020853b0a8200442a28533003e00646ee82d911f6234c4108c59112e226c1d5c4bf1f41004600888210a7600641c48cdd00e6004412283691ee10106122801106d2208429d8041071209947b89036808314ec2a282450ca601040efc38b200a36944658639075d01060088821075a01047208ed0808323ec4698509075a0eac0208829102a3d043da86e703be19a40b2883f0a3234da020c3ab10420eb421c851911963bec47d88d3048a20841d684390a32232c28482d906ca3dec34087af1ad23afc33d80410b8a022c04684370c190eae06d8821075a) (ReplayFast.packedGroup 6 0x199c77580f68a7b147428181af0a6b150427744e98bba36f2259c98117390b2e38c8d6106f6142416588b68827104c2598999028a281a259c13b027e2a0a209ca6313d204f45cd4011821e0bca007c00f002101f6007807c873f003c2c542fb801e22c2148c00f05210be600784b2817b003c05e42e3801e206a108c00f0421077600781dc855b003c30d42ab801e170a149c00f0fd5087e00787e2840b003c14941fd801e0be20fdc00f0fb907e600787d683ef003c3e441df801e1f0a0d7c00f0f7903d600780f48327003c3cb415b801e1e320acc00f0eed03be0078548804b003c01240d989fe033479b8692803b17f43008d26802f1714838400f802e06bc0ac800f002f327c00b400f802e08d429e8535001e07ec0fb801d02b6077c7dd85b31ab207f407780d90326104c21640ef802e14f429a823503be16cc04681fd035e0c0408d80ab0aba005c29a81f90a8e07dc31982ab119e087c46a80ef04d507f60ad85350a8e07f40fb836f02a6437a0efc01703f207dc701415b82b606be1ce88348327005c0fc81f7193a328c11c8bfa831313a40f4415b802e08d41964159802e08d41994103870a35b2010c0f11c25005e0ac8811040a040c0fc800f002e00840fb815b0a02145c0c48193035e0b8c0ea81311d1a0ab418082fb04b23f4c034881d19da07a41b981df0f9e1f541ac901883bf3a3425481df06b2069c3f642fb840a075473385e085c708140ac85010a2e0d0c010854709de122c22f41af82b221747ed82048327145c28081af032634da0d7c501035e0d0c0ea82ad036e3a32156c1f9002e07dc12b82550b5a39cc74641af8a2e07e40fb81e91c6e421c0d78254832720640ea8343210e3a320c4c20502061a2a0adc1030d1905664088205020614f42a381591092194c65e815b10aa1f94386885082b7056c18083870c8e16544224159840a040c29a85470c6a05641cf8cba82b314f42a38653197a14d431a81f9002e00840ac82ad03121a347c48192831332ac17d8c9282b307e400b802102b206241978c8c8207354c0814205902207e40fb82e3020624041b480ab040a171441a882f073a095c30585431b3e2022171c2e30d1a087c3fc882b18ce236a171c68d043e20ac408836505c602ac7e586dd0f523bbc46d42e383ee228c19482e31a6e1ee481f87ce914714d42a38d7f114529de3248cbc902314f42a38810920307ec0fb8e710205237e2668dee91af0dbc7ed48d589ee13ec48048bf84c2356a439c0cd0a0614740788866904312fc7d94815819a42922aec55d10550c6e18d863c82b714d400780170a8e0074319881502b520464398653100b191c65e48019aca226a3fac64519791fb640283590fea374c76f87ed0f6e208440041df8a0212a43fc800f03f6005c00e88bf103a236c46f84f91a1e228c1b7881106e6077a45fc7f90a7a14d400780170a8e025446b806d0c66236c45f86530c56191c62548cf8c56236a463cfe311aa1e72461ceeb10e922f626b8df890930dbc42448b789ea225a34dc04d013e1a6a456cd1503d101467328050909f079c0f284e9109d1dbe1bd85090edd229e5fc842c913f0d5c6f74895862e1a62448c3570e321c6c6b286d51a9e066c0e444838a1a120a301c3850c050ef628183bc9117051475243b980620ee2028c3e500a119b64358a768baf175c80842ef860e19b214dc29b05dd088e0f8822290ff0684821487d86fa3c3238fc3770e3d08463eb821090f30d6c84c487786ca3aea438c51915f521be132900e8d331a64290486d819e3e3242ec3431fcd213627e8f6b1f95077e2808e3703aa134446d813103be237a424c32921a9185e30b871a8a8732e434585430a7a38e2422c329117e3efc3fc48418f4210ea41acd55020515be1ab83790a160e5c083856e905f0e246aa482586ae3042411c023004d20762688df8903306dc71b4809903a179c42247f1863e4062171c80905c60d9c43f421f8fe220640ad821e90430c8418687f482b714d400780210a8e07dc0ad904c843f1fc410f855c903315741bd830110651fc654a87f0902f02ac76d480986da0b8a172c8390e35087e653821f01f50b8e0fe81f705ca377c17148018e4638323f8c55d06f620cc18688c70fd319145b647df89fe38da2aec825061a15723e6cdc70f5515761ba855c8f73337462740ef86ea0ddc3dc80ef11291f2e15b8f168f8f142c6f8439186ae0e42157c057055e3da23e2c50b09ee0e541358719015635940f180db02291ee61bc837510a11c36410885c8d57142c332c4cd0479165686188c28abb430c41a40ef83f207ec1c680ee8a8b142434142c18982212a11bc4f51c11087e10f87f11001087e6838c9b11590566626889f117e0c543fa41038a8e056429e8653046e040c1c4838b002e00841608325064e06242a2864703f2340c64b821f109a05ac3f6454590921fa4323816b192d0b060fb81590686433c0814237820605641a181fd03ee08dc439832520a508de1ce8c9e820714d42a381f7194e040c31a823710fa227c439820119dd08de29a85470c6a056429e86530206329c1c4838b03ee08dc43b889110de08043238cf8846f14d42a386350582212443688710a220d8c11b42c183f2087c3238d0a820705641c4855d112a227c43e8595194e14f429a81f90a8e07dc31a839d20b2))) (q (q (ReplayFast.packedGroup 6 0x12140c08902890b06042428843030212b43ed8fdb06de343c45c44ad89f206041d183a9004e12e445c8745027e11a2242c4f30c6506261c581891d210b9e0c0877711c9060624284f9095a121417381810b0e23cc26187c30f7219d22c3c485095e18ca256c48505ce161c0c083a9074a236447084ad0a1a23041dfc3810c9e0efa25cc3a9074e143439b448585ce23f4242818111de217c1c38634890b12e43a8873905ce308417d8165107a12146e187b11ba63adc40f47518b0e237239cc2e70a1a144433ac83d05f6219225cc58711ba060433a87390a1a0ea41d384fd0c661c4c25c87af0ea11ce633a8c2102ca13f439c475190ea216239cc3a9074e14343a984848ceb0b9c47e463387520e941d3850d0c8a39e22cac3a9074e20ba173c6750b2a390c26984a907460ea417387d30f7613ec3a842e78cea0ea41d384fd0e7218cc173885e8c673f9431947398cea1e3472146758c661ce43a287491ac21e8c3cb87bf106e1a1c42384f90c5619d42fe8f690f591efe3198f530f2f16543198e4309521efc3e982fb0f2e1f0239cce4309521ff439c88368ffb165431987fd1ea61f4a3fec6330a023a440988e4309521fee1d183a909f211a22cac6330302165447784470d0e24223fcc829107d1fce2ee86928b2b390c25485950fe51ce61d183a90e711fce0c087f3106218cc2238687108d1fce31984ff1d2204c46a98e4309520e8c1d484f908d21d243d1863303021a1c631888d088e220a319ce4309a612a42c383a3075223743fd84f90c56119c3a487a30fe623a4319882d219623b444047f38c5613e42c3818111b2111c3e88eed0cf220b41a88fda8fc70f5404a47c3898616523d6cfe51025161e3f185870f5a0dec31a883d1c86206c403832110651eb63f9837b0fc6390c25484d30f8620a442a83590f591fce28984ff0fe61f8c1d183a51c8612a426984ef0ad61234407845908b606bc71f8cc9078207e23f9c5fb0c7509b6136846c8fc7161c3fe88110fc60c8418b87f90fe520462c387fd102238ea3f1c5870ffa200c2c384cf0ffa0d6428083a306f61f8c47e85130a4e20643e98fdb1ca60dbc31b88af0c5a04c40d38ccf1cce0ffc66d4819899e1ff41ac881902623ff445788458c6e39da3fec4c30eed1fe675688028b0f06043fc88310b0e3cfc25488448b0f060428b851310b223cc2c38e1f10911fe60c08e4309521fe43fe84d30eaa23ca42ac777100503662bd80d890a7010c23d44e789ce11dc7f042e78a221cdc41f41ed89fe14540f681010eea10ec2fb82e7093213ba31ac4b90c6921461d183a91dfa18c470e48498ffa3dfc45447e78c5e33623e1c8130f861f9a422c77711dd203e4078846906b05945a4482f8a221cda415c6551979206e25484d30caa32f43aa86471191206603681a6901f203c3748908902312a4269875511f9202601e805b01291fe625481810dd223ba3f6c14b043d1fae1d483a70a1a3b9476f47e58bf61a2a3f1c4bb0ea91f861e58e268f871ba442f475586f618d2258c62f09611ba61d183a909f604f44788b248dc7195453b463587520e9431a44838c8a0efe3aa8f208303120c1d483a5030212a4268837b077e23f431ac6451e4214343aa43bf890612a43bb41818dd21b8c241837b0c6a1f0c1df818111fa430c18688c8877f0dec42f90c3061a214a0c0c483071e1a2c1df818110061fdc3eec30d21850efe1e5844121ba1bac22c845b0c12405c0fc83bf035d1f0e1bd83a9074e1434389901c8dc7120c1bd86e3048b0b9412246e3890618d419090c30dc51ba631a84fd09f21b8e41b8e8d10bd18ce27e83a307521d42241c6e30c661ba428b84831e7e1e3625485948ea318ac3c68ffa8b2b13f41d183a91dda18ac70e44838dd2145c610816509fa0e9427f8f3f103a12a447e84830a1a16543a846e989fa18d41d183a910be3bb431587a30e92119c2548e428c6718d437488130a022074432863310bd1ba61d282fb106e18ac374875f0a1a20f43e184d1103a351c72084eb1c8e3982374c4af098e20f480287e08c67143427c84af0c651b8e37188e10a1a18d442b83a9074e1ba441684fd0e6e1e7477688dc8dd3191428683a9074a3a342548dd308fa22646e187b11d6d1b8e1e5881d0c6a215c2688e8d105a13ac70588dd18ce1fea242c3a9074a1914242424586420912273c3a9074e139c37481e08c371d74158c0db03c61b9c3da82b10499161e287858709761b8c6e1861a8faf0c8486147ad86421eb23eac35907520e9c39b87190f3a3ebc333909a8c6b18d472147cf8c7e40ea3e4c08d02251f0e1e5883c8f7b13fc40e47b991fa1e5e288875e8f1b3b8c36b477787460ea431584f91c3a3f8a3aec3cb15b918d625484d109ae18d43ae88068ebf13e4319475d8a1e0ea41d286450ebe11f231ac4d10c6a1d1c3ae84a90a1e186c3afcdc30f6221d23aec4a907460ea447e87398c5613e4233470d90521c6231ac4d109521d4431a84e10c3613e447e463589a214443a884a90c3623f4319c3a307520e9c3158ee30e71186e1d483a502da11fa236c46d09c611ba2f0c37b04c20d5462845c38eba126a2cac3a707521c4a2c5c4c11dfa19a43d384e50e960b022aec0610ebd152617c8e9d0151151e27a8ef51e81150e161862d0c6e331a2a0c37b06b2260c27a83950cc2) (ReplayFast.packedGroup 6 0x173413f86f30dee13843d2867a8f7f3efc435463590de2d3c1b18eef179d169e0808ae31f7e2ec22a5c62b179d040600b82fb1aa62d3c1b182fb02022f3c76a84db8c8e2ec2080c2fb06222ec200bc4db002e169c0808a030596285c2a5908113c1152e27a83771bce382438c8d6108d3142431a89828203169c3df810121020894390874b08d214241608b7e88d313d41ac83770a12237a0ffc37516e504063df8359074a152c2d384490a3a1f045af81ff170e040421f85e310d6142418585c083ff140c1ac84f506ee379c1308e09116e1c6c39086230b8a1bd43a38d690e9610bc21480ab07622f8c13c84c11dfa0b040ff8ba909ca0dbc84690b908d11f061ac90a70b8a2f8c26085a08f7f0e9400b8755002e152c28487bf06c6183a3dfd0cb169d1eee2f185c08eab11245eb454b802e169c2a58a03133a1d546e989e08eab14241ac8de7191e283a2a5c0170eaa152c3dcc4f506ca1e36284837b11bd152e284854b1ff62f3a2a5c4f50daa1d942a585208eab13d453e83590a120dec6f784c1151115f61d18bc2802f005c26dca15074a2f8426d84c70c56009c31b8cd8802f005c6e985a6802f169c1d2801709ea26ec7d089f8802f1a2400b807186d60e2c78340178a121d5400b807109ea1e3436a876513761482038c4f50ea21334352401789ea15f400b8c6716fd005e4dd85dd070a0d9428484f50a42158c00b87650bc61b546dc8fcb041202ac21680711d011d563d685090eaa319c5ab47ad8a121e5e52583630cc22a223c6cffb0b462e822bec4cd1f4229ca0fdc57d03f51dde1858fc08ee3142c307c661179d15be0c083630ec61d946b08d691ed23f84476867b0c1e15d42a885c90ee114ee2b7853a8ecf13045bf45a78b4e2bcc50a8fbf17851d7e6a989d08eab26ec7cc4753899a3e623a8cdbb14cd1d166d987648e7319845bf4737936228ac27e84cd1f422b62374cb31216e2d7a36bc4f51d5e1aaa366cdbb16d11b1e3238ad8845713d417340639eda08ac0318e8e8d2f3bbc6d78f408ceb0dec6ab8f3c8ccf0304102401789ea168400b85628cc33bbc6e389c48b0f3acc36a876513890ea602680e101671b5405943958e321d8c3ce8395047a199c87640b383020d9427e858d0396047c01680b284070e1c6b28d6104061c420bcc6ed02f2015a1d3d09719390e964ba83a38caa2012165c2cb044905e60c0862d009a2ccc6ce80fb0f4e047c0a0839b02f23f2c34b86c6822b022c08a41a58cb635d20c0c3a50746060428481a509ee0ea41d38fa70e5e1b843d78587200a19d4319cf6909cf3b0c02b43a5874a06940c083a9074e3e9c3d78f410fed0e960c08509034a13dc1d483a7099a1cba1d1c3a3074a060428481a509ee0ea41d38fa70e5e1b843d788571ed2139c02b85e311c2036c75843a5830214240d284f707520e9c7d3872f0e361ebc31943a38746060428481a509ee0ea41d38fa70e5e1c6c3d783a50c670d5c1bd80f70cc20e521d2c1810a12069427b83a9074e3e9c3d788c10fa20e043f5844511c20efc46c43a3830214240d283a9074e3e9c3d7851d01e23f9c1b986830bc610fa0c0c1a503020e8c47283a51016240c26386e88b2b02ac5e344c38a3a03c421f43a583020e8c47281a5074a1444286886912163e7c3ed80271f8e22e21d2c18111a206041d188e5034a0c3432388b51e8d0e8e0c08903030206941d183a909f60e94405813d09861f6c01388b91d661b5c3a48594898706940c083a5101604f427d83a30752130c3a28595898e11a2261c1810b2a3f9443444858cb619e21d2c62b034a0d9427e818107460ea407d8db51dde04c445c87a3064e009c3a487db08ce12a42618dfd11f106960c083a5090a21a40d28903098e18ac25784f91016242c7ce863306e62394468830d0e9912161d28181034a1444366880b0c66239424287d48d9b0e940c081a5098e240a319c3a5030206941d483a7120612bc485900510d214445fe87af1e5e234222dc51b120a13bc1de845b035d185e1c5851b0c6615c21d6c6170759034e06080d3004919d625f885e874b06941d28587896a161a273c3a9074e3b9427340eb9ca60334281857b029603aa31ac65b0d01161e25f88fc89cf0e1c27343a5834a12fc1d2850909ea060434683a9074e401442f87130f5e3cbc46243a5834a13341d243bf8d06178c12643a5834a12fc40141a5834a13d4284858685cf3abc29041a5877e0e940c0890b034a0b9c31a8181200a202c18888d0834b06040d2863590d214440c0875f120506960c0851b0c6a04c433a88e5200a0e2c40581e9120605943fd86cd034919d61bd8635026206041ac83950e361d1c3fd89028c6b060448184f910a23aac45c426d86a618bc13683948c67003c0f4454984de06ba242c4f9120511fe22d8185029e397a1dfc18110860efc0c088431f42209a1d2c47f074a209a1dfc4f3106d0b9e0c082e712050e9628683a9074a0efa0f2c0e7109d03ae0eb834301ce07940bf85490409039e07580e7004911fe242847e8b0f0ea41d3872e890b121428383a7075213d4397448583023ab445c8485120512b61c680f503c9121627c885088ff11fc0c0880b0c6613cc401447f88fe05bc24284ad0eaa230225cc4f50f9a36ea256c16d02ca38f442f447f895a0e941d4850708fe370c3b3823c895b)) (q (ReplayFast.packedGroup 6 0xe363238bc483ff0adc1838e9a839f191c58641ab8aa206aa07ac38d04ca0dc410f81cf095a03d43c58204839f05ec0a588ac835b0d740e54067897e1f9a029c1ad00a607fc7b083a680a7014c0d6868700ce014c0ff81cf074a13fc45e87f908a908fe32a86391979073e02984ff03fe06b428b838b184206840bd81cf09de117c879853f1c7d089615b8e9a839f135c79f406780a607fc0d683a5039e0e647bf836b1d963b84343857b1aa63dc40608e5d0296009409884ff0a2a390c45e81df087612a40db81b50b6a019c277823f08a22c7c3348b08839f014c0ff81ad074a08940e7839989fe22f43438a85088e2a420e7c1ff1dc2052c7658f7f0a2a1a1c144853f039d089617d86870716393c52c8a9101b629cc2f390fd0d521ec43d9870f0dfa21f445f8a391baa292a0d6c053035a0d641d181ad03fe014c1128dd3073228ac4148cfa873314546e9837b1efe1a2c11b8afb1c12036c27c8aed17420c5c1cc41ad80a608940d68a7d1ba61fe457141ad844a374c57185110d1618d40d6879c87470dec234422580a60e8c23682e5044911b61d1835900a607fc1bd846d074a3dfc333837b046e382427c8aed09b22dfa1d1c3a3176111b6539830d0d3e0e4a234c2e5072d0e9e31b8cbb046f18b43158ba080a708dc02983a5004e2e9c112871b1ad23bf45f0423780a607be1bd81ee843f0dc471741ef86b20e5c38c8d6108d208da0d5c6e90ba104be0698dc0820f02fc275821f040a04ba029c053020e0e94236868903fe152c0d58dd30a121e5c1b283a503de305c8058f990da63584330865b1fc22bb20f7c3650cc22d5a0d5c4f50bf60e2414a836b1b4a3dc432a9095074e32f428481ef0356374c363856f0cb614822a5c68903fe3d8413283690bba13a414680d50be6092e744824b003111b60138845174d0fae285869a869b11b42ef410780a62f5408383eb169e0d8c1a643eb80a62f54083886f14fa0d941a6d0810ee22b8a0d6cd611dba2ec2083cbd50eaa0e92029c1ff0d12152c029857d03fe041c19383a50caa32f41a68638820f07fc1d28107035a2b04598850b06c61ce20d6c1ad06ca14241f541ad8f5a3ab41a6410789ea0e942ee8d530a1206b45608a590c1e1b343ce87a71aca0e6c02b81071f95183e1b481b30f5e3b745b941ad8a12354c1d281ad06ca0fae3308aed034b0e1427a80df034a226a1a6c4f5069a36ec2a3879d10022b621a6cacf16062e2a0d9c6d5069906b61d28a2b01be43f477d40538afa0e940d680530caa32f428481ab182e196c7cc41ab8c8e2d12029c1ad09ea183c193832b0602014c5258a3914ce1d445398363040218b43d182b71ecd014e193832b06d6140c6e086551d2232f40a581ab036e06cc0698e8f00be01841d38c8b19662fec6518cb104720fac029460f8c1e195487e8cbc8c1f0e2c76741ad87160da41d0851d03ee06b406a810a8a970e945ea8b7b0a962b8c285889b1aca1d8c4e28bce8a9707fc1d2860f169e199c53e854b182d183e6a98a7d06ca2f54284860e8ccf14742bd85030a7a35cc3338866834b3bec3708fb31ad20692350d08921291a6e1b186608c73191c671433d86c609f6284866083ff07fc131c3a313f109161048d5883ff00cc0ff837b04fa0d6431c832121862ef20ffcdd300660e9400b8245067a098c56081ff06b21c341cb4263844a1c6c41c826314b10cf628a869b09fe379c38c833d04c20e946f387190df20ddc35082890bc60a8406f827c8d430ddc1ac842f0b8a1b2c44b469b874a0ddc350869b04c7145c7468263077a14f421d840b02111bde42087748dd31e0c2f2469f8e3640c45444245802e00cc34f8d53048a2962365c4e109f22f9c576469f8066005c34f86a185ca379a34fcd5300660ddc34dc32121862a220c0c1810d351a560c0876a8447060411140078302001a30cc1810d4117960c0873a8bbf06043ab452b830214aa2ebc1810e85169e0c0869488db060434f427d8642430c57641ff86f20ddc560410186ee07fa019c017074a00cc50181010d0e285c13e899d08da40244e8446d84fa26746e98f75136109f617d89b11aa62744236827d0f3911b61b18eef141d09f66b08f2f13f104060198a03002e1a1c01983a5002e280c4f08a17020226745078eed0f3a358435489f882030bec4d880df0a2204043438a168203179c08182610ebd00ce019827d02010cf64148ab284fb005c13e833d107e20a46338aec88ab2bd42238ae8867b0e2c28b84ff10fd09fe3498f350e1109f600b868704fa28ac7df8a7284fb005c5488e4f01b6374c52c85e704fa292c1b185cd04c222fc0818ff70df509f65488dd314b2179c7218c210716145c27f836909ba2a24315827d0a7e38a4277427d89fe38fc2eb83cd080610a438485df050e03bc30c8d2c820300cc53e8c67179d00ce00b81010b4e1a1c00b83a5006609fc3df8d531dc204c4721882909521b2c3ce8fbf1b0e2d141b188791dde2e8475e8b1e84c7137472140339aa63b840988ecb01562bd45598447030217341b188631c8612a457684f90c563bbc2a6879d0f461e9419e82631ac21d2437b846b08da09f427284550ab200cc2f2868284ff0e9476580ab1aa609fc3748b8716be144406f8261020614542f182888dd31ba485b836310521e747778b7e84ff2bd45608ab306c6) (ReplayFast.packedGroup 6 0x39c0c981e68147146c23f80a303ca064c073809681470dbc0ab81d0812f07ac1a580a88127392c1cf408986ca072a00dc35f03210066862801b0a3e0f1c1b482650bba0a342f980890032183407f877c812302442d6809280bf37440848440808335a40be401ba18a0f1c1b4805f0082182c00d8da506960a3412286090a32008c3a8893b05ba13b200dd0c500be006c802850909ea146406185210ec61d946b28d611ad21e2c37d4041a18a0f1c02f80411b4a0d2c00d900509ea008c06182df05c2028c1ea8dcd0796418c04b4041a18a017c1b4801b200a142427a81a107420dcc06185210ec61d946b28d690df6078c2b180a31f42178c6e6804112b90686862805f0036401419580c3034206e465941a1a18a017c802801b09ea030c85482852089030e708869e81470e1c862805f200a006c27a869f0ac61b2c7d9405f80360f1c27a851f0dd6028c0ee805f0a1214843b18d610186069436f80230bc618fc04d90d303663c6202fc1dd014643141e3801b06d2146c1c5857103d206841d08f6d030a1524859805f0c16405431c820f00460bcc147405f80be0a120eec01b0c6e388c65d41b38a3215e421c40a3a18a0f1c1b480a3064a08246ae834b014a0a34870860b0d7906962b18f690895028e31b80a28307142c330417d9e2606ca095c5e71be504266e88d04818724fc4ae8fbf122d028e6a9801b0ed602747118c7880ff16f42c08fd0803743141b4801b04ca01fc7b083c709d2177406a828d0496006c2f983c681270cac12d40899546375a03fd0c50036147c6d48dd30712024c132901506d20d3c03f861f0796022203fc34f202a01fa049c5dd0d11022628c809301fe376c253861d1b62022400c407f89be01fa049c5191bae26fc2fb90ab0dde129a044cddb0b22129a03fc519093a187c30e812b0ca60f4c24f407b8c562b3202fc0931c05006e02f801b218a01fc1e3808900aa01ec00880931f19022686283c7003601fc7b6805f0a3e208c1e585dd049a182420d841d0f9a1354198407f920a017a03dc51906d240143a8860705e1017e28c90c5003601fc03d83690a3e1a24411810b01123914005805f0186111486580a281870a14305860904320a2414740a395fe2a740d28a3481130e2c802833107410216298866280ff006c0848519205600dc6ff809680f7435c802809a803701ec862836900fe0e841c5834b0a320f2c1e385ad120a006c3ed82910c0e10e203dd0c506d201fc1d0838b06960d2428c807b078e021402a82f11c8a176c303860b1b2a10e41e9821108b218dc310849107910216862836900fe0e841c5807b0a32042c722805f00c2028c21c407ba18a0da403f83a106960f1c03d82091ab2181c758407ba18a0da403f83a10696042404483c7010a0d240be807b01863ac431b8f730c1206d41e4417da18a0da403f83a10696042404483c7010a147c0ee84df00b61464250845905e9022610590c6810b43141b4807f07420e2c1e380850016006c02e85dd01110216862807f078e0da412a8085030605f4061425587420e2c5fb810883bb02541058037051e182c3ea90bd1ba23e92042d05b010a374427640a384b609542b08ce881131c54148407fa18a0cac28f80a309be0f1c2d6839d06d21f8c04482e303ba01fc127841283bb137c1e585190b5a042c19d84250c1a17bc2f881dd0846427a044c4df0112042c021833a8fc74314195851f0146241426f44139c8a389414540a3a18a0f1c6a9839d218a0da4192832b082616b405183cb083a01fc2ee82f11209104e20984cd088a27a42a389f485c714640f48185035d028e1b4851b0ae207a40c287e30ae2042c05182e300864242251c4a308b236c23f1c089049e18e40c980a305151f6e02f805504b51f56105825682bb1b846b286d51ad21d8c0ae47d389822f723e8c9df097a277224ec519093a0d3a30fc61f069d1f361b483a104b60d2c5fc828c894322243f18440893b187c24e84a107aa376a3e5c3650f5e31ac3da47c3858237247fd47c19e9a077a3dfc1f907a610e2272c4e513890eae52b83ab14a51eb62228a828f4b13dc2798a7a8ebf0514368469f8a3212a4860875f121a1a7a3cbcd651ac21e2e02b908b1ed11e0e57384c11359104e04e8c75088a104a3b8c37705990fb64998eb312c90f861f6877107be0f823b8ccd307f230021f6ccc9199a0fb45ff46e9936a28bc6338af081871ba406180248ed73f3449a8921027625a23afc75112fd14ce299906a8eaf414448e4755864242c222dc50308b514ce28180d70a651d461e584388e8712fc5bc473b8c5a18ac5c9473986222c2a386c37b0ec641bc3b646fb92923bf44a046eb897e133449046e98dd2009217ac4df1f4a127c6d882f488d718ac235441f86f60e1420f458b827e162a374c71501511b361a990828afb1db439182cc81a3060c2be40bf817e0342365c5e301b63e5234fc4a30c7e3bec06d86ea8ce319844f546398696068438a4635897e2b821e8c4d507a1183e323887c8bbf151c56b457d82fa00922b7c9690a8e25ca2a4c5490ae10c1618287ca8a9311fc2a44009802a00240af454b9376409c50a44d9a05a2c92256c62f0ce111b6190831713d9115600a83d684db0c54263813f04d903460688024874f1d2c4e242ed85da001a1d1c37b09ee1b6a1cccb0f084d))))) (q (q (q (ReplayFast.packedGroup 6 0xf2659b8f9914c1005e00b81dd8e02083a00bc01703f620443fe83c921f225b41c281dc87931ff4284851b08921d4c59f401783f6204400b89190fea24ba00bc51f08ae27244c987010a120e1400b83c91f31115e26683850bf613d46f985eb0bd2306432085090a421d946b4880f08ae18ac532481183de07ec408836b03ae20663808052902713d43ed4701896a1c02408c1910a1219845c9480f91da35d452047fd923227c44e4900913250b6616c82c08b670c3c79444db8c8a136a0fdc5b303f51f8e00c87e28fab13dc3ed45b399fe43121d7c4bf14f507ee0f783af03f63f942d988d7132d16ce46b85b283f70ebc0fd46178622239a0fdc1fb218916ce27a826914d907ee1b385b303f600640eb898f06c6266c34b899483f70e2c30b838b03f5185e02983850a123c843d88dc30a3a07a40b28f85133516ce1c581fb0b66006433284cd0c2d16ce2d980528e03191427a86de8ccb24ac1b189350d2e24c230bc3850a12111427a85630a42178c3b1824d1ac23b7453745b3870a1f5427a85ac8a37142433287630eca35846b4801f149e16c43158a8c83af140c748861703ad0ebe1d781ef0a360e142848fe50986178c34187af1ad216ca28dc3af070a13dc26185e30185115e2848f990357142427b85210eca35a42b183650b4219e440681aa875f0ebc02984b509ee146a1d7c01908ae0ebc27b85091f420d943308b4288af09841b0847109ee14241c283c90ac61b7c7d085210bd219043b187650e221b540e581c9015a1ff434e82b90e021cbc33084568793142437582dd07923e6a405c5e309851e6606782b30f31202606785dd1fb221b2403c5090f85200e6b08484900317142d04767900212dc3b3480193be12ac4f047c9899a39221c6c4b5097e2a220d1c08b004505fe322838c82f73e7c078851d169205ec0bf843b017a10fc3e487a0809313dc28485630b8215140d180488ffb048438847fb8cc22d9a3fbc4f312bd1fd663389688fdb141c25a823c8fd743e43e68def06aa24aa3f3c4b500a51f8e02987db8f561f5682087628fa712d44c147d19dbe25ca3e6c4f7113d1e6606785dd114e21b2168c0cd022d09c615b835b0e3609c438282d084e713f42428d3f04e609aa138c7190e361c446b482708f1f3bf431881451b6d0ea61bc8de70e321c6c6b281e3075207823c1cf39040a044a120c5031da108ee2e28d82847308e460a8cf70482339a11cc2390476091c60e42399a1208e4623477d824a38aa253c51901a2129a2fbc5f70d511dde046811a8ebf1c6c3cf47518376022c16d4087870e191404347158bc61b9237dc4fb0ebd1b8e7a680bc8d5f35946b08632895b131c25642ef85de1a02211c4230f5d1656130810301b63e2c37944bb89761b8a03bc11b00ee02f219cccb91cc6344a13dc3390d5d09e613d859504f11ab644586ad10ed1bbe08f814303011b8e3228ee91d6d056632a8b211979031e0ac80f1018e0204088420581da00920accfe716920d2c0bd817f040a056479c46cb86f63b9a35ec15902211a7e76d8f23111505560a681550049099e1338f388d2b114c25784b083eb07cc0fa87108d0b0c1c78d46638a1a19147a88dc51ddd0b861c382e08ca718b41af88c28c93262c0bb89948c7b14343228f831ea117de2f385f68c730d941b1898e8c430d7c1b2899288d7114c23540078d3a001a30fc5010a2e3f9c5a480f10686219c0ea80c5017204940c98ced04190a6614c87188c3b179c7be420984120c946ae8feb19c20292307ca1b1e5d01de07680768bef1ecc37e87b10e1e183a2facdb513bd16ce7768a008b07160c32b85b286df0dbc7fe814f05f2075a2f0c303056e17822edd07920d1126e6b78f468733191c1cc431b8636126a2e1c0ab1d95138e08f869482c7058c2718a3082df12dc28483810c9e05bc2718c188ad31b4c36e8d610f523be47b4416386fe19240b1416f9dbe05bc2b442e7899a0b9a2d6c50711fd164634e85d68af3082486c457186a61e322b4c64f1e8515862a080528aaf193c60c45498bc641d22a0c6550fe901e607680788a7f0e1c5ae451b8c8a1b7a276c38316b9121638c8ec4872b0d641bd8509130615041ca871b1ac235a424280f6851f0de43bb419d86ae13dc2858379033a148434c828f050113a63558dc708c505e66ce879d1aca05e226fc35506a62552265c08f0235128676e89aa80f301e408c449f828204d40c042559e8a290a0cec357093e09547d786d3033a21ea24fcd5106ae09540d18fae893b0d5450e431989360c6431e44919f422b5a245c0f30be617d223fc3630d2d112e0b583110d9d108e1c290a288271ed41df43c983661b4a1dcc58b15a50ebe26684bf139d0e7e1df82dc85231334148434f87960b8a19dc4c90f050bd628f8b6109961f4a178c4cd0fa10b8e28c856885c30e144d342dd899a13247ae4291897e277a147c199075d0a360a887ec84ab13dc448424b806239d2049c53f0125091625588d284330e3c2e1421188e21b8a107c01900a5082e203879883d7101c404401180aa00420f3c55707710796289848a83bb179c06141b39ac20efa0d2c4f706ae1a620d0c31506a61a620bec7af0dc218ca084c387079614646b28d6103c6078406d8165210a1e3c2f18685094d030e266856281530d5470640a38a3611fc05180c50172) (q (ReplayFast.packedGroup 6 0x14843b187650daa35a47e58fc30156171483d87968247027c011801705b61cdc27a899d149620ec266812285f31f0c57642dba18a008c134cf5300a506ae28f854a82a70d94068caab0d2e2ac203bca1d145211fc511405f9ad205f2011d0c50d6a027c0d583c700be36941a58349064e0aec1c183670da213d404880db1f6612a485680bd00ee008c79c815505b5024608c811700ea02f202fc3c70d6a027c0d590c51d5a13d400c83270a32034413484a902fa1b546b4858d1f963f0c6ba813101561714311842f085a0ba42758eb50ada017c04840d189ea00641c1850b01a210142e986e70826304a068c6d9126903162648b5281730aec0a98f650172031417c80d100ea06ea374c17103c11b6634d892a8d6b06ac04f8383056213d428c82698a1609a2158c50b05620b7232dc5690391185628c843905120f4c19ec15b085d09a6377852082470d8c09141aba18a027c00b826903560c9c15d8367078e0e841a58023010201d401280bd1e71003e00781be83573ab419e8019064e0d9c0d590c10cb6185460b8f9b015e09841b186230db106ae75681aa867b006475684e9067a430422484bf15e10cf6284812b129a2adc7cc8a2e84d3431404f80170dd209a43748f53219206ae1c2850909d217ec36f8df31f42190c32085e30bd2093435a833d0356287219ec3630cc22b5a134c017003209a413ec9a5067a26ba134c017003213d413e8269155509f600b809f06c61d9c13e89488ecf13d426687670a3e3ac41268ca510451ba63b98f530dd23d4c27490c902551dce00c8773156e112449e4773867a2bc422489488ecf178c6f9469d86ca142c7d982810a4237240b845d79fe6083a0aec36502b9048e13083830a1614841408fa11832158c2d087630c8619042f485cf0e22175c091869c8e87140c40a80cd1e6d0ac615889048ddf1e5c3b146d186960d0c77f820e8d7f033c3bb88088d6b20241074077811601da32dc4bf15611876512836504fa2b8224ecdef0f9a1272274c4f709e628a2273c5cd06c61872271d0e10d690f261ab84f71cb50eae279812a85c314647b7423f819e1dda04fc01700822ae4285809f14a20d943fd409f808213d400b8ab905c208fc04f8b6306fe032c3b9811116ce036c410423f808208fc59442e18082005c55c82e11652083c6a98a51069b13dc11642e1808208fe00b8ab90a160d8c3fd422d910a1eaa0fdc4f706f2142c3b187651aca1b546a781e31aa21bbc67841a39b4a0d241938367034608b2020c09f03f6005c170834d0a160c9c1b384f5047e3fcc1d583650082138a11fc50b064e0d9c6d2823f06920f243fa83651e1e138e33087af1e5e2dc21e4c32706ce054c66f875101720314068434d9036005c04f81fb05c2142c1a68b2f138a1d8c6b08f2f16550d3628583630cc2257c7568a571f36305c7cc86d30cb62bda170c32706ce09ac1e48aa71fe62aec50f80410f5e3d02135c3c90ecd07ee27a83950e86005c04f826b0a1613d429087651ad2203c0a9906b03f509ae0f78abc82e3013427181c8805b142c6b286bf1a9e078c13586d102e200b2148c4f7100d030e35587631aca13d41c384e7018500b6016818082c7171440a409f802e431414884cd02c63d4c17084f709d2142c51885210ec61d946b28d610daa35a444980570dda3da47f08fcb0b1a35d47e1809f02d2059c2dc86410c8600b4314834c89d313dc1348aba85c313a450f4291934e058c1708f53132213dc3ed89e1052217562ea87539d863eca274cfbf14a5058e274850b0f8e058c40d82910ea5058e0b187c709d21ff486589c68ffb142c1b187fc8f8f13a4408881b0f8e1aaa408c16309d2432c26684f51462142c59583630cc22dc2274c163134e13a4408476790362a9a274c3c921962a9a1e4c3630a12198455f4163903e13a400c820f0ece0f240b189911fe21d8c6b28e5713b1058e1e484e9041e058c5bb844912b90f2640f84e90032269c1e4893e903f13a400c820f20d61d9c28384f5026214843b187651ac21d1c43a846b157d13a640f88271f7e13a2413c917089227920b1c16d099a058a274cb2b09d22dda40fc93f08922b1240dc019047d1f1e3b187651aca1b543e38a5316563e6c4ae4811943e319c55f480f94aa3bb45bc41fb957a142c0fd42a386aa13cc72d41fb96f2423c3304017802e07bc15181fb16ca401411f41fb99fe07ea403c4f314ad07ee7568a5506ca14240fd43c98792083c40387650daa1d8c6b0816f1e423c0c5b843c9889229744658b8685470a8c7f282a3002e07bc5b2850913b6235c52a87c316f10a8e00b82a30792275c284807114a21f0c5b343c9879208fa403c16f14a50f261b381d700320f2431c85090ffb19844ef43c9803213343fa83c90a121f0c7cc8b2e8feb28fc19e8a568ea7245c4c88f99138d0f26403895e8547005c0f783c913b6014c32284cd054618ac5bc43c980322cb4284836303f719845bc4017802e05ec00b8fe503f607bc28489e7002e21cc5c987c314c1005e00b8189841e00642a040178792005c0fd81ef12ca40141d281891d6e1ebc6b48955125e0d847778968831340141d28969096a13cc3228eb70f5e1ec43a38dc31b1a05940c4813108d50f2600b83c9200a20621e4c01703f607bc2848667079212fc5c9451b8f8625a222bcc671749) (ReplayFast.packedGroup 6 0x1360f9825503d202c4026835706f2142c0828269039209e45c141c9920e0d5c27b83790a160a5414087190e36359436a8d4f03c6072424f81ca85031b345e0426983e609540f480b106ae13dc1bc850b020a3d1438c871b104a359436a8141026a353c0f181cb101a19d40c0404d86f205144124005809a113439e86b90d8a0012058c1a5049602c459d84ab097a2cf44828b3881630d5c2858195049609a45d28675016109a628581a506ae041412584ab097a0a0433a8268850312f4255824b173e24145d4426986ae13dc1bc850b1e8a1c6438d88251aca1b5409b81431a9e078c0e58181114a241445941a586ae13dc1bc850b034a0a04290830102ca1d9436a8e87039109560f9825504d2292425584bd14962414523426983e609541bc850b04d23d1438c8d651ac2353c07b868308ee0a8e2f18eb1151109a62d581f284ab029c15184f504a907ce053824b03e609a41818357083e14241bd81ab1562108c55f82798f3e098438c871b104a1c446b086f5058a1a0c2a4827888472bec28c906c83e709a40538423060606ac0f98ae7120a41b2181ca29095612f418144238496107e56684ab097a2b3c4828aca8607289c4828a2a84d3029c274826883d312a405381e90f4a142429087630eca358436a8007083e3da41c385e3037a0d740d680ab20ea200421741bd8f4a3ac418140079ac235943d2810504962b245c98a61166e22847b480570dda06f438b83610bc6047c0a181811d6209845ca8203000d07a625481e9084613d427245578e320b32272c3790a161ad2211c0a709d20d4c284837b112907a625480a703d2142c25884f7084512c6285824b14ca290442583550e1a297a0f4c24b09d22aa40f48ff486071f6c53e425586f2142c1a985210d321db4181872304a9108e29087650daa108a151c24b14ca29041518a2088473d3c678441f944a3acc57041619cfe05821d7d081002d0e9e4978e1f12650e361bb87cc814f199c05341ab9d661b543b284bf09ca12c2053c1ab071a029c8028dd3002e0d741d38509075e2d345bc8f9b070a1b4c2228d61077e2f221d7c50906f60e8c597890f0e32358422283bf16a50e9e6e980a7200a06ac0bd895f12b225ec1c2879f0a121c643f58d61077e25fa053c38d035605ec1d38053014e08445a140a78a12029a1d3cdd3002e06ac0bd895f074a1abc4ac438d835605ec5248935071a401453d837b1d8a1c646b085450bc609343d6438d835629241258a651512374c52b8a7108463b7a0d5c1ab0a12161c32d41e986f61db43918ec483570e9c0d5900514da0ebc2cf41ab8a3a0e9c6e984f302f6142420f838b071a07a429081650ec635843a780531dbe06aa20fc4f314da014c20f84ab0aad0e9e2848dd3002e0dec1a98397074e1c8235ac3531bdd1abe4b984230fa11ab615b83070d591aae54c8697153d196e6e980168c971e5447646258c56230a311c0bd1e960092003c383050205cc7d980e1000e1b7a125c2c30496008a003c64b000d175e1c187da82e31e743d38d65073607846b281e303ea05c22dcc6af0ec507ee1168b4e83e712f42218af081cb14ec1bc836109ee142c2908765101a07ea016c4f70a760de401681f3040502c629d84f706f2142c76288250e321c6c6b286d51a9e078c38b804d023e02c4056814901ca1ae436045ab89e612fc2c845a586ca1b546b490b5039109a628482688b230d8c72d40078a1614843b2876305023ecc4068711009a001a276c1710dd912761a78fd68563142c290876506ca1984406869c855f1bb40c08056818b12fc062427d9aea23b450e426986f61272125c1a304960c9c862424b8a3e2c54346418983ce373c12541678312059a0d1c16706da0b0c0118265078e3bfc0c440a18a421d8c6b28765070e158c60c80570dda20342dc85750c9611e42f2872f01421bfa0b3c1670346432413489ba82cf059c0d1827d0a1613d47d089f70d36272a0b3d0c5099a059a134c3870561059e15781670586008c27a8268855f13d40d185090a421d8c3b28d611ad23d0456b8c631555059e26682c30046059c157442d9ad20d947e18d75101a1c442a885b90b21059e161850b09ea14843b28d690ec628c41c4842d06ca1f0c7e18d751686173c2e486251ac235941c38de10dda3da47f0825f02ce15d440685910e2110b628584f50a421d946b48a3114e218ac27642af899a068c03b8c6708590a962f9824c84d3142c1c485210ec635946b08de116b2015c157826901b60a94758454b89ea0d9432d4263837e098a276c4f5146223b4521423184620462248c0f3120910b62748490882714643e0404986f6012217ccc650ec90b6e1f38d448557147421d41bf88e215020dec36109ee0722077c5a50b5603ba0d5cf8514e1068e1618dd30047008c380809e829b1b9c3da8eb6824713d42764023804643141b380170246083c0a683270bae13d42848655074232f41a483730d8e43f478786e10eca07840f1852102ca036c25481bf022e06f403a80bb055505360118017218a0f1c0918509029a083c7a980cf035617744ce907b0dde1aaa0a6c20f1ea626c417c8a2a82470f1c01190c506ce005c091832700a63694284865506920dcc65e86c7034643f478786e103c2078c0b280db0ea205340484123802e008c16d8737024606ae28584f50356))) (q (q (ReplayFast.packedGroup 6 0x19a43d183f108a21a9c335863f07aa129a0a9c3630d2e258a08ac94106b61a5c4a14077814e092c08a8363030601da08ac445001e029c332836103063bb43ce8d611e82250a046c4f3028a054a03bc1151595003e0028f53000a01dc25480a7049607240f4808d1e22046c06d80ab001e0cac72e81f31372213451b41f394ca2b345c4850b06fe40f47e541e98392092c03b80a7182607a425a84c90c5a2b9c4758d750f3a35847978178801f02340078dfc83d313245cd41c9897e01da0decf55153d01de0028f5300ed054e28582f90a4101de03b815306b6142c27a862d0d4a19e20a9c0770a1613d40ca824b06c60724330815280ef06f4053824b034a029c03b8f770f4e0e6c2a38ad7102e0aca0e5ca650ca23bba0dec0a7037a072c285822a8397029c1e381bd09ea065412583630916027c1c182b10393299434b8a5e837b092c03b81a506c21aac1008d770f1e177a0d6cfa114bd0696566847f158d051e22985070c5e0e1c43a86450ace1ebc3d881470e8e370c2338f8508fa05d4294415391560e1c34e41358bce165208aca271b6a2b9a07bc35f0cc10396285835b0cc1038e1fc82470efd03161c38fb308ee3bea002c0050ec607bc0718509138a2d32002c69103de029c0718aad070e00144ab85091aca358420281e3165a036c43880c481c703dc12580a7000a07bc284869101c6039427a8521093a1cec3ce85b08213017c77e40f78496029c00281ef0d22038c3f6805281cb13d431a852081c7038c2fd85090ec61d946b28d6101ee101402b86ed1fc23da406d80dd0bc615d408184f50e2611e407241038b7617b4351878881ef1d946b48f771591038e28480e3128a0e1c3b18d651ac2015c7b48f2101b6178c072ceb100a5038e4e2897a818b21d402940b19bd20912044c4b9159901f63188504800b006c002402d8c623bf470d846e80373f6c1a38e53029615ec0668f390f0601f43a14005818a02c4002802d01b6092c00d8088805b02c4016408989ee092c1c380571f661b846b286d51ad202240718eb3169a361474c867a81c716945c940c5816200140538a250496298406d80570dc235a477e8a7a8163039407180c50a16001406d837903c6359438c853b0162092c166895481cb0314285800501b60de40f18d650909031607180a70496031455480e5018a029c1258aa90d9a2aaa072c71b0daa3acc55840c58162038c27b80a704960dec36d80c481630014058850b01b60de40f18d650e321e7c1668d650ec6142c12589c5167502c607180b1014e054a058c0e501c6001406d80f7014e02c43af40f786f60d5c04f850904c21e7c41281030e321c6c2f58d610df21c4407b829d05ee184c090842c81631b546a88d6906ae13dc153837b016209f2072c0f30009038e00280db04960394285837903c6359438c8f4501c503960538a1d06f63b14390874b19ae28a2071c2cd1481001607280e3014e092c0028aad166e042408a817c821313dc0fd4005814e038c28480e509ee0014084813502833e4c7cc86d502fa1f9a09ac0a7000a038c072810904960d34029817d12f61b541f641098a1225147cc844502122b7a08ac6d51d662d32084c9050fcd039605380e3144a001449980e5021235c452a410990e2014c8668a6c81cb038c002893308922a02071c0e501c6029c1d1837b0a76092c5548825028a2ac2071c0e301ca00141ab84f706f2396c1cb87191aca35843cb8d4f01ee146423b83a481c7039400280e281cb045428580e5000a092c09a814114820d4c5f38a3f10e204220a0c135022a142c072800506aa3d145f387191ac205043cb85190211050604f88710862014a09ac0e5026a11245274135822a142c07280051e8a1c843a581351c3e014c4828c13047904d6125844914d504560538a1d04962884002850906f63b1438c8d610d06178c75881099c3e014a072c0a7000a249c285824b09be24bc1d38053062e1eec75840e3814e092c062c94103562522058c2c904e5001e6b2838703ea0aba002c005000e02c425a8bcf018a24145e440c587b23f5a058c4bf000d01365c881091729001e002802d0a161e940f4824b0a421d9436a8007172629ec5a681ad015604545898215040233aa003c005005a142c3d285210eca1b540268eb3000a00b428587a50a421d9436a8763014e001a026c50b0f4a14843b18d61070e3da42f181bc805b029c30e400583e601340588005005a0d5c27b83790a160c5c34c87c5011a0312016c24b167612fc1ab84f70a16092c290870d1669001605880e5079217ec1bc8105032a00b470f82cd0992001438c402d805a0d5c27b83790a161e7c7368719104a072c6b28d6103ea050409a80ad1a9e078c340847701c60bb43cd402d8bc20d5c366802d0e310396058824b01ca0e645c440e5897e0392002c3571aca00b400240e58a160e3407240b186f202c40d284f30aae35841bc850b1c3e0a8c34141a5834a02c41bc850b0a4207242ab83790a1635946b08d4f0d021e2c23b85191511072628581a5138900161bc850b1a9e00140f141a581620de42be40b18a16092c53280b11aca358425884ab0f16146453340b18ec62712026c1f303d209540d280b1009a06ac1ab84f706f20724369871903960c4c055811515f107261bc850b1aca35846a780f70d0611dc2f18eb116ad) (ReplayFast.packedGroup 6 0x264404f81c913be0a340168eb313c20bc41a786d28003000c01180410002142c3e184f50a7e03740618ba081bb13d429f85a302761b5407d817d046d000628581c90046000404480dd13d627b43e5815d0c65037604481c91b6a0372000c1c90046041400089f113d61fbc0464001839236d400080dd8ffe003a020c0030046038402084f50a7e142c06e86d714ca08cc53340dd89ea0e0c7a988152196171406e81910b4219ec2608fff1725037627a853f06be162c1d6867b00be2f3a020c00301c2008c36b84f5008229ac06e8a64808313d429f8f5300820d645cc80dd172503860118103011203840e4802313263d4c0fa89e681c307241af80e109ea07247a988150b8a19ec6b48fff02fa280a081c1030392264c14e8f5313cd040e0e4835f00020104070c99b02122672020c4f503923d4c40a85c50cf635a47ff817d008100060e48105000207a206ec4c10255010628f8bd7179e11841d540038006010413540bf818a269a033c2550009000e0208003017e008c06e8701041e142407087c300ce2ac2070c281135103764c580c5144100d601a820e818b13d428482e68007010405f870100a6432427a850300060e142b185e3045902fe0ee80048083031405f80dd008203840818115165d040e1c38103041d038604f80e1041e00142c58db51321038604f828d01c1037605f84f50a160e0c44d85d30dce1ed406e81e309ea174c23889ba81bb13d41c18166817f031405f809f12be36d449640bf81ba001405f40dd89ea175c10740c5800603140a6809f04f2037436b89de81bb027c2fd80dd0212014a119c5b90581053600180c5070e140c285889b0dce1ed434185e3029a014c116c519213e1852110c24d140d05360a6889a83c70e7c029417589ea08b2062c00304f2031486580bf817e0e941c384f50dd6175205fc005049612e405f410385221f6a059c38502cd000e00180b3158a0e1457884f30206059e3f180048207008c1dc89b4816711242848003129a24fc79e87b50e9602cc107800512260b044a440b3800614244a6893f1e7a1ed43a582451291000e12580b302ce000c081820f000a279404f858b1705040e5c180dd870e142c27984ab08a630647d985630e5e193406e810282e7027c4ed858b16f1059e224800281c3027c0588a56816713d400185d311361b9c3da90b71aca1d8c1c1850b01660bd4070816705820efc5f14167877e285a070c245096e284a059c005096a083a001c0030166083c00280c5922e257c2c5809e81671fdc11640038a160e0c001896d1e7a1ed437381e301b602cc1d289050886259a059c7b50e9609144b44035a1f21f6a001c4b9041e001427a800302ce2492001c50b07063cf43da86e703c604ac25480db074a1d744bf400189ea14fc058835f0706142c79e85e709ce04ac3d787b10f6a35841198f7d088611dc23a84731ad220340ba8173018a172c2e386010e6a19e407084210dfe189c05986b30d6e186439585e500060ecc2bf829704420d0400082c9058e00d2151d0eb128902fe05f8918853b142c0e4810506ee1fbc4f884f5123e22dc1d485c5102a264a146c4ab00590a066da89ae84fb24742c5897a8027004c00242799aa60012139c12902bd09a60b183ac84cf36d450042558972083a123c0050496087e48c844913e107de107800482cf1b5c4a64151897226a2091c9111b6a2482083c661124102fe0918940812f059c48c4013820e052c1468097002602fa083c21f03ee0d241b881d1020e075204bc51d02a2052c14681af012d08a6214821b0855085616b90e483a7397476681d2840b03cc4384201944202863e18acc8113080425c820501123d4c05b87d30451022610084b9040a12dc28384f50a421d946b480b7042a1f0c1b28d751f86022431480a084532d64564421596b22882102c4b9075d08060e482011ea612e40d186210392068c2838670840307240d184b903f707bc4f341f586f620542e288b683e71dbc4c84055819a0b4402a811a83d302c450941d786a619d20e6cd690daa0d947e181cd0b8a02ac75c41c9800a1afc1e341a59bee0afa0c1c0b504090606257841682f30c74256415389f211aa0a1c4f91e6505062868f84826f0b7411440f786d6075a072c0ed05c102ee04f8b6a816f06540d140238586008a020c2c3008102d605d8266800702dc00180b4801f38040bc4005800a003c12580d19676151c5a1400f800a13cc007850b097e03dc1258fa11669023628587cb02ba0d94279854b1e7a15a402b86ed026e050c0c08fca805b0d74046400f800a029c1258aa906be0342002c24b000a003c01680e50282054c422836b0a0637040ea814b01a613d41c387db088a014c5cd89050f9e0f420a9c24b005a029c2ef8acc828f11245d24141805a003c125856e81cb00b400780a70496019c072811589ea142c0a084f514ca194c6dd805f1511039612580a7001e00b4033896921f236ec25c805f00a5019e4a484e9159a28a47b58f9a805b029c125802d0c6e039408a84d500cd04561b181830349039600780530a0e1a6a016c0a7049600b41f584bf111e2b2a03bc7651ad2318a016c445001e029c125802d128e03944b3402d801e12fc0028077014e092c1e3811502a6388c2fd836b09e6140c2bd8dc101820754098814b01a6051c1d28f77005a)) (q (ReplayFast.packedGroup 6 0x4c1528aca8027006400980231f361b54002838f0006019c0be80328047004c284804d0f86008c068406780261424026801909ee008c02f801f0a7e12dc7cc807c809b004c00c80230006017c00f80010a3e27247cd84450daa27a43b285f3049a10dc4f5401980261424001801f0a36025a009c01f00260064533892f00be000422285f3049a298a00cc01f00260062011c0050006007c107804d0046019c25589ea809b004c00f820f0033000c4c9816f14bd0016001805f003e142400280a7003201dc04f801f00022cdc7cc8f9b088a420425b86d3009a2b22053c00509ee0e5410780050006007c4f38c2f1725027e29d83a300fb0ebc554407793ce0e8c4e44019800a000c00f80970f722592002c01f002607bc5304003800a00642a0800280cf083c25b802280bf007c02f807700cd017e02084f50a12007c00985210eca1b542c6805f004600143b58f9916761f0c4e4405f8082142400f80670f86017c016c02d13cd01de00f84c10956000c10f4067828e25a202fc01f008213dc28485210ec635840018edf12c611245c74041803e004c5328041098212ac00189928083007c0098a650026007c27981ac803f019c020801f00be13340d584b5041e248471989ce80cf01040e480010a3e26ec248813680bf004c3e440418a1208aa011c001041e0da43a28ff08027017c00980231ea6010405b84f51aa606443c6405f80463d4c0208013016e2e4c26082410322030a011c0230002004c02f886f008202dc0338acd1552142403b82c080cf017c009800116b2019a02fc041002602dc02f807d130613040a3405f813e017c00980b70082027c2248ad280bf142427a8041002602dc29f8053014e11245d282c100be1d8a053c4491731027e27a8041002602dc4a08969070e14fc26085630ea6014a03ec013016e01046a9894112d2255427984c10b21005e00b8aec80cf005c029405f8a32140c17183d51e9a04ba020c0c5002709e40d180130002010443789c906c6142433840178be6005a009c1ef0a1209e4009810509ea12e4029806701ee3ddc3d3874b0a42432400981050972014c02f8f7680cf09e400981050972014c0208001088a0a944ff4041802604146a98247002609e40828001008227f42228a0d1ba626d48668053069e37ac50940418892004a016c1a3059627c2011cdd30001004e00981c91ea6068c0fd8f53039213d41ca8e95111e2802009c013012e14241af810680270004002800301ea007c0098f6102ea2502009c001000a03d40018507096a13d429080130ec5007e25c8002802735946b08012802f146475880ff0081004e21882a2800700140e4820e8003000400b801f0a12400400f80010026000c00b858b14ad007e00980030002005c011801f1fca083c05385f51321007e00980030002007c082820f00cd007e0098003000200b400f4013800201f403880130006005c27a857102e501f600080130006277c0008873002e01f407b80b100a501f627980030002004c00b807d13b5019e05389c713220e8c4ed402d802e072426189db0bc607ca00fc00303ee245a001c003099a007c001800100e213d40168105070a142400b85210ac61d942f186d50b46204c029824d0b161eb200fc003003e1424000801709ea3e5c3b2876d0daa1c8c2d188870b1629ea00fc0030a12007c0168105032a0e14000801700ce13d429085ad00a6027c2f185450f6e1c8c4438e94813f147474083d50081019e001802d020a0654000801700ce12dc029845b0a1210cc0eb82f480cf142411e801f8a120e143b18d610d06178c000851d005a041400f843f01fa2064020c4390a063d341e984ef01a6116419e40358a561bc4113401f8ec63584000801700061db43918887003e162c5e9402d80060e142848001002e00b40388fe521f2008c1d280350b461b4c36a8d610eca1a0c29085e3049a25fa01ac58b126900b600183850a12000400b8035005a130c2f185450f5e1ed43db86d50e961c8c2d182c1110e29ea016c003070a14240008017099a00b201ac003032a0e142848001002e21cc375802d832a09f427a81a0800700b401a8003070a000400b810500821f54107862d1b6a305c4e7404193361f24447402d800200b40028035020a083c8028540806b00b40018001002e3f940918003005a00047f290f9016500b61c285090002005c016803500821dc438c871b1ac235a434185e31dfa111408282211031010600180350002005c1338996806b00b40008017020a019a016c003070a000400b802d006a130c2f185450f5e35a477e8a010ede266a01ac001002e000c091802d870a072401a8004800700040388003020a0e142848001002e004c27a835f0046014c016890f0e3214142228d610c620efc503402d8a12280477e888f0f3a06cc2194023800212e400b4003800601c40004003800213d44398013072a2472000c0030392000401180bf013d008e01685090002000c0118041018a0802020cf5300822b3456484c106b2030e0b185a080833d4c27a83850b1609a4570402d8002000c01181c913520e1428489af02a23bf444789b10f3a06cc19d40018006000427a8387005a2d7404f858b06be2dfc0be86d51ad23bdc33d816314ad00b60e4802d03923d4c4ed82cb13ca072404489e1013e05f46d389de805b) (ReplayFast.packedGroup 6 0x1f45e0830d00362a341ab901880fb01f41bd8140838712bc229848282833c843d88dc3106a050200dc1050386001e0e38007118e2a32003c01b11ae029c7298131000e284a0f9c0a7027e2a320e3c179118e19b4546830b02d23c7c5ad83550d9505e646380d282d31a2c4c38169129a05e449281f318420594263811512f105e60b4894d00e224e40f98c2102ca40141d2863d130d05a6135898709f2358c4bc40e3898e04fc317831506f20d4c2889069038e1b3c38d871d04da069c32181690e0a1a9c01582d502f21564071426b92f2029c0f98fbf04d624947bf893884d7261c1b28eef0f3a35847978978822b0c4413c40b184d602c452281151bf2290c254830d0c8e2924138c62b09f2253a135c4f1149202c4522837b0c561d341868a428163290c08a826b143a02c452586450a1a30840b28edf0f62370c7a88a48816329241388a4704d6287452190050162263a13cc647070218ac30b8ed504f61e42058c4c504d6287408a8687149e0c440588dd3147d09c61358a1d022a145c2688f3e84d729241358a4f04e229143078a4284d709ac4c782790a2209f4522835f14823d8451f8f3d0f62370c1468a4b14921204521428d822a09ac54a898e8503134c79f427d86b209e61c3811509fe09ac4c78f0914963c843d78d691dde292205bc4d1016d09c6343811484d73efc5214269997a191402940938a2a389c049843e84cf04bc0308e3e84ab14b415a424d806613e40b7820100e2358c0ba4247998a301c0cf8c768457091c115830d004e0802123c2470455092e1b182071ddd091e01381ee847f06541134117822e37d4095415d8f5e1ed477d86d51ad21b9c77684ec818708fc4048688817f0fcc75040a782ba030c56980a714d60bec34540a7814e115c4f840a782ba029c5d484d3017d029e12380a71731091e0618ad302ba401461082fb17520594535863d174900060009064848b0004259423d80023172119c0010cf908ae000901a844f00041da422580022332110c0011365087e00089d2841f00043ec4201800225da0fdc00112c107de0008ac283eb00044f141f3800226220f7c00112f907a6000844e83c7000453a41dd80022e320ebc001177107560008bb2839700045ed41c980022bba0d9c001142106be0008bbe835b00045c041ab80022f7a0d1c001151d06860008aea833b0004516419180022b6a0c0c00115a105d6000894a82e70004502417180022f320b7c00112d5059e00089ee82c700045cb415d80022eaa0acc0011429054600089fa829b000450c41478002267a09bc001141504ce000895a825700045a3412380022ad208bc00116a104560008a4c8213000453f410780022a1a081c00114d104060008a8a81f7000449b40f7800228ea07ac001124503860008a5a81bb000454940d380022f92068c00111ed031e0008b9c818b00045aa40c381862ea40628a6b1dae2e92061c0c5018629aa062c0c513e2031c5ac8ba8818f1a2c00080c7018a2eac2808ecb1dc200fc000896d13e22eac40e8ba5001218dc5cf80950c5601b460440c78c763d4c5cc40c5818a06fc5d440c580023e245d540c380022eac2898ba518ce3bb44f8879d09a6400c2758f08817f00047218baa810b021466040b78a22186a058c6470b2e19ba032ce8d0cce13743338501077a14f47108e51055601946f281d4814314d42b583430eb606ba04fc5dd20ad017e0008ba715a243345c640198002027c058805f174e2a3c18b8d9d0f3a1ea43858723057a02a45798b85163a2f0c00c875880bf02c402f8ed9013e02dc76c80bf062e04041aa80a101521c6400f8d99177902fe76c810117160c3427e82370e9902de5338a730bc2296202fc09f016202dc7e3831706f618b402f8a72816f0dec56780b390521212058c09f06f6200c790409f8fca027c0588a67167a02cc0638ace81670e645c540b18c8a02c40598a2106b2072a059c19506ae0dec79087af101a1ed437386d50a1a191427e88c7159a1ba477d40b1818e231c59d40a7918e2e9204fc09f06f6029c6d58a4a814f14340c080a71491027e3cc809e814f0dec79840a196fe08945b9409f862e387c54886fb17c501ee316807a812f191c4b9408d80021a82044c68d0a0206fc784805280fb231c578407780020562033c645070e3d6202fc35f04e20e4a026c37b093501262578e1b02a501063988678804f0004013403380022612016c00117a1008e0008ba2803f0c1c833401980022c82009c131000f114c2578668800b03cc28c80e50dc6045a001c0f31cde12440728dfa8003092c0008003000a081400f80410a12001c3e18003000a02245d040078006001404481c9003e000410289ec800b000c0028fe5008214241b2800705b20014001801f0986178c0248b92800f000c0e4801f000227c40df89ed088612444f440058082007c28480130142004c28480050082007c00087c31eea2e9402085090f860d9427b8003020a007c00082950a9615a409c81331f96001c3ce84631675004e2848005008213dc00181c9020a007c00089f10fde26a41c38365011a3dd40b884631391001600f8013000a2b4c1658ac88027007c00181c90059001602084f70006072400f8001033a0e1c29f8b95092210cc2ea40038002017c8408019088a00141c7800300ce00cc02f801f0002)))) (q (q (ReplayFast.packedGroup 6 0xdfc05980c102ba144c79f84d309523b840988d530a22112c503824b139903060598071034203040ea81368183064c05985031d22052c2bd8dbf018200940988f5300e209140e5862f1aa603141ad81bf0356068418382b705a60f54171870281d7178c29b40b3809a05c42998b4b00ca2b7c414879d18c62f22050c0eb0c3d015e3ce8d6101410136026805706f6070a02bc17b038e041a026c1f1009a1fe4083404d871e013404481c506b202cc02b89cc816707c41bd80b2838f01940f841c582f6354c083417b832607c4172842680af14441478192809b071402b804d06f60c8486181f109fe144c79f817b15cd01360e2804d03e2073c4d641c583b601340f24057809a0dec02b8a090fae2f6202bc359038e231c503404d83ea075c02681c51c26036c02b8efb0dc219146b48fe317b1075e0f88f8903ae041a0fac37b02ba3e7c0e141f38f3a3bb20f8c193061a0dd486181ca83cb0dec0f290c3140e07b60c98fbf15cd07961c78ce483bb0c4432386171eb21e4c2708c5e83af0e640c940a19e5e064a032ce8d0a2a14040eb80a100c9075e0f28064839f13fc3ef817b969205ec24784dc809b0c7c1bd804d21862f62026c6450a1a0c7c1ac804c838b2c644638b1a820f075c51381c514f2041c6108165039e2a140c986451dbe14343d88dc31ea22a0a0ebc1cf150a43340c941d18ada23d20e7c10703a2134c4cc81cf144e07567df819283a3390c08341cf838a29e40c9900513322a0c0e28a79020e30840b2801a838b0dec0e28192838f14343228321009907163ee8a82838740cc573419383262eb40e38ad5038627d41bc8e0f0389071e0c98bad038e075c76c8d7b03a1064e0eb81c709fe064c4fa8f5303ba29ba0e3c1c7039e354c53741c7838e2eb40eb81cf14de01c456a897103aa2eec85b8b6f071207b402b80db0a02390c2b5815c83db071c5d681d716823b2c055807115aa0dac77086e10dce1bd43da85b71ed2097c2f1812704ce1dd20eac1c7175a1a1c0eb41cf839e075456a41cf83ae073c4fa81dd98ce2ed20e3c1d7038e0de46bd81ed15a9071e1c781d115aa07545378089038d07563fc81d683a3075c1c781c7039f145c140815c838f33940e2d0c31769070e0eb81c189fe064e784815c830f131c4bd4163935a3fec573415d905619145db4151849a028a0a6cd53018602ea095cd53018603ee01380a2817704e402fc0a3004e017c0ce81e3020605441c385db056e0c1c7f08efb02121ec406f870f01c20bf41c48f27043a0d6c44e80b0803f191c1c08307056e3584385801f0e2219fc17e81f704be3de202fc0a300be0644013818103fe072202fc05f01460894013800f03b9017e47180a301be036c0138689040e367405d887100bd028e10780fb014605d41008163058613f41b2823d1e5e3efc0ae400f9b5a003a051c0fb014607bc1ab822b0299028e0c3816f01f613f46dd879d1ac204ac0514187830e306a095ceb70255061e09d832701ea08047808032830b18b405341518c8e078a0a6c1ef047a013409dc50d025504e60008076825700041d2412198fe1804640411186d209946d48111019e0a2c1278f2a822309940884117838a070c0e38c3682270cac0e0408381063b1a088c38901e608c2001c0f30006390c7138e6f02261dd201dc2131cba00ec08d40dd89fe22ea069c0a7027607ca05ace3f000100b632381d680030004011c0710d190006011802d02e602d40d98001201902d66da8147060a078a056c5d90f7e056a011c02d020605cc0b38c670045028e6e981fa805b061c05a8187030a05cc056802d03ea08140a6402d830e3f9411f80ad030e3f94082802d06f6028c0c280d32102044407040d381ba0e4406940ad830e028c7f28105005a0d641bd82c302e6064c0e780ad043e054426184850bc615ca056c3591fca061408b87190e36358438886d51ad215dc05681e3101615ca056c1f10b1a3f2c7e18d75024204e42a88611015a04ac15c85c90a5502b60f885730bd2169c1118781015a17420c9c1871fca04140168173067e0984095821f0616064a0e7c1871fca0414016835906f605cc0e7821f02a2130c38a8484839f061c7f28105005a0dec7f28105005a045c38c86f90986178c14f41178f3e045a0c3c027030e05cc07a807101f60e2c1b2836707420c0411e8ed50065061e013818702e603d42638032830f009c0c341939bea0d6414c4187806608f40f78173044e09c20b9d00502e6134c34641739c864014346416381f608040b781ff006500b60f781d51f3e05cc01680a302c500b60f78f9f044e05cc084836503aa191c76a802c82c7058c182802c830b3f942fd868e816b02d40788fe716920d2c0c2818703260b7c35e411586ee04520e3c1c507ca31020e2c1c307f60f8c61c41c387fe0ff416d41ad86421ce20cbc81d0e65060e20785b481cf32440738c0682f30f541e784dc81cf065c63b40cb84de0db406581d1029e060c07341418c8a073a089c05b08161e82073c0e7022504561bc8a9682230e440d640e786da02d476881d10526016c742407d81ce388200dc4c70229001e08280070036143c1bc835700fa19147908b59009a3bec3d787b514260c0418f80db0daa1b9c59186ed011605940dd81c5022101f60bc801b0a1e0de432281c31df60f1406d8e268037) (q (ReplayFast.packedGroup 6 0x7a461081511362262c0888365008226aa0f0c0530a1a1a1c0f48c2102a219140f883871fc21ebc3da86e703c220e432441f18a1a30840a8898b107e358425041e983d21a220f6c05313a227844ce8fe509fa139c4d841e98a2a13fc0c6838b10fd049e34581e9142e284c344815113420d9476b8663024e26d20f4c6890a2613fc0f489b5184227f43238cbd092a149a0f4c68902a226841b28a131dde1e7457289fc8127145427f843b0126100c21441cd8856385470c811a839704b45be41c98c562c4a0dfc1cb17fd06f661a8193187d066e0c98c3c82f3195c660416384b609743b0816282df3c8405f87af026235a477081a11ddd049e0b28c2081af05e421e40c79382270c4d18ed71319021627c8624809f3ad474b8fc90e1100d684e87af1e5d005e00b8ae103921a1c00b8ae1006a2ac4089836915ae2bc402789af0656354c7b88dd514522afc1a484fd0d521a143d78acd0af20732027caf1002e2b840e4811315ae191c188804f1452084465e8b3315da2b343de832502a60214661404f806a354c5584035802e2b840888949039200d41b1804f018e2bc4721814509a22bb4804850d1452170c37940c7802e06f4570404f802e2b840e485cd033500d600b8ae10392066c00b8ae1157e0e2408981c9006a28a47708ecb06d600fc0558d5d1ee201ec0af854d04be049a01ac1112012252200bc38f0d1606fc00b837b02de26bc7f787191ac2035c55881c906b21be47fc8aed09fe044c11a811110b62afc063826101561c7c11685cf0b92178c14f82a10cfe1b942bb804f0c8200d200bc16f135e3fe400b40c78392144c27f8111085e08b42f880c681af035c0f4416f871e04444a4816f037d044e0888949153e044c57081c903da05bc4d7806b1ff22bb42898f3f03df134404d8bfa83db044c57081bf837e28a2089c1bd15e22a7c2cc81111292044c4d7806b039232d45fd85b5082a390a0dec6870391044e0e4811303371a1c5784113822225240e484ff117a0512088c1ef15e207c45668111156206f40f88acd15ae0adc1c081ef15e2044455885cd03da2b841ad807b1eae0c1c32387070e1e1a9c17f82d311ce066c09884a9022626ba088c1c91e3e28a40df8ae102222afc27e81f1159a1a1456b41f183de2bc40e481f103da2b846ae83251d7a0dcc56b8abf0c8e1aa43d787b31ad21bf40fa8ab11e3e082427e8a2883eb179c1b18261117e0a7c14d833883e307dc51481c903ea2b840f88ab1153e07bc5788d890c061e743d18abf1ac21a9c7b089af15ae191c76f85b315da03cc3f081c683ef07d47a98ae083eb06fc46b8a2883e3072478f8a2903e22afc08881bf15c107c654f81ef15e217dc56b41ef83921a1c57081ed86f606fc51488d7102a08ec56641e98fe607220dfc35906f611a40e4404980923bba0d0c36506c602c20cbc1a119a633540cb8ccc834306840df81cb1991068666881a11995079608280ba80df0f6403741dd87b207a20edc3d90765075e1ec8e04801f0fdc00741d58b36003a0e7c3f9001d072e1fa800e838f133c00741c587e6003a0e1c3f1001d07061fe800e837f0fa400741ad87ce003a0d5c3e5001d06861ef800e832f0f74007419387b6003a0bdc401001d05de1ff800e82eb0fec00741738b3a003a0a9c597001d02fe2578152808313e402040ad8a3202b2017c3f1005d00ae01580be82e3065418c4019871e00620b7c105011100e6280877b007235f20b1c56d0145007e0c081910d1a0534091835b003e1e7477781c8805b00b42708679003e1e720aecf530422014a036c06d001d05460ae85fb02a20e0476580cd1dc204c403885011c8612a40b1881d00a63b7c3d88dc302de0fbc4d7416f8c9e14440bb903901b9058e7218d531d963b8401f850101ba04a426e812f0ad6099c07f85f91c96065c214415d82a2354c038868713aa26d479787af1ad2318c509415182a23b2c066815d028a246a0aece4309523b2c0668ee10262140440e805313ee054e1f781530c5613e419b87491e29054634389fc828b111c007413b89fe065a09bc48d07ad04ce5898a33028a2c12026c04d196904ae12985b4822f32dc2fe8cb8803b007465b410780ea38c207ac5651c31036e1bc81a681a319141d240c7a13e056a062c0c506460c7c18789f2818b06b412140c18eaa1d5a059c41d022e003a051c41b07c2003a033c027006700cc03382011dba1ebc6b480a31e02318c07a812b0265019e28880668147054405181ef011203d40b78d2f0065019e09d817480bf143c033404d8bfe32e2016c38105dd003e0598107001e01341b2802d17962f2427d80410325015e1c081dc805b003c026802d15be2f24059810718ce05cc4ff40418c560102016c00f009a2f240c980b3020e191c7f08f810f5d003e01680c100be003c0598107018a281c02b8eec818b075402fc05f001e02cc0b1810680bf031402f80b3020e319c0f640c5805a030628b8f3f005a308400784dd092a20140c9405f8dba1ea400780b31e0a041a016c0b3020e003c09b8c670395003e059810701821a1c068802d018a068402f815d001e3bec06380db05760242062c0b3020e030434384fd06ca064c80281ab008218ac0e540c183821a22059c0b30182354c038819302ba144c79f84d3018a2abc4d68ae70c8e0c4483040c58326) (ReplayFast.packedGroup 6 0x7640ba8c4283b307640f0c48701b9076604680dd00861ccc298852d08aa117a0e7c1ab190d06f60d58177187d05ee0de81c5035a34f209bc585005900862c0802c801f008400781cf02f6332a030c061026d003e0108cd5001e33320e0c60b198106fe6d1855d023106ce251844082d707743a082748277157c09d4065827205aa000c065000103de07b80008037006c00040138026000202fc05f0001013e0278000835f07bc00041a38f7a00020a8c151000100e601c800083433a5c00040dd81ba000205bc0b7000104ee09d8000833b1f7c000419b8ff200020c8c27f0001062e71f800083032074000417d906600020b8c829000105be770800082d73c2400041679c4e00020b2c70900010586291800082bb134c000415989a200020abc5150001055626b8000829f145c000414d8d0e00020a5c5270001051e292800082871404000413989fe000209acf3f0001032e093807f80fe0134065807f01c9048e0e08d4a81cb32dc3008cb48197000427f80cb1c2a10ac08d80010a2a00f42528e2701da3cfc09d84110211032e00084250196048c061805b01ca0422091c07f084a048a065c07f084a02e406581239cd6028a088c10900b6030a083c00101ca041a084c0011c8602a438480c3021e0422002c0010a2a13fc07980050ded04263d08774820f000427f881d0e1210bc06d8f3481d31044065c40b0187000427f842b021e389a054c00109fe082c713810f039901fe03f80b902363a4c000870900ff000427f8df901520464079800109fe039426e840f081210a403f8e3e8173390c00040a9800202a428a8f3f082a0222054c001021e1dd2048c091038a070c62440919a8605dc61a408d8d26000203bc3250d1500ce13984ee805b16d406185ae804f33f412c401f820e0244074862280031a340138033005a01dc00f808d06ce3694193834901720004787817c803f1a3401680770272007c0138033020e369415d834b017a3ce4311402d8d1a042409c8221032200b40c083810c8e0c4400b8139004e00cc3158c67098e000405480cb024504263468027006604240018f530a3200040d9879703e5042608480010d1a009c7a9803282133efc63381ae8207362c06dc03d01b5009e013808c81cb13fc28a80e50dc5040661281c11a45036e021811a814319540688cbc80d343940ec405580aa266a02fc4d109ae098a02ac4710006231c4cb401389ae11c408285fb09523f6c46b80a11ea60334729805506a2132c08d813103160cd40348411082a036c08080bf14020864009805e820302fc00b40db8c6e05c406d807b1a6234d40178c5681b718dc06d816d0e763262044c779018633a2011c02300e2028404480710666031465640fb81f6070c0c98d4881f735040d58d38818716a4061868881ef393c34540e386520062070c08b01b32ffc0d68cc881af071460340938bfa024a061c55f0ab63a5a05dc07d0bfa346c0e28c268127346c0c98d2080fb01f40c981ad186101f669c81c51875019e72a8f870f0a028a00dcf530fca024c06b80c300ce1a1c5e7801b1761019e28080671ffa053c0ab809301ae030c0b2807d0d0e2b8c0b58bb081533d64270864a80cf035c04980a90186131c04980d70d0e019c5ca813f00ae2ec2054c687179d024e0618359012602a45bf8dd3022214441478bbc815323ec0614093812618dc2808ed106b2030c1908195020a02a459e8b5701c6028455940a9846e0e3c05480cd1a221c6c08d8335049e35a413b86768127030c0ca8093017638ea06bc0d715ea01c45eb837b17c6030c06c8861014d0366066878681af2f8c2808ed116be030c06b8bd702ba21aa06bc511032a04141aa80e30642029c2e080930bc638ec07680d68187030c066877701b1030e46b81511406394c09889ed08da283c0a189f8817701e426e40af815e2ffc0e18c04815f05dc05740b197de06ac5f640af838a3332049c50106dd021600b8a9b118e2a82033cb950c5e2f3a031c06101d20554012814b02c101260248d3b035a30ca024c1c50335001e0038b26806b195465e810d0281008660281bf1805000601a810901760d6401080b10186051c0f1830b1d06012438c80011ac23b7c0d140498042019c058402183c600d40848021033a183c080402180c600cc01a810900920c2c1848147004203da024c03502120dd41aa804880c7041401a810906ea0d54115804987261c6c6b48048806b078c01a80e11ba6067403181031ec23efc0a3406383c600d40708dd3033a0e2404281a11e4d00d60f1806302060adc04280b106fa024c01a819c812707947f2803280c7018c0ce8085016209840d081e304061e740244063852a078c1c58d5d01ee018c6bc408583ca00cc7f2806783c605340a38fbf033901266318100805b191c316835f005901062638056802718ac31689ea8007000c0ac80131ea63f940a382211dae06ca009c00300820564033816703661a540a3801320d5010600180411ea6051c10f83611fca08840ac8085036501060018159043e010410f81b306d6140c1b18f0b0091010600181b3006605640a380af0d3e03ec0b3400389fe1a1c0f08df909ba01046058003012501060f084ff1bf207340678041070e1a1c0938151021e03cc0f6816f0b9a144431c813513223b5c4ef416f82de273a020c1e10d0e))) (q (q (ReplayFast.packedGroup 6 0x8d409c81a10022055c2c2855b0b26052a008c2350316001400881a11d4601ca008c235031602e400886090305004605c8167046a001400880590509004609c801101ea10ba039c167027210ac00880a280b308d46e5805880df001404c405980b2059a003c0b302b2001a034c17502ee308a032c1a11f92059200ac58f002a3d7a031c36703a101860288137015d013e32286c6800b013c05c801f02aa00140328cbd01a205140bf4005800a02e202cc5bf0315013e0328654809700f404a8059013615b412b40339536037c57e401f803e02e2017c3cb01661064023813a8043012c00c401f803e057432a401f803e0574134401f803e01d40aa815d0211007e08d80c902aa202409c811902ba008421a855d02ae007c3068063084a13bc09681bb006608a4194804e8043046c0648155027204640ae85fb00c215b40818733084a00840a68161003e13bc094802f037501860aa80518146012e044818a803300640d6817719a501261b28bf2807f030c8728164807704c4754401b8036014a01ac043008e1aea004c143001100c61c5818c801305bc1b5800900d1001e00381ad02ee34ca014c0b1005206b4642402982ee02c2010c0430e6614c471480dc803b0c8c1414019980a06ac6004007985606ac616400582aa05740108031000a040c003814d0032022c2c18cbd09b6050418f8d0c803305540ae80350009001e0aa815d000a06fc081802101c216d2002c03102ba05540038075036a022c040801d0ada11ec1058f351c32394c174852d0cae00640028073042e00a40538b11164e2c8c3568a3c8053394c0a6813309b6073c644401d800e05740aa8110800f00c4010815502ba058c01f815502ba0084018802902c6046c05581190ada036c23d8f350076033400e852d205e31840378007014e0bac58b402982c6046432a803f01b63cd43068435055231840a08028807f195405180910ec208bc0a0403b81b61cca01ac1bf0206008406c40318372046c0558119036e05740aa8e53019e0324018832b064e084c01a84251b16214c39980050a5a40bc0a68185014e08e4037403580620cac0dc815d0caa00840aa814d0b6a02440a0817f03aa345a018c1b9023603240678155006215b40d08f630652086a018c1b90236033c0db8e53027204640aa815d0062109401a803b01460954030403b823610940df85b502f2038c26d817a806b00c40aa81b9023610940ae8033037e18140c54033837205540ae80a30ec2096401a40318372046c064811902ba05540d08d8b0e660074017c02f065a195c12c82a90ec218340bf8028805f05540dc811b01921ccc2968d8b02320574194902f006900a60de8d2880430ec40d08155038607140ae8021005206fc61240298042046c0aa81c503260ec40ca8029009200bc5f6803103ce119439686c3006606c45fa811f02920b0c167821b181d00ce5f68119023606540dd8c2b00ba062408e80bc805f055401083b1005201240e28193036e30ac1d880a30ab6070432e817a805300841d880a30236033c7e7402182aa0ec40ae8110803b01f4300801d184a06b47358d1c800b00a4010801d023210d405180130042007401485fb0232036c3998e4b01da0012010c013005217ec010802d0b0a040c05d4029805e00a4009803301f6007402d81e10f4100ce01780290bf6004c01685851a3e064c68c4029805200be08380a88057041c26e4029802600a400e86011a2e064c0a38d1d00b612343d040298bf6008401685850125004e0aa807f00261044047802f02b2055402f8029028e053431b8335063600ac688873b160e18ac5d086730fe100ae18d83350c6e0414015813f0c5e320c698809d02d609040e98cf2805718dc31681051a62154c0ee874103b500a602f80a7063a0554009808f030a18dc2088331020a34c40b58cf31d8200ea009c155023600fc019802902aa004c065802f020a012c72980d300560142037ca3d16461a7c5934051820a31ec201840f17f232c463f854f1939012e0148119002600bc300811701ae32d2019c02902aa004c065802f00660144037816f0232045c06b804a80df0cd418d8c1e80cf18dc0c28bf0805300a45fd40519ca6034c5f4404b97d6309430080d28053055401480830096046404e815f0252050c1208066809700a40aa8013019631c40cf8cad04a203940284029846a055400980cb005e327401980291ca6034c63840298aaa00a408c8105022e10d4658804b00de1ac439481d701ca103c65740519ca6034a01fc0cd0139004e01f8155013a0564009801a807f17ec017810500a22fac0158c7b0806103c63e8c7f0a9e00fc64e405197f6017c0a68155033e365a01fcf2b1ca900be028802f0067046c01f816102aa02740a1803280a3017c028802f02b205547f280e680a300bc0aa832f048d00be20a8411005e104420a840b02b205540828d251a3e31b411985fb00a100be31b808f021e34ac58381051a3234946298599005d014602886371a55014606580f700a206a404e801b00f605b464a4051830a34646928d1f024231b402883b681cf063407340d781e614ba03ec12301ae079403e412381ae048c61d81ab1889048e0bb81ad1a91035e06b81e303d202340d0804303b2362c09141d983b206820f4c1e3186231140f2c55f078602320f1c1771862) (ReplayFast.packedGroup 6 0x42007c009005900060008009001e00f473380471e6a00460ec8018801f000402081c70012300a000c009001e002c01d8e3d032a04943b4805d031e0004004800f82b200ba000c03b1c7a04943b4805d00e200240ca877d002200040518493001d00460ca818e801b01040e3815302e600440248020801300340d18008801b1954009800b0012056478c8013001206540e58030801720ac00d804e8013065401580130076005c6e080091aba3af400683250692018c00e800b00dd007602580370149005e00d8013002e005400d801318ce008a009c195002600ec71e8195034633b409680dc8003000404480b48037009c012801d16b2050c0c0801a803b009c00e803a804f00fc0198027004b0054012403f804a00fc0138014807f066c0018035000a1fa44cb4025804a0014026402583363efc012403396b200d2009c03f0066004a01fc16701fa00fc0224013801a0592000c001026d0026009800880a30004033404d8002049a025c001025501160098726802b051400a404180da005201cc00101a500de00084e2806b004c0294033802607aa016c10b002900ae009809a804b00043364023800228ba00ac015071e00ea00ac0050026005448e803512dd00560158039000a00dc00a818b02ce06cc0ac8025001500560008157005600e40028139079604dc1ea8f4d025e008c0198013000205a40a98487002a00b40e38d4c806f00dc24c8032806f004c3648167006e38b2016c0131226194400989111dda2482015c0131c7a00b40504023802600ac323802318ce246a016c139091e02e2005c01302ae068c05c804100161c9c0c88289086a00b2020c1390ad500960ab8013008204e47a6800503be03742468459031607f470a83c101aa0854012404182ae04e47a6812f01fe15aa01ec00100c100ee000868a806f04e420940338272196200ac497002900c60ac8e608023004451e402180222c8a00fc0110b6900760028150801b004c02d90e48003055c00980370066050c0a58001029a00c400f8baf0042014c0c0801d001a1c9c2b5401d82ae004c0a68033028600dc0008031175e008402981810296123400e402180d2008405f403780020534018801f13e500ce00f8001029a00cc01889f2806700040a6803114da319c5d7402186a200ea000c0130002068c2b0400182ae04d41c780010042055c00980590022007c09c85dd013e00f42148f4d1cd238ac4298033068a0cbc0254021806e055c09a8001004200f609c81650322023401e860b00650086009801f042a04e432c848700410006018801f008227dc1ac8fe30f521c8c7e2800113550106009832106b201040ab80450286052c2548031003e0564036837b06b20c841c790c3034e04c4755832f0a862e22022c0130062007c48d814d0eaa25bc1bd90c312e5010680c8052803b006400e80508067056401940358182061c4bd862b0c8e015c76a8f5b02620d4475489328063191c65e86550172122406e402d82b20082012c1590316028c2c081a1014602b4016401d806a04ea008c14d003a055c57d80ff01f217cc21c81390172123402c8011077a10241e680251d1201cc0ad4011803a4204008801f018e004c0298b59010900ae00980968047004c745401d829a00740ce8030803b004c0188023008200ac00f899714660074035832314f6295431584bb035e014a020c02b003e00445898c67137900ae0158041064213640088b0106ee05f2020c01f002226dc4e08377206500ae0188023003e00ac008898c8057004c00e802b00a6056400f806d035d00ae7fc80310046007c02a401d8026007c015801d0062008c020837b002224a41c889528083004c499897b027a18ac020896e803b004c00e403980260282015c013003e00aa019c48d003100c600980330be214e40188157027210e430a8585079a01640324033829a004401c8045002600440198950808b004401c83591f8a05c438c403982262a6c08a90328067004409c8157039200cc2178cbb1bee056a019c013002200cc0ab80eb051100c6009801f013600c40f583cf05e60592018c013003e436c0b3402b80222452013c387016d004e015815700f200c409c8135034607340088039017a017c08c80f30026100c2048435079a10a4143807302b6009c0268044804f1a2c6e8825904b6009c1ce824880e7117406e401382ae00ac09a805f023203cc03c8139039a02f4067818b00e60eec00985f10bde07e415681a4802700ac03c8157026a04e40e680bd0316033c02f811901e601cc2128039081e00c400881a300260394022caa51646021c593401382ae00ac09a8139039a033c03c80bd00be0464079818b00e61094009840f00ee0112039c1390852106c3038e170b1216f475182bf01dd017e074802a80633f94002814f005604141068b4901e23f9c482843b011e103420381a90062017c205868b18e617ec0ee873f0e5232cc6618725197d017e0628769031900e602f802b81720014015403780b202e2001c005000500360068037007101be02c8196807f00f401f40698c8a198c05f81991da900c6018833280b3001426e401182ae004402c813900d2100c0a54069800a00440ab81390296123426e406580d2040202cc01102ae04e411a842b00b2016c01b806f0816052a02cc07300b208d4032810c80e7)) (q (ReplayFast.packedGroup 2 0x2e40ac8014800302e400081590a8200d2000c0b900b2010401d800b1c7a02e40008009092600540038051002200a2003c0150076002c71e80b909261254000816f001200e40088cbd001e197c0068325000d004601d800b0716357400f400f80820024602400b801e02e4004800b02b200f4021813b084a) (ReplayFast.packedGroup 0 0x760004002804d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25377 : (runProg 6 (evenMask 217) (s25377,get4 s25377 0) p25377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s25377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4094 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,(R Z5005 u106 106),Z894,Z894⟩,⟨Z1838,(R (R Z6784 u16 16) u80 80),Z1838,Z1838⟩,(R u40 Z2852 40)⟩,⟨⟨Z178,Z4327,Z178,Z178⟩,⟨(R Z1121 u24 24),Z5144,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2212,(R (R Z7233 u24 24) u88 88),Z2212,Z2212⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z346 103),(R Z4654 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1413,(R Z5333 u106 106),Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3561⟩,⟨⟨Z545,Z4863,Z545,Z545⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5567 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2602 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5060,Z943,Z943⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6819 u24 24) u88 88),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u1 Z207 1),Z4425,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1172 u24 24),Z5202,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2238,(R (R Z7405 u16 16) u80 80),Z2238,Z2238⟩,Z3327⟩,⟨⟨(R u1 Z414 1),(R Z4744 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1432 60),(R Z5398 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7656 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3618⟩,⟨⟨Z580,Z4917,Z580,Z580⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5632 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2660,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4170,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z5089,Z999,Z999⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6863,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u102 Z282 102),(R Z4471 u91 91),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1304 u91 91),Z5229,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2255,(R (R Z7437 u16 16) u80 80),Z2255,Z2255⟩,Z3412⟩,⟨⟨Z476,Z4771,Z476,Z476⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5444 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2516 113),Z7754,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩,⟨⟨(R Z617 u80 80),(R Z4945 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u102 Z1757 102),(R (R Z5689 u91 91) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2720 113),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4228 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5116,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2151,(R (R Z7073 u16 16) u80 80),Z2151,Z2151⟩,(R u60 Z3062 60)⟩,⟨⟨Z314,Z4531,Z314,Z314⟩,⟨Z1348,(R Z5261 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z7490,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨(R Z510 u106 106),Z4821,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1508 29),Z5499,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4973,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1822,(R Z5838 u106 106),Z1822,Z1822⟩,(R Z2782 u126 126),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z5015,Z920,Z920⟩,⟨Z1852,(R (R Z6790 u16 16) u80 80),Z1852,Z1852⟩,(R u128 Z2871 128)⟩,⟨⟨Z183,Z4348,Z183,Z183⟩,⟨Z1140,(R Z5172 u106 106),Z1140,Z1140⟩,⟨Z2218,Z7281,Z2218,Z2218⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R u40 Z360 40),(R Z4659 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1418,Z5346,Z1418,Z1418⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7620,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3570⟩,⟨⟨(R Z559 u91 91),Z4894,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1581 93),(R (R Z5591 u91 91) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2612 113),Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4144 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,(R Z5066 u106 106),Z981,Z981⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z6826 u24 24) u88 88),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4431,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z2242,(R (R Z7417 u16 16) u80 80),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R u65 Z441 65),Z4752,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1453,Z5418,Z1453,Z1453⟩,⟨(R u49 Z2490 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩,⟨⟨Z593,Z4924,Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5639,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2667,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4190,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R Z5095 u106 106),Z1009,Z1009⟩,⟨(R u40 Z2050 40),Z6872,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u102 Z286 102),(R Z4491 u91 91),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨(R u60 Z2259 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3427⟩,⟨⟨Z483,(R Z4777 u106 106),Z483,Z483⟩,⟨(R u93 Z1489 93),(R Z5450 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),Z7782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4953,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,(R u62 Z2743 62),Z3992⟩⟩,⟨⟨⟨Z141,Z4235,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2158,(R (R Z7095 u24 24) u88 88),Z2158,Z2158⟩,(R u60 Z3072 60)⟩,⟨⟨(R u103 Z330 103),Z4539,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1357,Z5271,Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨Z517,(R Z4831 u106 106),Z517,Z517⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4981,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1826,(R (R Z6749 u16 16) u80 80),Z1826,Z1826⟩,(R u63 Z2802 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R Z5037 u106 106),Z927,Z927⟩,⟨Z1859,Z6799,Z1859,Z1859⟩,(R u49 Z2902 49)⟩,⟨⟨Z187,Z4370,Z187,Z187⟩,⟨(R Z1145 u88 88),Z5179,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2223,(R (R Z7302 u16 16) u80 80),Z2223,Z2223⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4733,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1423 60),(R Z5359 u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7640 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3589⟩,⟨⟨(R Z563 u91 91),Z4907,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5598,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2616 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),Z5074,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6843,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u62 Z2965 62)⟩,⟨⟨Z264,(R Z4444 u106 106),Z264,Z264⟩,⟨(R Z1198 u88 88),(R Z5215 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2246,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2246,Z2246⟩,Z3352⟩,⟨⟨Z459,(R Z4756 u91 91),Z459,Z459⟩,⟨(R (R Z1463 u91 91) u124 124),Z5425,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2508 113),Z7694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩,⟨⟨Z601,Z4931,Z601,Z601⟩,⟨Z1712,(R Z5657 u91 91),Z1712,Z1712⟩,(R Z2676 u124 124),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4206 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z5102,Z1030,Z1030⟩,⟨Z2083,(R (R Z6935 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z290,(R Z4495 u91 91),Z290,Z290⟩,⟨Z1329,Z5242,Z1329,Z1329⟩,⟨Z2273,(R (R Z7454 u16 16) u80 80),Z2273,Z2273⟩,Z3437⟩,⟨⟨Z496,Z4788,Z496,Z496⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,(R u49 Z2527 49),Z3718⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4960,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1800,(R Z5733 u106 106),Z1800,Z1800⟩,(R Z2757 u38 38),Z4007⟩⟩,⟨⟨⟨Z166,Z4262,Z166,Z166⟩,⟨Z1102,(R (R Z5131 u91 91) u106 106),Z1102,Z1102⟩,⟨Z2189,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2189,Z2189⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u103 Z335 103),(R Z4564 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,(R Z5294 u106 106),Z1369,Z1369⟩,⟨Z2329,Z7516,Z2329,Z2329⟩,Z3506⟩,⟨⟨Z524,(R Z4839 u91 91),Z524,Z524⟩,⟨(R u93 Z1534 93),(R (R Z5525 u91 91) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z3767⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4987,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1830 40),Z6761,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u103 Z2819 103),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z5047,Z933,Z933⟩,⟨(R Z1866 u104 104),Z6811,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z191,Z4379,Z191,Z191⟩,⟨Z1161,(R Z5196 u91 91),Z1161,Z1161⟩,⟨Z2230,Z7350,Z2230,Z2230⟩,Z3320⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4738,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1427,(R Z5375 u106 106),Z1427,Z1427⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7647 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3614⟩,⟨⟨Z568,Z4911,Z568,Z568⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5604,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u60 Z2646 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z5082,Z992,Z992⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6850,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z275,Z4451,Z275,Z275⟩,⟨Z1278,Z5222,Z1278,Z1278⟩,⟨(R u60 Z2250 60),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3382⟩,⟨⟨Z470,Z4764,Z470,Z470⟩,⟨(R u29 Z1469 29),Z5433,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2512 113),Z7736,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩,⟨⟨Z611,Z4939,Z611,Z611⟩,⟨(R Z1737 u38 38),(R Z5667 u91 91),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2682 49),Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4215,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5109,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z294,Z4515,Z294,Z294⟩,⟨Z1336,(R Z5252 u91 91),Z1336,Z1336⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7471 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3455⟩,⟨⟨Z506,(R Z4806 u106 106),Z506,Z506⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5489 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2532 49),Z3735⟩,⟨⟨(R Z722 u77 77),(R Z4967 u91 91),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,(R u102 Z2772 102),Z4029⟩⟩,⟨⟨⟨Z174,Z4318,Z174,Z174⟩,⟨(R Z1116 u24 24),Z5138,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2205,(R (R Z7199 u16 16) u80 80),Z2205,Z2205⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z342 103),Z4571,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,(R Z5320 u106 106),Z1376,Z1376⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7564,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3536⟩,⟨⟨Z536,(R Z4845 u91 91),Z536,Z536⟩,⟨(R u29 Z1556 29),(R Z5535 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2589 49),Z3774⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4996 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z6780 u16 16) u80 80),Z1834,Z1834⟩,(R Z2835 u127 127),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4095 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z904,Z5006,Z904,Z904⟩,⟨Z1846,(R (R Z6786 u16 16) u80 80),Z1846,Z1846⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z179,Z4331,Z179,Z179⟩,⟨Z1127,(R Z5150 u106 106),Z1127,Z1127⟩,⟨Z2214,Z7245,Z2214,Z2214⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z347,(R Z4655 u106 106),Z347,Z347⟩,⟨Z1414,Z5335,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7576 u24 24) u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3563⟩,⟨⟨Z547,(R Z4883 u106 106),Z547,Z547⟩,⟨(R u29 Z1567 29),(R Z5568 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,(R Z5061 u91 91),Z953,Z953⟩,⟨(R u102 Z1968 102),(R (R Z6822 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5203,Z1186,Z1186⟩,⟨Z2239,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2239,Z2239⟩,Z3329⟩,⟨⟨(R u1 Z420 1),Z4746,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1433 60),(R Z5399 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u128 Z2467 128),(R (R Z7667 u24 24) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3619⟩,⟨⟨Z581,Z4921,Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2661,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4171,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5090 u91 91),Z1003,Z1003⟩,⟨(R u40 Z2047 40),Z6864,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u102 Z283 102),(R (R Z4486 u91 91) u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨(R u60 Z2256 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3417⟩,⟨⟨Z477,(R Z4772 u91 91),Z477,Z477⟩,⟨(R u93 Z1484 93),(R (R Z5447 u91 91) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),Z7757,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3706⟩,⟨⟨Z671,Z4946,Z671,Z671⟩,⟨(R Z1762 u106 106),(R Z5693 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2731 u101 101) u125 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4229,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1051 29),Z5117,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2152,(R (R Z7075 u16 16) u80 80),Z2152,Z2152⟩,(R u60 Z3066 60)⟩,⟨⟨Z317,Z4534,Z317,Z317⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z7494,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨(R Z511 u106 106),(R Z4826 u91 91),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5509 u91 91),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4974,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u40 Z1823 40),(R Z5839 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2787,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z5016,Z921,Z921⟩,⟨Z1853,Z6793,Z1853,Z1853⟩,(R u128 Z2877 128)⟩,⟨⟨Z184,Z4350,Z184,Z184⟩,⟨(R Z1142 u88 88),(R Z5173 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2219,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2219,Z2219⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R u40 Z366 40),Z4675,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1419,(R Z5352 u91 91),Z1419,Z1419⟩,⟨(R u45 Z2386 45),Z7630,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3572⟩,⟨⟨Z560,Z4904,Z560,Z560⟩,⟨(R u93 Z1582 93),(R Z5592 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2613 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u91 91),Z5067,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6830,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z247,(R Z4441 u106 106),Z247,Z247⟩,⟨(R Z1195 u88 88),(R Z5210 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2243,(R (R Z7420 u16 16) u80 80),Z2243,Z2243⟩,Z3337⟩,⟨⟨(R u65 Z446 65),Z4753,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,(R Z5419 u91 91),Z1456,Z1456⟩,⟨(R u49 Z2505 49),(R (R Z7679 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨Z594,(R Z4925 u91 91),Z594,Z594⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5643,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2670,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4196,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,Z5096,Z1019,Z1019⟩,⟨(R u40 (R (R Z2051 u38 38) u39 39) 40),Z6881,(R u40 (R (R Z2051 u38 38) u39 39) 40),(R u40 (R (R Z2051 u38 38) u39 39) 40)⟩,(R u63 Z3011 63)⟩,⟨⟨Z287,(R Z4492 u91 91),Z287,Z287⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨Z2260,(R (R Z7446 u16 16) u80 80),Z2260,Z2260⟩,Z3432⟩,⟨⟨Z486,Z4779,Z486,Z486⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z7818,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3713⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4954 u91 91),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u103 Z1796 103),Z5711,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 Z2745 62),Z3998⟩⟩,⟨⟨⟨Z158,Z4240,Z158,Z158⟩,⟨(R u93 Z1083 93),Z5123,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2159,(R (R Z7112 u24 24) u88 88),Z2159,Z2159⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z331,(R Z4561 u106 106),Z331,Z331⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨Z518,Z4833,Z518,Z518⟩,⟨(R u93 Z1529 93),Z5516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4984 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1827,(R (R Z6752 u24 24) u88 88),Z1827,Z1827⟩,(R u63 Z2805 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R Z5038 u106 106),Z930,Z930⟩,⟨Z1860,Z6800,Z1860,Z1860⟩,(R u49 Z2908 49)⟩,⟨⟨Z188,(R Z4373 u91 91),Z188,Z188⟩,⟨(R Z1147 u88 88),Z5183,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2224,(R (R Z7304 u16 16) u80 80),Z2224,Z2224⟩,Z3317⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4734,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1424,(R Z5366 u106 106),Z1424,Z1424⟩,⟨(R u109 Z2409 109),(R (R Z7641 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R Z564 u91 91),Z4908,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5601 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2617 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u91 91),Z5077,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z2021 103),Z6845,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z270 u38 38),Z4445,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1199 u88 88),Z5216,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2247,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2247,Z2247⟩,Z3359⟩,⟨⟨Z460,Z4757,Z460,Z460⟩,⟨(R (R Z1464 u91 91) u124 124),Z5426,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2509 113),Z7699,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩,⟨⟨Z605,Z4932,Z605,Z605⟩,⟨(R Z1733 u38 38),(R Z5658 u91 91),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2678 u124 124),Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4207 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,(R Z5103 u91 91),Z1031,Z1031⟩,⟨(R u45 Z2084 45),(R (R Z6977 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R u102 Z291 102),(R Z4496 u91 91),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1330,Z5243,Z1330,Z1330⟩,⟨Z2275,(R (R Z7455 u16 16) u80 80),Z2275,Z2275⟩,Z3451⟩,⟨⟨Z497,(R Z4792 u106 106),Z497,Z497⟩,⟨(R u29 Z1501 29),(R Z5466 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3719⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4961,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u103 Z1808 103),(R Z5734 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u102 Z2763 102),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z167,(R Z4266 u91 91),Z167,Z167⟩,⟨Z1105,(R Z5132 u91 91),Z1105,Z1105⟩,⟨Z2193,(R (R Z7191 u16 16) u80 80),Z2193,Z2193⟩,(R u62 Z3176 62)⟩,⟨⟨(R u103 Z336 103),Z4567,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z7519,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩,⟨⟨Z525,(R (R Z4842 u91 91) u106 106),Z525,Z525⟩,⟨Z1553,(R Z5526 u91 91),Z1553,Z1553⟩,(R u49 Z2579 49),Z3769⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4991 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1831 40),(R (R Z6764 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u103 Z2823 103),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4132,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5057,Z934,Z934⟩,⟨(R Z1867 u104 104),Z6812,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z192,(R Z4396 u106 106),Z192,Z192⟩,⟨Z1167,Z5197,Z1167,Z1167⟩,⟨Z2234,(R (R Z7398 u16 16) u80 80),Z2234,Z2234⟩,Z3321⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4739 u91 91),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1428 60),Z5376,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2421 109),(R (R Z7648 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩,⟨⟨Z569,(R Z4914 u106 106),Z569,Z569⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5610 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2647,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4165,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z5083,Z993,Z993⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6851,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z276,Z4452,Z276,Z276⟩,⟨(R u93 Z1286 93),(R Z5223 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2252 60),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3385⟩,⟨⟨Z471,Z4768,Z471,Z471⟩,⟨(R u29 Z1470 29),(R Z5436 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2513 113),Z7738,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3670⟩,⟨⟨(R Z612 u80 80),(R Z4940 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u102 Z1750 102),(R Z5668 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u49 Z2693 49),Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4225 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z5110,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7056 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z300,(R Z4526 u106 106),Z300,Z300⟩,⟨Z1337,(R Z5253 u91 91),Z1337,Z1337⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7476 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3456⟩,⟨⟨(R Z507 u106 106),Z4808,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1505 29),(R Z5490 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2549 113),Z3737⟩,⟨⟨Z724,Z4968,Z724,Z724⟩,⟨(R u40 Z1819 40),(R Z5769 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2773,Z4031⟩⟩,⟨⟨⟨Z175,Z4320,Z175,Z175⟩,⟨(R Z1117 u24 24),(R Z5141 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2209,(R (R Z7228 u24 24) u88 88),Z2209,Z2209⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z343,Z4572,Z343,Z343⟩,⟨Z1380,Z5322,Z1380,Z1380⟩,⟨(R u45 Z2336 45),(R (R Z7567 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3538⟩,⟨⟨Z539,(R Z4852 u106 106),Z539,Z539⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5536,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2590 49),Z3787⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4997 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1835 40),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2840,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4098,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,Z5007,Z907,Z907⟩,⟨Z1847,(R (R Z6787 u16 16) u80 80),Z1847,Z1847⟩,Z2867⟩,⟨⟨Z181,Z4332,Z181,Z181⟩,⟨Z1128,Z5151,Z1128,Z1128⟩,⟨Z2215,Z7259,Z2215,Z2215⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z353,(R Z4656 u106 106),Z353,Z353⟩,⟨Z1416,Z5341,Z1416,Z1416⟩,⟨Z2382,Z7582,Z2382,Z2382⟩,Z3564⟩,⟨⟨Z551,(R Z4884 u106 106),Z551,Z551⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5572,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2604 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4142 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,Z5062,Z954,Z954⟩,⟨(R u102 Z1969 102),(R (R Z6823 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u65 Z226 65),Z4429,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z5204,Z1187,Z1187⟩,⟨Z2240,(R (R Z7412 u16 16) u80 80),Z2240,Z2240⟩,Z3331⟩,⟨⟨(R u65 Z434 65),Z4747,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,Z5403,Z1450,Z1450⟩,⟨(R u128 Z2473 128),(R (R Z7673 u24 24) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3620⟩,⟨⟨(R Z588 u16 16),Z4922,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2664,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4174,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5091,Z1004,Z1004⟩,⟨(R u40 Z2048 40),Z6869,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z284,(R (R Z4487 u91 91) u106 106),Z284,Z284⟩,⟨Z1315,Z5231,Z1315,Z1315⟩,⟨Z2257,(R (R Z7439 u16 16) u80 80),Z2257,Z2257⟩,Z3422⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨(R u93 Z1485 93),(R Z5448 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),Z7776,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4947,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1765,(R Z5694 u91 91),Z1765,Z1765⟩,Z2734,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4231,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z5120 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,(R (R Z7076 u16 16) u80 80),Z2156,Z2156⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z323 u39 39),Z4535,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z7495,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3464⟩,⟨⟨Z512,Z4827,Z512,Z512⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5510,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4975,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u40 Z1824 40),(R Z5843 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u63 Z2792 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z5017,Z924,Z924⟩,⟨Z1854,Z6795,Z1854,Z1854⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z185,Z4355,Z185,Z185⟩,⟨(R Z1143 u88 88),(R Z5174 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2220,(R (R Z7296 u16 16) u80 80),Z2220,Z2220⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4676,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),(R Z5357 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7633 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3574⟩,⟨⟨(R Z561 u91 91),Z4905,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1593 93),(R Z5593 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2614 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4147,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u91 91),Z5068,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6833,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z255,(R Z4442 u106 106),Z255,Z255⟩,⟨(R Z1196 u88 88),Z5211,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2244,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2244,Z2244⟩,Z3339⟩,⟨⟨(R u65 Z447 65),Z4754,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5420,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5653 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2673,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z5097,Z1025,Z1025⟩,⟨(R u40 (R (R Z2053 u38 38) u39 39) 40),(R (R Z6932 u16 16) u80 80),(R u40 (R (R Z2053 u38 38) u39 39) 40),(R u40 (R (R Z2053 u38 38) u39 39) 40)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u102 Z288 102),(R Z4493 u91 91),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1323,(R Z5240 u106 106),Z1323,Z1323⟩,⟨(R u60 Z2261 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3433⟩,⟨⟨Z488,Z4780,Z488,Z488⟩,⟨(R u93 Z1493 93),(R Z5457 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z7821,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩,⟨⟨(R Z696 u13 13),Z4956,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u103 Z1797 103),Z5712,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u62 Z2749 62),(R Z4002 u91 91)⟩⟩,⟨⟨⟨Z159,Z4254,Z159,Z159⟩,⟨Z1091,(R Z5127 u91 91),Z1091,Z1091⟩,⟨Z2160,(R (R Z7113 u24 24) u88 88),Z2160,Z2160⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u103 Z333 103),(R Z4562 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1359,(R Z5292 u106 106),Z1359,Z1359⟩,⟨(R u109 Z2318 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩,⟨⟨Z519,Z4834,Z519,Z519⟩,⟨(R u93 Z1531 93),(R Z5521 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2558 113),Z3764⟩,⟨⟨(R Z776 u77 77),Z4985,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1828,Z6755,Z1828,Z1828⟩,(R Z2810 u39 39),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z5042,Z931,Z931⟩,⟨Z1864,Z6803,Z1864,Z1864⟩,(R u113 Z2921 113)⟩,⟨⟨Z189,(R Z4374 u91 91),Z189,Z189⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z2225,(R (R Z7338 u24 24) u88 88),Z2225,Z2225⟩,Z3318⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4735,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1425,Z5368,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7645 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3596⟩,⟨⟨Z565,(R Z4909 u91 91),Z565,Z565⟩,⟨(R (R Z1629 u16 16) u64 64),Z5602,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2628,Z3860⟩⟩,⟨⟨⟨Z61,(R Z4162 u106 106),Z61,Z61⟩,⟨Z989,Z5078,Z989,Z989⟩,⟨(R u103 Z2022 103),Z6846,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z271 u38 38),Z4448,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨(R u60 Z2248 60),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3372⟩,⟨⟨Z465,(R Z4761 u106 106),Z465,Z465⟩,⟨(R Z1465 u124 124),(R Z5431 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2510 113),Z7720,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3665⟩,⟨⟨Z606,Z4933,Z606,Z606⟩,⟨(R Z1735 u38 38),(R (R Z5665 u91 91) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2679 u124 124),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),Z5104,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z2089 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨(R u102 Z292 102),(R Z4498 u91 91),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1333,(R Z5248 u91 91),Z1333,Z1333⟩,⟨Z2277,(R (R Z7468 u16 16) u80 80),Z2277,Z2277⟩,Z3452⟩,⟨⟨Z499,Z4800,Z499,Z499⟩,⟨(R u29 Z1502 29),Z5468,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z3722⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4962,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u103 Z1809 103),Z5738,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2764,Z4026⟩⟩,⟨⟨⟨Z172,Z4296,Z172,Z172⟩,⟨Z1113,(R Z5133 u91 91),Z1113,Z1113⟩,⟨Z2198,(R (R Z7195 u16 16) u80 80),Z2198,Z2198⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z340,Z4568,Z340,Z340⟩,⟨Z1374,Z5299,Z1374,Z1374⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7546,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3528⟩,⟨⟨Z530,(R Z4843 u91 91),Z530,Z530⟩,⟨(R u29 Z1554 29),(R Z5527 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2586 49),Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4992 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1832,Z6770,Z1832,Z1832⟩,(R u103 Z2829 103),(R Z4074 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5058,Z936,Z936⟩,⟨(R Z1869 u104 104),Z6815,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z193,Z4404,Z193,Z193⟩,⟨(R Z1169 u24 24),Z5198,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2236,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2236,Z2236⟩,Z3323⟩,⟨⟨Z406,Z4740,Z406,Z406⟩,⟨(R u60 Z1429 60),Z5377,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3616⟩,⟨⟨Z575,Z4915,Z575,Z575⟩,⟨(R u128 Z1639 128),Z5612,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u60 Z2648 60),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,Z5084,Z997,Z997⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6853,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u102 Z277 102),Z4454,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1287 93),Z5224,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2253,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2253,Z2253⟩,Z3392⟩,⟨⟨Z472,Z4769,Z472,Z472⟩,⟨(R u29 Z1474 29),Z5437,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),Z7739,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3689⟩,⟨⟨(R Z614 u80 80),Z4941,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u102 Z1751 102),(R (R Z5687 u91 91) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2708 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4226 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),Z5111,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z302,(R Z4527 u106 106),Z302,Z302⟩,⟨Z1344,(R Z5254 u91 91),Z1344,Z1344⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7486 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3458⟩,⟨⟨(R Z508 u106 106),(R Z4814 u91 91),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1506 29),Z5494,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2550 113),Z3739⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4969,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1820,(R Z5770 u106 106),Z1820,Z1820⟩,(R u102 Z2776 102),Z4032⟩⟩,⟨⟨⟨Z176,(R Z4322 u91 91),Z176,Z176⟩,⟨(R Z1118 u24 24),Z5142,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2210,(R (R Z7229 u24 24) u88 88),Z2210,Z2210⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u103 Z344 103),(R Z4651 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1382,Z5329,Z1382,Z1382⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7568 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3540⟩,⟨⟨Z542,Z4854,Z542,Z542⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2591 49),Z3794⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4998 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1836 40),(R (R Z6782 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u40 Z2843 40),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4099,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5014 u106 106),Z908,Z908⟩,⟨Z1848,(R (R Z6788 u16 16) u80 80),Z1848,Z1848⟩,(R u128 Z2868 128)⟩,⟨⟨Z182,(R Z4344 u106 106),Z182,Z182⟩,⟨Z1131,Z5152,Z1131,Z1131⟩,⟨Z2217,Z7263,Z2217,Z2217⟩,(R u128 Z3310 128)⟩,⟨⟨(R u40 Z357 40),(R Z4657 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u60 Z1417 60),(R Z5345 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),Z7612,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3566⟩,⟨⟨Z556,(R Z4885 u106 106),Z556,Z556⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5573,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2605 113),Z3823⟩⟩,⟨⟨⟨Z35,(R Z4143 u91 91),Z35,Z35⟩,⟨Z960,Z5063,Z960,Z960⟩,⟨(R u102 Z1970 102),(R (R Z6825 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u62 Z2953 62)⟩,⟨⟨(R u65 Z232 65),Z4430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5208,Z1190,Z1190⟩,⟨Z2241,(R (R Z7416 u16 16) u80 80),Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u65 Z440 65),Z4751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1451,Z5404,Z1451,Z1451⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7674 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3632⟩,⟨⟨(R Z591 u16 16),Z4923,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2666,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4175,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5092,Z1005,Z1005⟩,⟨(R u40 Z2049 40),Z6871,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z285,(R Z4490 u91 91),Z285,Z285⟩,⟨Z1316,(R Z5235 u91 91),Z1316,Z1316⟩,⟨(R u60 Z2258 60),(R (R Z7441 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3424⟩,⟨⟨Z479,Z4774,Z479,Z479⟩,⟨(R u93 Z1486 93),(R Z5449 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z7779,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4952,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1788 u39 39),(R Z5698 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 Z2736 62),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4232,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5121,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2157,(R (R Z7080 u16 16) u80 80),Z2157,Z2157⟩,(R u60 Z3068 60)⟩,⟨⟨Z328,Z4536,Z328,Z328⟩,⟨Z1356,(R Z5270 u106 106),Z1356,Z1356⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7498,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3465⟩,⟨⟨Z513,Z4828,Z513,Z513⟩,⟨(R u93 Z1527 93),(R Z5514 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4980,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u40 Z1825 40),(R (R Z6736 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u63 Z2796 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5036 u106 106),Z926,Z926⟩,⟨Z1858,Z6797,Z1858,Z1858⟩,(R u49 Z2895 49)⟩,⟨⟨Z186,Z4356,Z186,Z186⟩,⟨(R Z1144 u88 88),Z5178,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2222,(R (R Z7300 u16 16) u80 80),Z2222,Z2222⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z380,Z4680,Z380,Z380⟩,⟨(R u60 Z1422 60),(R Z5358 u91 91),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2395 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩,⟨⟨(R Z562 u91 91),Z4906,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1606,(R Z5594 u91 91),Z1606,Z1606⟩,(R u113 Z2615 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4150,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z5069,Z985,Z985⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6841,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u60 Z2962 60)⟩,⟨⟨Z261,(R Z4443 u106 106),Z261,Z261⟩,⟨(R Z1197 u88 88),Z5212,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u60 Z2245 60),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3341⟩,⟨⟨(R Z455 u77 77),Z4755,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5424 u106 106),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2507 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩,⟨⟨Z600,(R Z4930 u106 106),Z600,Z600⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5656 u91 91) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2675 u124 124),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4204,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5098,Z1029,Z1029⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u102 Z289 102),(R Z4494 u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨(R u60 Z2262 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3434⟩,⟨⟨Z491,(R Z4787 u91 91),Z491,Z491⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5458,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2526 49),Z3716⟩,⟨⟨Z715,(R Z4959 u106 106),Z715,Z715⟩,⟨(R u103 Z1798 103),(R Z5732 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u62 Z2752 62),Z4006⟩⟩,⟨⟨⟨Z164,Z4258,Z164,Z164⟩,⟨Z1095,(R Z5128 u91 91),Z1095,Z1095⟩,⟨Z2162,(R (R Z7116 u24 24) u88 88),Z2162,Z2162⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z334,(R Z4563 u106 106),Z334,Z334⟩,⟨Z1362,(R Z5293 u106 106),Z1362,Z1362⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R Z7509 u24 24) u88 88),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩,Z3505⟩,⟨⟨Z522,(R Z4838 u91 91),Z522,Z522⟩,⟨(R u93 Z1532 93),(R Z5522 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4986,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1829 40),Z6758,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u103 Z2816 103),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z5043,Z932,Z932⟩,⟨(R Z1865 u104 104),Z6807,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z190,(R Z4376 u91 91),Z190,Z190⟩,⟨Z1160,Z5194,Z1160,Z1160⟩,⟨Z2229,(R (R Z7341 u24 24) u88 88),Z2229,Z2229⟩,Z3319⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4737,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z5369,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2412 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩,⟨⟨Z567,Z4910,Z567,Z567⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5603,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u60 Z2645 60),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4163 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,(R Z5081 u106 106),Z991,Z991⟩,⟨(R u103 Z2023 103),Z6849,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z273 u38 38),Z4450,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u29 Z1255 29),Z5218,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2249,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2249,Z2249⟩,Z3380⟩,⟨⟨Z466,Z4763,Z466,Z466⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),Z7734,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3666⟩,⟨⟨Z607,Z4938,Z607,Z607⟩,⟨Z1736,(R Z5666 u91 91),Z1736,Z1736⟩,(R Z2680 u124 124),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R Z5108 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2107,Z6989,Z2107,Z2107⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨(R u102 Z293 102),Z4514,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1335,(R (R Z5251 u91 91) u106 106),Z1335,Z1335⟩,⟨Z2286,(R (R Z7469 u16 16) u80 80),Z2286,Z2286⟩,Z3454⟩,⟨⟨Z502,Z4802,Z502,Z502⟩,⟨(R u29 Z1503 29),(R Z5488 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z3733⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4966,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1815,Z5739,Z1815,Z1815⟩,(R u102 Z2770 102),Z4028⟩⟩,⟨⟨⟨Z173,Z4314,Z173,Z173⟩,⟨Z1114,(R Z5134 u91 91),Z1114,Z1114⟩,⟨Z2199,(R (R Z7197 u16 16) u80 80),Z2199,Z2199⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z341 103),Z4569,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z7554,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3531⟩,⟨⟨Z531,(R Z4844 u91 91),Z531,Z531⟩,⟨(R u29 Z1555 29),(R Z5528 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4995 u91 91) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z6779 u16 16) u80 80),Z1833,Z1833⟩,(R u103 Z2832 103),(R Z4075 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4135,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5059,Z941,Z941⟩,⟨(R Z1870 u104 104),(R (R Z6818 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u1 Z195 1),(R Z4422 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),(R Z5201 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2237,(R (R Z7404 u16 16) u80 80),Z2237,Z2237⟩,Z3325⟩,⟨⟨(R u1 Z408 1),Z4741,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),(R Z5397 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2435,(R (R Z7655 u24 24) u88 88),Z2435,Z2435⟩,Z3617⟩,⟨⟨Z579,Z4916,Z579,Z579⟩,⟨(R u128 Z1645 128),Z5613,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2651,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4168,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,Z5088,Z998,Z998⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6854,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z2999⟩,⟨⟨Z281,(R Z4470 u91 91),Z281,Z281⟩,⟨(R u93 Z1299 93),(R Z5228 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2254 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3395⟩,⟨⟨Z475,Z4770,Z475,Z475⟩,⟨(R u29 Z1477 29),Z5439,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z7748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3690⟩,⟨⟨(R Z616 u80 80),Z4942,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1754,(R (R Z5688 u91 91) u106 106),Z1754,Z1754⟩,(R u113 Z2714 113),Z3979⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4227 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5115 u91 91),Z1042,Z1042⟩,⟨(R Z2133 u106 106),(R (R Z7071 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3061 60)⟩,⟨⟨Z308,Z4530,Z308,Z308⟩,⟨Z1347,Z5258,Z1347,Z1347⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7489 u24 24) u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3460⟩,⟨⟨(R Z509 u106 106),(R Z4819 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5495,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2551 113),Z3741⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4972 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,(R u102 Z2779 102),Z4050⟩⟩,⟨⟨⟨Z177,Z4326,Z177,Z177⟩,⟨(R Z1119 u24 24),Z5143,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2211,(R (R Z7232 u24 24) u88 88),Z2211,Z2211⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z345 103),(R Z4652 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3559⟩,⟨⟨Z543,(R Z4861 u106 106),Z543,Z543⟩,⟨(R u29 Z1565 29),(R Z5566 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2600,Z3800⟩,⟨⟨Z883,Z5002,Z883,Z883⟩,⟨(R u40 Z1837 40),(R (R Z6783 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u40 Z2846 40),(R Z4093 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25377 ok25377)
