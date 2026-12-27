import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529086) (lf 8707908156658962727000) (lf 57349)) (node (lf 8707709976289488486564) (lf 918844280247222339) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 8265105227498765598796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 107761669537806) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140924421) (lf 3375413) (lf 1140924421) (lf 1140924421)) (node (lf 134702859493557) (lf 900819985864507408) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843434569) (lf 16846323828) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930667) (lf 130851816718356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10000416900) (lf 3440993) (lf 10000416900) (lf 10000416900)) (node (lf 2056383) (lf 12214452278) (lf 2056383) (lf 2056383)) (node (lf 135804250415255) (lf 8707745983091911983112) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 107763280150566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745419399) (lf 136350381572112) (lf 11745419399) (lf 11745419399)) (node (lf 125907571875973) (lf 1144009971320078382) (lf 125907571875973) (lf 125907571875973)) (node (lf 761933) (lf 7305658327697637818380) (lf 761933) (lf 761933)) (node (lf 140204444672183) (lf 1071971072872398928) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1597587) (lf 3416479) (lf 135256305746036) (lf 1597587)) (node (lf 131403519221927) (lf 136347495546947) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 9372063005305799114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 7674521155976508391444) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 1117004865827602448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 101553901350691461298487312) (lf 7674485120582419595272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139104396091621) (lf 12349259798) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675913) (lf 3244397) (lf 1543675913) (lf 1543675913)) (node (lf 16980091061) (lf 13422411848) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 9076734907762302648328) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 114361558761552) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637733513) (lf 12886237248) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 9371846808334429126708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843423) (lf 1044936278015803404) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 108864805060676) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221568645) (lf 3326223) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 13422362640) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 972858891627593748) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 1071953478270435348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43431850270731) (lf 3408201) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 7231799291609604079624) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 129752439291926) (lf 1957999) (lf 1957999))) (node (node (lf 1843393) (lf 3187075) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 16107044942) (lf 17114325175) (lf 17114325175)) (node (lf 136904298930377) (lf 5460875833932270125068) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566517) (lf 1044949474571255888) (lf 8389566517) (lf 8389566517))) (node (node (lf 1044936280432214152) (lf 15033172003) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 9371864823832450269238) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976714764496) (lf 8707800028486463782924) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905641238745) (lf 129755526299716) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1135001672419213328) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 1130517868967493702) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638241481) (lf 7674737328758622568468) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080250851340) (lf 3391829) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 891809492369981448) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 8781541981979301953572) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12148121765) (lf 1335363) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 138555109113976) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 104576584825608356753915930) (lf 8559955859918876213260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440377399) (lf 891820490707484740) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11068532865973856059404) (lf 17046683715) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013063) (lf 9298077857433082495048) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 7305649321597894688782) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 127556637229126) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 1148555360443678942) (lf 9003074076237361938520) (lf 1138821)) (node (lf 8707709976289488437388) (lf 1080973874818842696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 8855446073854818779212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 3506485) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 1135007169977434128) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434513) (lf 6124949611188743929864) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930637) (lf 7305658333195195957270) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 136351656640566) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 135804653068487) (lf 7674737322161552801800) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192074417) (lf 108862791794726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15503515783) (lf 11544059948) (lf 15503515783) (lf 15503515783)) (node (lf 1026930679425286276) (lf 9298276001523035996206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980386013) (lf 91268860657676) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 1071975470918910040) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 139646433083459) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 7231862348601457147924) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797105876965343236) (lf 3522881) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 139646433083408) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 6051198663690790535176) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091565) (lf 107762206408726) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056275651919880) (lf 3441009) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 136352864600136) (lf 4362592311) (lf 4362592311)) (node (lf 5973401673) (lf 8781623031379431981064) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 891820490170613828) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416491657) (lf 13422362691) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1135006070466002996) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 1107986672799105036) (lf 1843297) (lf 1843297)) (node (lf 66528440295513) (lf 8781587035567761784900) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11074183301) (lf 3391763) (lf 11074183301) (lf 11074183301)) (node (lf 16174686381) (lf 15033171984) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 16845553686) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196222757368004680) (lf 891813891221798932) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241853509) (lf 8707538817509052563464) (lf 6241853509) (lf 6241853509)) (node (lf 69826572574799) (lf 792724804888477732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 319523) (lf 3416479) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570696) (lf 9002650696090946486284) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028069) (lf 1107999869354557520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 90068884478223274941366282) (lf 16107044899) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925349) (lf 8560262104693537964044) (lf 1925349) (lf 1925349)) (node (lf 1121531563521933528) (lf 8707800060372300988486) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 95662746484752) (lf 64324987297813) (lf 64324987297813)) (node (lf 43435743043599) (lf 16845946950) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712016073) (lf 7969930269934786052116) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 109963242962996) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151174) (lf 882806691161735176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788374702) (lf 118758262374436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15369412773) (lf 107213926793232) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 864785691690139692) (lf 680003) (lf 680003)) (node (lf 2056413) (lf 9076464693983683182604) (lf 2056413) (lf 2056413)) (node (lf 66528440279127) (lf 1062957276547874884) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 130304007577771) (lf 1080971124496269356) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125705) (lf 9150548940839411433544) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 882802293517877262) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 8707836094666878156880) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 135254426697816) (lf 1138823)) (node (lf 11142112669538808283150) (lf 1144024269602144328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7181279307) (lf 1080987063388209230) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 9076734911060837531662) (lf 7449944167) (lf 7449944167))) (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002839869819446395028) (lf 1135012667535654928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 7969624018563054534664) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792233005) (lf 936845489583292438) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838921751) (lf 3309923) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 112163071557696) (lf 8389140541) (lf 8389140541)) (node (lf 8191327264458147414166) (lf 9002902895471056437256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506789224625) (lf 8560262118987189125158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879637157) (lf 11677491246) (lf 11879637157) (lf 11879637157)) (node (lf 47833655336967) (lf 819754093462863924) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510338135) (lf 936845488912203788) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 15973417070) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 1135039060579942512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 1130533257969762312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 7674593213570546450452) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3227973) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505339063) (lf 1144052852273938448) (lf 135802505339063) (lf 135802505339063)) (node (lf 131955422757064) (lf 7305577260705321746440) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307497500845) (lf 7969930271034297679894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 221203) (lf 3252619) (lf 221203) (lf 221203)) (node (lf 8523341879) (lf 117661435084876) (lf 8523341879) (lf 8523341879)) (node (lf 729161) (lf 9003056017858387312648) (lf 729161) (lf 729161)) (node (lf 68727597867123) (lf 13154779204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15637881009) (lf 13691805772) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457348688) (lf 7969876222341210996748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264484952) (lf 8560262135479863541828) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 17046683664) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 12349472795) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404873) (lf 1071957876316946452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 3408207) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 105564793733166) (lf 12953526455) (lf 12953526455)) (node (lf 7852302357) (lf 8707601867903835865096) (lf 7852302357) (lf 7852302357)) (node (lf 61030076637231) (lf 972874287541846052) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1400995) (lf 3539325) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 139652339056726) (lf 175926223028284) (lf 175926223028284)) (node (lf 761931) (lf 6051198665889813790732) (lf 761931) (lf 761931)) (node (lf 1135043461982863588) (lf 1098997068146311256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745452171) (lf 16644333688) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 8855337980866691924032) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (node (lf 1121530463204868280) (lf 114362497499206) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764670996) (lf 1144009971319816208) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 100949364644900102929465358) (lf 16846028880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 114359142055956) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 1071957875511640072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946281) (lf 101166882275366) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368103) (lf 109955995164688) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 1728715) (lf 7969669056758351577100) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 972886383511928902) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 97318390243469) (lf 900819985864613942) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 9371954905720602493000) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 11812323342) (lf 7315693605) (lf 7315693605)) (node (lf 139104664527037) (lf 8707908152260916215888) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 134155988795496) (lf 1204363)) (node (lf 11142328850567594819598) (lf 1144026468625399884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 8855446079352376918102) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 118756785979406) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3473723) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258023) (lf 1117002666804314128) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843385361) (lf 792711608869699592) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873069) (lf 882806692101259286) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159239) (lf 3228009) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 136352327729216) (lf 12953559221) (lf 12953559221)) (node (lf 9076798001593970114710) (lf 8560226073697495678984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879637129) (lf 13087703092) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 9371810779537410097204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523604055) (lf 882806691430170636) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 7969885260326791331908) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 11677319184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 16845471756) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 936845489449074708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112161729912970) (lf 3211591) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 712787) (lf 8707529810309797806088) (lf 712787) (lf 712787)) (node (lf 8855504637150434525356) (lf 8707836062781040951318) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1826967) (lf 3408249) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 138552156323916) (lf 1581247) (lf 1581247)) (node (lf 8120901705) (lf 129751499767816) (lf 8120901705) (lf 8120901705)) (node (lf 8389599349) (lf 1062958375522631750) (lf 8389599349) (lf 8389599349))) (node (node (lf 1044936280432230564) (lf 14362001443) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745223) (lf 9371846809433940754486) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321425) (lf 7969885229540465754124) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554745) (lf 8707908145663846449220) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 918828887084204048) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 972885277557686299) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 7674728321559367811092) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361898505) (lf 3211601) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184565) (lf 117659421818926) (lf 136902151184565) (lf 136902151184565)) (node (lf 12544308436063285182484) (lf 8707610875103090622472) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 132507192090799) (lf 7305793448880598712356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 139653010145376) (lf 12953575601) (lf 12953575601)) (node (lf 778267) (lf 7231790286609372577804) (lf 778267) (lf 778267)) (node (lf 1135041812513980596) (lf 15839133804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1417261) (lf 16912449603) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 9371864829330008408128) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 792714907807285262) (lf 1990891) (lf 1990891)) (node (lf 1007723) (lf 118760544075846) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 1116991671687872528) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 1130533264412213352) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 118757188632596) (lf 16040943787) (lf 16040943787))) (node (node (lf 3556941843) (lf 3539291) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 139650057355316) (lf 1548459) (lf 1548459)) (node (lf 122610110881991) (lf 7305793433487435923464) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992464) (lf 12349390886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10847144907794593103878) (lf 5235040272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167947781) (lf 9371864819434403758126) (lf 5167947781) (lf 5167947781)) (node (lf 1810525) (lf 828752500785184780) (lf 1810525) (lf 1810525)) (node (lf 136905775538391) (lf 13289062470) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 130304812884133) (lf 1116992771199623222) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 963882476215320652) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 12349194254) (lf 15906709733) (lf 15906709733)) (node (lf 1139548160517701820) (lf 129756331606096) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 9003056061838852423768) (lf 90119)) (node (lf 8707655931444491223180) (lf 918844288233209928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 8855401037858544992332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 7674737325460087685134) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899020805) (lf 3391797) (lf 4899020805) (lf 4899020805)) (node (lf 134702591025317) (lf 918834384642424848) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523123217) (lf 16846340214) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792478765) (lf 134150351650836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12080816274) (lf 3473761) (lf 12080816274) (lf 12080816274)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 9002893888271801679880) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107217) (lf 7674737338654227218470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15503581351) (lf 136347495456784) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649893058) (lf 9371954891426951331886) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1024093) (lf 7969741114352389636108) (lf 1024093) (lf 1024093)) (node (lf 136905775440087) (lf 1107999869891428432) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 136352529055822) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 9298276037806919712880) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 8559964871516177481748) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626571) (lf 3440961) (lf 42332338626571) (lf 42332338626571)) (node (lf 11437512780695877238806) (lf 1135019264605519888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553901350691461298454544) (lf 9002650693891923230728) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057823949) (lf 7305793441184017317910) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877333) (lf 3285391) (lf 5972877333) (lf 5972877333)) (node (lf 16980091053) (lf 117661166649416) (lf 16980091053) (lf 16980091053)) (node (lf 729175) (lf 114358336749576) (lf 729175) (lf 729175)) (node (lf 16443662547) (lf 118759605272664) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416589989) (lf 12885450816) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 9371864822732938641460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114587351) (lf 1062950676525318156) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 16174686383) (lf 13690830864) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 9932333076) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487820872) (lf 1107982275289464852) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 43431850270727) (lf 3457353) (lf 43431850270727) (lf 43431850270727)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1089988771729391762) (lf 7674521149379438624776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826572574827) (lf 130851950936086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1835200) (lf 3219847) (lf 1835200) (lf 1835200)) (node (lf 1564847) (lf 16643981390) (lf 1564847) (lf 1564847)) (node (lf 123159866687688) (lf 792711609138135052) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104933028083) (lf 1062963873080770640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400875) (lf 15033720928) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 9002947933666353479692) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 130855037943876) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 1144008871808172048) (lf 16308920467) (lf 16308920467)) (node (lf 44535523106831) (lf 972886377069330459) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803273) (lf 7969885233938512265236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023080250851336) (lf 3424597) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499763) (lf 139649654702126) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 936845488643768328) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 114360215797796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11611185285) (lf 1335312) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 1827037) (lf 8707529812508821061644) (lf 1827037) (lf 1827037)) (node (lf 69827109511271) (lf 936856486981271620) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 11068532865973856010252) (lf 17047249022) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 1080973869248528456) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 8781388847497343172622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 1148555360443678910) (lf 129756868477016) (lf 1204357)) (node (lf 1433647) (lf 1117002666804314179) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 9298276018015710412876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3522869) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 1144014369366392848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 792710509358055432) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 8560036930209727168534) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691175955) (lf 3162467) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 7969885227341442498568) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 8560226090190170095654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100617059360903) (lf 11543273516) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 9372062977818008420398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980353229) (lf 101166882062348) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 14497022040) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 139651063988302) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1130517864806744072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 7969732111551181389844) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 1135039055815114768) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 792714907404632072) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057627309) (lf 7674737329858134196246) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 153937533648916) (lf 3457393) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362592303) (lf 138551887888456) (lf 4362592303) (lf 4362592303)) (node (lf 8120901719) (lf 9076770936559321677832) (lf 8120901719) (lf 8120901719)) (node (lf 16309182643) (lf 936856486444400708) (lf 16309182643) (lf 16309182643))) (node (node (lf 15637880997) (lf 13423370312) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 12986944728738600517712) (lf 12349177868) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077785) (lf 9002947964452679057476) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 16107044880) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629957) (lf 16845668388) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282196226605860044872) (lf 936849887495585812) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9961593105863934074890) (lf 3490125) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 106115288719541) (lf 139649520484396) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852466245) (lf 9002686722688942260232) (lf 7852466245) (lf 7852466245)) (node (lf 69826572574767) (lf 7305658340891777351716) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 352291) (lf 3441021) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 131955757547606) (lf 175926223028284) (lf 175926223028284)) (node (lf 136354476007624) (lf 9076437672385918910476) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028021) (lf 13960085584) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745468587) (lf 16107462768) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 9371954895824997842998) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990885) (lf 8707836057283482812428) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933496) (lf 8781587036667273412678) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 13355786375) (lf 13355786375)) (node (lf 11363464594523139899412) (lf 1080959575597105168) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 61028197523471) (lf 1130531063778312272) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579048063176) (lf 8560226080294565445652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 103366625961301253300994070) (lf 891813890416492552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788341934) (lf 8707908128071660404772) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99517413499013) (lf 107214061027344) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 1827027) (lf 81373255860236) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 1107993272821661764) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95119232770189) (lf 1135014320024813612) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 9298122893429356281928) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 936845489046421518) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 8781623070961850581072) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9003074085033454960744) (lf 1204359)) (node (lf 11142328850567594852390) (lf 112163272900684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 1117024657037197390) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 114358739402766) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3522871) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 918844280247222288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 8707493781512778776584) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 972874286602321942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159251) (lf 3342691) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 9076689871766028861448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587536) (lf 8707836071577133973542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416508069) (lf 13087653934) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848834) (lf 864790089736650804) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338127) (lf 972874285931233292) (lf 6510338127) (lf 6510338127)) (node (lf 140204310192311) (lf 16376070260) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 1144050653250650179) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 9127026696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 8560036929110215540756) (lf 16577781959) (lf 16577781959))) (node (node (lf 94567463469188) (lf 3293509) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 131956429430988) (lf 7674512142180183867400) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 8560226081394077073430) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 221195) (lf 3277175) (lf 221195) (lf 221195)) (node (lf 8523341871) (lf 123158993305676) (lf 8523341871) (lf 8523341871)) (node (lf 991321) (lf 9076842994153359736840) (lf 991321) (lf 991321)) (node (lf 66528306159669) (lf 936857585956028486) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15637815433) (lf 1335374) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852103) (lf 8265042165009354391606) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315920) (lf 8560172032700990390284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988130267224) (lf 8707836088069808390212) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 783720896249823248) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 2056368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 1098979474081218580) (lf 16175145191) (lf 16175145191))) (node (node (lf 95667109314694) (lf 3457359) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184567) (lf 109962840309806) (lf 136902151184567) (lf 136902151184567)) (node (lf 12544308438262711205956) (lf 90169080578056) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 61029808201775) (lf 1044931881579905060) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1466531) (lf 3359103) (lf 1466531) (lf 1466531)) (node (lf 21475369022) (lf 131956428636256) (lf 21475369022) (lf 21475369022)) (node (lf 761883) (lf 6124985642184786214924) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 1108004267401068632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15772016811) (lf 16643981379) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 918839882334961728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (node (lf 1024123) (lf 8560262136579375169606) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 864790088797028368) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929432590) (lf 1130533263338471512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 8560262109091584475156) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3359067) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 131953475846196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038389123694614) (lf 1098979473275912200) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946257) (lf 936845490657034278) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30239724199943) (lf 109964249595920) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 9150395804158429397038) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 9002686724887965515788) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1044943977549987910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103915728511117) (lf 900827140072210486) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906181) (lf 9150666034429723279432) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 891813890819145742) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054703836) (lf 9003056057440805912656) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 135255500439656) (lf 1335435)) (node (lf 97318524510375) (lf 117660831105102) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 9150593984532266614870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 135249460641806) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 1135017065582231568) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192721) (lf 828740405888663560) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639757) (lf 891813891356016662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 8707800026287440527368) (lf 1777753) (lf 1777753)) (node (lf 1085497268139327664) (lf 135251071254566) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15637815463) (lf 12215148598) (lf 15637815463) (lf 15637815463)) (node (lf 127008023060679) (lf 900818886755680308) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604047) (lf 891813890684928012) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968232630) (lf 8560181070686570725444) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 12080021520) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 16845488142) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 972874286468104212) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3293511) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151123) (lf 9076464691784659927048) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 118757322850326) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1564815) (lf 3424633) (lf 1564815) (lf 1564815)) (node (lf 17114341567) (lf 139651667968076) (lf 17114341567) (lf 17114341567)) (node (lf 123709622509769) (lf 130851011411976) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867061) (lf 1107994371796418630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1044931881714614408) (lf 14362632278) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964745) (lf 7896125297933001785398) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305049) (lf 8560181039900245147660) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456473) (lf 9003056050843736145988) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 94563234840592) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1130533261996294212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 7969876226739257507860) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3244369) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622837) (lf 123156980039726) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711091220) (lf 91268592222216) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 140203907735783) (lf 8560172045895129923620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10773132750418740527108) (lf 3473791) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559225) (lf 136355548954736) (lf 12953559225) (lf 12953559225)) (node (lf 680011) (lf 7305577262904345001996) (lf 680011) (lf 680011)) (node (lf 1135043461982748852) (lf 15973351534) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 59926403915789) (lf 16913031292) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1116998268757852224) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 81373390077966) (lf 1925315) (lf 1925315)) (node (lf 2072827) (lf 8707908146763358076998) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 1135006070465789968) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 16846225512) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 8707908119275567382548) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556941829) (lf 3318163) (lf 3556941829) (lf 3556941829)) (node (lf 2056381) (lf 105565330604086) (lf 2056381) (lf 2056381)) (node (lf 122610110881943) (lf 7674728314962298044424) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662171728) (lf 7674728331454972461094) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10847144912192639614982) (lf 13086867472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 1080959575597367342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794717) (lf 7969732107153134878732) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 972891881070067792) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 130303739076749) (lf 918841539252813888) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 1008918473160114252) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 7305793436785970806798) (lf 16443580645) (lf 16443580645)) (node (lf 9335178535360133824700) (lf 130855843250256) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 109956397858883) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 9150548943038434689100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 7969885230639977381902) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899086345) (lf 3424565) (lf 4899086345) (lf 4899086345)) (node (lf 134702591025301) (lf 100060793061392) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192783) (lf 5460866824533992112136) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930661) (lf 135249863294996) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 98966046916740) (lf 3490145) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056371) (lf 123157516910646) (lf 2056371) (lf 2056371)) (node (lf 118211661586583) (lf 9076680864566774104072) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107185) (lf 7969885243834116915238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282290311) (lf 139646432993296) (lf 12282290311) (lf 12282290311)) (node (lf 918844288368394372) (lf 9150666020136072118318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389369933) (lf 8560036924712169029644) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 13960151120) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 138551552344142) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 882780298318929928) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 82473304375316) (lf 16040927463) (lf 16040927463))) (node (node (lf 42332338626565) (lf 3473729) (lf 42332338626565) (lf 42332338626565)) (node (lf 11437512784544503480342) (lf 131948912164880) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 101553901350691461164236816) (lf 9076437670186895654920) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057823917) (lf 7674728322658879438870) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972877321) (lf 3375473) (lf 5972877321) (lf 5972877321)) (node (lf 1135012671898681516) (lf 123158724870216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 66526963769431) (lf 8560262102494514708488) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662515) (lf 129754721550444) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879620745) (lf 13087801408) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 1080962874132250676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827031) (lf 1071957875780075532) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 8560226106682844512324) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 638992) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960662733) (lf 9933119508) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282196226605860044900) (lf 11812372500) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 43433863553039) (lf 3539273) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973368901) (lf 7969669054559328321544) (lf 5973368901) (lf 5973368901)) (node (lf 62129856929871) (lf 134150485868566) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 16912449614) (lf 17114325167) (lf 17114325167)) (node (lf 136354476007638) (lf 828740406157099020) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641320629) (lf 1071971072335528016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154485291) (lf 15033172035) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 9150548930943806783542) (lf 57730333745221) (lf 57730333745221)) (node (lf 106994141370981130044981282) (lf 9076734909961325903884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641107641) (lf 7969930297422576746566) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 819750793317302288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 1130531063107223622) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712081641) (lf 8560181044298291658772) (lf 16712081641) (lf 16712081641))) (node (node (lf 1225023080250834952) (lf 3490133) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 972874285662797832) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374758) (lf 8560262117887677497380) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15369347237) (lf 548880) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 1810643) (lf 8781316788803793485836) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 972885284000301124) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97318390292645) (lf 900827139401121836) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 1117002666804363336) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 792724803412082702) (lf 1876069) (lf 1876069)) (node (lf 68727329366077) (lf 135253218738246) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335429) (lf 1148555360443547838) (lf 130856380121176) (lf 1335429)) (node (lf 61026049810471) (lf 1117002671837872200) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 9372062994310682837068) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 8560226076996030562318) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 105558351282192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 828739306377019400) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 91269531746326) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838659603) (lf 3195235) (lf 5838659603) (lf 5838659603)) (node (lf 4362575925) (lf 139650191573046) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 8560181037701221892104) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 9002947947960004640806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005875364007) (lf 13087637548) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 138553499295948) (lf 882802293383659532) (lf 138553499295948) (lf 138553499295948)) (node (lf 135805995245751) (lf 15570763880) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 1117010363385823299) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 972852292208517128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 90169885884436) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669491) (lf 1135043453861691408) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 828743704423596040) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127590605) (lf 8560181045397803286550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 153937533648904) (lf 3482023) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523358271) (lf 139651399532616) (lf 8523358271) (lf 8523358271)) (node (lf 8120967257) (lf 118756383326216) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 972885283463430212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15637717129) (lf 13691543628) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964805) (lf 7527136373262611120182) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944728738600517712) (lf 7305793435686459179020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 9076734940747651481668) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 13221798021) (lf 13221798021)) (node (lf 16174817457) (lf 16643981328) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 101166210138139) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860028488) (lf 1044936278552674324) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9961593105863934074886) (lf 3539277) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639157) (lf 98967723868206) (lf 12416639157) (lf 12416639157)) (node (lf 5973254165) (lf 82472499068936) (lf 5973254165) (lf 5973254165)) (node (lf 62129856700463) (lf 101166882258980) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1351843) (lf 3473789) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 136353804124246) (lf 175926223028284) (lf 175926223028284)) (node (lf 778333) (lf 78074720927756) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 1044953872617767000) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611234443) (lf 16107044931) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 9372080996614564446262) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876163) (lf 118756651761676) (lf 1876163) (lf 1876163)) (node (lf 1121531563521802424) (lf 9002947965552190685254) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764785700) (lf 1116988373152940048) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100949364644900102929465414) (lf 13959299099) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 8707800032884510294036) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 12080234548) (lf 516139) (lf 516139)) (node (lf 103367511432038939215151126) (lf 936849886690279432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144045712696983726) (lf 127554355527716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 125906229502117) (lf 100060054863888) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 1827019) (lf 792716007184711692) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 13154844740) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 130303739125925) (lf 1144009973803499566) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 9371909869724328706120) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 972874286065451022) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 9002983999846767853648) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 129757942218856) (lf 1335431)) (node (lf 11142328842320922066958) (lf 1080976073842098252) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 1135039055815114830) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 8707836058382994440206) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3359035) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 109956397858832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 9076428662987640897544) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 1107982275423682582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 3178857) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 117660629778496) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 108860778528776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587504) (lf 118758396592166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15637733541) (lf 12080930868) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 9150449850652492824628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523620447) (lf 1107982274752593932) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 16510287990) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483200005) (lf 3358987) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 1144052856904466556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 16845438984) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927))) (node (node (lf 112159649513604) (lf 3342661) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 131956429430984) (lf 7969660047360073564168) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368016167116) (lf 9002947939163911618582) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237135) (lf 3342711) (lf 1237135) (lf 1237135)) (node (lf 12953575607) (lf 131955086458956) (lf 12953575607) (lf 12953575607)) (node (lf 6510288969) (lf 127552476479496) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 972886382975057990) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15637880969) (lf 639043) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 8855337975369133785142) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401323098192) (lf 107761535320076) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554793) (lf 9002983993249698086980) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 810742494416699408) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 2056376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016103) (lf 12349243412) (lf 16712016103) (lf 16712016103))) (node (node (lf 9346855575561) (lf 3539279) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 112161863598126) (lf 16711622839) (lf 16711622839)) (node (lf 12544200349672228290580) (lf 7674593206973476683784) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 69826438094895) (lf 11812503588) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 21475369020) (lf 136354475212896) (lf 21475369020) (lf 21475369020)) (node (lf 778323) (lf 792714907673067532) (lf 778323) (lf 778323)) (node (lf 1135043461982863540) (lf 14496956504) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15771984011) (lf 16644595832) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877768) (lf 7896125303430559924288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (node (lf 1040507) (lf 8781623065464292442182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 900818886352863248) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 14496235547) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 8707836061681529323540) (lf 15906726059) (lf 15906726059))) (node (node (lf 945853788350218387) (lf 3391835) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564861) (lf 136351522422836) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 1107986672530669576) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913489) (lf 11812519974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 56628540203047) (lf 112155286855696) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167980613) (lf 8264961095818015064110) (lf 5167980613) (lf 5167980613)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 1071965575314260038) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 130304007577741) (lf 100060793167926) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 936849887092932622) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703804) (lf 9076843033735778336848) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597579) (lf 3326211) (lf 130857722298476) (lf 1597579)) (node (lf 97318524510351) (lf 131954482479182) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 9371954913417183887446) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 792716007721582612) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 11437260579116744491030) (lf 112155421147152) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 101553901350691461298487368) (lf 7231763262812585050120) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127639725) (lf 936849887629803542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429905047) (lf 3342697) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 139650862661696) (lf 16980123837) (lf 16980123837)) (node (lf 6510288983) (lf 8781587002582412951560) (lf 6510288983) (lf 6510288983)) (node (lf 7986913395) (lf 107764488994884) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416508041) (lf 12214362166) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 7896107282434980642868) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321431) (lf 936849886958714892) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 9002902928456405270596) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 12214255632) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 101165002088468) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 1044931880506163220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112161729912964) (lf 3342663) (lf 112161729912964) (lf 112161729912964)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 81372987424776) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1826959) (lf 3449251) (lf 1826959) (lf 1826959)) (node (lf 12819292335) (lf 14362001486) (lf 12819292335) (lf 12819292335)) (node (lf 136904298930391) (lf 134149546344456) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306044981) (lf 13288996934) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1044936279761125512) (lf 14362001475) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 8855355989767643299894) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101305041) (lf 108861046964236) (lf 15101305041) (lf 15101305041)) (node (lf 136905775456441) (lf 9076843027138708570180) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1080958476085461008) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 13153894427) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 8560172037099036901396) (lf 16175145189) (lf 16175145189))) (node (node (lf 1224988445433233416) (lf 3293521) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711688377) (lf 131953073193006) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 101166882029576) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 107763145932836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10773348923200854310916) (lf 3506559) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 138554572243056) (lf 12953559217) (lf 12953559217)) (node (lf 679963) (lf 7674512144379207122956) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 16376004724) (lf 2023543) (lf 2023543))) (node (node (lf 11068532865973856059428) (lf 17046683683) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9298276011418640646208) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 792716007318929422) (lf 1925283) (lf 1925283)) (node (lf 2089211) (lf 9003056051943247773766) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1140924423) (lf 3506479) (lf 1140924423) (lf 1140924423)) (node (lf 103916265447589) (lf 1144013269854748688) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434573) (lf 16846258284) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 127553281785876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 434197) (lf 3375457) (lf 434197) (lf 434197)) (node (lf 1564851) (lf 109963377180726) (lf 1564851) (lf 1564851)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662138960) (lf 7969876236634862157862) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88859811120685952352403462) (lf 117653516083216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1116988373153202222) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 90169349013516) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672231) (lf 1044949475108126800) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 130304812884109) (lf 107215269249088) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035209) (lf 1080976068271784012) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 7674728318260832927758) (lf 15638241477) (lf 15638241477)) (node (lf 2089087) (lf 134154378182736) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 8781713147352444665944) (lf 1106053)) (node (lf 8707709974640019669132) (lf 109964249645128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 9371909871923351961676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 8560181040999756775438) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205138888510980100) (lf 3473717) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702859460773) (lf 1116992771199516688) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412305) (lf 5534653800828964536328) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722662989) (lf 90170020102166) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12080816260) (lf 3514795) (lf 12080816260) (lf 12080816260)) (node (lf 2056363) (lf 131953610063926) (lf 2056363) (lf 2056363)) (node (lf 135804116164759) (lf 107761266884616) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074449) (lf 9076689888258703278118) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15503646887) (lf 139651063988240) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 9298239972726016966702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305037) (lf 8707610877302113878028) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 1044953873154637912) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 139648916504654) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 891787497707888648) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 792723704303091732) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3506497) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730988573316399126) (lf 138546787237904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 78074452492296) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091597) (lf 8560172038198548529174) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5972860937) (lf 3408241) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 6510288983) (lf 8707836055084459556872) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 1507504) (lf 16577880275) (lf 16577880275))) (node (node (lf 15637815461) (lf 13423108168) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 1116991671688085556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2089183) (lf 1098979473544347660) (lf 2089183) (lf 2089183)) (node (lf 66528440393817) (lf 8707800059272789360708) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 14362001424) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 16845537300) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040712) (lf 882806691967041556) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448974183116652550) (lf 3391821) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852417093) (lf 8559964864919107715080) (lf 7852417093) (lf 7852417093)) (node (lf 69826572574823) (lf 135249997512726) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 303139) (lf 3391869) (lf 303139) (lf 303139)) (node (lf 2089151) (lf 17046683726) (lf 2089151) (lf 2089151)) (node (lf 136354006221000) (lf 7969633027961332547596) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664576181) (lf 1098992670099800144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154468875) (lf 15033983072) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 9371909859828724056118) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 114358605185036) (lf 1892581) (lf 1892581)) (node (lf 136904835801273) (lf 8560226107782356140102) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 918829986595848208) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 13288128539) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175145161) (lf 108861583835156) (lf 16175145161) (lf 16175145161))) (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499739) (lf 105565196386356) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 11812274184) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796782) (lf 9002983975657512042532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12148056197) (lf 1597456) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 1810635) (lf 9002677717688710758412) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 1044942878038360132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97318390292621) (lf 918841537910636588) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 8265105225299742343240) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 101166882078734) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 8560262142076933308496) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597573) (lf 1148555359906676926) (lf 134154915053656) (lf 1597573)) (node (lf 61026049777679) (lf 1135017070347386952) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 9372081008709192351820) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 9002947934765865107470) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3408183) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 1116998268757737488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429645) (lf 891809493309505558) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838659591) (lf 3228003) (lf 5838659591) (lf 5838659591)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 8707754990291166740488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057660081) (lf 114360350015526) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8486322024707295297670) (lf 11678277678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 7527091336166825705524) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 891809492638416908) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 15839199340) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1409392645) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 1117024659922944112) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1130531058946473992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 7305658332095684329492) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3195205) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091751) (lf 1144050653250650128) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 7231790284410349322248) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 108861718052886) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 153937533632520) (lf 3424627) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228309039) (lf 13690847308) (lf 4228309039) (lf 4228309039)) (node (lf 794713) (lf 8707908112678497615880) (lf 794713) (lf 794713)) (node (lf 2007157) (lf 1044942877501489220) (lf 2007157) (lf 2007157))) (node (node (lf 12416589961) (lf 13690830915) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 864791189248278582) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585320401457348696) (lf 7674728317161321299980) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466164312) (lf 114362363281476) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1080969475564880044) (lf 16912449552) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 16845684774) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 1062950677062189076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222795) (lf 3359055) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 100067235512366) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852466197) (lf 7969732104954111623176) (lf 7852466197) (lf 7852466197)) (node (lf 69826438324303) (lf 891809494249029668) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1368227) (lf 3506557) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 138552827412566) (lf 175926223028284) (lf 175926223028284)) (node (lf 761939) (lf 5534689831825006821388) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 1062968271127281752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15772000427) (lf 16107724912) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 8707908114877520871436) (lf 1876131) (lf 1876131)) (node (lf 1121531562716496056) (lf 9076734941847163109446) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785684) (lf 1135002771930857488) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 100948774286038799349235726) (lf 13959651408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 109412288176133265261412394) (lf 8781587009179482718228) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 117659824472116) (lf 516123) (lf 516123)) (node (lf 103367511405016791359471638) (lf 1044936277747367944) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1974385) (lf 135250937036836) (lf 1974385) (lf 1974385))) (node (node (lf 8412526040113556504708) (lf 107215269134352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 9372026947921477763116) (lf 1663171) (lf 1663171)) (node (lf 2056415) (lf 828744804203675660) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 936857586492899398) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 130303739125901) (lf 878307492667850806) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 9150593976835685220424) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 1107982274886811662) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 118761215164496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 130857453863016) (lf 1597575)) (node (lf 11142328850567594852366) (lf 1135019269370642508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 1135043453861691470) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 8781623034677966864398) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3391803) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1008916274136809488) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 76974940848136) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873101) (lf 11812388886) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 3211625) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 131954281152576) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 7969930263337716285448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919390896) (lf 8707908129171172032550) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416589991) (lf 12080144436) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054863) (lf 11812306956) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968363734) (lf 7674737355146901635140) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630683653) (lf 3522827) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 11543085072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 666609712476880908) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 101166882127892) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3162439) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 114359276273686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1564823) (lf 3375481) (lf 1564823) (lf 1564823)) (node (lf 12953575599) (lf 136353133035596) (lf 12953575599) (lf 12953575599)) (node (lf 8120967257) (lf 9003074032256896827400) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867109) (lf 1044943977013116998) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 828759099600830600) (lf 1597518) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 9298059833138968330294) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101321433) (lf 7674737324360576057356) (lf 15101321433) (lf 15101321433)) (node (lf 136905775554777) (lf 118760409858116) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 819749693805658128) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 891820483057057819) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257865) (lf 7305793440084505690132) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 3178833) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526453) (lf 11677581358) (lf 12953526453) (lf 12953526453)) (node (lf 12544308438262711205908) (lf 7969741112153366380552) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 140203907735787) (lf 12349374500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29140078338053) (lf 3408255) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575609) (lf 138553498501216) (lf 12953575609) (lf 12953575609)) (node (lf 778315) (lf 828743704692031500) (lf 778315) (lf 778315)) (node (lf 1117027414004498612) (lf 15570698344) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8633859947400709554314) (lf 16912769148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 8855355995265201438784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (node (lf 1007731) (lf 9076770970644182138950) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 98961281417232) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 16846094424) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 9002983966861419020308) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3473755) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 12349145096) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722695761) (lf 882806693175001126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10847144912193109418018) (lf 112163272884240) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6778626117) (lf 9150503890549486485550) (lf 6778626117) (lf 6778626117)) (node (lf 1126021967398977738) (lf 6125057699778824273932) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672243) (lf 1107994372333289542) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 103915460010125) (lf 963870381587324982) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 9372081006510169096264) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 1071957875914293262) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054572732) (lf 127557308317776) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 135255768875116) (lf 1335443)) (node (lf 97318524477583) (lf 136350381572174) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 9150666042126304673878) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 828744804740546580) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820592747806859) (lf 3375425) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578662) (lf 1080976068271767568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553310987325458780586000) (lf 7305550239107557474312) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130307900154029) (lf 1044936278686892054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870385950048390) (lf 3539307) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 112163608428616) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 9002947931467330224136) (lf 5973401673) (lf 5973401673)) (node (lf 111830139851395719213236274) (lf 108864000622662) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15637880999) (lf 13087719478) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 8265042163909842763828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114603743) (lf 972878683977744396) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 9076689904751377694788) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 12885426192) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 972858889278283796) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642341) (lf 1062946279015677972) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3375433) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 11543363628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 792716006916276232) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 127553416003606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122058542596238) (lf 3539321) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564855) (lf 15033172046) (lf 1564855) (lf 1564855)) (node (lf 136903762043081) (lf 135249057988616) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131061) (lf 972891880533196880) (lf 8121131061) (lf 8121131061))) (node (node (lf 1044936280432230536) (lf 14362894422) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852101) (lf 9150503894947532996662) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101272273) (lf 8560226075896518934540) (lf 15101272273) (lf 15101272273)) (node (lf 136905775325369) (lf 127556503011396) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1116987273641295888) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 16845930564) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712016101) (lf 107762072190996) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035389073414974177288) (lf 3342673) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1116998273120780468) (lf 136351119769646) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426915254343) (lf 882802293115224072) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 8560181053094384680996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10773348927598900822020) (lf 3539327) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 139654083887216) (lf 12953526449) (lf 12953526449)) (node (lf 614427) (lf 7969660049559096819724) (lf 614427) (lf 614427)) (node (lf 66528440377431) (lf 16510222454) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11068532857727317475340) (lf 17046986878) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 918844280381472840) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 82472901722126) (lf 1990851) (lf 1990851)) (node (lf 2056435) (lf 9076843028238220197958) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4899020807) (lf 3522863) (lf 4899020807) (lf 4899020807)) (node (lf 103916265447573) (lf 864791188308672528) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523155985) (lf 16846274670) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 98966046916740) (lf 3408225) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 119311441649815) (lf 8560172030501967134728) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792527921232) (lf 8560172046994641551398) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282355879) (lf 131954482479120) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 1135002771931119662) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389402717) (lf 828753600296828940) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672215) (lf 1062963873617641552) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6936768500368374268044) (lf 963877535526600768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 1144026463994495052) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 8560172033800502018062) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529118) (lf 135253889826896) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p33446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e8cf8648a3430e548cfd123122946762ec8750928f1e6437085e28a2f0db41ef89468a2b14542b58516a17b01dc85e519b8e42181c2f151998c0e44b28cbc36b208d46560219150a3270a6c8c748318c3e139c1cb42c791f620c2162c2c505fa0b1a8c7c149231d218e0638863107f24c441f519189fe0e928c7c61700be05ea8c6c7210f721e721cfc36d073d0a5603883a285230a5417b8290a31713f41cf50e78ad2158c1a0880c8eb71e04873475581d203fa35fc75b0b961d5235dc6bf0b921aea8c4c2fb05ea203a8c3c4a70b0e11728c2c7d30b0a029c883869103c221c64a6892d10e1460e30a8648a303071410b517f8c1605ba8bec2bd056e06e28bdc489205d45e604980b2a2ef181c3a9517585620ab418451738d1a12546e0c0a71b81063e19f8343031d45c619e82be9b4f367c6d087ab1b4d45be423842f115623325fdc489093612545fd503d842e1f5481e516d814e2cca48ec89d123945ae30a86171e0505760a3803103b605728b4c71b22cf19c435e479f812602da3cdc79b0ba61e7a8b2cf431e8a1bc47a05163829e458631a818e88670cdc2194f479e8e3d043d58f3ea2bf0dac2c3838aa2bb1a247fc489b85e622ac44d515b8b4a143a8acc2a122af2564448c93d112145561008209039a02d28a9c7990f2e0af42885151812602d28a7c151039a008a89ac0592269453610586e6a29700542f151498c460e561b28394a28f0d940318396a28b09641845143809604028a0c14f0c62178a89fc0f109ee130a89ec73f0e7229ea89dc08710af215c89cc943105d44de821891491bb23ec46e48d7a246235a89ac365072a021c45b8941105930a61e783b5185144ce0e5822e97c7121c5f1513189a644be4a588e3927a238a81ac7d3206944b61b583f5128f01041c44821928e208447f85ae9277252c3d68823904624ea895c3110fd144a62bf87e686f70d8c1bd5127806200e46ac512590aa448e4a088b6a243051c0ae47e98fa61fa288fc06701194476312866aa22b1f7c88a511b86c617ac1e0837aa23320ec42c51178dce072c18451158e4615da889c5eb078a1922888c0e9020102f62d38347101d02e605c80090179443e3ee85a30f262032886c66309521c6a885c33b0fba1ddc40650e186564382884c7d50eca1ffa883c3170d221fb2882c3512207241448388a68ff31f7419d859f101a18b418e85890ff219c487a51018b3e43f2219c1cb047a08d2217c42f0aa210ca87fc5850d1240d287ec7dd0676203a87dc58b0ff143e624290f78d923fea87ac7db0fee1fe439086010bc5041e12287148207040c00581069033012c1c24817800a206440b50f38cee106a1d3c075074d43c63ee8777101a15ac39650ef8b622014876d03111f9213e49e884e874f0db42868633074d43ae2fe8382a1d317b40ae50e78682202a872c2610611438e12c82c0a1c30c441a850df86420c8c0b750dd9282245286dcb37014e2b1a86cc30f205520463ee881087430db41d050d786d605340268022a1ab180c225838aa1a714142bb50d1a19a245a867c60b009a0e1a459c8fb116543364a18856874313fc1f083a0a1970f8c42ec6292189207e40f885ca193029c56250c786da0e82862c36d074542f61b690bca187058c011503f8d8208d23f3c7d30fcd234e81f88d2a18319c437250bf8fba063c3188635102142f631b83a2a177053c0c750b9839608ec11a48cf919e255447e50b78e521e7285ac5d90ea542ce0e58234a16318cc857c36d074d42b684b85b0a1570db431b83a6a153053c31b818ea14f161c2538454a14b19fc37d483b926220ea851c955119d24864988920a1431c843a8488b8b0e1152414c8291115427e2c48321213b1f6c3fc509b928622ba84cc8fd11d325544744825904a234a437c94910dd425e81988fea12b23a44aa894491df241c47748eb904623aa849c24106c1424645988fb10b5423e2c5845aa11b0c6c836508b85ba19a43e7480b8fba202a844c8af1286245a843c73b062a1faa4a9c9530df52216442893d129542160e58230a107189c335508183961ac40b28200a0ff171c3cc507d8ba61764372507b8b8e172437250798c5a1e624a9c95312aa249283bc6fb125720944955075a0622512839c7d50b361b243ff5071860608e2837c15102a60c22836c1cb040940ae3ea86c9205541ae20b8576a0d30be411850678fb60c8c35987fa905720ac44682a0a0cb0ca48245063a09a0d32422c8a701c2209e4138844a0c3058418f81fea0bf2284441c949110541761b783710aed416e21c8576a0b3148425c84d6a0af12e427650558d160782829c259209d41461888b2aa09f072c18f8308a09b40cc450502f8fa60c5c34586fb124a249c4158821119e251c3f6854d205d21d644f882b10ea2234825c21705e20a82824c2530541411e3038388a08b2154821c94110bd1bae81383528dd31ba42e886eaa0830d34454c829115121fe414887e92171f542cd8804902b205448585c4a07b40f4402503f925a256a81ec95b10f724b443d503b842e249481cc95510e940de0b381bca06b1bec3f68927206725244a3503192aa254a817c55108e140b618f8200a0570cb42cd880520530d44813c95312aa227a812c48506ab164c2d8435386aa0b841a945b5882a114a2d9c5b50a9a16ca811c32906a5) (ReplayFast.packedGroup 6 0x48f61f2808ca477088c06951cb8446472245bc039116e057a22ec61702f1115e22b856708b946fe82191cb236e00648df51cb8c46018c82191cb02f148e611592378c6242ea76cced91dc148d619f82c2a467130439480f4a463185448b89152136448c88d847f072948be1338102a3d301848f4522d897248a204ac1ef0cea0252915c33506c148a62d7883711fd033612c828a8197074c2f14003819a000c065477589c61dd2913c8d7072948962e886b4812b02540eb4de38c5a378a911c423223548862d085c0a43f0d04184521d8b121fca90dc6030d69486631790ae85570aac08f51c18bd64702907ced5035e3b5a8fec58708a53b860198ee0a3eb04441cb44a185ea0b22064c4a1019147ae02085fd070d3b7e30b86231dbd210612c828c8943128442088dea3670104035808c8c9b189c3da91de8c97236c45845c38c9a170c325519b922a190a8c2c06b218d25060358940a2a7098c07a511d8f3a1e5c19f91098b4e04fa883c417013d440618182c890cf206c43350ff884a0dea76cd089217d37866f08edf07823b62874c6150729237646e891aa17f17ac32350878c5e0e92840c7a50c89128e46b84a2a0ab469c8db4ee1884a446a76dc7d10e421f3a6f0c3b507563b6a45ec8bd229125264a48de108ca3b826f1d07d0f2d255683d911c9293118c2308de2917b22f44348178928f18dc1d249418c520e9249ed05d23e924ce3168946926318d48a9492f8fa643fa496c043241d248e30d91b2923f0c5c8c24913829e42fa488c31720a9243e1b591fc920f0ee48f5490586d6466a418c063106123ee0a390e891f31f4c88347f98ff2440247bc59922111fbe3e987ee82b7051c0ad415f828e057a0bec14902f90e5e1b2839682f305240bc4177829205da400c7d51001201e3ea880690071f5440147ff8faa1ffa47ac23b210122ae3e990868fd71f4c3f5439986ca0e623f6c7d30fd920163ea8804902722ac40948939156224a429c8ab10a5211e455884691cb241c48248cb920e239244ec907119521464838850839322740e4481d913a2072420c89d108120ce44e8832903723ec40d48bb91f622ea464c92d1191230e49688c2908724b4421471f927a1c7a41bc949106d20d64a4883481cf252407348c79292231a424c955109102464aa8090911b255444648f3924624ca46dc93111b500164a080048e3f24bc38f466f923e19ba2e2c9130b89226648885c4912f243c2e2456191f21582435c8f70ac121264798560906f23d42b042f391320bca41ac89705e5072643581c881cf21240734091906a0242409c8370121001640980049037206c002481d903a001290bc62300c6118c1ca52158c5e0e7a8edc05d23b546de03191b6852b0db414a418f829e063a8bfc14d22fd05762f8815ca27f0dc489f514980c645228c4c59f2311449e01a9126a1e70dbc87950fb8fb643ea40cc36b10310e8603a83a0a1bf053486f50d586d64352875c36b21d51cb63ef872c83af05440eb48098fba2022406c7dd1019203e3ee880e88370dbc20d416f829a05ba1c2c36b07090e2e1b5838a8cfb1f8433e47f78fb61fda3fac7db0fe91fce3ed87f2874b0db41d2426582a60992261c37109851fee3ed87fa870f0dac1c3438386d60e0a8f2c63323c908760a8821ca21f0d0488740bd8fba02f2854c0772151433e1b590cea0cf162c83351fd88860e1a8d1c30305fe0b021c9c61506ca468c1c942098e421e820bdc617029247f40bd420384060be4104521380d64312908c1fd0611483e07f801901654836035920b8c5e43128e0c61323fa464a86ec6710d69217e30a885f21ba460a829c33d20a522de133810490d32274434485f82920d9442f88b702f647041cb5209807a447a903c41708b10aa61548308a40b019404652038012034a900d1370c8d47fe31686710bc547f689b8648a3f7467c32351f98132034a8c5c633231547de47f88e1929223828f4c36523d147d688a857701e2130a8f9c149041e05e28f8c7c50a8d47be0a4817a843b19d410e51b38292476c10791b2a3db0354043516180e6053c15e9160a3d717a43d59182a3d313841cb51e780e242ba855c07721552476419891d0c8d142648e88328a071424281519180ea46428f2c36d00ea14341d250ef8b2a43ba8dac5fd2369478e020808c912b255444a82f2a38f18a48e351e1863e0a4a8efc7210f2d47762fc86710e021ae28edc61b08d60e528ecc5d90dcd475e01e808c87470db431483eb074524d63ba893510d10e261b58388a3ab172437351d385f208ba8e8c03b0119473e13f8275061147361428102a32318a41b683e7232120c61b2829b106246dc8d3d1a71175113600c800b016510f6226843d0aed471e2fe91c68a07140c2bb51cb8416034a10ec21d03d202640eb49438eee178a49ac89d126924364a1890d0b89472604980d2a38f0f7433551c58ce21b9a8e1c7010c4a1b9a8e0c4dd237f0a5c08f51bd8e0243028dac36b236946ee8ce86b4a273074c18448afa27222ba8dcc1490c420a6c0bd51b5809646d28dbc1490c4605ea8dac3f3071146ce45d91a702f146c602191108c3f0d9430f84df072d411e0038017208d46be0a480c502f146b60038013020146ae0f981e7061146a684d88b8a34f23ec43351a58ada114a27dc5d90dd913de27d84f70aed)) (q (ReplayFast.packedGroup 6 0x42120c2c18500ca06ea9eec17f22e14a4e2cc9292a7b71664196876527b34c941a953d78b3e0d0440653d58b0e12ac2e053d3861e0d2a9e8c5950b5d4f3e9e685e30fbe097482753cd83061b7484253cb8dbe02f29e4d031100a20042ac8299112941a6122906906c14f1e2d790ed10054f1628e9056a4ff0cf493f52738b4e49ca9e1c40f0b0215829e0c74b0fe94efe18182f702c208029dec31125354eee24a80e0a7731acc87d53b789ca20da4a1c77d12854ed61a385a7017a203436d8942a2130d1c88441fb808a07ec0b7444b8876112c2bb42a58c2a17ac152853323050a9648a91230a464dfa151c2a505d60a8a075c0eb24d1117602b845c916f433445b53b380960e2a9d8c5390a6e14ac5f353af8ce218bc37251bb8c0246ea9d6c6130f4a19229d5c26902bd4ea629f87cea74f018c48753a5a1364e629d1c00721894e8682390c4a73f068c1475201a40205e2848c5f7212122f603188bca12300e4848492380c6248a8a6c62300c6410c8a68178a73b00e42fb9120a297005c8a5509186f6424489048bd8c4622f29cdc0fd147544d62319134a3eb410c89191f5236d4e662f5837aa6f70f649bd50ada15a1fb29cbd0970fd908863828220a72b1e4c16442218c6208848e253938c5a1b9a9c8c03d020144663039118a71f4114890538d87620e529c5c03b016944ee89d9120a71322841a54421884221223bfc77f0a1d4dd6301804107e24dd28e1c67123854e1e3a1872ca70b1d0c3fb511987da0e0a85ad0b50d6d02ae88c80aa8513012414453838bb21af2930c05924c14e068689376a6ff01641cb537d8ce245029bdc60326e94de6338880ea6ef184c3d48648a6eb11041c353738ba21af29b8c81f0b894dbe1bd88af010d4db634b86a30bc54dae2bf92d4a6d316943c3811d0a254d9e194829d26cb0d3c44888a2a6c71f8433b8576a6c3045408d8022a6bf152c28a535d830e06ea144c289267d4d6e0e88234a6b30dac1b78452a6af15f497b53558d421a542f153538e8e1d3c2f153518b2a4a3487685aea07b0714062903ca69f174c2e3875691db2094476503d86661b5481e534d8d4e116a946c33125194d2e2d980e1108f211c48441e38ca20e6c20041df83c60b940ef534784864d1a9a4cfa51a320ec47e3534782fe08ca9a2c67308354d0e25c852309ad4d061879300a67f18240b7533d868a4cee3bf82378b462032119c23705fe08ca47cc57d255a23e299cc67f21394cde0bf82c4a66b1b7c99553338eba203294ac803252a4ada998c68d08fa4bba997c76525e94cb62cf932b868a203a994c6d5042d4c9e1a69325a04e200a991c58921394c862bf88aaa63f071448f531d897e03d298dc0a71ba54c6618e909ca62f159428952eda5da252a98ac5a321f921fe10b887f08e149ae300926b0d714c4e2c287eca62303b4987c727098549e63949278a61b1eb494a8802a07f02fc81f530b8f022032984c4310aae16aa983c6cb10014c162bd852d0b554a362ca928ca60714b426b5301838a078297fc6910b0a1fba97ec58511f14bce437888325e54bee175826ea5f319940e052f7881e10c297ac4b90a4213b2979c1e105e209ba978c74b0fed4bbe19686c912a7166c4a952ed91c6135a975c81b11314ba635286990bc54af62cc92bca5cf0cb440152bf8b364afa972c3150e821faa954c8ef09d9249e4a986fb0aae4aa449352e38d9624ba957c323255d4b860b0828aa5bf1b2c40252dd8ada116296dc60307114b6683187eaa5af061415f528b8b061eb494587eaa5ab0d34969d04d0fd94b462b88458a59f0c8c966c5890fed4b2e943842aa2af0a848ab8802a59305c414f52c7862a22143f552af8b124aba962c607070d4b0e8188804a58322a449f52bf8d92201295ec76510054aee0b0828ca57324ac37e52b78e7e1eb295ac40f08e14ace3658952a563125449752af8d524272956c94f11ca16aa955c2850d7d254e4a98804a553231c21852a78c5a1e5a952c633073d4a8e469846ca543166c207929ca53f1b544024885910a09ba94ec80511a611c294dc5830e721faa947c59b251d4a663488b5ca52f1eb494ac82312b14a4e3b98802a5230444150528f86624a363b3880290ff21fc46a528b9046252a477c8ef12b94a263199212a50f22744a7528590461eca941c41b0aed4a064a688c9086149fe0bf822ea4fb01d4863494187d6250293dc62302f149e60758264a4ef497c184523980de48e293ac21705e721ec1795273868e20328d4c489092a46a2938c59f101949be038920aa4db099c0af526b8bb21d5a92dc5090c9147662e991d8a3530dec8d491488c17182c92d485790ae057a45bc5f7116d49a63928264a4cf0b1c8f6526587b60e22931c60b009a0e2a879c09721e5498630a83bd005624762f6891ca4bf19e40eb525d8bb217243ab51ed804e014c8f6525b809a0e2248ec91d010d4966004841a89f313e427a8576a3f710d42bb505b888e416a487c6110dea11848fd43ef8bfa0fbc48752578096465a487c047121d495603a885ca4a717dc1bd524d8c52493287fc5f721fd494620a867ca49f0964161524d87c60a520f2c1e50611480e901808ca49713742df8548a3f747ec1ca524986f642243235247a47e245a922c5c72189490e18f906ca48300fc04643a380d60e8a91fd0cd02bd) (ReplayFast.packedGroup 6 0x83444a550f808e45e2a86c5a5027d542e2cb90a311d211c42ad84eca9b3198c3e842c38586050a994c6650e2545ce19980c526510b0ea5a83192a121f6c3a3874f05860cec05e92730b4e41bc31689c7158647fc9a990fb0dae02e459984b322e62d4a161d5090e9652d419c8ac315b62d645aa81c50666542ca8694d916a6085c43d895b260e528c4008b0516921d7412c82c2aa1b52d45618319290e02e459980a71b55542e6a18adaaa1352d456d949316ae2b0c5a98d43167e1224366902ea9270c64a49824d29f5541e1978216aa0b244406b86faa9272b6c5ac94b5292549962a6880490e30c5c932887127bd540e2d2811d027d54061978333179553fe31a8798a9fb05c410854fb86760d82a7cc6650e3553de30085fb0e251a5e36b86969937036c64d54f58b4e4172a79c55511c2135aa61c625298553c623f80c501c153be31a87caa9db072c11d8200924f125419986cb124d53ae23f92a0a9d3166c94e54e780ca01a411754898fb649cc05e85a70c5a5222a72c7670f59538e12394e185ae52ba983c32f260d537e19b823d06c153762ea85db0dc9536e3548714a9b32d4c3658adaa9af160c3f354d58ece3d7aa5ac143067252d23a2c4bd0ef21d1412e4bc98b464caa5e1cbc90eca2f0aa69c3af1a11534612c82bea96b52d40a1542380ce508aa67c121188d533667394cb9c8a048474b54b585ae52d2a64c1231979531ea478ce6a96b050ca5a831f06c137ae89787e69a87031459f4c999932350c06d8deaa98b326464580d719c550c6a189108a987189c40854c1860607faa5fc101051552f619992bca97723849a154b98386085aa5bc067023d52d61238142a967224415154b1866e0d82a57c33906c152b61d48648a46f01a491b54ab807a0a4296bc11925ad52a62fb80392351529e3608800a94b0d240a154a38b324b7aa50c1092211527e1a1904ea7831a949e050578a46415aa4ec109027d526e3c382c3823a0b0a8cdc0850a6204ba3b8c76f0ee220548cd548d8906038a829c2592792414c3ef948c9227169c1a38912a9330c0c149549786221faaa4ac7931021524e5619491a07a2cfaa47cd9701aa37c2983c767260d08361068800a91b0964829833d0fc24f9a34bc69724a1522e0b0824904054de6148828f0c0a0bf49bc86b8a76b02f436b93b4a7134d04187886f2711304623f8c10980312546005489a0ba43d2a30c3450dc608c431a94169227244ca309416a90f1a9c87d5485838a4fe294fc59b253d520e33487d0a903210c452834aa8ff15942b8845aa8fb199438a547b88523d8aa3cc56325b951de17e828aa8eb1aac8a854738fc2073c18453c9863e05b43a6828c84274f241095449a892038aa38c68b038a0772a37c75d24e551b6241838f08dd51963979464841b0bc4106829ea8d7096c827545781a2515a945c7390a664a2a943d2fd250e503aa34c58d0aed519e0699108a8cb19fc3f4540f8b0a1a44a0754638ce20802139c27321c1244e8b0891300de44228eac5c723a9518691c891300e604faa2fc1110255517610b887b114a4f4aa2dc2511055032e18182f90195516618182f90519515e067802284bb0974396545586520d42a29c45b07da1162a28c25b00454ae695c88a4a89f0c7c827906f04ba178aa26c7390a661eb2a09c7912825512ea128007008242bc2045449904e229aa23c415082e075aa22c0470815032e83780cb0611510e0e18206a88305840dd543f8e0a02f2a1ec6630e3150ee12e8308a8730dac1b68400a86f172c2e3879ca86b0c2483781cf0bc550ce0398912a8630c240e680d2a85f0ca41a78273914240cc9de41e5863e09cc0f2542d808e0e2aa15c019023d4116822815ea8531c9c2f1542789663d2aa12c40b080201ac857542380ca4422a10c0d71b2d507e04c81d6a83b49cc9c980bc82d705ac101541b863e0804a0cc2730611505e2d38808a82b1b8c2f154138f16178aa08c0c508fe038aa07c0a7281b11fc97b53df8d224f7aa05c0a701c150260e79250a7d30c449f454078652418aa02c48927fa1beaa01c4890df550063709250a7ff1e0493953fd8d8202f248fc31125fa247c4a882ed20814fee19f8308a7f3031410b53f7863e058412493bf05254fd6188835311424fce819929aa6271a2498953f1a7ca1fb29f7c1cb20594fb63608212a7d70df430653e98b061fb29f3c5e327c20634160427984f2081a9f2c95127c722a41a953e18ef61e142f153df814e07829e6c89d10e548d612c9234a78b05840e053c1863e08fc0b681cb04014eb636c86dd0bc54ace19992b2a35312648d45231875648c2877c7d521dd41a619b9068854b0ebc15253a7876a4e9a9b5c31126d54c0e2bd9302921f0ed44874ed987823b6296fc33325bd4eae11f93cca71b16449e253578bd24eb29a6c5f527554aee02c938ca1ff11ec9ab503d8b3640f2409c58b26991f6618f92ba8faf00c487f42ab81de0aaa38fc7d70e3d19be3ec866e81cf04c40734091826602420e4c1331025052e0a581c8a76708ec9ef529386624a4a97fc3212781494e01c9252a4f7018c93d52e58b064b92932c31725fd462e025926484f70db48c541fb8c0a07ea075c27b01d54c8e30393b2a3d70c74991517f87ee47aa4a3c077128d0136026917ea3ff0cec87e91ff10194f7e1a286e30306))) (q (q (ReplayFast.packedGroup 6 0x497aa4ac30d02e952463b287aca8e3199c38a54438142510a9fcc31526252b6e0a6814f0371219e2e486ec841b08340a1480785a60d82106c13106360ce4123820d22e645b44338adb16b2546c59f80c50daa166c403895b104a4eec9dc8b32a777103c23f8470a5c70c6c9dc52c982c602c4101516d826243ee18d82470e79083612d820d15e122260888888841b04c4123833906360d8439e82dd10ce2d5c56d8b59160a2d54a8d87d3062a1cec1299549100615342ac87eb041a25125fdc6a70fe504c60988ac28e6b0d9439a4895891211b2422c84506a5204e1b5836f2a7a204a443c58b21f522062598dc690f312a4413c6670e3505ce0dc8173037d04c609881428e3f4b24117429f8d921ffa098c827066e04c418e825b15e2090492f873d06262d54582825310f24f2ca438b592a3645b405c8b33167e166c23f840f17f619fc14f85538e7e1c7a14fc3310faa22044439031111a2324403829f08621b040b88553112a08c25fdd51b15e20c743fa934f020603f46b487210f3121e658289c316a621e45fd951925c60cc45ac52e393865464a918b58a56f19fc98c525f866e09048b9c2dd06c1456618e87f6a1f71ab483bc7490fe5350e1a094948e7b0cd416883608e671ccc39e85c4989b18a42f14b838a424ada5bac00701a5209e413814293830cfca814827958604c418e94910fb60ce48379519017245b412d882715e2096c126810301fa3552447c49520ed209e12d8af115b60c4c19c813129220c743ed906f2a3245b40e28b53166621e40f08873104e350c9dd48798cfe1a3487d8b3290cf54045ba833117051cd6031886724f519be33481be8abb49fc18193dc8437084c88441318262050a109c223049d0566114925e82632d5c098855d1586086c0ac8adb22b2096c5788b550e760c5c1098b53221e49cc3458b490eba1fa4295893a82670904099455d82624ffc10d815915b645641094173807e4cfa0acc33902b104ce0bf91a302664cda0acc24106c2055e17b82f927ba04ce09a927e82632b0c12d8af1160a157418b887904361f4c19c825315b627044e281c5065e45cc5a982130d16244c05e927326761b043ae8b4902220a84447889310de40cc41a94710abe154c0988133189a055c0ac866f0fde1cd40b95173865e0934628883510ee45cc5ac85a721fa2cfc36093f88abb2c1443c92e30aba084c56d52e3843645661268f268abb2b6c4e089c50ab90a760b8829c90f3086c43c488986621dcc8ac929290f30904793485190a2222238fc0fd04dd086e12d8af104360b741688ac329222b6c4e089c5160a15765aa873b167e03141978253038a0c5c3e980bd24e61b043ae821710ee21e44419033106a2244136855d0aa604c4099829f02ae056438f87ef0d0605ca85ac6012169086e12082dd05a22b0c10d80bd27961b849718b5516a61cec3458f5d2a5e3d6210dc25b15e20c5ca8d8b59160a552c5aa42198436468a10ac21905da0852aa6c5ff0405528693980bd0eba088ca5082a0a6cb4d94832554b86624a3e39d9549251e2cfaaa4c25312ae25644418891104609bc15081230f59551e19892bea9630914a5852e384b62bc244ac1c31129308624a92e2983b006c00680b497970114021828a978730745e18bca983b551c610876b1839551e3b38773183555166ce8ced01aa37d2aa1c32d257d077618781dca73f4e7c14954158dc25052aa0c5ed02bd30460538d9697f712cc5fd80b922da3642604c28f00920a325fdcbfb18223022a9fc79b1f2954f600e800f0165494e1d49252aa7714c42998bee84b7096c0a155398a9e13b206ec0e508ca0372a98c39b0811096ea98824104b554de2318f3caa6354c40a155358652408c3b3859b264954ce2ec85d10f3954c616b8f26aa5f180435b552d865a54b2a77c64f29dd54b62cd952ba0522012a94c151029e08c2792cf251d9a076c6c55527830608caa92c6c10ffd44e63f09138aa472cfc4a9c6c90912254aa90c1190226008aa8fc33706320d829a3c135268d0a9e0b882a6aa3b198425a543b8fbe50eaa8dcb55160a1d9c5ac54c586424bc28b6d16d1585497e04c925e9933531464c80d501b23642a8cc58b21f61a6ca44549d817e527212bc13104ae2252a8bd4230119096e12d82d702855456390907f0ea14a463b59290aa2723bc2745509897e15daa82c171057d52d6334808ca777029c9dd54a38e5e03dc9a1549b867e526aa49c5990ee64a4c29184b902224aa2a23c4651a894c2e1a0930aa8170a2c304828ea2df45bc0724139827224f29fdc333018a1b542cd847f081e21fa96bc33f25ad4de612c93faa4cb11fca0551dd8f4a0a82493c317253521ee298837509a6156c215486d8372070403490ba8587511c184425b828652d4436832105861fd43fb85630b16524c43d90fd26f2477433886b902d20a3412c825b12264e440de487b90da0b0c19087f70b162ccca498b530af21fd433f8adb16b252d456180a7124d21b6a84814284272b0c5ab8b530d160c5c0e28b5906661b2c19c8213042e21dc43d903312b649943f642138d961f4c18b81c5017e21b4818821329462c14a818b4890db1a2c43689252a09084e199903904255246a488ac2aa230474a68549195b652445ac5173a2e62cfa0bac32d06a105ce0ba817325d508361979031111a) (ReplayFast.packedGroup 6 0x58e20cdc7bd03360f76aab8cf683371eec3de8f8b2c7258b43de819b1ef20f748f2419b8f7a066c1f78ef883371ef40cd8f2687df58b43de91ed105e20b4866904322464524b1d8dab07de3e1490b84611bf23e4403691cb1e4d58ee3de8f270f7a49ec10581351bf2476c7c891c3034e3e3c0ae8ed6a3db016409a8df91e4e47b47c280d92c76069c76b563b8056021a8f6c3ef23da36aab1cc1251d4158de0938e54ac5b1ed43de962ca28f188c8a356359f5e0eb47e856338c362052992c32d0b324c94aef562d8f7658b2832c11120c958c617a82f723ca251c15f562f8f761ed43de85fd2c5b3e2c7b684cb1f2558ae2b585c0a34b161c8d285c0ac530c743fa5105862244149e856279276525a982c52d0e7216143e984b90b224c1447e88ff11c240cc26987eb0fce0b9c20f8848a5a70c4434592d327a5589624286c9204a588e37d892b1205588629b85b2ac3f0c74a43561d869256f2b0dc629073d440e8818174ac330c341a756178b2214942d752eda5ca1d04976561586664f1a099c2d10265536e12594daab130c8cac4540183a6500294fc333253d4d3601a934caa5f098ca97561380563b8a42fc06310bd46fe03691bea5e70c4c97950ad8afe42b294ac32d25294b0e2ca92c30b5d580e27f9602ac2333f41e08d24ac1f0c5c3f5560d80320402b05c57f13b557962fe95e4ac13276c39c89d4ac0f3cac67183b11e655816303838aac0701d41d256018022001c05955ff8c6e178aa16c44f285957f60ea867cabc7578467e95e31a4957ee2e383a4abf30c843fd52c3a58623f2afbc2fd05ea0a32afac5b32be7440c1a955f181da0402af7c40506d60df42f155eda4c61012af5c32d21dd57a6042812cabcf0f247d1448b92ee122c4b955e5808e0e22af0d5e11f620ec47e955e3875e342aaf0c3bd07923e62aefc31102e9577630286bca73342fc8449398abb7433c1c188190c0e0a428cec601233a1af2aecc5fd0711575e19692d8abab425c3f548cb9196229aae9c76716054f1e2ca93c6a707172c9c155d18d421a9c1c555cd829a57329b9c5c726e52f2e5e580b4ab9f15fc2be8b38a86b0c7ca1a547ba8f63dfaae6c14f036d572e7e28fe7077a345aae4c603070550b6301942cab8f0bf417a8292ab8b0d043c5954a96d710a45b55419861e0c44564427d84fa506290fc7dd04b2487aae1d437214157063038750ab7f0c0c17c8292ab7b16a40a155bb80da01bca685451a0de514418455b98ba6171c3a852d986224b62adbd3bd0622418aadad03325f956ce6c981db1da156c67498ce5024238eaad7c8e50b6556b629b87b0ab573c8c66e81271c6d5126a248352ab531644274542b802250aaad3c5df0baa1e72ad2c32d2b4740a495e55a18bbe17343ab5519868e5462acbd597027d567e39787f6ab3b0b4416b8264a3470b540bf91a324fd566e302816eab3319543e7559785760c2293bc01904be49daacac5451ea9564e3df8f54ab231bdc7a5558f868e4ffc99d811eab1b0834ac15585856e0b7a15dc2bb2b094d961949364ab1700ec8a84b7580122dd2a14d05d285215daac4c6af2b0f1d243fa55198fba41bca8c558581de560e3948264aac3166c0629560ab0318043ac557fa0524a4a494c823125155f6186902aaaf70c74403c335100d558e34595629deb083c77a557985be3c9a137c30d04dd55de1a99559114155d612f955aaae70c44958488586221fb23f7c8850fdd55ae3bc956aaae304d428a556f897a15daab6d371224155ae3c1936caad31e3428c5567891e0392ab2c0fd2685219e2e38866906b07141898834aac71cec3f455618daa4eea3f7c3150fdd557e2e3860510d955762e984faaab70b549ee508b8a7e422aaacd03325c9555e0d98f26a7730c8c9dc555182c655429c2c323270955561918308aa0b059410154898c0e1d5a8b6c165037131460ff86710c0a1ad25abc76b0a421eb25aac09b08352d4e1a387dd20de314484e421185e20944a828210841b006400980d28263050c106813104b62d4c11e81cb06760c6c3ee950320de0c245aa81cb28c202f493986e10e52178c13288f502ca006400580b503fd2d4e5ab820d026249cc18d93b90676096c12391730e7a244c0818af101fa2d4c35495550fea0734390875702ca45b25a9cb3316a612542598e38a2db1974101938b0375314634e948896af45b45ab4877842e21fc43b855910690bce10b8c5105e52d5e12d8af1160a2d5ca91c2532a4555562d390fd0dae49cc36d831b06761f748378247061255545aa86a52aad517e295945eaaaf169c939872923fd5556837830904022d5439481650bc5554e02180feaaa302c40ff554f867645ca5acc72b097e0992106c20d16b1552e13082c0aa9308ec0bf833d210954ae196952aaa5f1304396536784a64d9aa8dcce71b2e036c7a542098f9e08243e854b5a96a06da971c2df037108361068142a53b348c73881211d6d4a3e3ef826306112d562ef802104c91c9600c800b01691c7e00c80b4841b04c418d820d066e08ec0e5825b15e254045aa9503160a546c1988253251e2d5c3ed83090e4a2d4c9718b33092a2cfc2cd95470d92103c4ac929d112202fc38f528f86620c5494755238e82160c07e92c68e4b08ec18d833722e61aa4a7687f502ca1c943ab5503863608ec39e55018636)) (q (ReplayFast.packedGroup 6 0x55661a29558ad6b4bec1a74813a772204ab4dc323213953c623d85b0a2fb0d1c99d458d8b5216341268142a0d3029ca78458dab7a173400b800f003a163418d831902de5ad483480d322fa4ffcb4d517d8cce49cc8be9108ad375a6c2d496b5221e1522834c2d10dbe05fc83456b58b1a0c6400785cd063605bc17c833b0baa5ad416e866510da4cd436f813d04695ad600b85d510161b7c85d858d0632173418d800f02de0d6c00b800f037206dcaa7c6670119163619d87dd0042177caa794fb0e7a5674184880b0dbe0b5c2d496b5002e0074069858cab4f15fc2be8a1690170cec87e880b0b46569aa1cc0c527751636a7a92732212569c280882d135616343339438ad6b176c00e93cb03ae5acead096a6ad6326dc2438966ad5f0b641b05677ad5e59dab47c2cb2d1d5abe249897b88f625eab56c57d13615aae1ab8308a8ef51dc1b054f58fba53d2b54c71109695a9e19186a90fe95a962a5882cad4704bc42788a3069d5a8622d870f08a95a7e3ae924ea5ef11f497b55a38d524c62aacc6df04694f46010800f01fd440e1969102a4570b2c91551a18b165312147c74b06420a3a881c30d2b45418e18a906325c941767d784291b8d3a0618894549bb711ec47c44698cc61c6a233c2db02c20a42094d05d0252276cb0484670e821504aac814288cf0c2c17a851b0af2276cb0489ab0e820fbcaac8543138e269499d89e308bf440c9e84129a0ba0dac09489db2c121d044cc82db1ed904a6010800f0202146c2bc836d06d617cc4ed96090fa61ce426884c71cce310c2dd858d2d3e271c1d4853f137e16442d788fd11fe24044249033109e119c37784a90cc639c42028e7d08be01ec30a8643234204a2233c36d1cce176c2ea8017003a273cb36898d136e592c23384691ce23a046ed8447088a48ec83686e6ad3f0db47338017001e26ac1d8808d1979417682e836b18be008400784d10202311ab4ec32d278d5a2e38580bcac9759cc4e75559863226628aed55911fd43de24985b0a11b0424090813f017e037a6a3d0ed0b55284e0628d468eff5a6c3bf8a132d3a284c51ac589244128962c48a1d8b3e1702509c9671426273c50e859f0b82161c2ed85cd0d6a276c4db89b10912457250ec7dd2d15286611e908c9427273c4168a130bb6175437289e312ce26dc24490f69427176c2ea86e50b9a284c35a84a71412281c50886c918fe5a2a509d68b0bb617543728a13094e2824503964b1421284e50c8a13143a5a7c5124a198bb6175437289cf2c9628d450c969f8d1231f2b4ec7db2d155a6e41689aaad331d643e85697ad2e285434889e8ad2f1a2434589e69d273a4c79a4f398b3a1442767cf391d9e076c6c75133866e44cab4acf37078a3ca2b3fc5890b3a1702416d67f10595a4e1d78f2cab5f56bc4a755e1abc20eec1e883c71f355a461d683b919fd5a3e18c94fa905b0dac1b6882cad1b0f14686568b86de0dc4b415689866a0d84abd831913b64b944cc56878cca090c38a5685acda26328d0c061234159ce24289b6a6b3161c9ac43eface60db41b7837107de59e42db85bb075631a42bb43ef87de59cc1b68c77075a31a21f7c36d06de0dac1b883ef2d0716f42dc8576ace70db41b5967308ee0fbc1b585b70b76317c82e56818762348aa69c3c929a5526618f816129324182970c259063e4b82b3fc3a92cf559f618d82472a9d59ee00b800f0119490e11f9242a9630c64a5846f992561be2b3cc5bf0b6e16ec638905c8eff0db41b584ad0cce10022c7c58f0efd286e2ab85b08eff0db41b885910b26165450d8a2b0a7e1dfab39d6790b7a59cab3cc36b1f5d59de4bb9675890e284ab39c36b18be16e482e5439895250e2a22c03b28893d4e316870523893a4e7a984e71d250abe1e785eb005a0dec457967085530abc15446758ce219d411a567180a603641e78086a2770164015913aacdf17b4323566d862e1a2c2bf87ecacd701048cb56698af616ba8acc58922b1599e3c1850eaccb138462456438446590ab2dc7e10fba18bcb2d566384161172b29d0bd2ca5488e31886eca17f118c61d405d80ba118c8745089a446422430a86f7217d59863319438acbf119c424565d8fbe1f7431a82b50f31318663d87a5190130ae3e3854a985330a461583bd18c11cd60a487348d2719b43788692aca71f843ee862f2ca6596e38586e4abff1f843ef836d2bfd596631a8796acaf1f7c3ee87bf0c6613f43cb565598aa068c62956538fc20c1c18087dd0c5e49bc11786ecaca31f7c3ee87970f32137414b905493e728343b389f2a0ab41548a34c4d8fc21f7c1b68c4c8f3f01140f8879eac9f009c06d8086ac9b179c3788644ac971b2463f564989fe49f2b21c7e10fba590ab23c53f0a1d591633f87e6ac8718bc37656418c5a1bb2b1fc60b094e498ab1ec041070958ee25580b90e16365aa58c2d9296158e62488689215958d6b1a8aab0d222a7ab1ac68d0d162a8ab16c6250c6206eaaabc6170c91480630b9200a20b0cb42bf9104a5e31b2c8775217862e1a2c85651ed86421624978514986762032827c31f209e51cc373482d905a452468a43ef87de3f447d083bf1fb145267d083c71fb120b64168d2d07623eda416c3ad0776341a1f7c3ef1f6e0eac7f743ef871a0eccb1a419b8f7a1eec7c5819b07ba0ea41dd8f7923ca) (q (ReplayFast.packedGroup 6 0x582c4e3496b8b2a43da416cd472519176e4ea960b13c614dc9a8899e8177005c125800f0d52587cb1496b30636455414194ae802f05044e380bb063a005c2c6961f2d5a278c2ed89d50a6e4d444cf880b849a1cf22edc0bb002e175618e922a802f05044e3857b06e2005c05e89e2802f05044e38017139e02eca9e836f06d612cc4db858b08b619fcb1241298a5e16ca05dc01708ee05044e380bb13b626344e7966d242e253c2ca88e513c65884ac789d4817705044e3858d2a7a005c23b836f06d6278c2ca898d13b615fc18b85b111fe40cc05d92fd0fd619fc4d884a908b626ac2b1812910591736165924e8a4b093416e92f889170c748b9436d9156149495640b78afe4ab4b364017816e005c0a089c706de0daca9e845508ae0db42bc858b0cfe16341548a0d0b5e23fc05dd0330176276a1b6c36f06d61154b398456855316544df40bb8fda0c5c4c640b79356259c0a089c7092e59ec1b6836b142d005e0a089c7002e122c1b580bb05523e9c1b68fc9016e005c1b885d50bbe17340da82dd05a2346c4058799076228444f9901e8b9b02ec7bf82a98282176c2e686b9016e199400b96a5135502de2ed85cd016e0aa435c40b78176005c1b6836b1f923e9c7f883af14062794007801d016e37044b940bb802e0dc433f80bb0e26283c4b540bb8cfe0dc405d8717002e17542e689eb0cd60c7473f40bb8cfe069c05d8ee292d72794501868d1411005e2ed85cd06da0dac4fe89fb0d72005c202896b1dc606947a1898712fe3d024c3c3711e8925fe007801d016e1bc450a89e912fe029c6c8496b8bb617344fd86b913fa02ea00bc9fd13f6005c1b5836d080606b477185db0b9a1ae405d496983b63d0a05dc00f06d600747fc80bb20ba26646e340178bb617344fd86b913fa05044e38371002e003c00e83ff016e25ac18e96292632158c87e94dd12ee034c6e38d2312d203547094977866e424a4b5c5db0b9a1ae4503496992ee261c4b4897f12d6165434692b2940f27ac7fc49fb8cce0aa612689fa844b089415449fd828259dc4e349fb86e21c624f3c3330daa0314a7449a590421fb24ccc1db13cd25ee18396ca92df0ed41e78cf88b1f160c25c80fd25d90fbe1f789c686e30dc44e3858f0b0e281c25593590d560dac1b7953d08a9204e17d83072caa07fa2c7c58f12ce26c423f89b68b1f0dc44e396790efd0dc61b888130b1e15f49db89fa8b1f204c1b886c1145625ec2c785952bd643bc2d889fb134a23f44cc89c1214602fc9dd89fc8b1f25dc2c7896e86e353d44bd8371140e09147a553b792f628ac360857b2bd525ee40993b712f625da9dbc813092659d2245c48b0926125c501522b849a39fe16e94ae9457281c2c689e2942f3ebcb408fd0941f59ecb5b49ff9efa3d8c1d78f6e93df3d0479583af1e6526fe2c98a2a86e3281c2c6837113c52696196833113dd26663ea86c111fa23fc81890a3100a1ffc177832d13f627fc4fe840f276e11b21b8c5950faa0dc440996ad08ee1b04af590ef0b6227ec177833111fa23fc4f7903121461ffc4fe840f08e211b441b80bf09ca27044ff437186e2204c50396ad0e1611dc2c686c1083e278c8778331133d107e18c922a86e3281c2c689e3083e2754360881308ee5ab487785950b6223f481887ff11ee1d74198836d06e2267c4df85a5023a146220fca0708ee204c2c686c1083e5ab4af589e28b1f15f4af5441f8a5e107c4cc44c7866243ba20fc813134a281c38187070b9a008400785df0eb20414ad3836d06d603f46218e5f1cce39f473f8c451d060ebc3a084c7141e285c2c7841e934b281c38193d11332269429780fd2c5239e43e28e54a9eb281c2c685db0baa1bb2a6ec2dd05ae5682409ca071026281c2c689e30b2a5ac436089db0afe43bc2d882e1065a0ccc19888ff134a264c4cf9033048a1facb0482d32d1128c668396971a29283628d852d2cc22752503d6cd138e5374b5f8a0d29ba281c28d86c12d9a271c2d988ff206653d4518858b13b65a144e756cda9ba5b345034a31931a273c5189622ad2f0ebc69a56738bb61734b3986b8ac8b164c2d64a31939e1a344d849ebad2e28c44f5868d142d4f1612393c4941b537450385db0baa003c00e86e72c8a4ee405a8a0d2cf2050ab22c9b70bb617543738a072d9e276c0e594dd140e146cac7857f0b2627542d588ff121240cc45488ab13320c7c1a989a5047a05841009645139e281c28d86c10e5e588c33f93bf05ae1f62506c1cb068a1f742ed85cd0042177c18d823d040a0c2435a959d14195b3eb3c89c6ad9b16eca7a5623ac4616cab65d65504015b26aab913702ed5b1e7d78fd1075e3fda503c77f138e281ca6e958f29ea27543bf89c70b9a177c2c587512c1214b48074a078efe12cc50356c5acaa0c1c17d823d0401281e3bf89c706da0dac5038403080206d4b258f84941b0c741b04a078efe271ca6e958f105a28245068a07090a14b47f75133847a44cab39c58b0d6d563e2c6834729ea15e4ade93ff0b4e43f499d8021002e563c8a4875d027e02fc36089cf137e267cb3985910a4e04442d688fd2a1626dab61c31126255b0616a9336ad5f0c64b5756bf8b1a592ab5ec4b31fdd107e20f9228ad6f0db41b596b726920ebcb5dc3bd19f55ae63dd9272ad6f0db41b58f9729a63f1ab52c3a92d49) (ReplayFast.packedGroup 6 0x313c02a8c690c2a595462585ed00560ef4b2885c70c5a31fc9d38c710742492c9bf43a1acaa312c3f087db117222ec866891b11f659bc0ec86ef0de21adc63e42c780aa31a462a8c83116e30d41de82c7189220c41d08c4e858f015463488b7186a0ef4b2a8c4b0056320c30a85ed0c760d940a387db0fba116c62782c723061e8c6308761052e1d548db905518fa218443487650ebe43342e28bf70d0623ea163c3bd00b25954625802b0c2a245448d904322460b1c22e937f21d2021c26e80c5237e30ea3b0c05518d20ef4b2a8c4b005618542f687dd105e24343b5876126fe4494890490da0aa1d945dc476183b218ec63087a3077a5954625802b0c2a17b41b281470fb61dac3b0937f117222ec866890d1236057c341966f04ce31f437790b4905f1f6c3ee8bf70ece2eda3aac7df0fb618043a8445b98aa0e860cb8c5280ab315422d8c7700aa0e8463d9191236a312462381b5024230d21d0cc5507421d5463883cf12811d5662a845b18ee0154b2a8c4b0bda20bc6238755219a245c42c89211356320cb298c7f1362110c4968c389363184cb2a8c4b0bda18ec3f087db22323184322964d0dde486c63e492dacaa312c2f6841d088231f40ed8692905f595462585ed00aa116c63b85750ad2462c301881918fa10744178c3908b2076c0ae885912421a4c63f965b18a520be02a88190742110c63883cf186a115603591d08743595462585ed00aa116c63b89ab190631542ba856907421154624882f0eaa311c8c58603103211648d691d1186a040c015926c905f21548669043122e464c9ab8c4f1902053c30395fe8eab595462580350fbe1f6c0af934d04ce32043e2917688ab116c63b80551356320c62a96551896580c27f85c723e2462c6408c4726ae43449a643a1916e30d41d08c49299e015422d8c771356320c92b918b1902171c40c9357052a110c48d8c3b24ce30e21d0c45b074231da02ac45b18ee26ac6418c5518be1d5445b8c3508aa266463d80550742312202ac82f0c26595462585f7007201542df80870242311c2a587a30c92245c84d90cd06f64e740af80a703b2099c4968c38905f184cb2a8c4b0bee00e43ed882f058e433448d815f26ae19241338c810f461afa4ccc1b118a511566298c71116e30d43aa8455187222dc61a87552caa312c62f85f7007226ac6418c55032e06c46278c7b0c42266420e82af249230ec37a964318fd26664d58c8318aa065c6278621036231ec3aa8c5f08b631dc3f087db1332108c63e81f526e61af4b018601189231848e04999acaa312c2fb80390fb642445f0924903b21bbc34586bb18f911566388c5f0aea15a405080db084a115454948b7916e31523aacc5f18aa1d5463d83c9128330d445bc1af18a51d5662f845b18ee31543aa8c35078631c42df8c2a8eab06d462a445b9356320c2b78301060a15cc28d875518be116c624851309c6251c62782c905362ec41e283c718f6250461a445b8eaa26ac641845b24aa31ea22dd6551896317c62a87df0fb6184c3d483c5099613348898c81188e245c14280e9116e010cac0845a8eab26ac4d886370c5231ec4cc875507a230d44dbc041223d1d564d589b10c6e18a43aa8999990631ec3d48c4f0a3615bc18083050ae6312428982c909c60a6c5e2812313321f224d8c51b1356320cb2a8c4b0ade15cc4d88c7b0bda26dc9bb8915208626fc62485132326251c62749bf935626c44db8755937e30d4b2a8c4b190631ec2f69377122e4334015815f04ce049c623804b0ea926fe03a91e2936f26ac64189b118f61ea43098c5507a20f2c61a8c7100d6482c9ba829518fe31f461d964d033a24546279043041e016c0bc49b18fc21f7c2fe914b218926ae31989ab242630d24d5d1e518923154b2b812518ed266692b8c46932718b43ef87dd20f21e8426e83970772066c63d49678b8e1e5a22dcc5f18fa595462583070aea0bec2b48c39040e116c0ed8b6a86ab121c1aa477f801e08141008093218513a618182f905150fbe6f08ee286df003cae2941486d7051c2fb803925d500763b292e6802f16643ea84b90af616ac47e903111d2200c3ff84e905de597a007c017138e1dfcb3c8967002e271c1f78477001e0dbc1b5801d136e122423f89b1214e4d6405986ab139d0fbe4d5801707dd176e24d95f48b1b22a474040178b52005c0a143718f0e5b02154c59f10110a7e37890ac81770d04407401792ce0dc400b80218b4e43f200bc01701760504b2589c6802f278c01080170552176c9dc89d50b1a0a7a154c0bb139e008415489990d96264a4ccc0bb02820dc42598ffa855302ec0a089c706e212cc87c858d14450a7e0a089c70936582c4f185df1325008605d8999004226dc4e78141138e0aa405d964b13c65884876829e93330dc405e45cd866a1732010c02106e21d74a0b8998933f0b2c87149998282271c2ed849b2c4223f4818899313c626362ca92de8bb702ec4e740218eba1e8c1b89417002e072c1b88433047a0cdc18d8141138e55242ed80210fb60c22359c49b0bbf0ccc97840218042003c2ef826520c24efc3599150930f37c477a8f5a92ff0cdc11e908492e714b49a840bb802e0c6c91580ba8b1b540400b40bb8282271c2c6801706e202ec4b989d50bb6278c29b85950b5e23f481889b7253e55244c949738282))))) (q (q (q (ReplayFast.packedGroup 6 0x53c0a9811d272942d62d7859313652fee2c58bfa9de314b4b344ecdab6e275a4c0c98102a227b46eec2db074a050a513c7bf24e527b64c08ecd1de227b413f89d10bae17848a08799133609fc8a094d513bd287e297966893db2744766899b216a1f6c778832120de054c0a682930e5e287c87c814f21ea1d743b3914102760d0c09b8ddd13da031451350f58f5a4b041a950b5a1f23b3485a4c5f89561c6a50fd0f91de23b3428d8a1f18be42d64cd89d11412275a62fc321229e16842ee85d70b9e007c2f08153029a006c14991410ea21e643ed8589213a41bc2e0813718be106c35c857721ea14542614c5f8bae173c0a7800d002a053485a84a7011a19ac0dd4a1f84b6317c29b8a1ea2831f741a3906ea1f305444d04ef19d9a26040a882de9d9b2604166800d003e03fc4d38e449bdf005400d9273056e519a517c4872c89260687c95cd15b6053c0068015029a0234766866707ee0fac1fe89811bde28ba766d5cd15b6003400a808d07fe14cc7914def9e3a3c7c7668ef129523c826f2c3172c7137766f28def053637720a8c33918a605440a99141063a0c228a0d1411311455e40286f30b6145068a0914f1b2e05340ed8ed4a29f003400d80b2a297275c39d89d0a28f0f049245141a0de3d648a0835b2b9945061ad85dd0b9e1adc00680152a9e2b6a89ac15102a60c6c184512586720c7483751198a82520a658c5dd0bae20346588808a227275c3458988a1f3053c0068015029a52d456d50f7895a50f287ac5d7002a12b486250498ee64122874c08d03750e961d285cf001a007c2f08759020a269c87489d7132a1d0416a8e52a1d30e944eb89952a46266a831c32d20c532c61a286e6934f03f44ca43a5a1d2003400f8105132a150429e85cf001a0e2400a85d7074a02342df80fd134e32c487a8e610786395a87ac3b1076e3962658ccb1195e0eac65950e9803e003407f89950282268418680fd1cf216242d08141134217042988523134e26ec25689b3139640ac8be89dea187129c2e04c1d801a006c05993b9183942d62c493d509561a9c96e4c5598aa41ba849c50f0a221d740849156a123053c0a681bca10322a4b0c5053801a007c0a9814d297d3f5630b96c89e8b090c3338ada9e87188c76c4ef58d2a3bd440785630ada427417c867c9deb0bd417f909d0ace19f25f0c78f17c139fe23e92b49c2f18a48f34e0582fe438a6f0c0a715952966b1a8a5914ba1a245304dc18afe2d72640ce9d1c9604846764a9784b62a5a63ed69119f131de2f18a110c4a1002635c2352a522792632c011000e02d2630c38f08e5317e24395f3025121ee2c0887a989f17ec8504c47810a04ba61cc84701c530d629385ae985f22dc4064c2b8b2259a2614c78f0f12178a5fbd4b70016447a5f6c31125a92fae2ca857b10424b925f4d1f709ad2f862d18808978b0c843fb4bb98b3e162440688b7101d116e1e1845a976f00ac02b938f23dd07b60f681f906112ec63fb8563101a41bc4a14b9d876a127446b90e896d700b41e1805726dd2a4e19193852b12427434e85e2916f18b484e8671116d28ae3c093d6944700d4323891701fa48fa50ac071218d2846338862f0bc5283e2a086630f912836332871894130c44a174287808a07dc143933e940f17ac30886f108524922501c79d243e1e5a4fec673012e106a007c00f286927ee007945093e7003ca9049eb801e55aa4f4c00f28292796007945693c7003ca2740cb801e032a4edc00f276927560079052939f003ca0949c7801e4f3a4a1c00f128526fe007937c9363003c97449ab801e4f9a4d2c00f2759266600793e09327003c8ff4941801e4d82499c00f26a924c6007936c925b003c9a9491b801e24ca486c00f229d22ee00791408ff3003c3fc48b7801e43d22f1c00f0bc5008e0078022915f0d94b19485f863251da251d0c50ba2106a02ec3b509460172418c8311c2e118c7ea483188c21194702482f81b244d23b8c6130bd242023b0c62300c646a4918966e8eab15fc2ca93c70b5e0b84aea46838afe16544d24649808645e230fc58325d91326818929e88bb012caec445b8fae22bcb2743a1841e016c9004393ab6a2282163cc2918d630bc1db8c64856b1854b37417b8c6208ac376406d80820e2202ac05518f6266462a405580aa31a41b28c552caa312c0a3856f0fba15cc2f682c718ee0ee40bd8c7f00da320c28784df0f522fb45f4839305aa1b243678771176101b60bd8c7f00aa31a41638c77077231543ee806d2cba313cb2885c7056a1e6c14b82b72cca415215ac05518d205ec63f82c718ee0ee4b2a8c4b18a6185462a84dd228e06bc1d0802b186901b61dc86152caa312c2f687a30f7219246408917122a4334891934d23d2476c6238c49187603a415b806d10be047c62784dd033a4dfc61a417b80aa31a41638c770772185462a87df0ade1f742b9817b189e18c422d8931056a06743dc87a1186a320426e937f233e241a22dc00f0fbe1f8402a8c69058e31dc0bd8c4f22820ee431d8c550ade1f6c2b98c830a1e137c3d48beb17d21f243a6872f0c0e2e7462f84c9099a4b1c12982d5176105ee1dc9655189617b4031817b19064ddc8cf861e82f7018cb2a8c4b077218542f6862d2ca21e8caab817b122a0a5c8918992858f0b1c45b8c34858f315416387bf2cba) (ReplayFast.packedGroup 6 0x163689a836906ca28ac4ce917d24e626f43ae8523022213bc2c688f0a28b44d48a289d2a29708ac16448499092227c1a751458a66136a8a0c47d29d122562cd836506ce1b2444a51358282268a898d543224b1b2495150c38b0e430a26dc36306d21ce42c19131277908e618c9144843305fc16a833d2346086411c44d989b2153c26d4bb785362eda88ec9c12239444e4e7813e96d7072c17b825f04022dac0228022a1f343e47df83b11fc143e61e483bd1f4142d659c8aeb2aee2c424f3d06f0aa2279a4afc31b13110d361a6895e8d371a6c2f1461f8a5e4b9430f894f0aaa43e238fc0430e3e0402848c23b24fd420622095c8a0e30cd412093dd266e05fc181875d2a4a08c2837c333090e1b5487750538d5628624b5c57d12d541060e2940f279a26523b4c33b063a162c3b44a97952e2e7a7c7c1d1013d37be17e9070914f229c472889f20620cb42ca857f22ae4daa37cc6f9129918f6344863c997f03f457447758e3a1e9c3ba400d801a37ba3b4c00d0ed1235600688d4922300344884a11801a2842614c00d185131de0068c76916f003445b4a93801a2a4a5dcc00d17711dfe006877e86df00341b74c4d801a31324f9c00d2bdd27ae006942893d300344f949e5801a27aa4edc00d13d1273e00689e4936300344ed498f801a263a4d5c00d139d0bae00682ea928700344a149a5801a26c24cdc00d1355266600689a4932700344cc4981801a264a4a0c00d128124ce006893292630034498492d801a24b248dc00d1235241600689048ff300343fc45e3801a178a011c00d00450d5e02f91b882a3103c4cd400f8246049c65f400d801a003c4c0831b18a605441ab94ae98ab167485749a18d1612142bf903486b3167429e93d4801f0d64006c143001a050400789a086b30d7c1ac435d8afe0d521acc35906ba31527a2c49b242d3b5e18f921e9d9b213c4b1c8a306a5003600689629c0b0d0c35b47fb8b161fea6fcc7190ce21c6a6f7c0d1019e008c4f995749bbb19941218d91837e00fc0dc4cb184be4c72625c5d90d7130be03b920a856b0ef415a482f876e20ba2b0c585081e158260ec5a127a92dae11f906c927715fc39d893b11552d4e2fd85f90fe52b6e0058007023d27f618b93f093db0cb42cd88052102257a4b4c9691b2107b6b2a81ec88ab0f9422a401d8b2a00724efc3bb2d211a4e2f3869293af0f04a6949d58636537a4cfc335133d032e17f80ca93a310fc4fe497b85f625ea4e5c69f2811271e1f2920c93875954625427f84fe040a175d3c1138d0846175821093570cf44d549bb86564e224d9c30d26c926b61869366934f17e4aaf499b8b2e51b24cac31727bd0796b2a81e4931f0b3c4ea427dacaa09f24c4c24d22e525861918b5281970c1c06549118b4630a440648d58b460c7419d87688fd309843964769985e43f239bc33b26751b16195854d0aa211c443f88d505ca410235bc7db2aa918f6188858525a917861a28308815700c405591208b9f17dc5b54151a26a05421eac25304dd0e962ca92b2801b00341ea8142829b16242e040ff850a0b7a00fc7651bad00360a089a1029a0e942c485cf0bc2003435394870fe60c843ab400d829a0e9460e92af13da090c1a988a110de16240068321213a19fc4d68989131e029c9a0400d935a007c00680ff1312029c4d38d6a8bbb0c849bc421b89864a0a0a6c9b3183a1adc10d85dd06160c8c1a8889f114a40c4495814d257e272a2eec3490bb9086e1a4821b0bbb450431e421b8b420d241d283230642086c2ee46b78b4230741a483a50fb60c9c196906f06460c841a988a5125617740a6821b85be27b465880bd056e086a0a6c14d1b563b5c4c481db139650144ef463d934217764e589b313be175e3759542874b47b41d243d58fb644921a6c8a9204509b619f9510840f12b438d41dd8b364b9a0a9d3170b81053e103870f03fd051604283d480bb118c02e4035859a381200dc6ed0e25003e00789df065a006a007c00f1376053c4cd83290037177476689d0802b167c9ea400f89ba1adc2cf85dd0bae17841a3800f10e220343ce89b3131e005400d89631bde034c0628df8801f00d41a387dd13ae0c442eb85cf0bc2054c4e58145001e444c1a688a51256258ca0289b2828b17744ca914b13a214aca3790f4806b0d1c2ee89d10a561f7435b89d7062225840a282ed05d60cac4c7896310e2272c1a988a1110640cc4d981dd132a452c136956321ea09bc3f480350be21d7c3b486812ad9077624485dd13a2275c1a988a512562284819886f062225842eb85cf028a17840a98267001e262488989110fd21bfc37d81dd00621cc439b863d0d8a4dc40af48718b3e4cd235bc9d70bba27444e1857f0d6e26ecaf996168d6f275c2ee89d1138614dc88289df0d6e053c4cd46b793ae17744e889c30a6e15fc74088a711ca42d22eec9d712c617744e195f31bb917764eb887115b6272c2ee85cf074a414c18f86b722263e3a56dc96306a6229c4728ddd15b6270a6eec57f237d21c64eb88710692377256dc2db074921c633283490286003400a9091011a3d144c78adb049226240e289630a821f4439785a110e24f544d651bf86aa26ca8cfc311280e1faa8c9c5830e721484b135183a12e585a8bbcd2d1d76048473c514f914e43e64728a1e930326044b1414f867e)) (q (ReplayFast.packedGroup 6 0x24ea616c2f3185930ce2d390fd0dae05640eb910928560934b474a03a876280a616c319169a2cf42c98c271582092c16b94fa984f0c5c4e9435d86ba031447e903904293096a399597041a0992179c2f31696291c59e85931e8a59f456042f395b2291c19c93ff017a2dac36082f297c30feca8b42f38fa62c0c59e8aef065e094c06283152cfa0b741268ac1038a0bca5b5c3191311282e5058b4e904315fc5a689f90a6e20824fcc9f9169928ce24d8493180528b618a96389453126c5a549fd93fa16545a84a0b94162d42510c4871679282e2bf8a4715b241bc59e49e7890e279a502c24b2d5d28060c5802293fb3d145a549f991562bba4fbc9a516d527d636a847b25410aa63be82a893e30c8c5dc49e58016130a4f0c32d20524b7a4ecc1cb2a9249fc36080bf1cfd273607789cc93a74a6c84b8ef0939b01cc08f49c585b2547a4dec62d0fb647149c9904f25fe0964a9949b5890a1b24af549af890a485a4bbc2d712ed229e45395de9353092c403475b8c661d6a4d1c6070705196e32d871a8f031a84b14475ba15e0e9c03891088ad71e04985856b1322439c3ad86db0dae24cc83b85e2932309849c3498b8fb6531497f83210e9615942b186a10d2a2ec44a182fd0e5a202436d8932930b1e0c3bc85e2930707444f449798596547a4bac4bd04b90f4e36b8ef486c70f4c1b189c492e31b145f649658b4a250409f48c1a0be0f52424c6630f9e279488644758d1627f21b1c52f06c50da6186873f10920d3a1b3c6db17c10d962c98dda86c70f4c4e2857b06c60d941b38c6718ba31d41ed89a912ca0214460436787a627141b3859512e10d9e4f0836707a6050a1b3c369137a168c1e989c506ca0d9c4b28975139a4cd487e89b513221b042c98487018a11d446785b292eb25941e989c5093616cc47e90a312ea442405f89b506ca0d9c2c9846e92eb0da44de836524e614042868fd891db15fc8c188aa8dbf169c3b444eb8dbe55221b4c3d3138a23b42cc84dd07a60d8c1b2857b12ea13ac62c8c570a860fa41b48c2489d723b44ba857b0b3213741e9836509d6150c631897906d230b2275c8ed12ea15ec2cc836513060da62d7836306d20d9447e88ff11d22384275812109a9260e4c18c6307ea309a4c1c3db07be30b24bec04125b525e603595fb0a2d25d62bd859912e31f541b48367245123b61e9836906ca0d9c4e289e10b2223b4615875d11fa505c85188e90d8213ac0849109017e11d44da496d867e0b3c92748ed86d20d94ad49099185513ce07e84f2919708f420f43d382820f4c4d148c5882a178a45fc1bd06be06ea424c8cb09b113ce39f84d889b703f48b9442ba98619aa1e9c3d309b626a21e9c3d30a7226d421584db12ca120c4d784f3095625941b1836522dd13ce4da896509060f4c3d189cd0c8213cc1b18365200a3f648e38fb689e716fc1b183651fa23ebc8e38ff687a710ac4d784f307a6136c2d089d30a7a26a44b288bf13b221241a389bd136a120c892484992ca136c4d4808506221f4c1b483670b0626f44f0832d0b32230442448bf89b626a42d09487110e0bd44d889bd13c226d42cc8483117d15867e891851a4513ce1e985a10856136c9ea8a010a6210ac4ba84db140202141b1836513150f4e4e684db07a625c44c18979090230cc4c28a2b12da16841b4836506ce0d1c8be880f24e225f4360875d0b2e044423688ed09e50f4e4e684db140a0f4c2b088c5144228a451589f4918b168426d88c5141627e4519833f224a443c51648c58b42136c4f0834722fa28ac4fb912513e10f4e2b083d313a5214e16f8f1e87a7136c4d484db140a0f4c4de917d13c10f4e042852902220f4c0968853118915862b089b4a24b165c45f4c338b360d941b39130940b12642448a04917f0da41b283670a520f4c45f90a311d211bca4e84ea870f0e7c86385c7000e0e1a4cbc0752189262e6968fb723663f62460c36306ca319c62e91b3186510ae8d1842a89a70e141c18007248910ae89284db06c60da41b389cd12ca16044d4848f07a6230446388e1085610b426984d50cfe029c39780f701fa262c9fb8996a347136c29889a887a70d8c1b2808507a545ce04296a2a2df3ebc7e880852366348a892c4db06c6468c2c489a912ca45cc042912513c225844c5868d014e45ba892c32d136a0d941b3847d0b36449495f51a393b2136c1b183670d1216141889313129a23242159173891a26a28abc0fd2d45451623e846c8b1b0d145dc44db89b612b44e689650b1a26d289ac75d1469163626d84a7226a15842c689af13c2162426d84a706c60d944b0898b0172029c6de83d91b6928d608889b28b1b136c25389af226a2764188858522ad1586196858c89b7136c2b08a3513b123c60d881af0815158626d85410a3644d42b088f113a52676171929091e30d8c4f089d9068e2ee41858321132e1cfc07e84d911ce20a645488292d6915862a089d3226a0cb429d851b137a0da41b285990eca544c95e44db8ac2146c2a0913509b6274a44ac2592935163695f88d3112915864b291450b1a1f4c89a83690b0623c42ce89e122e627349ea89af0b8215949b4899d1d0226d4454859b08fe31b42b05173a26a0c4481589b4a2af0d8c1b384950d124b2c98948f1937a16344f08599226a148c3e9836906ce31d441b88a12bbd) (q (ReplayFast.packedGroup 6 0x291c0568143089a4abc48580b9015a050c957858924e602f43ad86db0dae58ec45b8a2506421bac3b087f30e42241408185470bc60ea45a9871b080a06bc6ab8d9d1b4636646d08d9b006e42223b0c6d70d421c144d582df1b151bae93989b10f6e1a8490e458d807217dc3b0444d96962c5437580ad02861634226951906422c54939875d169a2bbc39f853321e9113693980bd0c5a16244b085a1110e30b48b687771286471420a9363038e130c226908e90731cfc3d9458d96962c542c686eb8dd620e22c6cb31015a050c2cf87fd162a291c8dc858d26560c8c3608353092a22944958bbb158146fe5008faea37302b40a18589237225845a851b9849e22628d1c75d21e927364e6822e86d314cc07e8368a0ef24cc83b5183ab12250a8bdc25f059145be1868aeea2db02f4939888721cd44c6ac49125817a49cc873c77713b5439607e812aa1331cfc07e930283c3029c34681e0a0831b348c0503f8e4e40d607884c29daf15f45984ddb8d5e1a742f14c218a5e5652602c07b28811a1e39f80fd04dd18fe31f86870dfd30062c980c50d9a39fa5e3c6350f412eee34686fa969f52cc4ac4b498aee1cac26143a589261a241d24899948e02e44858d969037206c44c4a218afe16c484b92fc93f32d34ae98b508abf157c93a49e5849245b2103cb4b040e2d424dccc07180a1d9c5dd490b9662029c560436b89363002103cb490d662b62056c0ad169d077618f8a0281bb19943e540ad85e60dac10380ad1bb60c444dc8ac106a6227c45088a5206240cc4218b51065a27e40ee8b3d12161d7406e929b1699037636084ab148e0c445108b230b0602142418bed01ba348c7a581db034a483a4dcca4710e22b0459e8353114a24ac5a5868b09121bec360932c86d7081c6ed9099148d081e1798ddb015a081c1b589b92a921b041888b512a5a2cf24dcc2f3015a081c4dc86c11bb60dac4f2831106a2227c818890b96a2242c59e49f990722d2a4dcc2f3015a081c6ed836b13ca26e425586ab047e1c5a4f2c32d06522f1a4dcc2f3015a081c6ed836b06220d445a5889f206220e65a89543167907765a881dd16791b163ef90e486d7072c1b5832916063b5cabb8aee86d70dac11d858306220d44450903303962fb433f89f902c240b21b5ca2b06d60ca4581436b868a49c43bb859f2656276cb1788710476160c52392d90e5e059435882030c1a110c1b54207815a376c52382f3040e0d0c11f81cb10e22cc459e8b5108fe166c19695df1e96227c45284ad2062210c5918805207e1a12103cddb06222cc45a593e5262502b66ed80ad15b220e452380bd0d820cac870889f20722cf4a428ac0815b081c6ed82f3015a2b643628839a1c2227c8188b51253e2cf2362ca470656438444f88a1114a40e48198843167a03143428b23185a160c8734685810a5232056c2071bb60bcc56c8a4703b202b2340c9ab24e5071e4f28388815b0cac20e8311167a26e45a5902b018a1b3424490e116a21b1481a889f114a4b6434086852072210c4958215042e038c07086fd038e02140408617015a2c8c41c8c2d102a1cc45a6436b8b0e30b450e92730f7e2d2c59184991f09081e1798ddb040e30821b1c36306d51cce1b18732903b0d8c40e400586c6001244bc363112d22661b188988b8b0d8c2e2481586c6205240dc3631035205e1b18816840f081c5238b3115b22b048208b3ca1332cc448f8ac0a04f577c813929e840f081c523909915b22cc42c290e1113e228481c903321ce2cf44108b50a1cf0d1c93980bd0d821b6c59e89f9018a0c7ca5c8a02945312b45144207966242645238ad90b0a43845f688a50cfe210c59e9411010a2c8c3328249040d30866108ddaa1330cac56c4c219842291a635c0c50d9a31aa610c31121322d2c56c8b3118422d4284cc0bd0d822d2cab98b309bb7376c58a506f848a0c6c35589d503961c6c0d58200a07758048e8502982464012812c54129b126a618d89a89deb092ca7d4ddb82820bca635c689092a24bc37d82e505c240ea633c343027d318e2568468932b07144ca4c5d86861aac18f81cb047e4f04921943b12f602c44cc946b18d531660429566985b161c2538a298a822872510c663141e51943894a1b880218cca124a0b8b7e34b2500c5bf1f6d27f636680c522f5268634880a7129a253c46488e5143610c2469c32b038a5172179c14305e62d22410d56111a64a7a179cb4f05e6208452393cb13fa268411e8c5d05ae547a4d0d3cb1342291a4feca472cfa4f2c4d0cb4b167a164c7a28ac092f30c5c4d0482185e62d3c5238979140227f411e8820940328a44fe89c5047a072c18d857f06722d4459e8b4b15de16543649025062a58e485684c711fa2cc433f8b03206241b4b6282d320e602bc05883090eba27a412f8a010589271611e89c493fb27f4560497985e62d3c1228a0b104315fc5a88b4d0b2a14dc410935112f22c0a505ca4716a228842bf85950b6223fc81994b115de0c543f6867f048a282c360947c941716542d888fd2062131c3ff8b0302671d7409942f3969e282c1798c2d18b2291c62ec57f169a2d2c4fc849b212e588262cc2f3185a291c56c8b4d1696126cb1088ff120640cc421892b2cda2b0459e86cd018a1bf4071863b00f6315e16b93c4985b0bcc939875d185a2d34577893b8a6e) (ReplayFast.packedGroup 6 0x2dc429b8b630b2a2c5451985b1062a4e5a357c5a9174e12bc7a54205a5ba4d020ffc593256907beade81ef06722dd4106831b048e0d848a8820500ca06a448681fe840b07bc5ba95bd048e45442d4831b29c60ce439e813524720d842d2820d1ea20814939955d2b3a51cc37686250c5e4d7c28c851512221abc28d847716e1081618d82470e7a18b427d82050f124d2436b89f78cba178a488c40524c606ea1ccc623073107be4fb95bd06361cf40f78625238627dcade85a918a61c1c48886ed039e56f418d8201035a48f2488c33b0dae19744884c5392f60c6c37486e7067641e40e7836128364db20f7c9c103dd26f6381923c83df27dcade831b295e26f483c92750e0619c4352936f2aba56f418d94af24ea0ce499d959d231207bc6298308a6df0cec48849bdab7a16a418d94e313ee52bc9b693492aba0c6c2d28339267604fcace811b26a659540b189bca6930cec36b934912214db618d86e90966168c19d880d19321c9488b536b8c5e4b9a83cc31b0dd20cec1b0823703524d9a27dd0790c5a13ea9b3c1cf28c54d264899348a6cb0cd43625189a31237c24fbc2472b7908de3749393046d062e0c589f70611302e29b8c0aa45308f40e5831b24514d868998181153d27de130818d13ed4d660c59132a4cf2d8c2638b08a46317e4aa64d438b46350a25ec4bd089541fe04d9344908f172c83f4535826a2d6491840df8b66211c06f41458a6a0512918d5830a3132c60b084e920c12e3e5c78ade97231d848eb4b8f95c222ac5664511a2c214425b8c57b0b6623fc8198b8f16e24c849338b64971f2d8c519923116292dc62bd8af926a22e3c5c8882116e1045e08b8cb0a48b06fc92281b6a6af24343bf535595be2d6c2ef8b62a6a706ecb1690baa4eb06a493a8202a69305940dd444583fe1114b2a8576a453286491482009ea356f418d8f51048e52ba9a0c5a917fa509a99dc019001608344b25337a62e1f427a8c2dd2b7938ee71d8f50a66b121c24d8b40a63b1f7c8e3897aa62f100420493038082581296ec5a92b7a092c96e84b317fa3e1297cccf72c6e3e2a978c7ed062a2bca976c06f00ca06fa912c5c724492f2e18181cd17954bae63291d0a407019490152e985ba5662973c7191bf21bb296fcedb2d313ac67348d1702423ac296ec35f2b792d662b98b5906114b6625e8b5928e6178a4f2c65d13c94b561249470a5970f441e28cfaa58f57c421e52c1822a0992950c73916310a3e3a592a1051d4ace200804108114ab62d19334a5471c6438b864f13494a866049110a5070ca41958a64a4eb00ec8aa526d8c66189c2045267a6a22c2a927c6d71851492e5b2898d15c114b62968b42a493164c207847b08dd38ee71d84d11e591abe1918565097a1fdc357909ca48b17fc335520189fa4802702c1cb1c09490e3ac87c8a47b3d2c6f880d919cd48c65f58b62a45301148a851e3a27a478a90dc31116c92f7e7fb86f11ff12a7e5ef80af00452a7654e848508f62a7a54ecaa509222a72102d393238a073c10245e18fba072c2f052178cce092438d520d955a187c53c51178f121f7488b826528e630a288bc5c70b961724132911681ab371469080d51c212f8e24d849717c54806a0b926f22112d5633b8b5497bb4e4c4074b9782c209248164b95972e2e543a08bdc972f1cfc39c8b96a3ff0d1c34c86a5122122561678894a3d3164c55451e3955a1d0453c4279860609e28edc2590591471e358869f0bc52f7e5ef8022a373072c11d81fea31350847a551758af6585261ccc390b6545be39c84d697fb126c243849317f945b669191139e9606bc7c250f98f920a143e750ed921a1ada85bd34913ae5aec7cb508f8a5e3e2a844c52f1fdd36be1fc81ba98b30d0c8894c219f163a840928cf6983312f4289461f81fa187a072c5b3108e0392518d0f91461305e6918e1301aa371a5efc90d220d2e9e24b848709262f7a5b9c5732c8e01521ced0bd24de42120c4c39d031218e25a9c25f057d1cb625e872c969b006425f92828d5f1abc3ab4b4b80d648f258acb8913ce305a519cb7313ce2e9a4dec90d0611081e14382070496114c49ec5a91841114e056828706721a5a1b5d175216d081e05685a9040e114c2a293b9148e16a41b596bc840f24f452385a9015a4ee41b58ed7050e081c11e9426927b4ffc143833b015a0c743ed91310b4e49cc05e910b230626f433c8c24913343b44c6488781fa39e23b0c013000e0412375c1211ca90dae1b58a3318311a5e123848a88a714bc2998c1a889b266438b4287815a050c2268761050e114c2c484ab0b42170495786a70fe6521c190830b162a151c9a786972c0242bc0818b3d15de2d442cd80fd1ce2399c230952a8d2f116422b841507e61c6c38982430dd90a1e25585890b42170495786a70fe6521c17a87db110e15043a187c50f821c4c4cc86972c020a1c8e891c9037a04fc45d841512791a5e22c8457082a182c8cc88bb0379114e2c484ab0b42170495786a70fe6521c17c82f52312203434b86eb0db61d6c39085e3120a151c5a9845308ae101420b808b01651d860a18761089a2c5452380ad255e242c05c889916622cf423f8dc69133291c05692af0b1212b444c8b4b166122660568321213a1c3c44c4b4b921645bc5a88b23065a520462c48b79b8636bc2688d5c8ec3)))) (q (q (ReplayFast.packedGroup 6 0x26f452ec537158d26f62d988ff20662b1c5628689137927d64d0806f14b227d439b8a5093eb27d4527894fa5fa253c4729621149927d60378a6114be588447f9033137b1ce489449a180de15f42ca85df0b6223fc81989a1158a4c7c5ae49a195564bf452e41ff80de03ac2be95bd03fe27d45e48737137a2e3462789a116cd2f26075806f03fe27d45598a5b0a6e2e249438b7c94b716cc47f903325fa2b824faca6f14a628842c98a68937b03ac03781ff0ffa1e3c0378ad715664a1c570478f8f1e29ba0ffc9f501d607fcade8737137a01bc5658a13a63e2d924fac0eb03fe56f439b89bd13ce01bc05c8bc8937b01bc4de8ab114c647a451049bd80de15f42ca833321de1b5452d8a21154d26562be8745958e1d1455b44c991f2293a0ffd5bd0b4a07fc264899518ee14b40628537149926567f7968b1ea913260ff806f017226544fa852d0b2626f406288fd099229424cac06f0b66265405f8daf1901265603789950b6623f4818929f0f02284c5284995948a2dbc6e641ff8b4a56f419c806f0a3616cc47e90a3132a43f440686c10a02442405f81ff1901265628d85b300de03ac4ca8daf9206210c47e9031253e29448348aca9903240c4218a4516de03824cac8ff10de291455f8995168931de29689f50b2626f487e8c5391fa1b0462949f58a5a27d429b8b6298a7428c0ff4c4f971a4bf45b34c2b945a2b325fec1ef19ed2f8e2f683bd227511ee23d841a8a23144428746518ca21c62075c23701d52ede97386310e3103aeade8bb701d60c7419c806f131219ea5dbc06f01d656f418e857d017219ec5db85950b6223f48188be315be4a34126873d159d2f8e2be85950b6223f4818806f01724a7c5228bc996de09346cb4bb78f02365c1af8daa974f28e40538ab296df029c55f47819bc2294233dc0b90afa16a437484b31ff6371c33d85950b621e0456b86c915b919ee571867b14a11e0647e90310afa4a7c2ef8b408cf719ec0538b6e8cf71b3424bc6cb168d11ee33d830888932d0456e86d516bd03ae075823788f6124c52240ebab7a16a4037852f06764cec05c85a3101a1e2487e862d221e0c743ed80eb0dae097422489332b061e041848905283e44242808dcd201610a47db40eb8b460cec40690fd0c5a443c39b831d0fb608dc25991c50cf23fbcb148ff90612140492e827701d641749818c80828b125c0a249f5866627d24dec57d29e1018603089bc83d709240f541ff88f607fa5b9c4ff24012a765fe8a9c8adf15bc5b94279863e09e2229c06f08a526be28e8c2a89e7164c4d743358a6613ca11cc3350471163e291858e86f30cc41bc420780de081a4c8c77b13212d661ef91b2954b072c8484a9f8f6a313a01ac33d006929de11e951e94cf0cc48494a238bd6288a519c5eb228d281e3388c76802f147400b49bd8c4647d2175c24305d50de6088904884bb0f4c1908379125a15943fa86a1126630a412e491b86222ce240dc53725850de6190892d0fed0dde1bc837710351e3e5298a670f1e29c247aca2125fa1a442ab928090f32c6c58e859515722884588482d82b24de23c7c59514411d4e3a98b1c8e9f0c843a787f48ea72bec58c874d8a6e1d162ca882c8dd72a9453486cb15511abe3a2874d0bc5106620c95fc888f06e492081be8317072c0c5406fab7a0e74081806f273656f4223824b1c89195e36a8a768a9701041c54535a73639c2223d5bd073a3d4403785a902064e6c22393b909662a7473844478d7e483489e8e82873b091c18d94e0840b18845db406f840a56f403789d5066e08f40e5831b27560e7482995510a6a4c7483789cf0b4a10e42239508873b56f418d806f13aa0b5c11e873d03960cdc2d48b59040a4eac2d2839d019e48a43548699134a106c3ef9468873b0c6c4ea823d086644cc0ce8193137a53b2102c2052b7a01bc4ea823d03963d4418d88f50e7a554416b85350636072c19b8b59277208f42d28135139e4a3c3a9854b24e61464289839d07360f9c1f085e30af64cd44e586c11ffa3ffc7fb87a524cd152e48d897f179253fa29ac31b047a072caa888f5066e10cc89993610c62064c94793670bc5112636b936e888b37b406c8ce484cb16a42a5852f1ea907be3758ea080df07bcade824704ca01bc0f5c6ab10f101be0f795bd0636091c19c873d0b4a4ceca7182650f1e2dd499a81351ea201bc5ac81eb1e9610dc224844483d725ec9ab830900e214d2037d3b90d5e4cd437486bf146615ec05f8303121a0194038806f0a5e4d540f581ed1e9636bc7aa41eb860e3d2c50381eb0872111c0dd85770cae4b62503c5b31202208c1d48f5507da51fc28c875d0f6230e46cb80271eb63d645038f308f1f169409f811b153e02c40b1808b06fe040c02746af901a445c4074265ab7a0c6c123873d03de3d442d485a506720d84a7182650d5e1aac4bd87150e2e197432981ab25b2416c10146af8b523d4425a8be30d5d099618d94e306724cec123873d0f1e1ba427d955d0d5609944bd92c928e60c2437681cd0c5e25049af478f848e0c6c19c933b0b4a1cf440687890f1e244cac19117238e51cc964936f2a2e19740b288be96e3022c58ac37f080928ce1be86b102ca198430646af8b52152c84441ef840a56f418d94e325ba1cf40f793151ea21abc33392d50e32536c33f84772b9e) (ReplayFast.packedGroup 6 0x23f4818849116c223dc3609347171912462ca8a21260a2b1a236c5950a4e10cc236857d0b2a16bc47e9031253e2d1498f8abe88db165455988f915c110ce2648a3682d71d3424888f50b2a149c2be85ab11fa40c494990a311fe05ac3a685df086611b45834433847a072c18d93652af610cc36088f716b60bbc5a14433886625fc914818d1bb5177e47a874d02d61654293857d0b5623f4851903111fe1acc2ef82ef15ad1ace2ca85270b5623f4818833915ba52f434b8b5a8d07292c1778a4482d71d340b584918922124c525416b91ea1654293857d0b5623f481892930e9a05ac4868b0b047a16542be85ab11fa40c494990a311fe0ce43418b0716121a244e286b2921b15f4465cb070bbe2b3a0b5d50302d51ace81985950afa4bc41778a2d15d90e969148aa482d723d43a688cb0b2a149c2be85ab11fa40c41d2816b0d66492c5ae416b85a60c6c19c8259279251cc4c986b5246a0464089824712f64de45e5816b12191ace2ca857d0d6630ac56e46b38d66163c57943a58b2a149c2be85ab11fe40cc47e903115561acca5e83a518452aae18d94e3171d0e961d294bd16b5232e2ca8aab1196292c5278a2d14752aae2be8a4b0bbe28e23a6c23711ea03ac3a689a104960c6ca5796a70b2a149c2be85ab11fa40c49498aab0f8a3d52555c5270b521e6c2a2901114471d94584474d91ea1654293857d0b5623f4818929304960ce407589a10e9a2c2c3418b09140a163c572468383964af447b82e10d821a0c11a867f24511d362ca85270afa16ac4af88fd20624a4c2be874d1611268618d880a92d71cbc3ec48f581d616a45238493040e02e44858dc7096602b418e88f524561e6c4fc8dd691eb02b4272c31d101511b658082ef8faa103c3649073257e11b427282ef106d21e65858a21156d1d4e33287ce8e9b4d4456794bd160512be1968329178103ae07595bc86cb40ccb3640eb81d60d942578b350b52290c24d84b304823d2a3a2d0972cd912be25783651486121c59744af8e8a03ac1b292ad167609142bd806f17120cdc2ca85b111fe40cc55e8aff098e1b04257848b167112be2bd85a9062e1fb433f84ae8e8b03ac956874506ca2cea3a2c3650e8a0c742bd880b0e991d162ca80eb048a0d94ae78745083e1d323a2c74511fe40cc59b89a116711d3659b874d15fd1d162d885b30afe302a257c715095e1c5a1b2c3650ea61d1454e475386ca03ac99e85a9294a16a41b28753096601bc05c8879017e371c1aa80a7148a28fc52688f52c410d562be8a3715722afc1aa88f598a6008243cc7530b5212cc1b2910924e61404844475386ca1d1695680ea86cb58741b28a9d0e890dc608e83708e8b16a443c8745028603ac053806f017209046cb474590f21d4c2d481430e8a0c7492f80ea8e8b01bc565806f01d615f44b588fd2062165452e88f50e8921e61b2887914a215f4525868d2c4a291243cc06f146d1d4e1b2806f0d7602e443c8753132b029c46a8dd28ea701bc1b288790ea62ae403780eb16ce2654564896b11fa40c42ca806f14462b14aa38abe932b25ac47e90310b2a23d608e8b8c90f328dc43c85950f0223d455848799442293a3a9c3650b5201bc05c875310f22206053888090f3294452685950a6e13223a9c06f017216a435d8a3709661cf67fc8dc721921a245644365846e0d922a9c31304a6154a1b2c0eb068621e41b285a902860914245436580de02e41b280eb0afa1d4c39e89950f022aaa4cac57d132a029c555c2451b2d2656526874d147921e603780b906ca15f40758879048a265455588ff177616c2555d03325fa3044527499581d6265455594b1048a01bc2be85a90b2a16c447f9033156e2b2455a84c7062a1b043f6867f0e2e041c257c663095d26560378bbb0afa1cf45108b6116161d345b2473d959629744ca423196aa08c420d43658e7a0d925ddc5930b2a2d1a39ec0eb0b52050c18e82450e790d962d4814301d609145c4811d00de2eec5b1853706c92eee2be85950b6223f48188b8d85a241c25c4c2d3100e0bdca4d4b878ce61ae25bfc2430dba549a530ca3d014e2ada328c6dd0ca108c60e9823094ab05fc880927e831759540c54a23960e379455b497996be28b457c489d8d9a25e2439c491113a21cc980489d8afa239444e93089427298452b952314a90d965b28b4706ca2b2a3ffc5951a8e1ffa4facdb91abe35ec6c18dc91b62188c1d78a2291ab1a3494c478f820639e2075c0eb15aa27d4ade80eb0f1e15e4ae788d5167527d60758a4313ce2cba4dec49b2b5e59b24d0d32115d517363ae811d0b991e3e07595bd0f1e268439b8b3a934356f4075878f134216940378b2f0b2616bc47e90391486031455e81c5167643f488786c12a0e2bfa4d0c537166d253e2c98c268f1f03ac297833325861b5459746cb8d96206a0ffc6d5103503ae11b80eb0afa56f40ff89a1137a1e3c05388f5170e1a344a78b890e6e2e34b128b7e929f588447f88c721fe2dfa47ac57d11e91e3e4de89a100de03acade8a6f0f1e1cdc4a749bd934201bc55949a183fe03acade89a113ea26f439b8a1316cf1cdc555c06f159526f6ade80eb03fe27d44de931f134201bc35d80b9155614dc5b04aab814e4c7c2d9934b120602fc4958b6516ba168c19d910913822eec3469433041e361a4dec06f1592)) (q (ReplayFast.packedGroup 6 0x2c420cac4d505de001420f8b1101f623fc81988fd2062149c19c831905b252c45028b3b16722b5455e92932c2a583c57f875d0e5e09644cf87cb032a0a3220fc4d50a4e001459d8b3917d62baa177c00509aa0bbc58880fb11fa40c40028b3b166e4a4ca5e8aff15aa091420f42ef966e03ec47f88e105de2baa272cb37167223b457544d581d6001459844938222415a248c8e9271910ce474905685d302f436b93cb24e60d1c3ee87210e525a9c18481d7283e0ba2217c31b1de91086088877320ad03763a592ff059e1a8434a899301b90d564c987ca83bf1d04ab240fb8b2230d2051c2cd29a1007e18f9378800b5874ade800501d6077c05180fb06aa0c7405c84930afa16a42108dc718de31b44858b6f0b22149c00f4421817a12cc381958713610d5605685910a4e10849e58354884302e424985a909661aec4ca873c86ab15f424985ad1206210c47f903311fa428c05e86c106aa4bf452d906916890d5655f9439156503ee00281df014603ec293849301d616a405c85451fde373425980a716de0d549e580c515651046501815903ae0ba6a15910882a34e4c3738631133d03ee07585a9121602e429785451b99028eade81df040e149c00285a7092616a418d80a324e603ecac4910b1362260425987f50f6e3fba07dc02124e618b4103852701d616a42a28fef09660c6c77a96a713424632051c1df040e149c00285a7092616a40a893cb0966028c8a489d50f7e3fba051c31b000a05442f0825103be03ac9e5823d039651841058207068e540c0518a0324e5028e2be8527092616442d68901109e23fc81988fd11d2223448484110866103c1748b6116162bdc088945f0ed64a4415180fb01f213c417680a285d316449fc963915ea2b94170899c85cf0c6c217415183be16a421084b3040e149c24980050b4e05448a48fef0f7e3e120a8c57d040e149c2c88491081e054417482e7245910be0b082cb019905462be82070a4e124c2c885ad1202208c47f903311fa428c2178c01287203145ae89c916b61b0436886d3249205443f687eb282e1a3c398875d115e245432395ac89930c6c0b082cb1081124618d857d040e149c24985910b5a23fc81988fd111a1f7424882e105c62d145a1841116821a2494887e716021cbc16b816128b24de2210c31b0afa077c1038527092616442d68901109e23f485180050b4e03ac12590fd1dea49cc36084c9017e4eecac98420899349cc8848109056e50ac56d812d016a523a210c57d040e149c24985910b5a23fc819839d08232d145a1932115d9077e51f8421082200143ee857d0632077c2c885270b5e23f4474802124e61d749c68109022244244168a3c884310442be80eb148e02e42c885270b5e23f447f88e102064e6c6228d6b188612e421084d489232d04b1c8b4488db03f45774433a0662d74579932116b51046208839d2b79104e18f87dd0e964bfcac4869d17611046209857d01d6104452385910a4e16bc480884f14fe29cc08890e4882303ac0028a470a4e0c6c2d4841124e6040c9cd8e790a8a1edc8c1869d0fe9104651d967d0821104eade8413048e107a217cae12c722b72209c00501d6291c29385a927fe040c9cd85451cf1104652688ed149d0bbe39f956485a718b4501428b84b20b340b0828b29461f6211bc98326f1077e0758a46839305848dc416b8a4e117a072c23b13b101f616a824302fe3774006927f1306157200fc40f24590016ade801f01d62944249816b0172001403e80e50632497c33d40e581d629440b580b900fa00143c08b5f16a22be456585910a4e28b4189868d16ca21cc18e925f15c501f6002833909262d44565859114422d9418e8988800b1e04249857d046e07241338b5f16a227745b18acb0b22149cb0b868d01ca588c47e88ff1206020403e88e910de231c49581df281a10c4217863f0dfe057c20884130c2221548918815000a4aec3af810d09e107265af8b5115f22b2c29381c906261a344398ae305a209046c542378f0208dc18c824d29c108de5a88b6315f223b45b2831d10162c343cd876b1bad05ae52884930afa081c2c885270b5a23f4851816b046e0b4c4e28b5f15c630045a342d386721a5c4bc8b64846f2944103831b21f6538c0e4c57d0a4e124c2c885ad1202213c47e88e9111a24245b18af9161a094c088876b28be0a8c94895e909da13c407c80fb05da0cbc45e855b01471cd405180c1039105ae18d833913120ce4125857d14a2081c29384930b2216b4481884311fe238418d80eb0b5205ac35495a32d4e52bc2a28563134208dc14182850406455473c80a115b6423475d423796c612e484c8af882d7081c5b1839d16ca23b457c41578ee64aa200fc157046e23d42be85950a4e16bc47e9031252605ac05c833901d60b4c530801f11960904245879b16121d946ca401f863a26243cd801f16110b4e16980b90b521394440857d0b2a149c2d788fd214640c417788fe85a715f42ca85270b5e23f481888ff21461a0c2be85950a4e16bc47e90312526139451e415782d623d429385950afa16bc47f903302ae124c51b92fd149d055e47a857d0b2a149c2d788fd20624a4c47f90a302d602e4219887902ae1aec1698a2105df2b141778abe85a72654564415791ea05ac23682450922201c169815689231654293857d0b5e) (q (ReplayFast.packedGroup 6 0x505c81c829927d90b665858b071602227455b428d8ed62a2a0ffd29f1301037eb0e81ff01be00142c5961f298a0a345b18b5f05b22d442c880050b1653145b18a512c3e2d7c24d9621120624ac42188fd214640e429b8321168e1ba406286cd06ba1a142388c39042a588c37e80a1165a103403d81710cfe18eca2982d7073a21cc0de82890ff50b66528849b2c42240c42188fd214640e426e806f1596126c5a38bbb018a1b342398685208208541979054851b037c0ff80050b165314b0f8333051a29342bd86cb14950a36002858b298a587c4f3852d13ce4cd45a088990b6507fe58e800501be468429781ff050e0d94547876522e907fe1468a8f0af60ccc0ff8a8c851b01bc29789e7066616545ed8b69038a15ec778961512e623f43ae8baf20720cfc12c89c1023a02fca7e82c881bf037c16c828c86cb279c2bd96150eca2f6a16cca3f13ce2c4a146cb1d01bf037c16c831906721734037836513ce26241464365948a0c6419c89890a5e0d922e6c2d9066602b429385cd0daa15ec96145cd948a0b6418c8339131202b429383658b2a260c1b242d986320ce416c806f159629445b28b4713fa26245af435d890e03149a542d9815a164416c8319067229445b2857f01f623f448190a310862d1c24380c513122d7c366902f0fce038c1ae8acb165a01ec0b882470cdd037e06f898b00de17324c5c98b015925763b28773150d17362e6929f12ae257481988e5131a16cc52e8537207a29324c6c487149e29344938a368b9b14b45a28b430afe25ccb0a85cd1601262e199852713161b5494f895d11ca16cc2438a4d0af6206a4c5c333131603ec2bf8b44931723f481892bd16850d961b285b2851b292c5278a37051a26324c1c8fd206226064c68b4086cb126c6e085ae81bf00141b28b47130201bc35580ad14a2149c24380c52916028406f807b010a315c3338b2c9303164c5658b63184e2d921b2cb6316be29445b2898109361644b10820711fe0d94565498196be29445b28f45073a2b2a161c575058525e6603876b178109764c5825c92eb0734883492d8936121c5bd490d890e2e92485c57f15ed23e601d917891eb2b2c9498ab688270d1c2094485890a2aa2465cbab13ce2ea245ecced19de0f046744881915e2202250c2f7094122be45792cb09c922be1df83cb079a33fa453cd192b960ee46844881ac22345a43cd44b2c0921ce7c48e51024e33c23fac7f52762306a2d5c0e92285003ead8800f1c3a049465544218c5a178a1d2c30d0b560d3a174c599084109761d28321017a097436d82e890a319dc45d449389264312420d34f05ea51e422b8905101920e6428812a905b14cc41c43678a560d9a34ec69d0bc5201e171882a8feb14a42958bee8fcf120463047b7882e008a3c8c74321e11e2e19e8a5486cf1d9494b94bc84bb0d9c12e475f865a55fa3a7cc2912e91d362c286890e7237ac82c474b897245ba39ed3bd212a4bd2398c40f0d924502369c72f25091b461908bb88d6747ac8ac87431266193c34a86a123da0b741268173117618d450685bf25d11a7619e817f05aa264caa546978cb21a0e352871a8cf71b0405d463f93564f5a2efc4ad104d176e2a084ad244117563a3893289ab13541cf42a98db60aa22d5d05f04e115f612c829289cb3e947f383c71a31135650a84928993578caf08c7c892718bc85e823288db102c3148402883f3db46d584251f09072618f81c8862b19642f142e9a4e60ba43ce40218b5a542c47e4005803a15ec939875d000a13542c880fb022210cc47e4005800a008457f42ef8042007400280eb062a0a1ca3782ee862b00742d38005004203ac2bd914902061d7418a859101f623f4474849315fd0c56523820708da242c05c8d6a85df2bac57f8a35162105ae01c8a328043007400280eb02d60bbc01083a5166a2cc4588852706290e961e980bd24e61b6c3c589ab12661d3a010c7dd06424de401082cb24e619e43c889ab125a1d3c302945885df00749ff82ee862b176c52142ef800a03ac2d4852f0a8a040c73c828f81fa2baa0b5d5bd2b9e007400280eb015a03ec47f88e120664ffc0b5828f16722cdcb368abd09920b9c39780f720b10a3e18c880b166905ae00e93ff01d6001427280ac803b001459d816b05de007400280eb050e149c0ca8bbd175a176c54141958a4e1654198877302ae153c9e3401d862a007429382ef032a05ac002833f074a0c8412c82cf162215ec147969f2d390e962ca800516222cd4575830d2a561b24597401d85de05ac0028b350af603ec47e9031166e1d9400e907317a50c56177816b000a03ac6018bd51dae26d45fc42ef89aa06540b5831d000a2cd4177857b01f623f4818898d24be2b52177c57b000a2cd407d88fd20622cdc3b29073165d0a3683a966c832b573c075800502d602b4293819516720a344538b10851b2f5c48d845e832b03ac00280ad01f623f4818929315fe00140b580eb015a2ce400280fb11fe40cc47e90310b2a2cd44c6966d032a0a3455e898f15a90a368198005166a59b455e8a4309362b541d2867f15d60c54856419589ca0b2c55e8a7715a9055e949811102ad05ae2bd8195000a03ac0b58b311676149c07d832d2d3a24243b2877311522cdc57f961901ba2baa0b5c91b166205ac59d41958af60bbc00281950baa) (ReplayFast.packedGroup 6 0x2bc4ba484992d23b8a40dca6115fd202ead98f4e88e311c451d47fb918251523f5d15d135d1f9e1e18d108fcb4b9458546fd8dfa2d1a3d0cd5d04d2370a3aad0db14990db62bd8591147629341b68a4e8e8b294451d8a3f2206293237ed10316851b5637586d50d9229aa365c32b065a2b8a34ccaf925262b9233ccb5d0936293a337ca3b090e2bb232dcb4f2525195e3b98a228b9b2c2cb368b068ab309649ee40b7a66a02dc5a045459ede139c7c145438486556229fc18d23b514b6015815e8a4b16d437245119a2a139c69f4439887210fc38944c98d124bda242c44b0e3511ceaf184c92bc2277cb4642eb83962e5c34c82ea88a73fbc75b84e11fa111361db8fd2888b111479f442f8aca4b42206c7c105210d7e80d8fe109ce3afa065c233045e1894065435da7220a420b3c16729550ce67a595371be108d625486511262124422641d383a608d203cc181011201e2181c30313990bceade8267002e0bbe18c897682fb218c0be42e796be126c24242d98b96171c3d042cb9d2e0d7c750428b8cd20702132c6a30e35092e92885e2848f42a42884239acb25342075d61f0009037e1909486802f037c56695bd01d6037c11c801d1472005c8d08319048e114c293824b11fe23845718ae1032a15fc1458ace848f14bc1234239800a56f407580df1472005cb3e85a9002e1cdc2d3876905b1005e1738a390472005c56f424b925a16ca00bcae315ba2b6424d8765002e2b5a11cc24b0fb60ce45718adf0af625cc56782cb047209944e042e7800a169c2d4876904960bcc2c8852705de0d742bf80fb11fa23fc47488e115be12e43a5815101ee0b9c567435d8b4e1da457042ef8b520bcc1778a6b14da29bc529857b0e8a585a177c5a905b30bcc2938246849701bc125824714d629bc52984f314d1091e1238ae0849714dc56f424795ba26f455940eb81d6037cade8acd0b520014239831904ba169c87e86db24e60d1c12382f3140630cc355842f0596463457085270b2216a42a2900b201e1f944e98ade848f01bc5708adf15ae253c55940eb81be03ac566801d2c3e2b842d4961f05b20bcc123824b0a4e2b8c56f81950eca2b3c3aa8259059625aa16cd61f048e2b84037824b97762acc6138ade848f0ce45b540eb81be587456840df81be28ec17780df01d656f41258525040e00149dc840d120624ac42188fd11d240e457b820715ea15fc1ae85270b222bb457980c50d9a0b642ad80e3042a1bf4123815100f605c431d81bf05a22b92292c31b0b4e4c2c88591490b4e0d1c199c7dd283a073c612424b81be03ac1778207000a56f49dc840d00de092c939875d2cfa0ccc57a440d921603ea199c0050d56149c2d4890110461ec431d871b095215242938f5485df037c51d800501be03ac2d395bd0ed20bbc55a8af315ee227457642ef81d600142d380df081a56f43b485a921fa1b5c360833305e60bbc29386810d46093424885491ea90cce87e86c1221e2bd429b833288e311c457b440d81be103451d4471956a3d14579440d81be03ac2d385a922fa02f49ff86c102860bbe2d482ef0ed20bcc2938333956a2bb41b28ae481d703ac06f840d14fa15ec53c83330cae206a206caf913ce2bb21aec49b121903ae06f961d06ba0b7406f80eb211e1034208d3351475103628d85b311fa40c40ff8af881d7587406f835d01d60ce44af40ebac3a037c1ae80eb2c3e00721cec1b91b22566a075d61d01be0d7419c85a901d60bcc2c88527081a10442bf85af11fe40cc16e84110afe00742d48989049a19941858d9121560e7404587eb0e5e150c3e84411919629ea1cec6650a4a0134518839d09521012206c0eb01be0074b0e835d05ba1044126866525da103404684a9221a4b9c38c959b0c6206e2208c0df003a03acb0e835d049a1994206841100d202342548bb6882306e44c3886702dd1036332824d0a4a06fc026959b215628c4886839d94ea2e6c4f38ba081d7587406f835d01d60b745ba89c1000e587406f835d049a19941ce808b007e111c43685d30b8e1d64a77439d8cca09340038525037e01340229163215228c4a63908b14e903aeb0e80df06ba104416e80eb2c3a037c1ae83391312093433292ed05ee526c1ce840d01191046b0e80df06ba0b74075961d01be0d7419c8965082e169409f811b1382262412682f9013e0e748e8840d8a7e21221cec665049a14940df933f29de42ea1aeca731726279c5cc40b7957e02dc5a2415182221dac27640df81be56f40a8806f073a0c64206824b00de24f216cc299119e28ba14cc487018a11c20a8c15100090996add91f882a349cc2d38769073a1f7405e826502a20d743ee80bd073a0544360875d0532126c16c852f0b6624044118ac7289a2b2216cc52f137a2d1416c8365865e0d92132c41104c90d7651b81c5149e29341ae8a3c88230c644054265817a1b5c939862d073a0c642088789185209344988265092312a432d44118c5a0d1c208415182a219e411c429996ba2b1418b81c516b60a6416c439d873a1cdc2d39149017a0d1cb578f5325fe1d7498584730b520bcc2bd849102220b62248c0fb092223f2239c34716d510361a380bd24e64e4c31681cf14050d960e28593018a121c8c0887f10fa15444728a2e86bb0c5c14cc32f0fa6274c945929b0ab21d744a289511136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161434484950df222aa094d54909d601140fb831b154a024c36080bf047605fc8a8938b008e06ec383866724de04a41358b0e825304a4196826b16422c7ca758a4084d7285c1008b2f0906290a100c48f08f22912094cb4716762cb423c8a16808b2a94049823b039609ac0948201008a02d2094c6a5025109ae11d9549154a05fc0e5809318ca1c948a8938b0efe058c12fd0dd0bf206ea12dc1cb18a241b2120c5f921b908f63ef87e10bc5066e0cd92728423049474b4195832a07fa103c589152507fe1a29270832b439c996418d84922e5ca3a906083170d146a1879322950556440887f02aa13941e18fb082ab0f3caf3414599ba3c8406d8d8a82670c343fd4131800a04c2083ca9b154e2a8c1ba851f071e3e6207dc58325a503ae29093bd225e1d2a058c00504b502be4ae828c804300145e1401d842220d200bd491126e24e4818888325f6200a002c2f302aa165405780b1002e56f41228005004228ec55a801d01d6242c57b831701f62bbc09985b111fe240c819884311862bb43f6867f124e2bd45c4910d15ca2ba426386850d8211ac083863b028904ce002866e81f700140588155002e0654572807d000a56f405880eb15ee02bc48580fb11fe40cc55a892715e902be00295bd0162005c103802115f200740ca86ab015e2b92058c18b0afe1f8c0aa8595000a005c0108a3b15e611c424d82070b62147447e90310d324414573801d016225fc36081330ffd062e0028af70042001400e858b02aa15ec57995bd15da4adcb124155800a008457c40b78d922c4a002c52f000902c60e5831b26ca06348e380afad8a02ba002c0050af6062c2ca85af11fe40cc05887e50af616542d788fd20624a4c14f820726a2094c480884f11fe220c00b8beb149e2b245b080fd062604bc8cd826b00f62cac0aa824105ba0a2a058c0050af6062c0ff85950b5e240442788fd20622fac05b8b1a815f0cf40e5831b14320c2405880af04be273c9ac802283170014010861f16c900162bd95bd000a040c07e85950b5e24044278017025604bc0848241299502de07e8595002e04ac0848b8c800b5874002818b016e081cade961f002e0cdc0108b0d159608f42d988ff1106154c5b18241091508f601082e68317008458e8103002e03f412082d11c6d02de3f18021016e2c72094c1cb067a1b144cc823f03960cf436288c1031a062c4d28200802f08f409480170c3e2b8211ec23d0042007409480eb0b160a6498c857b0cfe2b5cb128adc847b005c14c8595047a04a4568429982520084571423da29e52520ffc30d08bd04a6297823d03fe03ac09480170b2a15ec14c85ae83ff04a42ca8a1f11fa40c40ff423d825208f400b429f921222a4a4a861f16350a6647e9031253e187c5a2423d8b2a287c47e8909206222a494f9495162504a600b861f2b7a008400e81292c3e2d92094c02116ca08f400b95bd00420b9c094802111fa23fc851829f0ab62d7c5a386cd05310a7e18e8021003a162c07e857b11c214bcacf84d6816f008400e8b650b160c74acf80fd016d08f60108a50838b0c7c0b093b3238e53b2082c34727fe0c8c89892730eee0c5205bc57b135e12e428e8be880df03b40824021ab7a0cbc199806f016e00844e2823c816f44c411e4021866659f419780b7066601bc0568591038a104418d85e104a2082c48583650b6223f4480888d10462bdc5798af515da540c572876b252256b401082e1053d08f618d85e1039608f4a3087dd24e60dac4ea436580de0db4056433386ca0bcc05b81c50666121c55a84f315d9121e1798af286670bcc57b40b78b4e02dc3b48004816f14d42d38267065e082c0e283330e6e4ffc8a480bd015a1d743608527016e0c6c2f089d524f2289c44340b7a66a149c2d988ff2066164405b84870b9a2ada243c5270b6623f44748591022254e401043338666182410343338a6a071419980ad221e187c5b08537266a2c2c56485b311fe220c2a943338b22121c19988ed1e8a2b1a29ac5a704ce07142d4865b0ed22a7425981030a69196e30f8a4e890f2d744768b5a865f0cbc1b2c6df00090cbe00b861f002e219c19780ad0e6e2d8408186bf01fa1cfc741432f8b4e005c0e2852706662b8433c93ff229216cc585875d11fa094c197811110550cce32d8b60862b169c19941c5862a03ac9e58017017a1b04939875d0e6a02b4103910f06ca29345638b4316c22b7c5848313090e07121b2c53712762b845278b4515920d945854735a796005c304c65b0fd62d821aac2d506a916b632b89f8851b0a3455744edab1a565a010c1110a4e16442d6802111fa240406084ec8abf12cc25a91c727d507163e98253065e071218ad3cb27fe244c4d886590b4e442c05e86d724e618b412682dd134e21b40df8d91062a2f843e787d10c12250a276c88d11d2213c15184ed09e204b425d80810e69071606281c50abe21da460c23f210922be7888efd0792335a132c65d04c920c64188f3e913b001c85d43158e2e1c6c36b831483bf238c0ef40218b22008244dc75b24e5195e32b8b630ed62c3232dc591143e15ec39f91f72ac9164e3b9865a8533164c14c41518a5605423a5c5830e95055e2cc815689231a8c24848998b324cba43fc51b115d1d3e2e5874e8d674abc35941df8b06077a43ec52f2a75219e133801690c7) (ReplayFast.packedGroup 6 0x589a174ca3705ce2b2c2458ab905d20cb417995b715910bce0fc82e71596122c55c8abf093a2b1455a858906421fdc06f909d0e8e2af4499882115660ba42458ab9156a0b9c5659535156e4f6c560811d05e51276815848906165064977858926710ba624f8ac103f22b1c24e8a370b422afc1748abd09564f542a08abb010a120c1c7856085d32afc24f8ac103f22b1c24e8a3708fe0ba42a084ad0a463fba174cabf146e11fc24f8ac103f22b1c55d8529083a2ad41748375059e576c8df449f83f22b1c24e848b15720b9c5658ab523da2b24a0c832d0b42225429e8ab727aa515455e889f114216148189033110a19fc55f859b253e201455986c12d0d12760fc848b15720b9c5658ab523da506424dcac520562afa174cab705ce2b2c47a895911d60ba2245c14103f1121e3b383310e725394238d28b100e24da173c1f902822ae41738ac724e61d742388ac928324a2a238c2e7158e11c45628ab9146e0d4c452892b017a1b04939875d068e07e42c486d1090e443c560852b21ea1cbc3f98abf0cfe500a243cab508e22ae41738353113e223455b832905be094c79394a1049d0b9e2388ac5157228dc0fc917d14562b0405e9273156e1b043ae8111204626cc4518ab5109e47b4564941925622af461682e7157511c651b8ab903f221c4559832b017a1b04939875d068e2afc0628471158e0d4c44f88a12072220c10b82e505e24a2c3438ac90da22ad2238c1f9157e21c455980c515720cac05e86c124e61d748be8a2b15822adc08888752045117e9398777017a18b483b89b088a71d9c9ec441191de22621fdc2cd0ab10646247887a826304c40bb40cd974e2b52051c0a3032203321fbcf091d1a139c78d43f1a18214921b7c78116750db655e868b16710dae56288d516690d9612987410fdd0cce231828c865f17f4301871a864702c40bb431585ee5302036c3f700d90bce19e87950a7d0b9e29495e8800b00143fa429f800a2a5a14cc00517390176002805c81930014064428d800a127a135c005094909860028bb284bf00145f3425b800a2f3a120c00516d907e60028ac283ef0014592418b800a2cca0c2c00515e105de0028a4882cb001424e4163800a2cfa094c00517e1045e0028b9e819f033c4b18afa819f00140a08b0480c31b04a42404580ea019c202400d83b205fc552954904760114094825b030a0ea40b1806102ee07dc00682030376489486e860107f60fc41f285cb0abe033c86e85e5244a4304300867105ee082c14b818b015a045c0b281f9229a3f5442a852b14024e7471584d11dcd07e62918f1482cb05947ea8f051c5e048c74441658a563f6208bc11702ca0a347cd4165a29a21540fc84e102ca388a0fccfb1273a3b920b2c4e1099a3a9a08bce331d16048c788400d847606140bb8aa52a9205fc022812902c6096c0068165019e128408b89ce819f033c4f441f7aa9205fc11d80450252061412d800d05ee0cf49188241040606ac8b882c106de04746f14177954a55245aa823b008a04a412d82fb02fe06140b18061139e12cc076968280c305fcaa4823b008a04a40c2816304b600340e59061154a033c4e789e90942018412f816504d50186aa48045047604a412d817f030a058c55280cf13d2128431682f727ba0ea40e5906103b2082c14b81b50352080c33890dd0c0243042f2860303161d6c081817700c23e947f984d11cd5018676991272242215442d88b300c20a343eb914d1b0901867538eff00c23e6a0bbc1f703f23b741308ec902ee218484d8ee11af9098676f86151d9507e6893912110aa216c82188b303f2185c30a8f011dc236020fcc1771e023b846cb41f79dc645ac893912110aa410c13081771e1a1344718416382c6022c12f400d84762a940bf82d50cd236440064185808a552411d8129154a07dc0c28625246200343354185808a04a4aa4823b04b607dc552817f053207e40c290e8853308ec022820302ca04a4aa4825b03ee072c8308aa5067a0a64a73808c853305fc0df82d5019e273c4f484a104d7040c08b41f783ee2a94aa48045047604a412d82f7039641840ec8163040605fc86e85f90376364416a803d0c061794912802524de0a5c8608135031602b4100826a851b39942688fdc84d73b8c8908855208609ac14c91b7051a3bea14cceab1f8e463c781428da36e0ebc785426b8a46151c65f8e6884c33a9477d80611f2d097e12f820283ef04a425841178c5a48cc08b89db0f2d04f672c8e6b075e3982094c23b008a072c8309549154a05fc19e84eb27561b6409489990d3a1b1418d81f70e0607e438080cf037606145aa826124de0234020826b040204f4b638b0e84030a34520820114850a361458b1f09062cba145c48f08fe2c8209ec23d026a050c09e84a113d61e342dd80ad216a114c3a2847f0df909ae51d8aeb15d2123cb63426183760614130808b004627a4260810301e907de55280cf0476011410181632a9204a44cc826102fe07dc0d589e922e107de11d80450406058c19e81cb2a9204a44cc86c506364eac11e8aa50e362d544e784c12d06050a094c6a52a0901165529549008a0c6c18f81f7047605fcac581bb036e04a413580a1017e0a2c59c8a4f16ba1254422428b8d820c2cabb8a3b15d64ac4579426b85aa18ec3608b1b162e2c4451f8ae71632)) (q (ReplayFast.packedGroup 6 0x2f4939862d039e280a083cb290a5607dc1a3859f266643d205ac19d020e067c1598073044e42ec0cb825b081602d42ba8307047a180c1be838112f604544a089cf0172027a05ac1310566067c0ce825b0812041c282850b0816089c0cb80732176045c0c7825f0252511405c9151016a42e404b857721aa457c2ef907a8253041c12d819d033e102c204850b0a0a0acc098825f00e6089c85d818f0a1a0ea40c98197022e04a430181350cea06549d790b90d71065630186750bc63264377967f0d7a076418a89e30e5a4c8cb02939b004a14746ec8e3d1c4e390c0298613123904a6083825b033a067c20584090a161414159813104be01cc11390bb031e064c0cb82030252002409a8c9903a615dc2c485df14b23d62094c2b300e6089c0c981970406041c12d819d033e102c204850b0a0a04c412f90bb022a063c08b8941139e149c0a08c992cfe53e416f8267071617940ca812914a207e45278a3f065a0d3a12fc37f0b0e10f422592071281074e20d867703a5096e0ce819f04c229040cb819d026a48f2113c1070c6e18d42d2850f0aca16940c1c5c10261045e1598913033a041c2d1819f068a045c204850d101904a62998aa0822f067c08382a304b60acc08b82db025204d40c9819705ae099c14f8871144a0c2c1138a410306097c24491648617168c81685c10b0e290405c8c9885470ea4130d0bd0899096e08381170b4604d40c98197068a099c0cf825b0812143440882270dc206542f289db0e9e0a04a1d425b888a2902094c107022a04d408b82b300e60b6c0c98197068a0b5c3ee819f0cea096c3018155081609848e781d1044e008c02190bd193204a44188a9484c30d1433a825b0c06102c0aa86010bca099cadf81950a8621f451281830252097c2448f471651097e2998be4832b065479f425b985249ca0cacf4d19ca3b446f6802b10ae59c20c1cbb517a22fcc5048bf4825314cc54c4117820e045c2d182b3067650cc3ee835b2656203491c82272b2d045e08382b322fa0b7a083d0ab033e0acc0b881090f020674204810702521e040cf819d0812041c159817102122bf459681410b260a1a083c19f033a10243c082b30212041c0fb8a2502e202b40a08afd16521dac1518b0f1122228c8289454820f067c0ce84090f020acc0b881090326065c16d82dd15b650ac4898183050e041c1308117135a096a083c913068e169c3ee8409143a289405e819524e615e42c39239044e32fc8c68385016a565c3068c99061619fc0838a8106ca29d2094c25f04c2164c0944781833e0674226469382ba076c42c89210d2512ee1c68609075a0ee4797425599c20f0c79940f99ef23db41d58f8481cf043412a80f90976039a209c0b91b55041620981048eff01c490c46978d2e266495140818b36499404047778b3612ca3b8c41b09f1090604e8308814f0e4c05382408ed31dcc44482e3096513b627683088ec727a45a980228a6b08fc859442d881e11fc216452783a24d6c04f822f20f641f442845258a4a37fc1d58e068a4b0f041da8dfa889b1494293844d0a6a342a279c4f307820ed4751474b8e7e2d820c5c5cb12cd029e0bb80a703151cde0ec866f8cde2c7a39ac4251dc2192c13546fd8dfa049c0918c868dfb353c0928c848df319c49b986ec8de718748f946df8bee057a356cafb0ece2c7234dcd931aaa048c6b6469987262c42343c0fd15cd1a16adb8a4e8cf32cac5879063165916ce2d98e571cca0f14731466f872629022d9c5b31ce60eb472e45b3877216ca32dcdc91b620ebc6dc4487949e294451e848714990bfe17f8bdf0de61bd480a461f824a0f440938e228c133d34b498f348bc33a5c7aa81231c89173624a83931ab916ce1d78e5a8b63194c4fb45af8b5e16c47fa83ab1f7916c61da83af1f5916be7e78f9f07823f7a2d4cfdd1f9a0f047ce45958ee23c322c8c6bf02064e6c8f18e528b174e6c2bfc393051d15f608e92c08727029c0fc434f861e0e4c1a7457b8d5a1a6a2b0c2cd25c1157e2ce853d0299156e2c094bb1141156675f8d35024239f229fce9d19da04947bd45378a82102229ac527076a3492297c05308c6489c19945278a4a11341e583b31a1911361e783cd0899149645395cb07a20eec7e34333876e0cca290c3e92309147e18f857c8a3b32d465b8cbb195217b49c088fa86d30da485b89d712dd13ce7598ead07563a9a275ccaf19660f0465b44e59ed23dfc2128da289b73e0c6d484251ed5135e5be86c917150da685b836907860eac686436999fe0edc7cd42ffa03a405c37b8ffa81030cb429980fd061a525439f929506d245ccb5188a30ec6020441193990f65073e2cf82ff0396073c5ee92708823104495e44c781fa2bca259c32d264d12962c48bc4893f4934884849da3ca01d4905941689173d64ac88f5685d30b6c3e740cb8342032a173c541094e05320fcc2e905ce2b2c0fc8141146e2ae4196830d09162b048818ac7093a146c2a0849e893b0ba42458ac104ce040c07e849b8a4639e2245c2e903f2050455c830d05ce2b2c2d0848b159212940a6849d0935129617481f902822ae418682e715960cb451b851b0a76127e26d8aba893b0ba40fc80fd04ce040c51b85a127aa12b455e8abb0a620dd40428e5b2c7a32d2245c2e903f2050455c82e720c62b2a179c7390b06) (ReplayFast.packedGroup 6 0x63e07e8ae4830b391c7268e1f1c960f040ee4181820606149cd8cbf010a22f209ec0810d4e064c38940dd8262150404083832b9253dc90e40a7831e04f203ec66505aa029c0c086a70d5202e406e810302821a8434a89930cfe15ac37787cf0f96146c2a0872f0e865724499860f00fa061c162839d02121c3c0c8939b1c96355c7268ed91c8d06460fc801d2bd2213442788c711c2228c0ca81911621065636593d2830b02e46ab8cad1c9a391c1e4866e814f060435486a7014d06060c292af0301061604081852c3e064c38984ab028506160c281d3213906160c28195003e1d2417b82f505aa178c4c98187058106160c281d38b1204c20c2d3190286020484e82f90cfa15b417a82f7263210642e486650e26061406e86ef095a0e0c12182d50b7e1d4c3c39631050e02e408192d701a604fc8b081c3034a074c9cd8cbf0a5215fc4fa41d3817216cc33785231abd070e08180b910e611cc65f866f1aa635044918d5a832b1d0c4c885650fe50616abd81850285064e327865901022feca43874305f2092a0c2c0810e2a48743e187c10f6a1d4a0c0c9a9028502060408130814f03740c0810302ee02e40538d6a830303f40c2410790f25092040c0810b12488408387010f824872083c1070a822fec90e95c90e0a1a5435091590102157c9578355032613540c0836917ee054414380b9022208044ff87bf0b5e139c40d8db6831f063c73283ab1cb9063e1da818e82a313cc0a841818a82041c90e87050102157c0c986a113321b7434a83550b121fdc17c82f517f647b40819159255e1f6c65f8afd03ba060411781f72b1606520c0d23903023874a15811f0b42074c4f5952e8327041c90e86a10d2a0d542c487f705ea0bdc2a08bfb2b921c148f6810322b202042af92af0326070c1b48cbf03ba07dc31889bf0f221bb20fbc1bb2b362b6c70e41dd95fa044414341c3928e421c0dd80072b35064e083921d0d421a541aa8192832b0a1c3378bf70222353a0c9c541240602042af8589020e1fdc17a8bf70b4204fa0a8ceb31d4a0ebc75541078a8202042af92af23da16243a487430f8a48540838705003a054489681932076115a0c9c20113fd063e1e08e5682a30da40269197070606f4023885108b104a621484271cb1041e04087430e921f1495791ed1bf21c6c45d839c810304c42df8703026212ac95784ad2c7619bc2c4909d05ea02043a483830e0e1c2c083921524de482c2ce8075027d041e25d96950c110206381801fac5248740a1401d803e2cac0fb8081165247b45748141161e0c3400e8b27020e04a4596410783ee0204594801f1656050458791ed15d245f45159273164644d457e401d81022ca40fb801f165629040a08b0f23da2ba42c492af08be07e459687d5065a586445088a9118e0074591855f0a7a12ac65f8103163e02e439b8b210b0230dc6af859b27861314216401d803e2cac0fb8081165247b45748141161e4abc0fc858908be2cb419696191146213c44f888d207222843ea85a106f22bf419f8cbf0206148c095810905aa01f409f8c3d15a602fc00e408183ee041c5968081164605049ed8b0e8103007c59580810642041c59681f702822c3c19687db06a6227c8188b210b3654d494f880315fa2b4c3ae833f023a270491a822523b502060838b2d03ee0504587832d15d2586444f903101022c9caa18b2081032ba459081f714820504587801f16564abc0fc815115fa270405f86ef020e2cb41969619114a210c0404151820e2cb40fb8141161e54d45904107803e2cac0fb87f9161e49cc1a3875d0da22ba41a988a31046041c57e910f17062c8a083c01f165607dc3fc8b0f0b1225840fc83531142220c1a386d10aa62ba200fc01f161e05040fb40618e7211c43d6401f803e018459681070652443c57e410780c22cb400f810715a645f41398b28820f0184596801f267a56dc594406180c21f8c82884b30b362c82030c061020e2b4a030c06115fa07dc00f83430ece2ca429e875d0b3a29043f19051164240aca968b270d824f5458f891f1576230429a90bd2ae101863f190511642166c1a984b311421d748198060820f409c5904061803e04743fe83490fc619e49de8ae912da2ca200fc061165a054458f8a4116422084569810716460d243f1818f039601542cc87e320a2007c57e8773096505460a88b27020e018459683490fc62c848138ad318ba063e33c8ae882a3018459687e320a204a2083c061165a1f8c8288107164e04a68158b20820f07dc5208061165a2c8c0fc891f163e12ac992876516520cb42cc93d3113e40c440286c1114240cc3f190510b061fb433f932880c3041c09481f9148207dc4388ad30656438444f80bd207201845904129948207dc083887115a60cac59187e320a204a4594852b21c2227c451834724e602f481c882316421d7436086db0f5a031410b873b03860774574412983ee21c4569832b14562bf45908111018a0d2c44f9273017a40e4446875d0d82412a083cb230fba1f8c82881f7164e0d1c0838a2b017a2bf4939862d06520444a2a875d113e26cc4468ae90542094408b904f1575045e2c18474820f07dc5918b271482167c5948353113e2294474892b020e07e434584750a9a153c0a88afd1642122433d86fa820f2c8c0fb8b29020e1cec574831f068e))) (q (q (ReplayFast.packedGroup 6 0x32f4669934d1a79029e32e81ab033e06d416f8267041603e4053814302c605441db82f682a333ec77196131df617d40a841638be60eac1d88ee319aa00e40a8d04524f5050e0da82551f4103e6a8a87510e4604d428c40a781f2029c68183b71f5503e67e687e71f39029e1d583b11a3d017e1a183a9000a03441218131095600ec039814105be0bac10580f90dba08ac114827d037623e404691d70082029c22b83ef126250ec09a828102a2017c2d4814307560ebc7f941439f560ed47dd405fa69a215482184d11e02017c0bc927b0c2e3e6a07cc243026212ac38c40c9983a04c2058c0b105bd01ce121800501a20ea4039885d217a111a039c02100e6001406883a9011a010407c40738042090c002807319ee3e141db8f7880e703441d4803ba4de217438c4021895604c2002c03b075201cc0a0961f048a4f2c05684d500421e6c0b183a90a920e3c0028fd680e700ec1d4824309aa0a1c377841d0686082c0a1817710e21684255879b015e04fca15830315b601cc08f808d01e20cec15282df05d602cc7a48293045e0be4064839100b63c1a149c19f058e12142d7407380760d0c0a181770b4204fc56d8243060650ac1438871015e1e6c25583a909aa1bbc20e820b00a2019c039833b045e0b7c17c81cb01660a947a480c981920f3414940c99a263254231808f01910a4e1d483b7079e0f0c7ef8fd71f3e06ac8f891b505250a967048e11076e32920a1c03b0752090c1a1814305be0bac05885a1095604fca158adb0166447c64c414380760ea412184d50686050c2d084ab027e2fdc152433b80760ea41a1817710e21684255879b015e04fc7c18cf524fa0edc7bb403b848600ea185c0d901ae323201dcf27007605bc16f403b8686543408d83a90926169408482eb064621c425580df00764f5428d848680770d0ca86811b07520c2c01d808c86170d0c19185872a1a326418580b3082e0744117819f016a0b1c27b403b807601040da833b13de035c6c683ab1b1d0cee2928dfd1c060ebc706430b9932011c17b960701b20f0c6f442f799c2338c1d58cde854b3c8466e83b71e3d0a8e204844d00390a7e03a921884e70084a9f426189ca36642118d9c84bf15dc04d813e84b710141b4801c849711cc00e422786ea0072112c4f10aaa13ba030c53300c1086e9f2912a802f14ac3b28599002d0646198819083ef56e40c741dd8e4a554a0e1c6ab18bd064e19695b683231d9ca72930d12721534a79418f832240640c79020832306443d287ab2021064680d87a72009063e3d4900e83133a0c74287a51cf9061629e807d2485054e34684950df504f62b2962a81bb16740a9408194760e4c575407d8262050403e81310b12176a03ec13123da04f49cd92af00fa2fec1478393243a1a5435080b901ba19941c18cbf01021efc4c28287254a14a432d4081826247b403e8bfb027a0a3c9cd8cbf091e02149578393017219943e480810b7e323a040c13101ba02040d785bf141904f609891ed0206020403e921d0d422fec06e8665027a15041c181850b7e1c640d784eb031239641e78e5c83130f241e18e6a830b04c495780b90cde35aa09ec13100fa487434a86a117f619943e48985027a0e0cae8854b095a0606936944a827b04c403e921d0d421a548f680dd0cca1f244c28103010204f425688f121ed04f695285b3003901f609891ed01ba199495780810f8a040c03e8197033a1c5450690f70d4e420485e80b908e632fc3378d591abe358464282a51ab501f6377807d026203743e291ed02061ee43a187490cca4abc040813d1266178c3898715083212ac25681af034602e41c18181009e04d44a0818524fa11cc65f413d80fa04c404080dd0f7216243e291ed02061d0c3a48665255e1f6c3d185d10c7216849ea85c1017212b41c1813d0312063c0468009083615dc2828191032619bc2988e78832735646af8d4f1ac235a46a983c52381064605c939b197e14c414783931b99063e37781310b1216842e887db169a49a495780b90c72040c0c08135026e14142bb841b0012027499f83090fe206149cd8cbf010a14c46678cfd1a4a32446948d2708521a4a0c2c185031e06420c2c0b90cde35646b28d611aa635040c28d62831f064c1e883c71cb906060818181031e064430f8193996e0f1465741919ce632d41e48e5a831f02e49cd8085031e22bc6958c91198a0a6c40d418f8246133466041818172040c65f866f02e71bf46af413da18e0044009821a81bb037409886650b7e04f4040968701ba04c43e887cf1db647b4957870f126618d40b9416f828204c209ec665027a0374377807d026247b42df85a1095a12ac957858901021f3c76d87d10f061d2449985e30706427438a82f90cfa15c41238181037a05bc0038b75218a070a0c0c10301724a2490181a5030216cc3378d591aca35846a98d411b4606162f783a08303040c05c939b197e15fc4fa8d99078a368209ec0dd00fa04c48f685bf0b12117c2d084ad255e04f490186650f9e3b6c3e88bc702e61c3c84e82f517ee04fa09ec0dd00fa04c48f681030b7e162422f84ab255e02e4256813d0f9e0b64952838308e632fc3378d56827b1c44ad540dd82621624910813d01ba01f409885410cca157c3598287255e47b4081818117ee061465f818f02223a7474c83c11d3d) (ReplayFast.packedGroup 6 0xeb468b450b8b823ea2108c5fd036206d433082110a16058c79f8f2b19c618c48c88e91024238e42e391ad218908460d8863f036a19841088f548c7f16fc31f464183b6322a31fc65d2a3914d629a8f348c73140c952463199c60ec4799460d966a0a2c52541638cba18342fe86610b8e292c0b1863124260214683463182c617f43308f31036616a20b1c66107560f0c32f85f90cba18345258475182617ec2e38631078611d490981630c6b06c4673416382c62bcc39f8cf282c7058c60a873919e518c631881b1036633aa318cce1036a3c7a30fc3c31a7118763b289788c1b1984304c45108e629122fac7190efe096a2f9c56b205517be7d78d2307923fda2edc5ef0bb60f0c1e08cee8bdf3d8c67683c91ef9176e67483cf1ecd175667b8f6d07863e122e1ceb307863a9a2e0c3b107863f2a2d9c56b2b4910363e3840c8b5f1cbc19143d381be521c5fd86a707a621022d4c5a907560edc68345a99a2a0f0c7d045a587820f2468f45a383b61bfa2c9c74b15ed16362c68fb307a23ee22c6c3c9078e4002120c2410aed16267719613007233ea272c68702062e547294261859a0a420bcc4e502f209822bfccf11f020edc7ba436d859a1afa1b5c36b03f21a341b642d385a620322bac3db070915ae18781f88acb40141e78fee8abf157c7db8fef078634b22afc55f1f5e0f34683455f86d20f1c6914555835a0a420fbc85d03ee43122a9c0850259153e256943c832314cc0c845438a1e150c1dd83bd2009153669183b11fa115263909488838b072c18f943b0389150e68a8fd11fc216fc1e88fd88a73202c1dd8ece89db0c94276423784b200d40bf82371812022c32690368a6f15049ea453599ca0ec4796448387760eb466f4481890612041d783c51e6914c617a91d28a5f11842318df68a53092405c44ad895a04c2293c5a514cd066e0cd85368a4b089c58844a5845a1292104c07d10e2150487b8663204a194463186d904123b6c35795808a3b341c1d68d148a3334d41e28d068a1f34b469a83b91a2914362868dc91b760eb46d9450d8a1a36c41d78db88a1b0ee41e28dac89af135c5c241b78c16576444e81b689e7175419140bb8c7e1b5c05d421189e649541088ce68a17142c1e6836919bd142e67183c71e5513ce79e83bb19cd13c62788ce307763cca278c3b3079a3382202c1470c3a1014336886110d21ccc91f44ef922a11e2275c13d1e7113561ab829b1269132646b828c898b001c1c444bd861a455a249c4ad092512ee5fe932302a912ae12f80d289532a8452f86911559129636c838e893f15048614499a43e0b34a2c44938a7659fa18bc31703f11086390842085a70b4c407448f965e2d0431e8b44891b2d0cadb8b44890f0ed41d78faa890b3eec1b4900289073cbc79b83ad1e99120679683b91e510ea62c08b3a810f0ea4043447b8752190a23cc3a90c8d0a361d4828c84d70ea4135437b87520dea1cbc3a9072d0e561d4839487af0ea42e1401d87ae0072041c08300390f1e1e3801c87930f2400e43c5878a007223ac483003911ce240801c88e311e400e445f8a720072228c49900390f0e1e1801c87830f0400e407f80fe00721e6c3cd00391136294801c877b0ef400e43bb877600721dcc3b900390ede1db801c876b0ed400e43b3876600721d8c3b100390ebe1d7801c875b0eb400e43ab875600721e8c3d100390f3e1e7801c87970f2c00e44478c820072222c30d105100061da8000887f0cfc3b1423f847e1a5a214c3b70a5d10661da858c88230f0439a440b8b0a1322199c0d9066510261968410880b016c37943e387c6127a1f7c507207d01b62fe806c8647129419143bf8da20c8a0b1c1632bf10e868f683228463026c1184391847a27aa1c7c23d13c504a673681291ab90de68c2961b02a90dd614387f901590da61df801c86cb4ae487043558a6200721a7c287263202b21a5c77918310cee74984e109be3a5218dce8f1d26138c79d430b83960c6c19b83088607161c101963f08b109ce1398a4a85ef1a3498d42c788f615da042c08500390a96a2082de80ef18dc03b8c54852755141858c9b1a8909ce36a86eb0d9a29c212ad34f2189091675882450246049c66142459cd238840928cb282ab0554205801c833f123400e4179884e51ea0b2c0fd15f1058e2c4832282b700b42f583c924b6021a0a0c603225903e61c7801c8003059414c88d900024e92068cc470039029e197838a80e702bc523400582de034400285a10b4e029a002c0d100e6113c3558005003a12a407c83432c0200ec857813f11f2199c12d40f984861942068c073087e11443518005003a169412180d080bf1a8c02f893081a312a4328805f046902c632890ae814f05dc058827280e7001400e84a90486209a02fc23d2add00eea158adb016500161d480c90a8e04c403984ab02820d0c16f80df05d616844388243000a03441d4803b00be06ac32e8653047a029ca87814301f2054676781f881f304c42d08073095605041a1805f0ca6197411e8005048621c416f80df0752034401d80a702860e2401282eb2a1e06ac0cf8267041603e4771884902b62154821927b1de5050e25e893081f301cc09884ab0282017c32e83a90192001412188710b420b7c06f80d10076029c8da81ab033e06d407c83b70416336c93d8861219a)) (q (ReplayFast.packedGroup 6 0x43ac1c1963d070a171c9d182a286d311d42388a4282630da409845c18b42060a215c5c108561f662e087d919fa0eac68547d98b820edc1e18f9886c7167c89283628f6b1ed47c383ad1ecd1ed61c683af0f691f5e7b98f61078a3dc23e6c4051ef51f2e06b8a428f2702cc05c80970e851e4672a81231d410da61b483cb0f210da63c983b306d23e6a3c9c7931f491f061e28fe08f6b3d941dc8f608f4f0ebc1d690048f2b0ee47df4793875a3f1a3c8c13107720f147cb478782d200e40de478184d6192c92942918b3a141c54f829124c61dec86b447388e611d4525477b8b0e41aa318c60121411216318848507960f047da4779837a070412190a88ec7352470780db194519e63b18779076619e23bccf63075a3dba3b6c5fb2c5e1f323b1cf711ef60eac7b2413182623e8c7cc83b51f6104c60988fc5075e3f9a098c3ab07823f4a049c0930261077e0ef813089af135c0984753a13e04c21eec3dd02611d3e88c8130893f127c09844eb89d604c205dc0bb026114de29b81308927124c098419b833604c22a1c54302611d2e505813084130824098407780ee04c20c2c18502610c0e181813086b30d640984749911604c23a1d1fd02611cee96681308e6f430c09841c3838604c21bac375026104f609e81308e6b59fc09840dd81ba04c2173c2e70261073e0e781308e67317c098414d829a04c2103c207026107fe0ff81308bbf177c09842a9855204c2396c9f102611c8650081308e1740940984703945204c2379cc2d02611bae50e81308dcf49c409846e1a65a04c200ac01502611b6650781308dab289409846d1a34a04c2365d15902611b1eb1f81308d874f5409846b3a7ae04c2354d2cf02611a5e95781308d07457c098467da30e04c233dd0a7026116762ce81308a7b14f4098453b8a7604c22a0c5410261167e2cf81308b43168409844a7894e04c22dec5bd026116ee2dd81308b7316e409845878b0e04c233cc3691ec1168e2d181308b6f16dc0984233a3ce42ac119427d88c2186c04d404d837606fc13e804c86c70d141b145b58262161c31291c30b6a1b9a33bc1310b0e18941f846758cea19dc69083c11a6519de1e483c31fe919d67de8d05079e3eb20adce4f02f20a3a029c61300a6056a037c06f0aed19be8bb85bf299233322dfc127024a3892203c06b243109e62df8130833f09e40cf8a428497101c125466b82620a8c23b8542880b101409846618dea3d6a29ac0390cd5120e29a866109063ca2336c5331c75198629a8483078e338232fc77b2a95196e32e86828cb3180c0aa44f189e233941db8f348c9f338c79f83d109e2586c7a0447b91ba11ea326cd391ff20edc7f146478f0e4ea22aac3ab076e0ed47b68cf71f1a46648da855489931c64508825a88d312b4234409b89920e52049c09b0126429a321c05b235d1836301854a833f067c30646319fe63eac1e28fec8b4714642a88a01079240122a8c3d1078e3efa28cc5191a5910ae1e683b306d233e21eac0392105058e2d48162877f1bd430883a984d6237423c43a5a35a475a163c36300720d1484182c710110d8e01c842a85e30d1c1df426f87262cba0efd2af00fa1d520bbc1211ae1039e7c68f6d075e3de2068cfb71f163f641d781b52009033e2cc84b2812352942d080910a4603f407380cf1456163c5b2800316ba111447393430b022ce429b8a4f010a051c09740cf819e077c58540918262148c07e80e7012201f42d080d10b42148c07e80e70122111447393430b02051c097808505ce2bfc51583a8828f0c34426884f1106228cb5a40e7822220e41ea40d181fa111447393430b02148c19680032c322cd4451849f109e0342048c17700fa292c51e800314562942001c30d01fa0cb4291859913c25864a9583a5096612f444f88a1114a228c36186c70d92051c015876d11062384073892b109e09bc9a184d902560bc42a885810bee043c40a889706c62154456883f06f602141e183c92242000c2d18090803b134400e451d8a3a3edc3188d2c8bff01c412d45a784b606f44f99262858f18948ea866a84830904163454d9b163c8406b8de686771f742d3857686370cec18d450b94fe2a2c53290271509135e2c3920684f311441458b3484230a4413c87d88417142c68e41638a9a3eba01cc0390422058c7c24039807205dc2df820b0cc2171c90981b30bfa12d67988f3d075a3d52105c03902ee16fc330820b217a17f41eec51d0c85082e10886610bfa082c7b683c719ed082e32e85c70422197c3309245080a5aa201cc5fd0cba198401c820b096a0f7485e851d0c8d0f7666d8f01078e0f72105c65d0cc212d401c85fd0b8e0684909820b07bb16fc78a420b9e020eb478440398b8e198401c8295042217f41ee8f6d07623de201cc65f0cc2197410582110072021467b44058b7e3e2a01cc9550bf217ec2ff85fd0bca06cc76a8171046637c47ac8f311eba261c7ad8039080a135a105c3e30cba198410585fd0c9a147628e83bb078e3e82326c4b50c8f16fc321ca0b140218c61d88fd88417197433085c90b8e484ca0e8661042206cc2ff85f90bca082c318463f9e3a3c7c1d68f228c633b54a11951723a200943188855208649ec78f46319e4a448226ac62109a90e6603183988b8317047d18cfb07763e5a2e0c5c1078e0ec47e245c19a12) (q (ReplayFast.packedGroup 6 0x117c04284bc8a431e8c19687e3091913ce0cf8477040213cc5a2816f09462c4a279c16f16260cb459785812bbe2fb4aeb95b7113e19fc3978b4320621b64331875d294e1c4a251c07d0d2e124c5a1856b2b4a2cf223ec4f30ea510360a0814c833f11f4206819f168111f6206819f092a2912206cb3514861224597419f88fa11fc525414184f2067c3e287bf0f8e150429e87a3081a1bbc0a08521128e128c33a87bb0b4a19142e1869d079e0f243098efa8d3b1a746914645904e14822d2c5eb0bd216941e78faa8c27184c322913706ad1eee0cf87c702823efc206853d0a8209e40cf87c70a42128c2ed819f0f8e197e13c8ff6894706bc03584a28a43067c3e381410a82201a0a0c279033e15043e3840d02821fac2ae448b8b4204fa0a0c1af02821c6a206c279033e1f1c2a0853d0916103432f92db0a4217bc2a0853d0916103432f92db0a42067c3e387bb078615123ddc7bb0a7a1034290819f0f8e34d23ddc5410a7a122c206865f25b614840cf87c70d3b0f042a2465f8a8214f400390c6881b103413c8541033e1f1c2ae440d891609e40cf87c70a821032245c279033e1f1c2a0853d0916205432f8ff71a460f241cf8fae8cbf176c1cf85448bb70f0c1e08d348a8b341c1e78fbe891709e40cf87c70a8215740d7848b033e150413c87c70aba06bc02a853d0b6e0ebc10c87fd0082172c0468a4b240a004c3fc9188881b25f41d742198aba44b41d741a194a21dcc51e419f84f2103429e85410bb6586c10c81630bb6067c10c85410a7a019c5fb91d1067e068401c86550e92197c462440d8a7a15042ed961b0f7608640b78829050e19942068b91101a1a743e58544881b176c4148541035a0e9420648298a7a15042ed961b0432058a2edc2190a82176c29e85210a8208641d7419f8a8209e40cf853d0432586c29085da904f1504b2448158a7a1482408ceb707823afa406ce9d1d360eac74c419f901a09e42a08665033e3e12406c5410432201e13c83ae900b089c7cb480384f23f4234ece4b1c8e0eac724457f95b64442145c36917fe0a2c55442198432150413c87eb04e73e147c683b51ef1086603691b517fa1994b5c81350a7a1504aec8adb008e17f403687bb0b7616dc13c87eb0caa0864374857f052609ca10cc2190d3a042c9b147ff8c4a46f23fcc4c308791fae29e8541073d1ade35b8eae8f97131c228939a8eeb03f457b47339cb232cc1d88e608ce716ec2bb464d8d921b3457146398b3a14ec0c143f18b0e18bc1f844e3849a1cca1d7c3af09c60eac1e08fe0875f3ebc1d78ff68b871fac2e183c9079e3a92310c2b70f35187e12687188b1b167c169455d8c3e15742c683b71a69187e7fb8fd1077a348a2c6c3b50ab9138e7d78fa1076a3efa262c6730d790ebe1d78fd08943128439d44a3a10e1c62018c031070a19320a8c20302a10e1e1c28031070e343c68d83b51a5d0e1e1c383cf076e3f6a1c3cff1077a3f221c2c279006234e47f183bb2015042e89f83ef0ff100c60188d39070a0f1c08543858c3e3fe2085c2792015031e21287ca80630e14018810b018e3f041c390bd1e2e128cb24827b1d7a407c1ab8861219a0e7c2ce84f5024210f43058e7b1b9e3bac8c580270bca171c0af90c504ce1d82251d0bd1e2e161c80083cd1fe210d412a901f094649f41a784e31d79128e310859d0aee141475e829b06ae219447981210eea39ec92b9012870f01fc7e0438589a63f02085cc7918b617f462640c780623404697807f8bfa131442e403180fe340461880311a4e0f2c68d810b1a6e495c65c89a30b0e10d412a901f018e16742bb850502463322085c0311a4e0f2c68d8c310216407c12a8633218a001c1c242558b0e10d431c410b8062349c1e58d1b1862134c2c38435217a336406384dd0b3a15dc28280831991031e1a7927d09c63322018c4d3073e182c66885ed09fe332427e901f09ea14f42ce84dd186210f464990bd006233641ab8861219a057c13380831a6e411c12a40838f4a042a03fc07f079e09e47fc407f8b1a0f44042807f01060f3c7f480c70b3a31cc85e8f13070e20641c28e750012001c09084a30b7a434c75c43878b3a13741e883cf1fd231cc0428587086a00842bb85031496141480f84471d721354090871d1cea495c80440c7928e3c4c30b927d070e285490a8eb9088638548038dcb041e023c063439fa18e0e7c2e384c48b1b0f3c31d858d04f23e9a3fec3f52c7915d602085748dcb05bc143464f8d721b922fcc6250bf247141b190c08abb3f841e78d1489e3128416f42c58aba59042ae922305891166278864e87670ecc7f78d2d076e3f621d9c3b3079a0eec7e843b39a2a0ecc691417d88b21054372410b8e3a1352063c0c7021605f2063c149102e20f40634245a35a09123fdd0051f6e0f047f747f78fee3d623fcc6b920f9003e2419255001d1fde7ab86f11eb51fd631285348fdf09e42d145519286505a28cc5190aa240141e48fb68d73505c0ff91d88d6f3aa41d58eb68d6b01ec94e83cf0ab107a635c86b503d21ada243c4870fde0f041d58fdc8fdf3e741da8fba8fd7330c66083c1198d169669885a51a051f9eae382de890f3fcc2438fcc8faf093c24047b58f6a1f5a3f2d49905bd13462688fa28fbf202c3ef47e1885604c433cc1b50cf11f7e10181f888e3) (ReplayFast.packedGroup 6 0xd1c08c813f0b7608345ba8101261e097c069806517f905ae2cf87dd083619ca08cc4ad0e36092409a811882b735642118d62823312b438d824d0336041c00d815b011204640b581e682b7167c93983ef019a16ec19d84ad0e364f2c8b081090eba1c4c29d889b0336041c1ba851b0db61b5c0f8841b001250ac8888297017657142f285a700f60fd40d2920f224e04b40bc884b03f223a4112823f02be099c0ad828f03b6355a11fc85510b6410c45991b724a63bda0f8d273019a12b438d824d2796458429d889b0336041c00d84d707a619f45b8843f07ea079e0f881e683e7305c06b80d9192d07c69e584ad052609da0f3c2931499066e066853b095a1c6c389859f0fba066cb0080b924e6226c8e58b71221202cc1f7877a833712b438d81e703e607c434b80cd0a761c4c36d86d70b3e1f7400d9273068e46ac2c687290d7e565c2f191cb27d63192083c0cd0a7612b438d87130db61b5c2cf87dd020e49cc44d9217017206bc4f9825b0e4e10f2083c4ad0e3606bc12480cd0a760dd412687130dae1b049e5801b02d6041c33e837d24e61a043ae95c3033604d40fc81a1041208fc1238277947e4a0c3424247818a1d8c46992a1163508fe5708acf14122b42104cb01168a282458941a18302293456f80c51685066e1a3859f027e02fc0c081f903362c2c8c98afa833704440cd8a3f16364a8475a8d7301b6332a0cdc329091a234c2cb873d15c106060fc8b1911a62b7a0b5c0cd0a7612b438986db0dae007c939889b120a096a083c4ad0e360924066853b049a1c4c36d86d70b3e4f2c3ee810706821acc16682ad064a49dc98781698b760902083c1af0a76167c00d84ad0b7649cc44d943704b60e4492c838a819b12b438d93cb24e60d1c083933b019a23c40d7914305460e9c33740cd895a1c6c126859f068e1c4c9e581072676443c09e824724e61e2436b8c29002a1b54360801b13ca02e40b495c1262e0e9c09f80bf1b5602e40bc8a4303f21a6446980cc82d3167c05c875d068e1b543ee816909da1394a0f9109021205ac584881b1b4d05ae4d9832915ea56dc57b416982d20d743c34107895a1c6c1ba889b054606bc2918f8a803712b40a08663003600548be82a90e06041c03e86d908d21d6c0cd81af0e1501f6a2590d52849006e00d807d05aa1c2a03ec141095a006c2d086c3027a4da4331807d059e1a7203ec16b0cc6050400d807d05aa4b7a0b5c663028212b400d85a10d8604f49b485c7020d02d651f8a51149e166418881a10965006e00d807d149e006c5288141095a16840c1857901320c4451e919f0e5e1b643ae8777148902660b78a3e803712b40a0807d0036026405a83590c7215e42ce834b047e090c234867f041206040b7816a83030504256854f06b216741a5823f0c7202e42b483432a1a08a434d8173a39e040a0b5c699072612bc5f68b38816b006c04c80b505b2090c3318141095a286c328944b02d502d63318141095a1b643e781730302512cb02814100fa02b425680b5089e090c2a782770efe0c6a13bcc9907be0c6a0c0c66300fa12b42e986dd047e1c4c9b985a10a6d05ce3318141095a0554a1281af0ca1026600d8663028212b409a80990b421b0c0b986d916fe041a0b9c2d9099a286a04cc1350cc60504256863901320e9c95984010d06090c1974099895a050409e866327521b648ad839b02e6055404c8601016b090c2344099828212b405a835900fa0d0c04c87590486022c2ec8469045e25040e686bc82e7050425686d90cc60d64303854b2c0a51141218c9881331abc14082772271006e331807d028212b400d86d90132181c0b982a30976060426683590ac61d64124955d27061c4a2b1c14105d106062568141003603740c0452996ea05aa266cadb02d5060603e81410cc612b400d80990db2181c0c0944b0ba60ba43ac44bb8cc612b49b5854e83030504256801b0db20264303816a82e71b6430384ad028201040b5c6830b81026604c8663028212b4200816b0c5e23c42a7416b8cc612b40a0809911e24b9a00dc0990cc60504256816b0f064b9c478816b0f06198c25681730b92180c00d417382d60d6425686630f064b9c126807d0282152c1c582a3288a012c1d38249099a1bf40b9416b8cc6050425682d914361684361854b03020e2a04cc141095a17040a086630f9e12b42c393370c664b9c29481410cc61f3c2568587266e0e9c31992e7049a1c2c2b18569013212ec0d283df215201f412484cd1b3a01f412684cd0dde05ac3828d451b4a35fc232820f09e62e02266c699072613320b5c17902d61a64266c0cd04de0dbc8138b3882d736846bf8d791b32185c0b54099849a05042568663266e1c2c3e783a7097601ac0d283df00fa1e8c377820d2392034c09d82492722026427682670f4e133472683d7122e426c86687bb1aa23b8471447bba24e55023d3cf7d1dc60f5c89385ed248d13360bb83d7122e426c3d38123099a3a623d3cd9f1dc23d920bbcf8702463a7a0b9c17302ee32423cac0b91b8d1e161888b608d3b1f3c3c281068a8315047ec467588ee150a322c0412589170e2a08fd90f823e822a0c7a70a81169634c8a3e8a831e547db453d82be434423c452181aa035c06d8ca485170a2c1b484f2897b3f947ff83b71a7d128e522832d0a422d1406f84a315da))))) (q (q (q (ReplayFast.packedGroup 6 0xf8675d8ccd079e46549918c211bbe3b1406c87ab0bd2015c0158e8703463a5a1ecc0770e6e1c7a17fcccd1d6e0f3c29d82ff21563a3217fceb7079e0f6c754802d0a76010c31d8c490c2e16ec2db91ad0e3e57c420e8577146648644e882fe83bb33340ee83d1050b09e475d41dd894e0f841ec8ebb1d52132c7628c21050a0772215c3e108560f6475483e5199a308475d85bf09964734762442b9d7610ac5ac8ea9078a0e8c75f442b9d7633341e383d11d523afc210c45d0cdd100e30185a10aee112c5c343e38082545a1e9d273249e02f211cc33f047248d21d8c435222a181c1d6c1c70aed0e9e1d7837984f2170a12fc67104bd0dd600783ae8063290c26281f90d2200c21b0d1b7234e0e621aec03110920edc3208ed486b7003c3778855219a410c48b91b70b290d667c285551ef10d2e6908d1709be34221a0c44d050d0cee8ad95e5085d0c1e253830686370a1cb0f80ac863305042a343078b0e18e206ac0d50a42352c06c8c9486030d4c82693e885f7132438d42e98b4215da16cc31116150b5e3018a1085a70d6cb5542bb847a0df402a42b988be154a154c1410dd50a2e201842a850314ec2754277849a0b5c658824d06320d8417e885f281606b48b4861e84df17b429640578c2e015ca568509010d097e300842084bb3d2c3308f56848f007c3a98548848b263c570423f886a4c442bb422587aa1fd4a0b42018c5214d203ac0750545079e30e81e683ef164c3a0873915e907c6224864d092e2b5a0f3cbbf0ee630320c2c16f03ee07c400a81e7030a1e8c00780bd24e618b436b827b04022fec34b83d3084224142fd903b04b508060f381f1002a06143d18547221e08220f8c1f1168d07de0f88b47002a003c5228201010a45b20f8c00f03e21a5c52281f709e609bc3ca41f7830a05bc2518b1283e305bc0c287a316260cb424641e783ce005400781850b421b0c2998fef09e62d1a0f3c00f03ce167436184710fc2003c0f3859d0d8611c439a81850abe1e8c035928903ed079e00781e72c3607c433c842a83e3079c2d086c321d5079e2d0800f0d8605e42389185026106165a180c9830a079c00d8141001e032423841e78036050400781f0830b006c0a0800f0b3a45f41ac84710516079c0b5822502f2484c94485c705d20612112c00f10ba0e8c92a824483cf006c0a0800f03cd07c61bc81e78cca04c20e6c5290b9247540c0c0150dd905de2d08736829f30840a7804102ee0e245ac9205232e1454036910913821f444234177889a1b920a7c14f078a0eb40c0812302ee0e8c74d4181829e0eb41e28f7900d6475c1d18e4c829f3a640918e4723ae01ac3da81b30c7d00fe01f814f1bfa0ec4701414f876e0f0c6fd403f9942327c1d58c9c804312c4007c4ad0042003c042803f06aa43ac52182270e4100fe13c84ad001e01ec2d184ad0042003c13c807b08ee134c2a1400f804212b400787110e1e060497581af049209e40f3963d029e007c3a981cd007e14320e6d34f2425053e0f384ad00424bac0a7928900d607dc1aa87551b3d053e0a781cc83cf12b401087cf0fa24a240a78645039b12b42a0418184f212b400787110042060428c419b949e0e4c59c400f895a003c0cd82790cea12b40cd800f04f20f7401084ad21d5066e2568021001e09e40cd81ad219e053c2a0419b801e09e401084ad03361c1c0a781cc83bf45f414341cdac7a15020cdc279001e12b401092eb029e066c38687de833712b438a93750a81053e2568354807f12b4010803e81a316942d9836e807f077c22f80d0801f16f413c800f095a46142d080211696002490985d108364bac01f83a3138e1c540a785770a0a00f42f0414f80421f6c17d8307029e4dca007c4ad0042134c2de82790b420084256819b07c6432c92a924d2c3618a40088007027e2704180800f0a06106c2ec87990f7a3372007c5132be2003a0cdc4ad0fdd063634b800d031a0b7a0c0c4d30a1d05e6238815482d7174c4cb834a82d3586c28e4119a6e64e0c3cb40cd88ca37ca05dc46108d637d200ac0cd017a1c04a1f834724e600540b7859f0fba12b408c83a707de0aec05d84910d42180c352832502d2100205dc59f24e604641f793cb22c2006c00a816f2b0a033405e87010dae50fc3ee84ad017630a4a158adb020e286c0b586ab0739046606680bd0e021b6c36b943f068e49cc00a816f0b3e4f2c3ee84ad027e2dd408c85e318521c9c0838a1b0bea16eca1184aa823302f4380943f068e49cc9e5859f0fba1a84352832502b20c2427682ad05720e7200ac0cd0b3e006c25680150a7602f4939943f04ba226c3808631023202ec24886030c0a096c13080bd0dae00f49c895f1003205aa08cc1790b3e033400d825d24e61d7405e87010db61b0400a853b1136146c0b793cb0fba12b4a1b879d02321c9c225877b06ea096c03d942301a6442408481a1025a212c47490570b2e08220bcc59f019a006c93980bd0db61b5c00a853b068e1aac18f89a505a61c9c0e6816a8233167c05d938326e6459c3ce9416820f112c1c540158b3e12b40c180cd002a02f48ff86db0e0201f200ad273002a12b436a80cd26e6167c00d919d030605bc9e580bd068e50fc360870122ce01f4197933b080205549c883a7027e02fc3368180819b199c08380cd0a76167c9e587dd24e6) (ReplayFast.packedGroup 6 0x3cc202bc163028206141004047804e46d40f781b1299900ce1e185450066206435a40338786151401381410002151c2ae80550b3a13f427a843d0c16406c2258dd11dda42f40198386804f009c01bc3b30abe00dc02380571fee0f3469a405787a20f2c69140478766157c01b85651a5900deb0d859d0306161c87540339e3217c40ed8204804f009c28c80010cde495c02583550a32003c02a8d2d201e40141de80851fb2292c9bd83850de2403461784b1242a3c5412a84dd01064042013c027071a108428e4027800200dc0138033000e432a01bcfd92c36137400782010f46000461087bd0f864044807871d217a135478a4033801e576428e820102d216743378c210f7a57c42894027824a3452000c0011d6e003c01384a700663afc01b8eaf219608041d180070282333475d83c72bb23aa201bc0011d6e009c253815f199a0eec142403380023adc14280011d6e009c25383c507720f447548eaf16b23332013c02702be3332013c03300f619bc0138ebf00023adc03d82ff1d5e00cc1258ebb001e4c8c76280371d0e00ac4838c21122e2454866904311f6076474b82cb032e093cb318e8c806f00cc0138ebf00023adc03d82ff0d8e092a013c0011d6e003c01383fd096100ce00082791d6d009e0008eb7001e12c41fc8e9703623082000c033033e00dc333847700023aa401b80290066009c75782a3008e061423084631d86377c306854b0bbe171c11181cc804f3afc023803700023aa41ef8ccd00523aec01984770dde19bc025932303ba3b146ba85e90f56036c01383d700ae246474688db00ee09ac0c1842721aa3b02023c033033d00de01980011d5200dc75f83cf076a0f2c6668eaf0aea3aea01bc03300023aa48bf84d3199a0edc7574033806600dc02c8eaf076e011c6664059806e00cc000807f1d5100de01980011d523afc1e783b5199a46cc757403380023aa40148176800300cc000837308ee0f0c35b83a3199900ce0198ccd000200dc1f38eaf010e3b0c12f837308ee01642318ddf1d2e1c2411185b480b3021c761805904be1074000837308ee06142da809b1d0e494c45688b12246236c1ca83330c46377c746821f1d2d026e00081a71d2d021e12f841d0002118430d92bb11723a5c84d81a724a63a1a01bc033199a097c183841d00020dcc23b873705161b44236859f00ee385c3ff8e8d1bbe3b0c10780d908ca29a42e78233034e3a1a019c25f00020ffc0bb40019d7e00cc74b80371bbe031c6ba80010dee3b040fa80b8806f3afc01980871d2e06647468617033e562c3778ed91ae900ce23b88111d7e0dcc01980371aea1d2406d80d70ada105c6668e971bbe1cdc0d283e900ca034c7438eaf043e10647464037806611dc40883071d7e17ac00086f70dea3b0474b8ec303ea016c712803704423a348d48eaf0efe101c6ef80d91999016e021960d016500ce019805b000100ce23b8811060e107475f83731aea1d240198ee10822105c45886f51d2e20ec46d8ec3051a026c0838ddf011e02a2083c0650bfd026e90c8eaf08c648ec6ef405b9d7e3a5c37a8ec30dee3b0423b881103ea02e420e83072c02088490c91cb1d1a3abc6ef862300b6118c04d400188ee204475f800104fa0dec5218a4b08463b040c2958b1bbe01742328eaf1d860fa4382810686f7000413e8ebf0bd611dc408841d0f0209ac74388d921360dec01b8e25060e107475f83811bbe01747578407077e3b0a1c0ca4b034a070c324427d88ee204475f8ccd010e00b420e911b0c9609aa000c47710223afc1b9825f083a0c1c0008ccd04b600b406c8ddf0efe3b0c3088a32800311dc408825f02ee097c20e8ebf08ee20441f48eaf000211842318ec31bbe01948e58e9684bf021c0afce97035e3a82083c373080201ac52587190e36486475d80dd04be132c7624087999a041c0438d751d2e03646ef879f1d0e17dc8ca8e25005a0f0c0cf818508fe0dec45a881f01fa057a083cccd1486108c76080871aea02e40fa8e96810f036c2128a42808f06d4750402987ea33341ed8eaf00b20fb475b83f31d7e14ec62485b7008e107458a802901b603646ba8ddf1d2e50b421e8ec10dee0a642308ec30446083409d84c322f21cac8d54029808e0df41ed83f507e60fb458a841d199a0ea471280290b6e3abc02c8ebf1d6e312413e81071d821bdc13588df1066021a13ec3f31d7e0f6c7578615008e10741f68eb707ea333402c84291bbe09f476183811d2e088c10643818ae20fcc75f83db1d5e1854023841d07da3adc1fa8ccd00b209f476185b70b7614ec98784c31d8e174c2ec91150c9e3b1437785e90f4a11ec135404787ea33341d48e25005216dc2dd83db1d5e01641f98ebf0c2a0fb475b853b1892498c74385ed105e243c6ef8ec316aa15dc02383d924c22f8c00583810dde1bdc0ec84c318963b02023cccd01b635d4023915087530fb475b83db1d5e0fcc75f804b07520f6406d80d91aea46546ef43a9809616dc1f68eb718920ea406d92c71ae90ea620e83db1d5e0fcc75f861507da3adc1f08ec10bce1bdc1d443e1809616dc62495f108950f66931838b1d0e180c93086f71d810bfe66682791d7610ac1e841dd83ba0bfc31d81551d76333475b83cf07b23a341f08307089e46b408190b11d82486487c8ec70dee1c4c3d48523183d)) (q (ReplayFast.packedGroup 6 0x4a2c193832d0eba1b9c52840e5963a166c36488211cfe2b4405f81f503e60bb41988afb13820a1c47b895710de078407281f883e7168458e86c90b3639fc0f38b1b10422b441a180bf027e042495f895912b62244495815303f238140e5823b01ca09440f941f58b422c744108ad106861b242cd8e7f017e04fc08482e105c64afc4ac895b112224ac0a981f9039608ec07281f3845e2bec35682a683cf1b2424a868912a60b8449741dd9626234441290a3118e40cc4ad892503e6079c58e86c9257e07741709313163507ce5898ad1034e1b340ee8b1a83cf0d140f381f90e5a2c6c20593f90142072457341e782a61b0437041dd83a6428c492849502a607e4852969a83b71a2444741cd834e06ae9f296c2834f2c4c6358ad082f316840a085732cce08f20b5c737004d05a624486c91cdd03be5ec836f13762de206cc0330fa100a6288802881af320c09b81351c36036406b8f5f1a7e375ca5b803b01de46aa0afc54b014e498c003935282bb079c4dc414f98d242fc63841498d2e1afc0fb8f92824b0c5c94541239ef23e142308f9081bb003c06e410d8d4e1cec118911481cf003c19c4071a4aa2174038848a8163003c31c80b0814f003c05340dd9e963d6c2308f3c81b73284684846b1a3903364a48ee2815302a40f98c1701b6329a063c00f0e2502a60f98d4c8137107c5214055801e459c38086588067050404d805501520a8c0988041011a019c01940bba2fa0d02054c1410136015405480ab8b8626dc01340a988ee015404d81410a85015602a927d004d015604d805501522d640a083550ff501562ce814102d60b6c04d8055035e06a4944921308aa1f242e387590fb6009c03591d7138e003c2588587083a16742828577086e1fdc76a84c71c8238f46aa86931c7d015604d8141001e015425840a98136050405480ab00ab16742c3818300aa009c2d1850523f502ae25881788153050400780368137026c0da8141010a02aa04dc1b10cca0b540d582db036a1f0c0a080bb0136031c25885870152110c21a8441060657643f9800710ba14e450940c7828200da05dc1b5028202ae1aa8d2c813705043de81b503560b5433282dd050e586c01c8655047a06c42d09273089a02ac04280bb0962026c2c38443086a11042bb8203101612dc531815714ad02ee0a081830fb2161c23840ab8156067c258834a8157161c3a58182815305040da859d0b0e060c04dc02724aa0f72047c08b0112008a00ec353114a228c461884f104614cc0428451088e04bc00e87b2810f074c047863908ee0c1c04381d916be0dbc59d8b47081e1a342c0843127c62332047c30f004e04245288085023a2c34a2a88a3109e0d540964087801e124c39a80270a36042452880851d9a04b2041c40f228901fe19e917a80ef0254908402da246410c311802c80d317bc2ed854480b30a0c191405789ee009a028c2df0eae1282023c185008e3dbc05d8f80808f14bc0668f74807b17b429e402da3de04441cb401b80363e2c0d78f54803714cc01383e5060e0e6c1f58001005a3fdc02b819f0e3e005400d8dd11f1a1d540d781a904fe00f2016c02707ca18e40e980dd060e0e6c1ef83eb005a3fbc7db819f0dde0f5c48b909b219a3b846e680b903b23e2c9ce81a91dd100b60138001024600b43c88e711cbe06bc0cf85df003618c42658e82805b040c38f802d1f5e3db46da819f035e06a413f82db0eaa005401ed1b925cd00b62f5802d295a0f5c30b86ef033e3e140ce8f0e805b245c84d84cb005a3ff47c287b9255500b60cf8ee1003636ac9558dd4804f011c019802d004e01440d7803d04f2178202bd0291cf900f601e8b4b06f101460238033005a009c028803d1696039a028c03304f21e447c54047806609e401381b5029e3e2a019c027006606d40168f8507463de41d58f6c8067009c889802d004e00cc1e08f6d035e3cc2019c0271f1a06bc7ab402f9cbe0f0473e402d804e00b45ac802f035e06d479e8f57076a3d2a017c02716b200b40368272805b009cb1e802700820234034920516b209e49ba841d088600b401784dd0d8e0e242f2835520163f6470c8f15200a37347748615011e05740ed80ab10aa410c8918643073100be2de85b9004e0104046806900a248145ac827926ea00041a78033088601542268111021a3f6478a8dcd236e139c0a4808f10c2404440b823f005e39e2019ce1909c2382a016c06d004f009c13c8027000200b431d855d0066011c69183c11a0e18ec2ae81410a8e137427e8d3f217a431466d9047010634f2023c00107920f3c7d7827b1ffe011c9d08ffc808f0f3c0a0854709ba42f40418f0e806700b431d855d004e00042e3803307920f3c7d7918b0d6900ce31d855d0c6618dc31780551a4634ec66d8d3f07821bd468380331a7a17a43d286128067171c2e98141269e1d442a3838303a61d4c21d84f8805b00040168d35006600b469a80271a46011c2d491b50c6a2ff2023c027028200b469a85351a46061414a8ca708ca34ec3848ce68067348c31586250c52189c66d8d3b1a2a12f414d846109ce0d82016c02700663fdc01691b5253900b6013816304f63ffc85e8f0f10ba3ebc0168001253a0d5c2ea876110c206ac13390cd0dbe3b8a019c0270066011c0a08163040218a41e18057052a38042328fc30e12) (q (ReplayFast.packedGroup 6 0x3bc02d867d04f61c1420b80d3027e025c0d783e9008d034e0178667001e041c0694097849a03bc017805b0cfa1a9c00d828704860054007833f0276000405481110a162a2202dc0ef048609240178667002a016c20a809708721bb431782830165016e2d080ef00fa16ec007874302a24454121824900b50546077800f0e861a9c3518243049201f4064875100b7580402d91c90b421c14126802f0cce032409f82fd05ea0cfc9cf82df03f6011c1f4877881df092405c80ee828b090c124802f0cce00549c18144828716841828b4881df0004077801b049a0a1c03e802f0cce003c3778151033206bc1f481431df23e347c28f6d1e863de20a8c02f0cce003c12d8111002a1bbc02b8db51ba2058c2f584790486183c30b847d02a2040c0cb8d53024232220b1c243122e24548669043231e05440cb81a3191235dc090826f245e354a0a8cc8d1afe048485481871aae11f40814143805e199c3778199035e0fa46bf8da11b3235bc6cd86230bd600b427740ef8036090c124802f0cce005406480ef0232050c0a2d55d018d050e0178667002a032408c92a7018d03be01780150036093414380570cce1bbc07781430002375c6da8dd10bd6184c6c481971b55050e0178015049a0a1c02b813d805e199c0648dd71ba21e946d5836d1ba903be017801500360934143805701a300bc00a80c90cae375a03ec5a100fa003c0c1801b005e199c06885df043e037416b862f284903760178667001e100495990d481a31684007801b029a02b40178737002a092402b80b90a46373203ec5a1001e053401787370cce00542e585d30bb201f412482430d7a1bb4063407d8b42174c0078183005e006c333807d0bbd006e2d0802f0cce0054064800f0a760c1c249813d0a26037400d85cb0f1a034412482430d7a13ec06340d18b42003c017853b027a144c00d87290f1a18e42b482810736124c1838667002a03242ef821f00c64e0c18583430916527c0f6923925c5006e06e802f001e0a041cd83070a76124c33385e301a2177c10f828500360152068c5a1019200bc0078281073614ec09e8513002a1e6406e86390cce090c376911d018e2dd486a80d081bb1684007802f05020e6c29d813d0a26199c00a80c90bb2172411887990486447429480d180360552035c00f231101960328067091501a6126805f81921d1202bc24d049200fe06480d10ea900de121824d049203240fc8b1101de15acad2875513762dda018c0c90d4e2fec06f80c7269e1bb2017c00f005e01a401b80310366058a018c06b006e01a401786530cba003c0a185bb006200fc2b884150b62015c22b82210b420f4c3768005023a55a202bc02f030a1c0401b80dc807f1684007805f0e8500c601881430b7601ac01786530cba08f402b40318b4206141b481430b7601ac01b8069005e194c32e823d001e15c401f822126c62d548798b4d083600240088101011a1ccc64c939b08fa522c0188a4e807f06141b4803700d200bc0078255268a41fc4e8800900220234105803f193211ac4028a42828700dc034800f0fc101ae01b8069001e0c643f04037805e194c909800f006d01a601795d9000e21742d0802f21d601a418c86c280d3168401790eb2bb25794101806d0c16194c32e823d001e050c03481b103f20d740a840698b4200bc87595d9004e047403480df0ca6197411e81430096001c005800f05220cec007835880d305bc06482df005e576402595e500da003c034939b1c9232b41db8e4a80d3003c0a2829304862dd2017c5a1019201a41d2802f0c1658f4b358b590082447c1c492db011a48142e385c909c6004c1f18c5909161bb419f95c705be011a017c18500d20e94017836903ea1684034802f001e059c0e987db029a0c641ba921300d6174404680090ee1059e0b380690192003cadc9213075d059e01780fd06aa01a4975818506d20e94064800f052a059c124869729320a3c0fb82271f55059e18c800f030a00bc1b4806925d60e9445b80c901021d54191819b04ee1ce40c98233090d00be03483a50192003c0e184570d4e1a8c1ba92132b7200bc0b38219090a133c14ac4d10909059e03483a5030a070c007845706ea01ac04692130c5e1a9c06495b9005e11d49cd8167035e087a017c02f03eb003c73841c3838640ea0c9c0c903360dbc3aa81930b4900de0fa803680d301a4305829b001e42f445f81bd073e0a542e38219006d0a5630580c9218a0a540088007235a27048cb87e712c901a600780688537003c2ae42198632009c27f8218846f0b3411b428d85be139210cc279043105f62c3817c8517003c2fa4063801e4b9a016c063005908460b08210838b0d140e24039836600e2023c00f008d0a16007865a84cb003c132400581920012141c4a716e109f629d9530846b090c11a427b8b0e5a82139c00f0ca1078e29d81e281b3050406c40bb82de02ea098c401026109ae0a0876c84bf4f2c1b142558e0217e20e1c249038504160648104847f003c19742338a762dca118c00f1bf108be0e993848447074c4b04221801e1c5a10fc00f0e31083e0c28b40840b074cb4d42038d56092496441e98c0207a2100c1410f91032e0a087ce81470b3405140398072032a0fad649004d07ce521824903f212a43488a9127b62ac2030c06105c24a2a0f0ca4f0d0a) (ReplayFast.packedGroup 6 0x441068047003208c4018841b0e4a177c10f807d0b76032437c95b9102615dc076816f019200a43f2402d805e199c00780250062004400580a70026006c10f921904b6011c0ce85df002a0324139802d015a05bc0268229031a046403f80b5002200bc333800f004a00c400580a70026006c10f921904b6011c0ce80c9002a177c139802d02de0134114818d023201fc05681850e4a012c000811110362bfc23f8dc4809700bc00a80c90b59011e0088019005e199c01282310062106c10f85df00fa16ec0238273005a168401786670686013411581b92caa1814aee85770bc61cac0f64047802200bc3338025046200c4392800b014e087c00d80150192003c1068063058a18b4023869700b5011e008802f0cce0094118821f002a018c316820d058a003c009801b2432061402580ac805b11f449981030982454a008c047002200c4012802f0cce087c03e85bb00360054064805900522d540a1806b033a0cfc01682c880d700bc00d807d0b7600940188667043e011c0148b55028608c400a833f02f60afa02cc047005200c402c80b9008e009401785df0cce087c118801b001e1dfc14595ed047e4d740e086bd08fa0b44143951b00bf00bc00a805e80b316840238011006200940178667043e01f42dd801b002a00a45aa8059102601bc2bb4059806200bc01285df0036199ca16958b0515011e017801b002a03240238697015a05bc32b801b015a0324000811116162c2400d80ad0002044457d807d0a360bca023c0110062009401785df0cce087c00a86f9002200c40178667004a087c2ef800f0d42057c02390a9246e096a023c031005e199c012821f0022177c350815f002a032400d879b001e1bbc02382f50e7605bc14380b900d60b7c07f826708fa1d1c02c860f0c5e0bec907912700e700f41af406b8062011c0178015002202e409d8667004a087c2ef86a102be032400d879b001e016e02d8a4300e6136a02dc025006202e40354047891600c40178667004a087c00885df0d42057c3ed823100fa16ec00d80c9283e2d54145814301160c2486f8321063a4b8a008c5a10062009401785df0cce08c410f807d0b7600540648273002208b483f817b008e1a5c23e86a1126604341ce8391063a13c2023c02f003601f42dd80250bbe00c4008907f02860054333821f046205ec11680c9008e0b240068118808f168400d802f00fa16ec01285df0062004483f8143002a199c10f823102f6011caee80790375011e01780150cce087c118817b045a09cc2ef80c9050a07b4252823d03720c2c16f40118b42009401782730062177c3338231043e01f42dd801b0192011c1f480b12156004429881bf0376106cb2a8605072215dc4cc878b0e461cec9c191330549011e01781850062006c00a80c9001e011c34b800d015a1e6c025c05b009501362d08c66809700bc00a80c900361e6c01880251fca02b401780150192003c0ae80af08fe3cca023c025005e09cc01885df00fa16ec06480470f16012c049847d1266013442940938b4200c40178667004a08c42ef800f0d7a180c12d807981163162025c025030a011c018801b001e012a026c5a10fb60cdc365831d0e4649a4120404b80b6291c05c9188808f00bc00d8015019200a43cd40318b42009401786670462087c03e85bb0036003c0f582650636011c1c68283009606140188273009a016c03c87b7072101360178667002a08b40ac817b01260fd402640318b4200bc025801b002a199c012821f2aba130c2ef8031030a011c1c6831b001e000402d84e70126320c2254093805e199c007825b0126023a025c047005e009400d831b0cce087c0078185009618b436e820d00b700042738fff08c6386a025c5a10036011c1c6802f004a0994333823100fa16ec00a80c9047a178c03184c104c615dc07a804b0f36016c9ee4047804a00bc333821f0036011c3178097002642ba04bc5a1004a00bc023807d0b76025c058800718b1025e012802f0cce087c3178231030101beaae84c2809716840178235004a177c35381eb0cce087c064800f0ae2105c21d825b011e54bc13186bf01ea0bbc01a80ff051206e41a1822b027d011e0128f3c806300bc00a80c9005900ae0178667002a03245fd80df24ba00c2014c33f0915009603e802f008e0fd41ed801b049a0a1c1218667002a03243778001021e00a40c5802b1a2a34d430a806f24c60e2c6698025009600f465e826704d2152469e406f805e199c69a800f1a46345406480150dde107414c8461005a34ea015c0c9003600bc00a8029031609341438001021e01f402383db0486199c00786ef012e00ac0f78f851f1a012c1c5841d0532048c016d55d254d00ae2d0809700020484064801b005e0054014818b005601f402383f5048609242dd8667032e068c16682b1055a034c016855918f601ba069c5a10b7638b44e1806f809609fc03782c3071500b6090802f0dde0ad448a802d020638d2014c00100fa00bc02383f507b6006c12682870cce1bbc1af8029012e139c7ca819703460fdc777802d122a0ad204bc001024200ac03e802f008e0f6c7338f7900b70b34081402b80fa00bc02383f507b6006c12682870cce0054064879b06be00a42d6824d005e03243778fe51f2a18540d182df1dde099c015803c808f1684121807d005e)))) (q (q (ReplayFast.packedGroup 6 0xa8c12584350aee03c435c84c2801f16843ee858707de003c00283d52c5e189c9ff8033224a093c0db8482807f001401e927d005a00fc4db83a707aa4ffc5fb403d800a00b48be849d007a019c0468041008e08940028099004a00b4009834903fe1f5a023c005005a45f400983d5090206bc3da403d800a1684009802d22fa12743ee8587007a0f54283800f801e0a8a01ec005005a45f4009803d0fea19aa01ec5a1101200b2012c02d0026009401e8045893a00ba01ec005004a00b43ee80130b0e00f4154917d00660114024826b224a011c31291d90bc6105428e85a1075901262d08587074e0ec406c4045807a009402283a72cd60362022c02d004a01140d992c9223e009a023c9cb0aa10116019826b0d3e09542a8403d8b420014012802d058e00f201fd273005900f60128013006f02ac335403181f211347ec402f8b4205aa016c0050132294452585d7148900ae08e8006804b16840098736803300142d08213053e04fa009c0990282006400982f12772040c9cd83490037001405e92731c8a395410995852211004e0a08a4d000a0264009853b14a2006428d8a4b088e291486c954303f2256436990668027050404c8a470026294200cca4f0032026418881e08033050452640158212009a009d3db149900460028fe71fd61ffc33b86252bca05f2007d1fb0495002e3b5811100c1001e1838026800b00bc333800f0022001c12185df043e09cc002847d068604d4175800b0a760c1c31c811500aa02e42b38f8f011d002e003802f0486061400881350cce087c14f80e6800b0044003802f0486002c09a86670192003c0b782df0026001405c80150a9a07045219263083d0016064800b02de0b7c0088007005e090c09a85df001e1a9c002854d0b2100560b780130192002c16f8011000e00bc12181350bbe003c05c860d0a9a026a009c0c900160b7c0a4400b800e00bc1218667043e0044007817f026a0474089927f053e07444f4808f05062442003c00702de004c056800b0142004409a802f002a003c00d91890032015a00dc011021200bc00a80c9149a29442048a3e803316843618011026a00bc00a80c9001e02a404583f50cf6105c4f4879b0b5a035c7ff400b8b42002c0098011026e04d40178667001e0064022801b01721c941248285023e177c10f809503fa1b145088a07098606144e885bb029e15da00dc00f002200bc333800b003201140098135003616843618587002200bc333800f030a0a7c85784390ba644fc2bb8c7f18761194638401b8b4200440b78013005e07ac01d81130d86161c00c91b1026e04d40038667002a003c141825b0f2602cc0c289d1012a053c0a1877b02720c2489f83250ba609840d28062803316840088135005e199c00a800f285a177c063824901721b0c1ed81852aba053c89f843c801716840088135005e199c00786ef00161b0c6e88dc71a9a00641ed83f51b7a02a402e40198b42003c6e3802f0cce3744361841d1b6a06141578463192e0fa46de400b800e004c0088135005e199c00585ab0afe03a488893910206012416681bd057a00bc333800f1ba235346eb8db5027a02a40298c968017001c00980ad002205bc09b8135005e0054064800f001656e435f91df003246742ef8dd303e602a40d7819921c6034200cc0c9005e001c00595b9002600548ef86bf015a1584068400b802204d4007800b049252646b591892735002e0098011005e199c6d5800b003237446ea87a51bad0066017801501921882005c00702de03240058a4d03f22d8448f8b368027004409a8007005e0054064800f060e18e44e081150ace06140098249028a02e400d8799004a06bc9c8808f034a027c0ea84e90dda1afc00c8da5288e3672012c00f005e14ec0648011026a18e41838007002605144e0801500361e6412480b90cce0554ae0818f0152293200dc02f0a76199c00785c70736078c95986828027003c01786390a76199c00a85df01ba0e6c031400782de001a005c0c91631001e01786970056124c143800b000e104a005c02f002a00fa004c7db0bb9001e0178493050e00ac0078011026a1a5c05c80070bbe1d4c0d780a900bd001e2d08011026e00bc24982870056003c0a681350d2e02e43ed8667019219fc34a800b0012001c56d808b03ae0aac14b82b7059a0acc0b983090fe20064009870519324e6c0c48a4c802700bc0458667002a003c10f8069006e068c06a804f07b6061423f80cd01b636fc6db835b0f4209ba005c67f0016004409b802f09260a1c09a802b0d2e02e43ed8667002a003c37791112ba2011408f82ab00460adc166959b00260c2404f81850fe215c43f489330c1e006400d821f00d200dc0d7847f1b7e162477187a10079006e2d08697001e053428d8011021200bc00a86c10e0a58b403d812d109e228c00d81f9032a1a1a00dc02f0cce03240c481a0803300bc33380c90eaa162c0c440138fb6074c17c809d02721cea005c011026e1a5c3ed80c90032002c009811305be1d4c190869503ae27ea008c5a1005e199c00a80c9001e1bbc00d807d0b76009410f82310062004400c800b0026029c392841b2432096c02381a9033a00b4031955d241e183c2e3862d00961f6c34b857703ae03b407982d3224e0a1c028826700e5012e2d08025005e199c00a802d00c6) (ReplayFast.packedGroup 6 0x49cc3be875d02de000c06f8005004a4ffc1a380bd0fba0a1c01a8b3915fe0ca40888a351d0200bc57540358d824ffc3ee80350622024a01acb0b0652044451a902315ee00be44f945b013100360168003000a0034017902b006a0b9418683111236023c1228af6805f2cec0d58b64801b014c023802d00060014053802f001a015a017c02d000605bc00280df004a0a1c2cb876900b900968be802f112a009402a8895008e01748be8053204e161418887d30b360cb420781d902825154259952d113e228403480570eba18643b786c10d9e428c44688c720661fb434785c5008a11bc1c6856f0a2a527c084813504a20a746f74025806a009458683290c7a2cea01ad02b2a860d3416c402fa2fa00ba012cc0f179a0ca4012402f805e016cabb8054805f00bc48d902b174655dc607402f805e2bdcabe8b64805f00f4abb8af880430a3c3448774800b05040b781d30fb60e8406e802f004200d43548207045e0414102872f0ba2010c1438783073602b428a8135026e046c2be90ed1c0a001403b808b0155010e33f810308ee050402192ef02ca126a021c09100b500d6017803502de0a1c1d081410172040c24d858b1b2e37340938dab035e325a01ac0b90ad60e848be810303f2021c8158047018603146b5402f8742050405a802f006604dc01b807102064be403681b30969000e016814102de00d40018b01065203540e987db07420374576802100860a1c08180fd1cf204cc72a8e4509961cbc72f801f0d5203c40a08669035e0804283866e80870c343af8a3528de2d1a001c20f27fe2d1c19680d507420374576802105aa19a43a786470e5e000c1434035841e05bc0268b47008601441d08895168a0a1c1888599019e27843ae803515ad010e0268b47065a05bc5809023113e2284818903325260a1c021805195da0184019805080c302d4abb8b4480a32bb408180fd1ca9010e10783a1168a010c07d81f880870b6c1d08b45063e05842c18301292e19fc397821129da119cafb804326760402026d3ff22fa0504379802f010a2fdc05d8d2c805b00b45a1403f863e0d1c2c392730b8202cc2c68501000d00c6013828724fa03e44018030805b01440168b3706a6227c45088a5206240cc49595432d862d8c5b083470e5a02f40fc86c101a500b60308b61005a02fc0378adf009a0144025816f06a6227c818954316c60bc40ff95850dc23e14371803e80c300b405f806f15be01440b7831120562d8c180868b03f22a940e2823b2af100b6028804b005a2d843c2902b16c601840fc93fd205d0186028802d16c2012c031823b15be438419586cd013a227c452867f2072210c072821700c20c7c0b0944280c70144016878520562d8c1a38b6100c619fc34f86b1013a2b7c0e59461071e039204ec04b06561b344b8406380a2012c072806315be4384366889f114a0d9481c88430c76085404e81711809018e1a381cb2802518403140e5aaee2bd2031d3ef02da0e3a016c051009605bc016816f068e4ee437380630c5a00fc7a580a11c2501060208cec819705048ad8179130a10541744075894e01d40aa82a304fa0dfc28282bb01da008a03ac06700e900de0198141006e47940654005800a07a2007c0e5001d042e0ee800e820f076c00740ff839a003a07ac1a7001d03ce0b4800e815302a4007401d803a003a078c005080503be15c800e81db16843bd40e9800a1f2a073c00507e1038e002847281c3001408540df800a067a06ec5a10819036e002853481b3500c00740d78b42127a06ac005091d034e0a9800e81a3168412040cd85ee003a042c085001d032600283d4818f173400740c58726003a061c005098d0306002836a816b168417340b3800a073a058c00503e102be91e800e815b16845a640aba98e003a053c821001d0296002926a81430014109409d81c6003a04dc5a108790266002904e812f16841c84095a892003a049d2b1001d023e9fd800e8103247c007407f800a46ea03ec5a126c501e6002907c80e7001483d406f818a003a035c495001d01a600289c880c71684407406181c2003a02fc0050d7501760028b0680b700145794059800a2c5a02bc00515b901560028b5c80a700145af4051800a2d6a027c005049d012e244800e809300143744047800a2cd2022c00f0182052c12b800f0182030c1bb881d014a10b201fc00504f2129c29a8045006d00f60f3800e805b2d0c58c85d716c500960028b5f0c7a2d92009c0a10391003e0b78a3f004a00b41a382f10e5a49cc9cd81030eba29140098349149a05049ff81df001e02e452184b90a46165c61f8c411abe4f0c530808111264192016ca45000a292c52886c9004a004c5268a51074227b451d4025800a292c0078a430356293a009c005001e292c52181ab002607e401283470e5a293a012c02514a200142d0833f1496003c521832d007a00b409f403d821204742048a46804b29440128a3c805b02fc3988a44804b54d45224013800a292c0078a4303b21e8c1a48a4f002629449988a4480270bc4081939b0035003e2d080130e6e003c009802e801f0094016801301320d2401e927d007e003c0238049009607fc002824f0905012e00285a10fba161c2fe825f038e093c8fd84588093001435c40478b42001404c8349002600b4012803d24fa00fc00787dd0b0e)) (q (ReplayFast.packedGroup 6 0x74451853b109e3d5400980f7235a040c095831f021208ec008801b04ea1f741a394308027001400180010016003c02a8b3900d614cc004801d0a76004c0fb831f0e5e3d540088017067e079428f4017800600443978f5506a6227c4468b0b06524e7c0d781b104a219bc802810923b9004e00180010016003c02a85330012007429d8f5521ea1d74939801a801f4fd4001400b80060024000805916222c6c29986890e72535c4a688c90016003c3438561041203d4009840a801f000c0028b1b0e720164588868929ae252c47184d90a4a14ec73b807f1ce9002e02c8b1102061c7c0e480fe8013000c0008287001203dc081800b00b22c443a68b1a8017000c00580eb1672156c1a9400b8006002c18f872f27b6005c5b281610931002e001800f06a6228c427801728be2c2a004c287000200242b081610016000c007872f23c20d4c128889f111a005c58583292521005e39c80028017000c0008b1b00162bea007c0030a560d4c87a88a10ed640cc9de8b0a8013001400081f70d7e3a0c34380c30eea008410d4001802e0004588800905e2000c02c8b130216003a00bc00101be000c00b80090a660bc400882cd00ba000c0299535041d005e001853300120bc40008353003a228c4118017167601ac008801f050e0b3458685af16ad007e0018533010e14ec0fc8f55003714ec11d80490162403200bc00306a6228c41188a1118e227c818801d0a66002419080010fb6074c19693db257e0a1c29d80df165e3d542c0801716021d9c983802310021ec456b85570de208ec0628430802f0cfc12c811d138203441fd80a316ea57c2008c4051f09002600180050002040c004822324e602e400880170186016c02385330e7e03146b38d5f0a92029413c815b0251005e00281f9017a1b04081835300362294147892b01a5004600180b9020601643438b110b4a14cc06382791abd00260018533000600040088103002e0a1c0048109003e00a405f80271cf209e473893db00a601ac59d4027851e030c090806b0129007e002828705be195ca9f4017800a040c00b82df1f16101472a853b01d23e1200bc10303a6047401386390a7611dc202866f035e00c2008c003020601643438b110a6601ac73882791cf100260018ecd27b60594095400780962c4a000c003000214cc02c93b90fb6001c004868706420c8c3a9872f0cfe00441838609088e1ecc49486fe8023000c58e8533050e524c1b38afb15a20b3401983191f150026001800500024ee40fc8007163a14cc3ed800906420c8c3a987470e5e15ec0c88afb059a061c1368f2704723e2c18c8237009d0026001800515ce040c189873f1caa005c16f802b050d001e00282f10d0e040c00d4001800a000c9dc85330002001c1a988a5114624ac41182f1020602f4939801b0d821d7407e87ad15da1cbc06c867f003d001e001853300020bc4939805b01861d7439f8445028e24fc008812f0f5e0c1c03d863b006900060018533277207e42b5800700a60d4c00e80871142228c2538287110623844278823006e0004088810f161a00a40048af902ca040c416873f066a04bc73886f704e2116c979400980060c8c3a980090e5e056410e87b30c76097201bc7db021204d4096812b00f6059405480af064200ec019804e800f000c9ed8175050e001c4514035800a074c25380bd24e618b444d825b048e10ec1be8671012d00ce11b83fa80633d5413c8f4a802b0054077402d810a00143048025004e003406d802d2412046c08e81b3036a56e48e88cb1051900be002803e805b001406d862b0192009c0068bf700ce06cc0da81ad067e0b048e883148023000c22f8010804b000c30484470cbe4012011c453000500363a58d22800f213c0018307001a001a008c085025d003608480ee800b1e8c001c16f00062c64001816f1626000c002917d028205bc02c8b1d0faa166c364800d1622103c2c0803d014e2c6c56883a10d0e2b9c0818c4306e22becaa3825312ae256c41b8825096e020c1c68526801b05bc02c917d163a1b24025800d094e004402586c9004a03cc0118102804b1a1c011c2db1f01004605a8b1b094e01648be8141009219a41b88afb2a462b9c16d80110a7e045403a40118cd245f40398049094e161c0a0808b0112004406581310ae212fc01189cf03a2027c431942d03f21a2c7bf401180e6145c073400da2fa05041aa8085001a1d2c003900d026a04dc01b807900720122006c085006645f40a080111fd6345c31d804906860194046920b008204c2002c00d02de0a1c001800502822c44291802516360e84343878e804b160420784b90b2e05043e9803d163a02f463a86c1020e21aa002c00d009605bc14381410006161c002804d0a4612e425380b5163a055c58d86c915f6163c7f58ae700f2012403982cf04b2266c03e90352ab50036001816f00b100160718030800700b4001800501ae038c019814106aa1f32002c02d0006001400680b900be00940178b39019a07e2017c0250be605bc017836f22fa4ffc939828710361d742cb81111d0210cc44f402f80be02e40608dd2804b011c02a808103f1003606f802d000600140b78025050e0034017805524e61df43ae8347017a0c449ff87dd006a0ca402e403586a2227c02e888d022228d4150805b04a20262017c00d005a) (q (ReplayFast.packedGroup 3 0x7e40048117000f00140fc80090002001c00181f91636249c4a6892b0d161bec0068003024a2c6a006c6c10eba505c05b8b1c801700240018609010a117c012800d036a0042004c0030002016402a93e5124d0016001800b000a3b3400a40058006002c0048001000a0c1c143835327b622845b2921b27e5001600480050a3605da002c00b000200242538005000600bc93981f72345002e0018009000214cc0058307005a0162005c0030a66000458d805900120a1c2c7802d000a2b9c02c84a71626012c01f8003000a0a1c58d8739163a3ff43b295b923be3ffa004c00300120004005800f00aa2ce41a9806b0a66) (ReplayFast.packedGroup 2 0x2de00140fc8009000e045c001800503f2000400581770182017c05c819b1ba5000e001800503f200240008007001a14cc018804f06860d4c452892b001614ec14385b316ca1f740088279017a06bc0d886c10032028412d80d3221202a459c80e10135003600281f9001200040258b45000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33446 : (runProg 6 (evenMask 217) (s33446,get4 s33446 0) p33446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3233 u64 64),Z7818,(R u1 Z3 1)⟩,⟨Z1143,Z4555,Z1143,Z1143⟩,⟨Z1865,Z5802,Z1865,Z1865⟩,⟨(R u113 Z2553 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3563,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1346,(R Z4839 u72 72),Z1346,Z1346⟩,⟨Z2036,(R (R Z6708 u64 64) u128 128),Z2036,Z2036⟩,⟨Z2736,(R (R Z7289 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3760,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2225,Z6843,Z2225,Z2225⟩,⟨Z2867,(R (R Z7596 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u84 Z968 84),(R Z4038 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1754,(R Z5565 u103 103),Z1754,Z1754⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6962,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3032,(R Z7708 u28 28),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,(R (R Z7852 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1181,(R Z4639 u103 103),Z1181,Z1181⟩,⟨Z1931,Z5867,Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z7180,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R Z1383 u28 28),(R Z4873 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2054,Z6740,Z2054,Z2054⟩,⟨Z2771,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z567 12),Z3813,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1533 93),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u42 Z2245 42),Z6861,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u113 Z2921 113),(R (R Z7635 u24 24) u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4146 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z5616,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6986 u28 28),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3051,(R (R Z7740 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3390,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1232 84),(R (R (R Z4758 u14 14) u72 72) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z6207,Z1962,Z1962⟩,⟨Z2645,(R Z7234 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z304,Z3653,Z304,Z304⟩,⟨Z1408,(R (R Z5096 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6769,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R (R Z7391 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3866,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2285,Z6884,Z2285,Z2285⟩,⟨(R u42 Z2965 42),(R Z7661 u24 24),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4169 u14 14) u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,Z5679,Z1830,Z1830⟩,⟨(R Z2482 u128 128),Z7011,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3092,(R (R Z7762 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z4811 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,Z6572,Z1983,Z1983⟩,⟨(R u84 Z2670 84),Z7257,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3708,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z5113 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,(R Z6820 u24 24),Z2198,Z2198⟩,⟨Z2828,Z7535,Z2828,Z2828⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z3903 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u128 128),(R (R Z5190 u14 14) u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2312 45),Z6911,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3003,(R Z7688 u28 28),Z3003,Z3003⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4187 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1849,Z5759,Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z7086,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7786 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3258 u128 128),Z7824,(R u65 Z20 65)⟩,⟨Z1147,Z4576,Z1147,Z1147⟩,⟨Z1869,Z5807,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3569,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1353,(R Z4847 u72 72),Z1353,Z1353⟩,⟨Z2040,Z6718,Z2040,Z2040⟩,⟨Z2748,Z7323,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3764,Z512,Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5135 u14 14) u78 78),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2232,Z6848,Z2232,Z2232⟩,⟨Z2873,(R (R Z7604 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4130 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1762 u106 106),Z5584,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 Z2358 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,(R Z7714 u28 28),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,(R Z4647 u103 103),Z1190,Z1190⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z7205,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3619,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,(R (R Z4882 u72 72) u103 103),Z1388,Z1388⟩,⟨Z2068,Z6750,Z2068,Z2068⟩,⟨Z2775,(R (R Z7361 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3828,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2251 12),Z6865,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2934 113),(R Z7643 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4151 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z5630 u103 103),Z1818,Z1818⟩,⟨Z2435,(R Z6990 u28 28),Z2435,Z2435⟩,⟨Z3060,Z7744,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1240 84),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1966,(R (R Z6292 u64 64) u128 128),Z1966,Z1966⟩,⟨(R Z2652 u20 20),(R Z7239 u28 28),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z323,Z3675,Z323,Z323⟩,⟨Z1412,(R (R Z5100 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u42 Z2147 42),Z6774,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2795,(R Z7489 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R Z5178 u14 14) u78 78),Z1606,Z1606⟩,⟨(R Z2293 u76 76),Z6898,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2983,(R Z7665 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z1065,(R (R Z4173 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1834,Z5699,Z1834,Z1834⟩,⟨(R u113 Z2507 113),Z7016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3099 u128 128),Z7771,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R (R Z4818 u72 72) u103 103),Z1327,Z1327⟩,⟨Z1990,(R (R Z6600 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u84 Z2674 84),Z7265,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2210,(R Z6829 u28 28),Z2210,Z2210⟩,⟨(R Z2837 u103 103),(R (R Z7551 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u84 Z924 84),(R Z3992 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2316 109),Z6915,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3007,(R Z7692 u28 28),Z3007,Z3007⟩⟩,⟨⟨Z1125,Z4356,Z1125,Z1125⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R Z7108 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),Z7798,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R (R Z7832 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),Z4588,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1879 45),(R Z5828 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z7150,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z218,Z3575,Z218,Z218⟩,⟨Z1357,(R Z4857 u72 72),Z1357,Z1357⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨Z2754,(R Z7335 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z522 12),Z3773,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2237,Z6853,Z2237,Z2237⟩,⟨Z2885,Z7612,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4135 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1774,(R Z5590 u103 103),Z1774,Z1774⟩,⟨(R u45 Z2383 45),(R Z6974 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,Z4716,Z1196,Z1196⟩,⟨Z1948,Z6012,Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z7219,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3635,Z292,Z292⟩,⟨Z1393,(R Z4903 u72 72),Z1393,Z1393⟩,⟨(R (R Z2079 u72 72) u103 103),Z6755,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2779,Z7370,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3854,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6871,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2947,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4156 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R (R Z2459 u16 16) u64 64),Z6994,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7748,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z1254,(R (R (R Z4767 u14 14) u72 72) u78 78),Z1254,Z1254⟩,⟨Z1970,(R (R Z6449 u24 24) u28 28),Z1970,Z1970⟩,⟨Z2660,(R Z7244 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u79 Z343 79),Z3682,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1444 84),(R (R Z5104 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u42 Z2156 42),Z6801,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2803,(R Z7505 u24 24),Z2803,Z2803⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3879,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5182 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2299 45),Z6903,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2993 u106 106),(R Z7670 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4178 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5713,Z1838,Z1838⟩,⟨(R u113 Z2511 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3104 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u28 28),(R Z4825 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2001,(R (R Z6628 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u113 Z2708 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,(R Z6835 u28 28),Z2214,Z2214⟩,⟨Z2841,(R (R Z7567 u24 24) u28 28),Z2841,Z2841⟩⟩,⟨⟨Z936,(R Z4011 u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2322 109),Z6925,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,(R Z7698 u28 28),Z3017,Z3017⟩⟩,⟨⟨Z1133,Z4475,Z1133,Z1133⟩,⟨Z1857,Z5782,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3202,Z7803,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R (R Z7841 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),Z4620,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),Z5853,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z4865 u72 72),Z1375,Z1375⟩,⟨Z2049,(R Z6736 u24 24),Z2049,Z2049⟩,⟨Z2764,(R Z7343 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z555 79),Z3795,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1527 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2241,Z6857,Z2241,Z2241⟩,⟨(R Z2891 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4140 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1791,Z5607,Z1791,Z1791⟩,⟨(R u45 Z2394 45),(R Z6982 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,Z7734,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R (R (R Z4754 u14 14) u72 72) u78 78),Z1200,Z1200⟩,⟨Z1954,(R (R Z6100 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2626,(R Z7230 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3644,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1401,(R (R Z5091 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6759,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2783,Z7378,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3859,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5163 u14 14) u78 78),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u12 Z2262 12),(R (R Z6877 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u42 Z2958 42),(R Z7655 u24 24),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4165 u14 14) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1826,Z5671,Z1826,Z1826⟩,⟨(R u80 Z2470 80),Z7002,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3082,Z7754,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z4804 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6541,Z1974,Z1974⟩,⟨Z2665,Z7249,Z2665,Z2665⟩⟩,⟨⟨Z360,Z3690,Z360,Z360⟩,⟨Z1452,(R (R Z5109 u14 14) u78 78),Z1452,Z1452⟩,⟨(R u42 Z2160 42),Z6813,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2817,Z7522,Z2817,Z2817⟩⟩,⟨⟨Z901,Z3883,Z901,Z901⟩,⟨(R u80 Z1640 80),(R (R Z5186 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2305 45),Z6907,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2997 u106 106),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z1095,(R (R Z4183 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1845,Z5724,Z1845,Z1845⟩,⟨(R u113 Z2515 113),(R Z7041 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7781 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z139,Z3539,Z139,Z139⟩,⟨Z1341,(R Z4835 u72 72),Z1341,Z1341⟩,⟨Z2031,Z6656,Z2031,Z2031⟩,⟨(R u113 Z2720 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3741,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1486 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2220,Z6839,Z2220,Z2220⟩,⟨(R Z2861 u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4019 u72 72) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u42 Z1730 42),Z5558,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2329,(R Z6948 u28 28),Z2329,Z2329⟩,⟨Z3028,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z1139,Z4503,Z1139,Z1139⟩,⟨Z1861,(R Z5790 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3208 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),Z7820,(R u1 Z8 1)⟩,⟨Z1144,Z4556,Z1144,Z1144⟩,⟨Z1866,Z5803,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7137,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3564,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1348,(R Z4840 u72 72),Z1348,Z1348⟩,⟨Z2037,(R (R Z6712 u64 64) u128 128),Z2037,Z2037⟩,⟨Z2743,(R (R Z7291 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3761,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,Z6845,Z2229,Z2229⟩,⟨Z2869,Z7597,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z969 84),(R Z4039 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1759 u106 106),Z5580,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6964,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3033,(R Z7710 u28 28),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1184,(R Z4640 u103 103),Z1184,Z1184⟩,⟨Z1936,Z5869,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z7182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z251,Z3616,Z251,Z251⟩,⟨(R Z1384 u28 28),(R Z4874 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2055,Z6745,Z2055,Z2055⟩,⟨Z2772,Z7353,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z569 12),Z3823,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1535 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R (R Z6862 u64 64) u128 128),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u113 Z2927 113),(R (R Z7636 u24 24) u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4147 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z5624,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2420 109),(R Z6987 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z7741,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1234 84),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1963,(R (R Z6229 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2649,(R Z7236 u24 24),Z2649,Z2649⟩⟩,⟨⟨Z307,Z3656,Z307,Z307⟩,⟨Z1409,(R (R Z5097 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2133 u106 106),Z6771,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2789,(R (R Z7394 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3868,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6889 u24 24),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2973,(R Z7662 u24 24),Z2973,Z2973⟩⟩,⟨⟨Z1042,(R (R Z4170 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R u49 Z2490 49),Z7013,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,(R (R Z7765 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z4812 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1984,Z6573,Z1984,Z1984⟩,⟨Z2671,Z7258,Z2671,Z2671⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3710,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R (R Z5114 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,(R Z6821 u24 24),Z2199,Z2199⟩,⟨Z2831,(R (R Z7545 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z3978 u14 14) u72 72) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5191 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2313 109),Z6912,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3004,(R Z7689 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4188 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,(R Z5764 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z7091,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3158,(R (R Z7790 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3259 u128 128),(R (R Z7826 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1148,Z4579,Z1148,Z1148⟩,⟨Z1870,Z5814,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3570,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1354,(R Z4848 u72 72),Z1354,Z1354⟩,⟨Z2041,(R Z6719 u24 24),Z2041,Z2041⟩,⟨Z2749,Z7326,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z515 12),Z3765,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1500,(R (R Z5136 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2233,Z6849,Z2233,Z2233⟩,⟨Z2876,Z7606,Z2876,Z2876⟩⟩,⟨⟨Z979,(R (R Z4131 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1763 u106 106),Z5585,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 Z2363 109),(R (R Z6971 u24 24) u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R Z4648 u103 103),Z1193,Z1193⟩,⟨Z1945,Z6000,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z7208,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1389,(R Z4899 u72 72),Z1389,Z1389⟩,⟨Z2070,(R Z6752 u24 24),Z2070,Z2070⟩,⟨Z2776,Z7362,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3829,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u12 Z2252 12),Z6867,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2939 113),(R Z7644 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4152 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R Z2456 u64 64),(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3066,Z7745,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R (R (R Z4764 u14 14) u72 72) u78 78),Z1242,Z1242⟩,⟨Z1967,(R (R Z6400 u64 64) u128 128),Z1967,Z1967⟩,⟨(R Z2653 u20 20),(R Z7240 u28 28),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z324 u15 15),Z3677,(R Z324 u15 15),(R Z324 u15 15)⟩,⟨Z1440,(R (R Z5101 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u42 Z2150 42),Z6776,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2796,Z7492,Z2796,Z2796⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3876,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5179 u14 14) u78 78),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6899,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2985,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4174 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5701,Z1835,Z1835⟩,⟨(R u113 Z2508 113),Z7017,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3100 u128 128),Z7772,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1328 u28 28),(R Z4822 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1996,Z6608,Z1996,Z1996⟩,⟨Z2675,Z7266,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z440 65),Z3719,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2211,(R Z6830 u28 28),Z2211,Z2211⟩,⟨(R Z2838 u103 103),Z7552,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z926,(R Z3996 u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2318 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R Z7695 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z1127,Z4364,Z1127,Z1127⟩,⟨Z1854,Z5777,Z1854,Z1854⟩,⟨(R u49 Z2525 49),(R Z7110 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),Z7799,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7834,(R u65 Z25 65)⟩,⟨(R Z1170 u24 24),(R Z4592 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5832 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R Z4859 u72 72),Z1358,Z1358⟩,⟨Z2045,Z6726,Z2045,Z2045⟩,⟨Z2757,(R Z7336 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z550 79),Z3774,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1505 29),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2238,Z6854,Z2238,Z2238⟩,⟨(R Z2887 u128 128),Z7613,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4136 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1786,(R Z5600 u103 103),Z1786,Z1786⟩,⟨(R u45 Z2384 45),(R Z6975 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3044,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,Z4727,Z1197,Z1197⟩,⟨Z1950,(R (R Z6025 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z7221,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3639,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1394,(R (R Z5088 u14 14) u78 78),Z1394,Z1394⟩,⟨(R (R Z2080 u72 72) u103 103),Z6756,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2780,Z7371,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3855,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1568 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6872,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z2950,(R Z7652 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1823,Z5667,Z1823,Z1823⟩,⟨(R (R Z2460 u16 16) u64 64),Z6995,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7749,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z4799 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1971,Z1971⟩,⟨(R u84 Z2661 84),(R Z7245 u28 28),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3684,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1446,(R (R Z5105 u14 14) u78 78),Z1446,Z1446⟩,⟨(R u42 Z2157 42),(R (R Z6805 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2806,(R Z7506 u24 24),Z2806,Z2806⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3880,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5183 u14 14) u78 78),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2301 45),Z6904,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R Z7671 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4179 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z5717 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7776,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,(R Z4827 u72 72),Z1335,Z1335⟩,⟨Z2002,Z6636,Z2002,Z2002⟩,⟨(R u113 Z2713 113),Z7272,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2215,(R Z6836 u28 28),Z2215,Z2215⟩,⟨Z2843,(R Z7570 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z953,(R Z4012 u72 72),Z953,Z953⟩,⟨Z1712,Z5518,Z1712,Z1712⟩,⟨(R u109 Z2323 109),Z6929,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R Z7699 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z1135,Z4476,Z1135,Z1135⟩,⟨Z1858,Z5783,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z7119 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3205 u128 128),Z7805,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R (R Z7842 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1175,(R Z4628 u103 103),Z1175,Z1175⟩,⟨(R Z1920 u103 103),Z5854,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R Z4866 u72 72),Z1380,Z1380⟩,⟨Z2050,(R Z6737 u28 28),Z2050,Z2050⟩,⟨Z2768,(R Z7344 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z556 79),Z3799,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1528 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,⟨(R Z2892 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4142 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1799,(R Z5609 u103 103),Z1799,Z1799⟩,⟨(R u45 Z2396 45),(R Z6983 u28 28),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3048,Z7735,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4755 u14 14) u72 72) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,(R (R Z6168 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2628,(R Z7231 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),Z3649,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1402,(R (R Z5092 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u45 Z2096 45),Z6762,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,(R (R Z7382 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3860,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2273,(R (R Z6880 u64 64) u128 128),Z2273,Z2273⟩,⟨Z2959,(R Z7658 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4166 u14 14) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1827,Z5674,Z1827,Z1827⟩,⟨(R u80 Z2474 80),Z7003,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3086,Z7756,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z4805 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨Z2666,Z7250,Z2666,Z2666⟩⟩,⟨⟨Z366,Z3691,Z366,Z366⟩,⟨(R u84 Z1454 84),(R (R Z5110 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u42 Z2162 42),(R (R Z6817 u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2818,Z7525,Z2818,Z2818⟩⟩,⟨⟨(R Z904 u20 20),Z3884,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1644 80),(R (R Z5187 u14 14) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2306 45),Z6908,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u106 106),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z1114,(R (R Z4184 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1846,(R Z5729 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7782,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨Z1343,(R Z4836 u72 72),Z1343,Z1343⟩,⟨Z2032,(R (R Z6672 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z7278,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3756,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1488 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2222,Z6840,Z2222,Z2222⟩,⟨(R (R Z2864 u24 24) u64 64),Z7589,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4020 u72 72) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,(R Z5562 u103 103),Z1735,Z1735⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6952,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3029,(R Z7705 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z1140,Z4520,Z1140,Z1140⟩,⟨Z1862,(R Z5791 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z7128,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3209,(R (R Z7814 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),(R (R Z7822 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1145,(R Z4559 u103 103),Z1145,Z1145⟩,⟨Z1867,Z5804,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z7138,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3566,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1349,(R (R Z4841 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2038,Z6714,Z2038,Z2038⟩,⟨Z2745,(R (R Z7292 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3762,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2230,Z6846,Z2230,Z2230⟩,⟨Z2870,Z7598,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z970 84),(R Z4047 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1760 u106 106),Z5581,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u45 Z2337 45),Z6965,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨Z1186,(R Z4644 u103 103),Z1186,Z1186⟩,⟨Z1937,Z5989,Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z260,Z3617,Z260,Z260⟩,⟨(R Z1385 u28 28),(R (R Z4879 u72 72) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2056,Z6746,Z2056,Z2056⟩,⟨Z2773,Z7354,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z574 12),Z3826,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1552 u78 78),(R (R Z5152 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2248,Z6863,Z2248,Z2248⟩,⟨(R u113 Z2928 113),(R (R Z7638 u24 24) u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4148 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,(R Z5628 u103 103),Z1815,Z1815⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6988 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3054,Z7742,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1236,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),Z1236,Z1236⟩,⟨Z1964,(R (R Z6231 u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2650 u20 20),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z310,Z3660,Z310,Z310⟩,⟨Z1410,(R (R Z5098 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u42 Z2138 42),Z6772,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2790,(R (R Z7396 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨Z830,Z3873,Z830,Z830⟩,⟨(R u93 Z1594 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6890 u28 28),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2976,(R Z7663 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4171 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5695,Z1832,Z1832⟩,⟨(R u49 Z2505 49),Z7014,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3094,Z7769,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R Z4814 u72 72),Z1304,Z1304⟩,⟨Z1987,Z6580,Z1987,Z1987⟩,⟨(R u84 Z2672 84),Z7259,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3713,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2203,(R Z6822 u24 24),Z2203,Z2203⟩,⟨(R Z2834 u103 103),Z7546,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z3979 u14 14) u72 72) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5192 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2314 109),Z6913,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,(R Z7690 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z1122,Z4332,Z1122,Z1122⟩,⟨Z1851,(R Z5765 u103 103),Z1851,Z1851⟩,⟨Z2522,(R Z7095 u24 24),Z2522,Z2522⟩,⟨Z3176,(R (R Z7796 u64 64) u128 128),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3260 u128 128),(R (R Z7829 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1161,Z4580,Z1161,Z1161⟩,⟨Z1871,Z5815,Z1871,Z1871⟩,⟨Z2574,Z7146,Z2574,Z2574⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3572,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,(R (R Z4851 u72 72) u103 103),Z1355,Z1355⟩,⟨Z2042,(R Z6720 u28 28),Z2042,Z2042⟩,⟨Z2750,(R (R Z7331 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z516 12),Z3767,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1501 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,Z6850,Z2235,Z2235⟩,⟨Z2878,Z7609,Z2878,Z2878⟩⟩,⟨⟨Z980,(R (R Z4132 u14 14) u78 78),Z980,Z980⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6972 u24 24),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3041,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,Z4683,Z1194,Z1194⟩,⟨Z1946,Z6001,Z1946,Z1946⟩,⟨(R u113 Z2612 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3632,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1390,(R Z4901 u72 72),Z1390,Z1390⟩,⟨Z2073,(R Z6753 u28 28),Z2073,Z2073⟩,⟨Z2777,Z7364,Z2777,Z2777⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3830,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u42 Z2254 42),(R (R Z6868 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2942,(R Z7645 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4154 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1820,Z5654,Z1820,Z1820⟩,⟨(R Z2457 u16 16),Z6992,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7746,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1245 84),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1968,(R Z6405 u28 28),Z1968,Z1968⟩,⟨(R Z2654 u20 20),(R Z7242 u28 28),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z325 u15 15),Z3679,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨(R u84 Z1441 84),(R (R Z5102 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u42 Z2151 42),(R (R Z6778 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2797,(R (R Z7501 u24 24) u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3877,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5180 u14 14) u78 78),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2297 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,(R Z7667 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4175 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5707,Z1836,Z1836⟩,⟨(R u113 Z2509 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3101 u128 128),Z7773,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1329 u28 28),(R Z4823 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1998,(R (R Z6625 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u49 Z2682 49),Z7267,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2212,(R Z6831 u28 28),Z2212,Z2212⟩,⟨(R Z2839 u103 103),(R (R Z7556 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z927,(R Z4003 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2319 109),(R Z6920 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1128,Z4418,Z1128,Z1128⟩,⟨Z1855,Z5778,Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R Z7111 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),Z7800,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R (R Z7836 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1171 u24 24),Z4608,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5833 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z7153,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z4860 u72 72) u103 103),Z1359,Z1359⟩,⟨Z2046,Z6729,Z2046,Z2046⟩,⟨Z2762,(R Z7341 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z551 79),Z3793,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1507 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2239,(R (R Z6855 u64 64) u128 128),Z2239,Z2239⟩,⟨(R Z2888 u128 128),(R (R Z7617 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4138 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,Z5605,Z1788,Z1788⟩,⟨(R u45 Z2385 45),(R Z6980 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3361,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,Z4732,Z1198,Z1198⟩,⟨Z1951,(R (R Z6028 u64 64) u128 128),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3641,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1395,(R (R Z5089 u14 14) u78 78),Z1395,Z1395⟩,⟨(R (R Z2081 u72 72) u103 103),Z6757,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2781,Z7374,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3857,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u12 Z2260 12),(R (R Z6873 u64 64) u128 128),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2953,(R Z7653 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1035 84),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,Z5668,Z1824,Z1824⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3080,Z7751,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R Z4800 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1972,Z1972⟩,⟨(R u84 Z2663 84),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z354,Z3688,Z354,Z354⟩,⟨(R u84 Z1448 84),(R (R Z5106 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u42 Z2158 42),Z6810,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2807,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z883,Z3881,Z883,Z883⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5184 u14 14) u78 78),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2302 45),(R Z6905 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2995 u106 106),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4180 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1843,Z5719,Z1843,Z1843⟩,⟨(R u113 Z2513 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7778,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,(R Z4828 u72 72),Z1336,Z1336⟩,⟨Z2003,(R (R Z6649 u64 64) u128 128),Z2003,Z2003⟩,⟨(R u113 Z2714 113),Z7273,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3735,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1484 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,(R Z6837 u28 28),Z2217,Z2217⟩,⟨Z2846,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z954,(R Z4015 u72 72),Z954,Z954⟩,⟨(R u42 Z1723 42),Z5527,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u109 Z2325 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,(R Z7701 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z1137,(R Z4483 u103 103),Z1137,Z1137⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z7120 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3206 u128 128),Z7806,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3327,(R (R Z7845 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1177,(R Z4636 u103 103),Z1177,Z1177⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z7176 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1381 u28 28),(R (R Z4868 u72 72) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2051,Z6738,Z2051,Z2051⟩,⟨Z2769,(R Z7345 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z557 79),Z3800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1530 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u42 Z2243 42),Z6859,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u49 Z2895 49),(R (R Z7633 u24 24) u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4143 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,Z5611,Z1811,Z1811⟩,⟨(R u109 Z2409 109),(R Z6984 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z7738,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1229,Z1229⟩,⟨Z1957,(R Z6189 u28 28),Z1957,Z1957⟩,⟨Z2633,(R Z7232 u24 24),Z2633,Z2633⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3651,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1406,(R (R Z5093 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2121 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z7383,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3861,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2274,(R (R Z6882 u64 64) u128 128),Z2274,Z2274⟩,⟨Z2961,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4167 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,Z5676,Z1828,Z1828⟩,⟨(R u80 Z2476 80),(R (R Z7008 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3087,Z7757,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z4809 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R (R Z6565 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u84 Z2667 84),Z7251,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3694,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u84 Z1457 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2189,(R (R Z6818 u24 24) u28 28),Z2189,Z2189⟩,⟨Z2820,(R (R Z7530 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z906 u20 20),Z3885,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1646 80),(R (R Z5188 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2308 45),Z6909,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4185 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5750,Z1847,Z1847⟩,⟨(R u113 Z2517 113),(R Z7056 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7784,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3542,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1344,(R Z4837 u72 72),Z1344,Z1344⟩,⟨Z2033,(R (R Z6688 u64 64) u128 128),Z2033,Z2033⟩,⟨Z2731,(R (R Z7282 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3758,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1489 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,⟨(R (R Z2865 u24 24) u64 64),Z7590,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z962,(R Z4027 u72 72),Z962,Z962⟩,⟨Z1750,(R Z5563 u103 103),Z1750,Z1750⟩,⟨(R u45 Z2331 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3030,(R Z7706 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z1141,(R Z4524 u103 103),Z1141,Z1141⟩,⟨Z1863,(R Z5792 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z7129,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3211,(R (R Z7816 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z7823,(R u65 Z19 65)⟩,⟨Z1146,(R Z4560 u103 103),Z1146,Z1146⟩,⟨Z1868,Z5806,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z7139,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3568,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1351,(R Z4846 u72 72),Z1351,Z1351⟩,⟨Z2039,Z6715,Z2039,Z2039⟩,⟨Z2746,(R (R Z7319 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3763,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1497 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2231,(R (R Z6847 u64 64) u128 128),Z2231,Z2231⟩,⟨Z2872,Z7603,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z971 84),(R Z4048 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,Z5582,Z1761,Z1761⟩,⟨(R u109 Z2357 109),Z6966,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,(R Z7712 u28 28),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R Z4646 u103 103),Z1187,Z1187⟩,⟨Z1940,Z5993,Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z7203 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3618,Z263,Z263⟩,⟨Z1386,(R (R Z4881 u72 72) u103 103),Z1386,Z1386⟩,⟨Z2067,(R (R Z6747 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2774,Z7356,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z580 12),Z3827,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,(R (R Z5153 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u12 Z2249 12),Z6864,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4150 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),(R Z5629 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6989 u28 28),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3055,Z7743,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1238 84),(R (R (R Z4762 u14 14) u72 72) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,(R (R Z6232 u64 64) u128 128),Z1965,Z1965⟩,⟨(R Z2651 u20 20),(R Z7238 u28 28),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z321 u15 15),Z3672,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1411,(R (R Z5099 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u42 Z2144 42),Z6773,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2792,(R (R Z7397 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6894,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2979,(R Z7664 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4172 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,Z5697,Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3098,Z7770,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z4817 u72 72),Z1307,Z1307⟩,⟨Z1989,(R (R Z6597 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u84 Z2673 84),(R (R Z7264 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z429,Z3715,Z429,Z429⟩,⟨(R u29 Z1471 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2209,Z2209⟩,⟨(R Z2836 u103 103),Z7549,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2315 109),Z6914,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,(R Z7691 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z1124,Z4336,Z1124,Z1124⟩,⟨Z1852,Z5774,Z1852,Z1852⟩,⟨(R u49 Z2523 49),(R (R Z7107 u24 24) u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),Z7797,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u128 128),(R (R Z7831 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1167,Z4584,Z1167,Z1167⟩,⟨(R u45 Z1873 45),Z5816,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,Z7149,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,(R Z4856 u72 72),Z1356,Z1356⟩,⟨Z2043,Z6723,Z2043,Z2043⟩,⟨Z2751,(R Z7334 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R u12 Z521 12),Z3769,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1502 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,Z6851,Z2236,Z2236⟩,⟨Z2882,(R (R Z7611 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z988,(R (R Z4134 u14 14) u78 78),Z988,Z988⟩,⟨Z1770,Z5589,Z1770,Z1770⟩,⟨Z2382,(R Z6973 u24 24),Z2382,Z2382⟩,⟨Z3042,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,Z4710,Z1195,Z1195⟩,⟨Z1947,Z6008,Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z7218,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3633,Z283,Z283⟩,⟨Z1391,(R Z4902 u72 72),Z1391,Z1391⟩,⟨(R (R Z2078 u72 72) u103 103),Z6754,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,(R (R Z7369 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3837,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6869,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2946,(R Z7646 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4155 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,(R Z5655 u103 103),Z1821,Z1821⟩,⟨(R (R Z2458 u16 16) u64 64),Z6993,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3076 u28 28),(R (R Z7747 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z87,Z87⟩,⟨(R Z1251 u72 72),(R (R (R Z4766 u14 14) u72 72) u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,(R (R Z6448 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2659,(R Z7243 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u79 Z340 79),Z3680,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1443,(R (R Z5103 u14 14) u78 78),Z1443,Z1443⟩,⟨(R u42 Z2152 42),Z6799,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2801,(R Z7503 u24 24),Z2801,Z2801⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3878,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5181 u14 14) u78 78),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2298 45),Z6901,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z7668 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4176 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u113 Z2510 113),Z7022,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3103 u128 128),Z7774,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1330 u28 28),(R Z4824 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1999,(R (R Z6627 u64 64) u128 128),Z1999,Z1999⟩,⟨Z2705,Z7268,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2213,(R Z6833 u28 28),Z2213,Z2213⟩,⟨Z2840,(R (R Z7566 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z934,(R Z4008 u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5505,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2320 109),(R Z6921 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R Z7697 u28 28),Z3012,Z3012⟩⟩,⟨⟨Z1131,Z4472,Z1131,Z1131⟩,⟨Z1856,Z5780,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z7116 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,(R (R Z7802 u64 64) u128 128),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R (R Z7839 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),Z4616,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5835 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z7154,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R Z4863 u72 72),Z1360,Z1360⟩,⟨Z2048,(R (R Z6730 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2763,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z554,Z3794,Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2240,Z6856,Z2240,Z2240⟩,⟨(R Z2890 u128 128),Z7618,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4139 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u45 Z2393 45),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3046,Z7733,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3370,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,(R (R (R Z4753 u14 14) u72 72) u78 78),Z1199,Z1199⟩,⟨Z1953,Z6033,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z7227 u24 24) u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3642,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,(R (R Z5090 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2083,Z6758,Z2083,Z2083⟩,⟨Z2782,(R (R Z7376 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3858,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u12 Z2261 12),Z6875,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2957,(R Z7654 u24 24),Z2957,Z2957⟩⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨(R u80 Z2468 80),Z7001,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3081,(R (R Z7753 u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R Z4801 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,Z6533,Z1973,Z1973⟩,⟨(R u84 Z2664 84),Z7248,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z357,Z3689,Z357,Z357⟩,⟨(R u84 Z1450 84),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u42 Z2159 42),Z6811,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2815,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z900,Z3882,Z900,Z900⟩,⟨(R u80 Z1638 80),(R (R Z5185 u14 14) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2303 45),(R Z6906 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2996 u106 106),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z1091,(R (R Z4182 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1844,Z5721,Z1844,Z1844⟩,⟨(R u113 Z2514 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7780,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,(R (R Z4830 u72 72) u103 103),Z1337,Z1337⟩,⟨Z2030,(R (R Z6652 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u113 Z2719 113),Z7275,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3738,Z459,Z459⟩,⟨(R u93 Z1485 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2219,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2219,Z2219⟩,⟨Z2852,(R Z7578 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R Z958 u20 20),(R Z4016 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u42 Z1729 42),Z5556,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6946,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3026,(R Z7703 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z1138,Z4491,Z1138,Z1138⟩,⟨Z1860,Z5788,Z1860,Z1860⟩,⟨(R u49 Z2532 49),(R Z7124 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3207 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R (R Z7848 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1180,(R Z4638 u103 103),Z1180,Z1180⟩,⟨Z1930,Z5857,Z1930,Z1930⟩,⟨(R u49 Z2589 49),(R Z7177 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3614,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1382 u28 28),(R Z4872 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2052,Z6739,Z2052,Z2052⟩,⟨Z2770,(R Z7347 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R Z562 u76 76),Z3809,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u42 Z2244 42),Z6860,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2916,(R (R Z7634 u24 24) u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4144 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),Z5612,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2411 109),(R Z6985 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,Z7739,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,(R (R (R Z4757 u14 14) u72 72) u78 78),Z1231,Z1231⟩,⟨Z1960,Z6205,Z1960,Z1960⟩,⟨Z2639,(R Z7233 u24 24),Z2639,Z2639⟩⟩,⟨⟨Z300,Z3652,Z300,Z300⟩,⟨Z1407,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2122 109),(R Z6767 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,(R (R Z7387 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3864,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2276,(R (R Z6883 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u42 Z2962 42),(R Z7660 u24 24),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4168 u14 14) u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1829,Z5677,Z1829,Z1829⟩,⟨(R u80 Z2479 80),Z7010,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3088,(R (R Z7758 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z4810 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1978,(R (R Z6568 u64 64) u128 128),Z1978,Z1978⟩,⟨(R u84 Z2669 84),(R (R Z7256 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z375 u16 16),Z3696,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z5112 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2197,(R Z6819 u24 24),Z2197,Z2197⟩,⟨Z2822,Z7533,Z2822,Z2822⟩⟩,⟨⟨(R Z907 u20 20),Z3886,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1649 80),(R (R Z5189 u14 14) u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2310 45),Z6910,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3002,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4186 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,(R Z5753 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2518 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7785,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3543,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1345,(R Z4838 u72 72),Z1345,Z1345⟩,⟨Z2034,(R (R Z6700 u64 64) u128 128),Z2034,Z2034⟩,⟨Z2734,(R (R Z7286 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3759,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2224,Z6842,Z2224,Z2224⟩,⟨(R (R Z2866 u24 24) u64 64),Z7591,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4036 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,(R Z5564 u103 103),Z1751,Z1751⟩,⟨(R u45 Z2332 45),(R Z6960 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3031,(R Z7707 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z1142,Z4532,Z1142,Z1142⟩,⟨Z1864,(R Z5795 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z7131,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3232 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33446 ok33446)
