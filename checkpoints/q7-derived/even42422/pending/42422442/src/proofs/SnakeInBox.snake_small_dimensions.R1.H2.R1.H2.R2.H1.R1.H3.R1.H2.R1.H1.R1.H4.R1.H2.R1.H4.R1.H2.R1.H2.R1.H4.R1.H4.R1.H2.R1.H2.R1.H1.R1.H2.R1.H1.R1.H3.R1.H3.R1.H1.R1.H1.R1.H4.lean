import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677319203) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 6420241643651337650206) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 16845930564) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 130852890460196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9740205152083657170948) (lf 878300894926897196) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 738665108900970504) (lf 5839167571) (lf 5839167571)) (node (lf 206716105719864) (lf 8707755023276515573828) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 17044108140551) (lf 98966247473176) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416622761) (lf 138005084799003) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 891790796242812942) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 1130512368188047382) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 11006148640) (lf 15906676901) (lf 15906676901)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1597518) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 7527082316872943042590) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 16846028880) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919785) (lf 8560172046994641551398) (lf 17248919785) (lf 17248919785))) (node (node (lf 13624254603) (lf 107214061289518) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1135001672419541036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 936823494652854280) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 1153035867104346182) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429708439) (lf 10603839518) (lf 14429708439) (lf 14429708439)) (node (lf 11584834534455200006170) (lf 1130534357481406472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348640) (lf 1044913185855242254) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506485)) (node (node (lf 125906229469349) (lf 16912449614) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 17180131355) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 140749836845088) (lf 16040927463) (lf 16040927463)) (lf 3228009))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 963857187447930910) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130537662458789992) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1071957873766367280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43432789794823) (lf 963877535526600768) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 8265006135112823734324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 8707745983091911983112) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 95669054717996) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 1130533258238197772) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 9003056021156922195982) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 96218610196615) (lf 6641584554839210524696) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 1130511269750145062) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241449) (lf 16375513120) (lf 15638241449) (lf 15638241449)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 107212987596830) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 8264952085320225423400) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 666607514862911496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980596) (lf 2097200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 1135019269370642508) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 1135012667535818816) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2056395) (lf 9002650696090946486284) (lf 2056395) (lf 2056395)) (lf 3408153)) (node (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1130537656418992142) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 6789140491931134230550) (lf 7852597349) (lf 7852597349)) (lf 3244369)) (node (node (lf 57728185999399) (lf 810731501045317656) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 138004547862576) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590604) (lf 1098968476816900132) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 7527046288075924013086) (lf 128105521160357) (lf 128105521160357)) (node (lf 936859236700815496) (lf 1130537660042870852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927759) (lf 9003056033251550101540) (lf 7449927759) (lf 7449927759))) (node (node (lf 110511187370117) (lf 900814488306475052) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308936883) (lf 783720898799976492) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 1153035866970128452) (lf 2056427) (lf 2056427))) (node (node (lf 10268893331) (lf 10201186328) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 137997836353544) (lf 12416524441) (lf 12416524441)) (node (lf 6376054863) (lf 738668407435853838) (lf 6376054863) (lf 6376054863)) (lf 3440941)) (node (node (lf 1466531) (lf 13422461000) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 1130534358420930582) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 936839987327189024) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993))) (node (node (node (lf 872488965) (lf 14362001443) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 7527136360068471586846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 1130537660848177232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462198504) (lf 127554489745446) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1155085) (lf 900827139937992756) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 864786791604420654) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 1098953083654111240) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640521278) (lf 135253218738246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768341) (lf 138549069316126) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056381) (lf 1130481581190922252) (lf 2056381) (lf 2056381)) (node (lf 141302345490641) (lf 101164599672846) (lf 141302345490641) (lf 141302345490641)) (lf 3350935)) (node (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021381) (lf 1130504672546062372) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 1044942872669356064) (lf 16577847527) (lf 16577847527)) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1008889885857701912) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 7084324435803647606824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 1130537662727225452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 1044942872669356080) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938911371) (lf 918844288233209928) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308711) (lf 918833285265195060) (lf 12819308711) (lf 12819308711)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 17181818990) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 112161729380396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 140754333827084) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 1153055654555844622) (lf 1925351) (lf 1925351)) (lf 3342663)) (node (node (lf 15503581351) (lf 7084324427007554584600) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1130531060959739942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1099008059235991584) (lf 7449976939) (lf 7449976939)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1135014319085289502) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 8265006128515753967656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 82472499068936) (lf 53331750412365) (lf 53331750412365)) (node (lf 974951) (lf 107764488110136) (lf 974951) (lf 974951))) (node (node (lf 46732801122323) (lf 138551552344142) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 1008916274136907848) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9395634188) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 104464276177038) (lf 109963242962996) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575599) (lf 1130494775867523092) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 8560117995003019984918) (lf 7315693637) (lf 7315693637)) (lf 3391829)) (node (node (lf 57727649128485) (lf 7896071238244798824472) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 17181925424) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 101166076067876) (lf 15906726061) (lf 15906726061)) (lf 107213658325027)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 6641611579735509680158) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044949476249731208) (lf 13288128539) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 891803990382477350) (lf 16040911023) (lf 16040911023))) (node (node (lf 900803497552822404) (lf 1135001675037114412) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 8264952087519248678956) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879364) (lf 747672308155727880) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1711436585662906428) (lf 134153572876356) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288604825) (lf 1130504670667014152) (lf 106115288604825) (lf 106115288604825)) (node (lf 6375989279) (lf 747675606690611214) (lf 6375989279) (lf 6375989279)) (lf 3178801)) (node (node (lf 55528894341157) (lf 13690847308) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 138001997414432) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 114354578391072) (lf 7047274567) (lf 7047274567)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8265006123018195828766) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 16846258284) (lf 130306155323595) (lf 130306155323595)) (node (lf 140753327947984) (lf 17181229094) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 11610988683) (lf 1008905279020490804) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 918829986730311726) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 101164197019656) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050817) (lf 129756331606096) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301641) (lf 105564391079976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1130494775330652172) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 108861181181966) (lf 140752589668572) (lf 140752589668572)) (lf 3473729)) (node (node (lf 8412526037914533249156) (lf 6420178589958019465240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1130531060825522212) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1071965570347876384) (lf 16577781927) (lf 16577781927)) (lf 3211631))) (node (node (node (lf 2617319431) (lf 810734798842003486) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 7084333443002902364200) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 140754334629998) (lf 52232238784583) (lf 52232238784583)) (node (lf 68727329300533) (lf 1044949469739221040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95667109314694) (lf 112155421147203) (lf 95667109314694) (lf 95667109314694)) (node (lf 16577405079) (lf 9298167918430513791028) (lf 16577405079) (lf 16577405079)) (node (lf 1810643) (lf 8707800026287440527368) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 101165338624136) (lf 123156845821996) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091061) (lf 137998239137806) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9932374036) (lf 1990891) (lf 1990891)) (lf 3440973)) (node (node (lf 26940786663461) (lf 7084333434206809341976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789314) (lf 1130538757541249062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 900827139132686376) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 900812290088566824) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791076940) (lf 882780298318970888) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16577781975) (lf 9002947957855609290808) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 138551552344148) (lf 12147925139) (lf 12147925139)) (node (lf 31339638497305) (lf 1135019264605536332) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 114358605185036) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 999903581552427150) (lf 117659824472116) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 1130512368053829652) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 8560226081394077073430) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 31339370061833) (lf 83568521494552) (lf 31339370061833) (lf 31339370061833)) (node (lf 12101532530700077006856) (lf 1130531062167699512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980484325) (lf 7305793448880598712356) (lf 16980484325) (lf 16980484325)) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 13691543628) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 783713202218582046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 1130534361642156102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960209) (lf 1098969576328527910) (lf 16040960209) (lf 16040960209))) (node (node (lf 900812294652502148) (lf 900815593925050414) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64325255864341) (lf 900814488709169196) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 9002758780282980319240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304224719037) (lf 1153051260133146692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671546515) (lf 98966650126366) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 9127026696) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 828740400520232974) (lf 14967038111) (lf 14967038111)) (lf 3195187)) (node (node (lf 88255274414891845003001860) (lf 138552156323916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 138004279394336) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 17180262432) (lf 7449927719) (lf 7449927719)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 918821191039942686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 2097179) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 936849882931986480) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758734477) (lf 918841539252813888) (lf 13758734477) (lf 13758734477)) (node (lf 6936804533563976614036) (lf 1135002771931119662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 7305793433487435923464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 17181573200) (lf 3187075) (lf 3187075))) (node (node (lf 31338296188937) (lf 11274977320) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362575925) (lf 1130512367516958732) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 129751902421006) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 711652309242986520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1130538757407031332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 140751447654432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342703))) (node (node (node (lf 4764852231) (lf 918821190502998046) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 7084360464600666636328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 639585916024897544) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908754148) (lf 15838576688) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3422740499) (lf 963882476215304259) (lf 3422740499) (lf 3422740499)) (node (lf 16577454247) (lf 105558754050112) (lf 16577454247) (lf 16577454247)) (node (lf 1827019) (lf 129751499767816) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 14765162636) (lf 109962840309806) (lf 14765162636) (lf 14765162636)) (node (lf 1564735) (lf 1130517865209397262) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819)) (lf 3408207)) (node (node (lf 31339370061863) (lf 7895990173451506008088) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575395639430) (lf 138001997414448) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 828752495148138532) (lf 68726792478765) (lf 68726792478765)) (lf 3539325))) (node (node (node (lf 9740061028098481635332) (lf 1135014319756378152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11215908654132681343016) (lf 918826688598081576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206733) (lf 1044909887320227848) (lf 15101206733) (lf 15101206733)) (node (lf 7986815033) (lf 1153055657374416952) (lf 7986815033) (lf 7986815033))) (node (node (lf 12147925125) (lf 86871619387416) (lf 12147925125) (lf 12147925125)) (node (lf 4362543145) (lf 9298122895628379537484) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 82472901722126) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 53330676293657) (lf 112163071557696) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568160) (lf 1130533258775068692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 9003056025554968707094) (lf 15638241477) (lf 15638241477)) (lf 3359067)) (node (node (lf 89464347826477860678582308) (lf 9298122867041077215256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107132035271) (lf 1130538758749208632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484269) (lf 8560181053094384680996) (lf 16980484269) (lf 16980484269)) (lf 13087604776))))) (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 6641602572536254922782) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1130531062973005892) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 134151425392676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92919001325703) (lf 864785697394393132) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920812058490978322) (lf 7379481350381815316524) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7718215763) (lf 6789140484234552836104) (lf 7718215763) (lf 7718215763)) (node (lf 206715971502136) (lf 114362363281476) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 1130480481410842632) (lf 12416622745) (lf 12416622745)) (node (lf 6510338127) (lf 936826793187606542) (lf 6510338127) (lf 6510338127)) (lf 3326247)) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 16845553686) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1044925280483049504) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1335380) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 810734799580200990) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 1130531063778312272) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 108862791794726) (lf 15906709713) (lf 15906709713))) (node (node (lf 11476787339) (lf 95663149309998) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 7527082325669036064814) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672326) (lf 9127198728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9335178535360133824700) (lf 127556637229126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642887) (lf 10603888670) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 1130537656016338952) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 1071934784022118414) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359035)) (node (node (lf 125905424130181) (lf 14362001492) (lf 125905424130181) (lf 125905424130181)) (node (lf 42336097181701) (lf 17181925408) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 891820483057057824) (lf 16577798375) (lf 16577798375)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 864774695835664408) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1134993975838146590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 1130538761970434152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1098979471933243440) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 1135012670153392192) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 9298023803242437673012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 9002893888271801679880) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 17181769832) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 98967589650476) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 1130534357749841932) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 9003083042754686468110) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 127005338443943) (lf 7084306412609045069848) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834057990151) (lf 1130512369261789222) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638012073) (lf 16509747232) (lf 15638012073) (lf 15638012073)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 963857187447791646) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 9297969753449839362088) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 6789068426640514777096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908639412) (lf 1099005860212703280) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12013723795) (lf 13086916686) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 918844280381472840) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126021967398977738) (lf 6789140486433576091660) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3424537)) (node (node (lf 18144022421519) (lf 123156980039726) (lf 18144022421519) (lf 18144022421519)) (node (lf 516143) (lf 1130538755930636302) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 90170020102166) (lf 7047258181) (lf 7047258181)) (lf 3277139)) (node (node (lf 57727112241161) (lf 7527136356769936703512) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 138004682096688) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429720636300764741676) (lf 140748494602276) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 13087703092) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 774706002561171486) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 1130538759554515012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449731119) (lf 1153055656032239652) (lf 7449731119) (lf 7449731119))) (node (node (lf 110512261111941) (lf 918828892922937388) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466515) (lf 9297942734051098345516) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 8781388844198808289288) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 127556503011396) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 10201235480) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703145) (lf 1130493675550572552) (lf 106115288703145) (lf 106115288703145)) (node (lf 778327) (lf 6789140487533087719438) (lf 778327) (lf 778327)) (lf 3457325)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 137999715434528) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 1044926379994693664) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 864777995108745246) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1130538760359821392) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723298000) (lf 129753513033766) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217674757) (lf 107214463942708) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 140746615554056) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014103650366) (lf 17181491270) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 13745439023113) (lf 94569274638376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 1130484879725854732) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 9002839848374808018958) (lf 141302345474257) (lf 141302345474257)) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1130511269615927332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 936857579513495584) (lf 16040911047) (lf 16040911047)) (lf 3244397))) (node (node (node (lf 1105927) (lf 1134990677303123992) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7379472340983537303592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 140754334613612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 13288128560) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938911367) (lf 109962102161480) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454265) (lf 918833285667848244) (lf 16577454265) (lf 16577454265)) (node (lf 680011) (lf 8707754990291166740488) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 135256305746036) (lf 3547567) (lf 3547567))) (node (node (lf 84122707067016) (lf 11543363628) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980123837) (lf 137998239006734) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 6789077440436839301140) (lf 1990887) (lf 1990887)) (lf 3408201)) (node (node (lf 15503515783) (lf 7527046284777389129752) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1130533259983028262) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 140753863868448) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 9298023796645367906344) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 738665108095631368) (lf 53331750412361) (lf 53331750412361)) (node (lf 974935) (lf 1153029269094957112) (lf 974935) (lf 974935))) (node (node (lf 46732801155093) (lf 117653516222531) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 1135017065582329928) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 8707691942095406694412) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 122056462221454) (lf 112162266251316) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575583) (lf 137998641790996) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 9002839852772854530070) (lf 7315693605) (lf 7315693605)) (lf 3424597)) (node (node (lf 31338833158153) (lf 9298023787849274884120) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1130511270958104632) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 8560118002699601379364) (lf 139104127639757) (lf 139104127639757)) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 7084333437505344225310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 16845946950) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 936839987327270950) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 900812293645844612) (lf 878300895061114926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412517) (lf 9297969755648862617644) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200348022960848916) (lf 6789149491433807593480) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1711436585126035516) (lf 17181474884) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 864792845361676440) (lf 1130511267736879112) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778271) (lf 91268994875406) (lf 778271) (lf 778271)) (lf 3211569)) (node (node (lf 55528357404677) (lf 13690896460) (lf 55528357404677) (lf 55528357404677)) (node (lf 614467) (lf 138002668584992) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 393248) (lf 7047274535) (lf 7047274535)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 9298023791147809767454) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1153052357631524902) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 1135006073083625524) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 918829987132964910) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 8560117987306438590472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224555201) (lf 130855843250256) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 18143619751945) (lf 109962437656616) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056371) (lf 137998104920076) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 114358739402766) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)) (node (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1130533259848810532) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 13959299104) (lf 15503777959) (lf 15503777959)) (lf 3244399))) (node (node (node (lf 4764803079) (lf 878300893987373086) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 7379481348182792060968) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 1130538762775740532) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 1062963868517138480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95668115988618) (lf 112163272900684) (lf 95668115988618) (lf 95668115988618)) (node (lf 12013854871) (lf 918839882334961728) (lf 12013854871) (lf 12013854871)) (node (lf 1810635) (lf 8781587002582412951560) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 253979) (lf 138550008840236) (lf 253979) (lf 253979)) (node (lf 1548461) (lf 1130504671069667342) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 828743699055116308) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 31338833174565) (lf 7527055291976643887128) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 140754334040102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 918841537642201128) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 8265042157312772997160) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791060552) (lf 891787497707929608) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805928259798) (lf 1153035866164822072) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10268876933) (lf 1135024762163740739) (lf 10268876933) (lf 10268876933)) (node (lf 3825639465) (lf 963882476215369804) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 129751768203276) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 35736342749209) (lf 123157382692916) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 1130517865612050452) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304034852) (lf 127553416003606) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408215)) (node (node (lf 57728186064937) (lf 963853888912998424) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614661) (lf 1130533261190987832) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 107763145932836) (lf 15906676941) (lf 15906676941)) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 13690830915) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8264925058224903012382) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 140748628820006) (lf 17248936169) (lf 17248936169))) (node (node (lf 1006739467) (lf 900827139535339566) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 9298059827641410191404) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1153012773199069192) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 114362497499206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 16845438984) (lf 516139) (lf 516139)) (node (lf 123160269340830) (lf 891790796242944014) (lf 123160269340830) (lf 123160269340830)) (lf 3375413)) (node (node (lf 99517413531813) (lf 688206) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 138004547862560) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 891813885987192864) (lf 7986798663) (lf 7986798663)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 711652308504789016) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 9298077834343338311710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 2097403) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 12348489776) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 107215269249088) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 7527136372163099492404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 7674728314962298044424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 8707908152260916215888) (lf 3195139) (lf 3195139))) (node (node (lf 10330428900450345598996) (lf 117659019165736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362575917) (lf 1130517865075179532) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 130851414065166) (lf 876647) (lf 876647)) (lf 3195205)) (node (node (lf 10847144904496058220550) (lf 711652309645639704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 140754334023716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 15570108448) (lf 15638257865) (lf 15638257865)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 918841536971112478) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 7379508369780556333096) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556239) (lf 6124958618387998687240) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135041812513980596) (lf 15972810800) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570224147) (lf 963882483530252364) (lf 5570224147) (lf 5570224147)) (node (lf 16577257623) (lf 963875879145553984) (lf 16577257623) (lf 16577257623)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)) (lf 3244303)) (node (node (lf 14765490324) (lf 112161863598126) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 1130531059349127182) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359)) (node (node (lf 26940786663433) (lf 9297942723055982067736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 138002668585008) (lf 1646665) (lf 1646665)) (node (lf 59930564993069) (lf 891802890870849572) (lf 59930564993069) (lf 59930564993069)) (lf 3359103))) (node (node (node (lf 9740205143286557491204) (lf 783720896249823267) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369121227842879528) (lf 9298077839840896450600) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101206729) (lf 1062924286098145288) (lf 15101206729) (lf 15101206729)) (node (lf 7852597305) (lf 7674737355146901635140) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 92369177608216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 138546787287118) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 8559964868217642598414) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 303139) (lf 12885540928) (lf 303139) (lf 303139)) (node (lf 11806208975238779502624) (lf 1130534358286712852) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638241445) (lf 747687700647411744) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 101716168335525) (lf 6420223629252828135454) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1130512371275055172) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 114360215797796) (lf 15906480301) (lf 15906480301)) (lf 11544059948))))) (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 7084324430306089467934) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 1130533261996294212) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 135250937036836) (lf 1957999) (lf 1957999))) (node (node (lf 110511187370119) (lf 878307491996762156) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482931) (lf 7527055302971760164908) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 7305649318299359805448) (lf 5704933395) (lf 5704933395)) (node (lf 2072827) (lf 8560226106682844512324) (lf 2072827) (lf 2072827))) (node (node (lf 10256777027746147745798) (lf 109961363914776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526441) (lf 1130481580922486792) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 1062927584633028622) (lf 794719) (lf 794719)) (lf 3457321)) (node (node (lf 1368227) (lf 112163608428616) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1130531059885998102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1098968476816801824) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 688195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 810734799982854174) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1130533262801600592) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248919761) (lf 8560226090190170095654) (lf 17248919761) (lf 17248919761))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 7527136368864564609070) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 1044909887320358920) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986864191) (lf 129755660517446) (lf 7986864191) (lf 7986864191))) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1130538755527983112) (lf 1548467) (lf 1548467)) (node (lf 1585320401457250336) (lf 1098956382188994574) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803)) (node (node (lf 99517413499013) (lf 15033172052) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1130494776941264932) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 936856480001851424) (lf 15638257863) (lf 15638257863)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 918817891968114712) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 6420241649148895789096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 140754334580840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566579) (lf 140749836845104) (lf 8389566579) (lf 8389566579))) (node (node (lf 9961593105863866925062) (lf 1135012667535679552) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416606375) (lf 900818887158333492) (lf 12416606375) (lf 12416606375)) (node (lf 761883) (lf 7674737322161552801800) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479))) (node (node (lf 101715094462601) (lf 105564659515436) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 1153052356020912142) (lf 1876163) (lf 1876163)) (lf 3227975)) (node (node (lf 11342766215) (lf 756688305516773400) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 1130517866820010022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 2097184) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1134996726899245086) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 7527136365566029725736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 140753461166128) (lf 2023543) (lf 2023543))) (node (node (lf 945853788350218387) (lf 117660831105102) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107989974287171734) (lf 918844280784126024) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 138550143057966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516127) (lf 140754333843470) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 8560036930209727168534) (lf 7047258149) (lf 7047258149)) (lf 3293523)) (node (node (lf 31339370061861) (lf 864774696573861912) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453641) (lf 138005084799024) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 7231952429390097743908) (lf 16980484331) (lf 16980484331)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 774706002963824670) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 140754334285892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 828753594659766310) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 110512261243017) (lf 918841537910636588) (lf 110512261243017) (lf 110512261243017)) (node (lf 1990835) (lf 7527082324569524437036) (lf 1990835) (lf 1990835)) (node (lf 1089988771729391762) (lf 9002749773083725561864) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1711436585663037532) (lf 129755526299716) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 1130494775062216712) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 90169483231246) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 29140078370853) (lf 123158724870216) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 137999849668640) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 1071947978161569824) (lf 7449944167) (lf 7449944167)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 864777995511398430) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 140754334384208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753462198480) (lf 130853024677926) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9887797121270128132100) (lf 107214463991860) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 9298023799943902789678) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 7231952413996934955016) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720439936224313406) (lf 8707908146763358076998) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 18143619768329) (lf 95668786282536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564843) (lf 137998104789004) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 107761669537806) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193)) (node (node (lf 8412526040113757855906) (lf 138553498501216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 1130512369127571492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 13288128544) (lf 16040911015) (lf 16040911015)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 774711500119310376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 1130537662861443182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566517) (lf 1044943972181000240) (lf 8389566517) (lf 8389566517))) (node (node (lf 783713206178758790) (lf 109964249645128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416508055) (lf 1135006070466002996) (lf 12416508055) (lf 12416508055)) (node (lf 12765570287955020955674) (lf 114358336749576) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761))) (node (node (lf 101165338640532) (lf 11543412780) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 1130493675953225742) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 82473304375316) (lf 1892547) (lf 1892547)) (lf 3375437)) (node (node (lf 8486285992611741450374) (lf 774702704026288152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 1130534359494672422) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 747687701318516772) (lf 15906726091) (lf 15906726091)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 878296496611885096) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7527172394363048755240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 747672307484590088) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 108863999754296) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876947) (lf 123151745450051) (lf 10268876947) (lf 10268876947)) (node (lf 35737953542169) (lf 8265105225299742343240) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 1153022669072302092) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 122058542669974) (lf 12080234548) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564847) (lf 1130504671472320532) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549)) (lf 3473749)) (node (node (lf 57728185999397) (lf 918817892102406168) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1130512370469748792) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 8707691955289546227748) (lf 139104127639725) (lf 139104127639725)) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 7527055295275178770462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 1130531063107223622) (lf 15772262603) (lf 15772262603)) (node (lf 16040960233) (lf 11140464678) (lf 16040960233) (lf 16040960233))) (node (node (lf 7379454317793297612932) (lf 864786790262095907) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339638464533) (lf 8265006130714777223212) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 91268592222216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088509751603462204) (lf 8707908145663846449220) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118207768879239) (lf 94568603549726) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 1130512367248523272) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 8560036925811680657422) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 88255274414894044227608610) (lf 117661435084876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 262171) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 130849266073632) (lf 7986864231) (lf 7986864231)) (lf 3195235))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 900806792127774750) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 16846323828) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 882806686598234160) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988677) (lf 1135006070465912884) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025301) (lf 9298077843139431333934) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 9002839845076273135624) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248821441) (lf 134154378182736) (lf 17248821441) (lf 17248821441))) (node (node (lf 31338296188949) (lf 112161460944936) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056363) (lf 1130504670935449612) (lf 2056363) (lf 2056363)) (node (lf 140752589668560) (lf 9002947934765865107470) (lf 140752589668560) (lf 140752589668560)) (lf 3522881)) (node (node (lf 1368103) (lf 7084261376612771282968) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 1130534359360454692) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 1044949469739221024) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 783718699374067752) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 140754334679156) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576181) (lf 140751447654448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95668115988614) (lf 112155823800387) (lf 95668115988614) (lf 95668115988614)) (node (lf 16577355943) (lf 918839882737614912) (lf 16577355943) (lf 16577355943)) (node (lf 2056413) (lf 1153035862943596552) (lf 2056413) (lf 2056413)) (lf 3195149)) (node (node (lf 12684796045) (lf 98967723868206) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 1130511268139532302) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 101165002326036) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 22542605918217) (lf 783709903281045528) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 138001057775664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 9002758795676143108132) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 1122313) (lf 107213658636328) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 9298059825442386935848) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556937) (lf 936823494652723208) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913385) (lf 127555697705016) (lf 7986913385) (lf 7986913385))) (node (node (lf 12147957909) (lf 1135024766928781398) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 1008918473160163404) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 134149814779916) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953509409) (lf 16845537300) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906709733) (lf 129752439291926) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 57727649128457) (lf 1134990677303214104) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 1130534360702631992) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 8560172045895129923620) (lf 15906676909) (lf 15906676909)) (lf 13087522846)))) (node (node (node (node (lf 1335435) (lf 13691805772) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 1130538759688732742) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927441) (lf 8560118003799113007142) (lf 16040927441) (lf 16040927441))) (node (node (lf 9597722763) (lf 918829992434565166) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 9298077842039919706156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 828737101985349640) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 8560226107782356140102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 109961766567966) (lf 14429642899) (lf 14429642899)) (node (lf 516123) (lf 1130531058946473992) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 936826793187737614) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 125905692598437) (lf 14362001486) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 138004682096672) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 12348489760) (lf 7986798631) (lf 7986798631)) (lf 3178857))) (node (node (node (lf 13221568645) (lf 783709901133471768) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 963857187447881758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1130533264412213352) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 1044936275599491120) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 105564055699520) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 864790089736650804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 1153049061915164752) (lf 3219847) (lf 3219847))) (node (node (lf 10330428896601853558792) (lf 123156577386536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389140541) (lf 16845471756) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 134149948997646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 10847144907794593103878) (lf 7895918115857467949080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878448541828) (lf 137999849750566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257833) (lf 15838576672) (lf 15638257833) (lf 15638257833)) (lf 3252619))) (node (node (node (lf 4764917767) (lf 107212987547678) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 7527082322370501181480) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 639585917098639368) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554908754100) (lf 16375513136) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10134659219) (lf 1008918473160097859) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 1008911876090347584) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1728715) (lf 17180983304) (lf 1728715) (lf 1728715)) (lf 3211543)) (node (node (lf 14765490316) (lf 11677581358) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 1130533258372415502) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 828744798566613014) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 57727649128487) (lf 7084360455804573614104) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453701) (lf 2056240) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162339885) (lf 11006246948) (lf 59930162339885) (lf 59930162339885)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 878297596391964716) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474381430824) (lf 1134999473396236328) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123159329734856) (lf 1071931485487104008) (lf 123159329734856) (lf 123159329734856)) (node (lf 206716105818216) (lf 108864805060676) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 1135024762163740750) (lf 3825541145) (lf 3825541145)) (node (lf 2072797) (lf 78068547059726) (lf 2072797) (lf 2072797)) (lf 3227943)) (node (node (lf 319523) (lf 12885590080) (lf 319523) (lf 319523)) (node (lf 11806208975238511067168) (lf 1130537656821645332) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443613413) (lf 90163174998048) (lf 16443613413) (lf 16443613413)) (lf 3440987)) (node (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1130517868833275972) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 127554355527716) (lf 139104127590605) (lf 139104127590605)) (lf 11543273516))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 7379472335485979164702) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249747652) (lf 1130534361507938372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960527) (lf 17181212708) (lf 7449960527) (lf 7449960527))) (node (node (lf 110512261111943) (lf 900814494413422636) (lf 110512261111943) (lf 110512261111943)) (node (lf 12148170899) (lf 783720898397323308) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 90169080578056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056435) (lf 8707800059272789360708) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 112160387203096) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 1130484879457419272) (lf 12953526425) (lf 12953526425)) (node (lf 6510338079) (lf 1071934784021987342) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 1400995) (lf 13422411848) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1130533258909286422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 91262686642208) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1130534362313244752) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248886993) (lf 1153035864956862502) (lf 17248886993) (lf 17248886993))) (node (node (lf 909820592747806859) (lf 864790095440904244) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 864786791201767470) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 1071931485487235080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 210014640652382) (lf 130855172161606) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 140754333794312) (lf 1548459) (lf 1548459)) (node (lf 1585320401323032608) (lf 140747018207246) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522875)) (node (node (lf 125906229502117) (lf 16912449620) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 137999715532836) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 13153894432) (lf 15638257831) (lf 15638257831)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 963853888912908312) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 6641602578033813061672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 1130534364192292972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 13153894448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961593105864873598982) (lf 918844286085726280) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416606359) (lf 9298059832039456702516) (lf 12416606359) (lf 12416606359)) (node (lf 778323) (lf 108860778528776) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 17181802604) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 109962706092076) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 1130538755796418572) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 9076897040647423164430) (lf 1876131) (lf 1876131)) (lf 3293511)) (node (node (lf 11745419399) (lf 6420241640352802766872) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 16845684774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1099005860212703264) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 1134993975838007326) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 864783492666884136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 6789077433839769534472) (lf 44535523156041) (lf 44535523156041)) (node (lf 974963) (lf 140753863868464) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 138546787237955) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 1135017065582280776) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321749) (lf 828739301008605196) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 86441664369572614550798350) (lf 105565196386356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1581247) (lf 1130493676355878932) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 101165136543766) (lf 7852630117) (lf 7852630117)) (lf 3375445)) (node (node (lf 26940786647049) (lf 864774696976515096) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 138005219033136) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 7305739405685070168100) (lf 15906726093) (lf 15906726093)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 9297933719155262193694) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044949476249747592) (lf 1130517868967493702) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943791) (lf 882796790993518630) (lf 16040943791) (lf 16040943791))) (node (node (lf 756688309476966532) (lf 107213927071788) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482805) (lf 810742496161595436) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1153011673687425032) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436585663037500) (lf 130855037943876) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 101716973658265) (lf 137997836484616) (lf 101716973658265) (lf 101716973658265)) (node (lf 778319) (lf 9002749776382260445198) (lf 778319) (lf 778319)) (lf 3506479)) (node (node (lf 29140078338053) (lf 138551887888456) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 138001863180320) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 101158828245024) (lf 7986815079) (lf 7986815079)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 7896071241543333707806) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 16846225512) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753462165712) (lf 134151559610406) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1207006484530044932) (lf 963877534721294388) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 103916265447573) (lf 900815588220796974) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 7674674271766769500168) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249050849) (lf 127557308317776) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338296188951) (lf 98967321215016) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056383) (lf 1130493675819008012) (lf 2056383) (lf 2056383)) (node (lf 123709958095056) (lf 9002893891570336563214) (lf 123709958095056) (lf 123709958095056)) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 6346391613663047041048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 16845668388) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1044943972181000224) (lf 16577781959) (lf 16577781959)) (lf 3342701))) (node (node (node (lf 1543577607) (lf 878297595452440606) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1130538762373087342) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852433461) (lf 13959299120) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871016292486) (lf 109964249694280) (lf 86871016292486) (lf 86871016292486)) (node (lf 16577405095) (lf 1008905279020630068) (lf 16577405095) (lf 16577405095)) (node (lf 1827037) (lf 8560226073697495678984) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1153055660864077932) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640520) (lf 117659287601196) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548469) (lf 1130494775464869902) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 828743699054985236) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 1384489) (lf 7895981166252251250712) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 1130537658029604902) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726059) (lf 6789149506826970382372) (lf 15906726059) (lf 15906726059)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 878300894658461736) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 900812289685913640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525640) (lf 828737101985218568) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577880279) (lf 114361557975096) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 138546787287107) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 9298167929425630068808) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 108861046964236) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 122058542669966) (lf 12080283700) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564831) (lf 1130511268542185492) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 114359276273686) (lf 7852564517) (lf 7852564517)) (lf 3490133)) (node (node (lf 57727112224777) (lf 918817892505059352) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 16845832248) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 9002839860469435924516) (lf 130307900154029) (lf 130307900154029)) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 783713201815928862) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 1130533262130511942) (lf 13758980235) (lf 13758980235)) (node (lf 17248936173) (lf 1044926379994775590) (lf 17248936173) (lf 17248936173))) (node (node (lf 900812294652502150) (lf 864786796906020910) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325255864357) (lf 7527172396562072010796) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308434414017740820) (lf 8560036922513145774088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224719085) (lf 9003074065242245660740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429659287) (lf 95668115193886) (lf 14429659287) (lf 14429659287)) (node (lf 499739) (lf 1130517864806744072) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1153012773601722382) (lf 15101321375) (lf 15101321375)) (lf 3326257)) (node (node (lf 88255274378863047984037892) (lf 123158993305676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 2056224) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 134148203610144) (lf 7449927751) (lf 7449927751)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 918821190637289502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871693) (lf 16846340214) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 891813885987192880) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472325) (lf 1135014320561684532) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 95663149400110) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1153022668803866632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304157438144) (lf 135253889826896) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759285257) (lf 11274928168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065187498) (lf 1130511268005314572) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589652176) (lf 127552879132686) (lf 140752589652176) (lf 140752589652176)) (lf 3547567)) (node (node (lf 10847144907794660253730) (lf 7526983234382605828120) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 918844288368394372) (lf 1130537657895387172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047028777) (lf 1071971067906097184) (lf 7047028777) (lf 7047028777)) (lf 3309935))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 7895990182247599030312) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 7674476113383164837896) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 15570108464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 112163272949836) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 7896125303430559924288) (lf 12819161239) (lf 12819161239)) (node (lf 1827027) (lf 127552476479496) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 12617678988) (lf 105564793733166) (lf 12617678988) (lf 12617678988)) (node (lf 2072765) (lf 1130512367651176462) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 1153029266679037972) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 57727112241189) (lf 783709903683698712) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 138001863180336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 1153012775078117412) (lf 68726792478797) (lf 68726792478797)) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 107213658685480) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605737) (lf 918826688195428392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 9127067656) (lf 14027432137) (lf 14027432137)) (node (lf 7986913337) (lf 134152767569976) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190661) (lf 1135030259721961539) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953443865) (lf 1135019264605585484) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843421) (lf 1153055654421626892) (lf 1843421) (lf 1843421)) (lf 3326245)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779568176) (lf 1130531059751780372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 17181098006) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 57728185999369) (lf 1134990677303263256) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 1130537659237564472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484301) (lf 108862657576996) (lf 16980484301) (lf 16980484301)) (lf 11275624488)))) (node (node (node (node (lf 1597579) (lf 639043) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 7084360459103108497438) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 140754334302278) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936145) (lf 107763280150566) (lf 17248936145) (lf 17248936145))) (node (node (lf 11476770955) (lf 918829986596020270) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 963864884029325356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 891787497708060680) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 8707800060372300988486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546503) (lf 112160789856286) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 1130533257969762312) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 9529851918) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 99517145063557) (lf 15033172046) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 138005084799008) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1098979471933243424) (lf 6912794663) (lf 6912794663)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 810737553325326360) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1134993975838097438) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1130534363923857512) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1062950674377408560) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794827) (lf 105558753960000) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 864790090139303988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 129757942218856) (lf 3260675) (lf 3260675))) (node (node (lf 10330428900450345582600) (lf 138549740404776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 135249460641806) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 11745435815) (lf 9297870665461944008728) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1130504672680280102) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 15972810784) (lf 15638241481) (lf 15638241481)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 86867056287774) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 810740297540993064) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 8559928836122088685576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615604) (lf 16509747248) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013707411) (lf 1135019264605519939) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 963875879145603136) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (lf 3277079)) (node (node (lf 120958896734348) (lf 11677630510) (lf 120958896734348) (lf 120958896734348)) (node (lf 532543) (lf 1130534357884059662) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 10066591766) (lf 7315726437) (lf 7315726437)) (lf 3211601)) (node (node (lf 31338833174537) (lf 7379508360984463310872) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 138004279394352) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 1044925280483147812) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 9740205152083657170950) (lf 810742501865848876) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381414440) (lf 1134999473396285480) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 206716105818168) (lf 8560181070686570725444) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 17044108140563) (lf 95667712540696) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526453) (lf 1135030259721961556) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 882783596853854222) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 352291) (lf 117660629778496) (lf 352291) (lf 352291)) (node (lf 11806208974138999439392) (lf 1130511268676403222) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906676933) (lf 828752495148040224) (lf 15906676933) (lf 15906676933)) (lf 3473755)) (node (node (lf 128104447402149) (lf 756691604051656734) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 13153894427) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 129753378816036) (lf 139104127590573) (lf 139104127590573)) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p28533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be11980ae8e471f743918320a08f0f6c049504586d605a2821c3990b4a0ff41ea50418282025281fc039011d40f628c903b86d605ba81cc397077540de1a48156a06b00dc0494711837209f437cc7110df140be1938264855f0e5c021902e854f0abc1538336a06717242f140d781ae0412818c24f01a1406e80d8746a05f11041dc44a98952138a816c117029d0b6631d833685ab0b5416c8336a0571f2c3ca853ca05316941fa90278af217122cec2b50cbd02060be80510b3901fe03f800101014096129860ca04712bc271473b844e0cda367c6cf0e751a6634c865aa04305f42cec59d0375407e31b8672a03b05f42cf81baa0371e0c380501989b2110a80bc5510c2540567cf879c9f43094c0dc44bb87320fdc7d044b98972135c25d501380e63d92808c6370b06156a77cc3971df10b963c186d085c70b8c19582e4a01f00dc7ed500d8aee1712803c17d200d402e37e86db8f7a1b6a804c0090249401e2c9805b03750f461cc83d08dbf1ed436f42c380da0f5215fc2c3064a0afa802c5150a5d400e0888519096d2a4e19e833906762a4a800c037011e004c05d4fff9b3a04de09b8d509ffb0bac33149dd830601040d5466385fa0be44ee465d8cc6150c32e4ffb803602cc77f4ff989ea11ec7fbc6af0a653fd63ea870b8f761c2a7f9c64d0c9e2b827f8c15901ba3bfa7f7c58703653fb607280249fd70c8c7f4c51702dd3f9e27b8fce9fc70db416e4d299fc634a27f2c0dd02493f8e69b867b1a791d6630584610e9e1f443ac47a58e521e927f0c0dd01f53f7e04e80d09fbb02740664fdb813a02ea7ecc6850d6d3f5e1b48f629fab13dc297473786a6091229bc39709e60ef229ac537099e14d2393c7e706421cdc3934fd3872e161c1de44b58ce60b6c25a4fd185a212d27e7c5170a5d3f3604e80ce9cbf397c72b474380a61d0a7e5c36907053f2600b855a9f8f167c1e3c391078d3f161c8805f07913f0e14283369f8306142d6855a8d9b03543664fbf840216b403281cc9f7b3ef44ba864b12dd3ef6326864f134d1bc603e86f10d9f1f2c36747158f7a1c527ddc5b903723ee606a879c8e231f243884fb79f3e1d723a1c391078e01f43a187c90d991f6e3ed87dd0ecd3ed600a801b019d3ece5f2867517cd3ec633a8c2a9f5f0fbc1f18b149f5b087c1324fab88aa261a7d4cbf7052a2df27d3c64b16f93e962488fa38fa61dae3e2876a9f4300f41dd463d8ab61a1c31e84e28f9f0d6c1bb46c58f9e1b143c385208f871f4c33f86c78d8e1f0a1d5c38f07553e7e3e48742832f05ec0cb4f9d91f60bec4984d4b826604b409c8d4a9f370e3c2b183e907553e6620984e908553bee1b78efa9f1f3e3c2904f9782a60d8406181669ef70d6c7bd4f958cd61a9a7c9c3430bbe1a4a7c8c5231f1f0dec7c6c78d0f1e1cca7c5c4e70a3d1a8627c86a0871b1a1434f86a10c6e15f42ad438b830600ec2c282b3040e06c204cc38d06460e2a04bc0990012025a35ec047076d1aee00386bd0d7517462e8841887b301c41ec4f898a463e1e3558f859dc61e12371c7c50dc50f661cc84b10b5e0f6272fce3b0cf2397a7c1c57907693e062b281969eff0a3419b4f7d850a0b7a7bdc33d06f53de602380fa9eef34fc69b86791a513dd610f82429ee7161c02483b88e7f1e0c39f4f718f961bc27b7c5a51ed91bde06f83368d871b0c37b40a5814a033a1e9c39907a53db61cc83d49ed716ac2d982669ecb0e647b546e79eca1b9a77bc60504d51bae36486ea8eb73bdc3ad4f6b8b660f527b4c4750a5d3d9e27b8ed29ecb1f743c24f63843e09aa7b0c5af1ebf0e641ec4f5d873216cc1ec4f5b86920e227acc4f308ea11127abc73d0daf1ef436b4f5586960e223abc7dd0ead1eae3de87aa9ea718dc32c4f518d0a1a827a7c7cb0e751dc63ee87708d931b243ad47078fa21c1a7a6ceed0f0d3d2e3b887dd0f991dde3c787768eeb1b1c3ba4f4989f63d1e1a4815c8deb1cfc3c186f49e8b0d1c7924ed589f63b527a0c4fd1e813d0e39d87cb0f3d3d061ab815c9e7f19341a086909e7b0d1417f83829e770ba479cc34907053cde17483828c731a1c31c84e29e6b087c1334f339b7619ec6ce4f319dc61f32797c34707053cb618883829dbf0c3476f4f2b85ce0cc41374f29816e0572793c18703120cda791cf2306f13c9610f82489e473b5c3554f218d0a0d5430086a29e3f19d46dd4f1d9e0e0de278dcf0706ed3c6619e833b15353c5e065816e8e3b1f4438e4f1587360e742714f13902e20540124f1189021252787c481094d3c361428f0b843e0d3419b4f0985de19341bb868f1e0f3bb439649df85f60bbc4ef4f05869e3c0e07a815a9e03261c061891c9dff05740ac834f01f53bf6184814e9df7043c0b64ef98b060eea3c9c6ef01ab1f2437c40d381a6004c06a47358fce0ddc365c6cb0e691ae635c87930a793bde3dd87e29deb020c089814e9de71aac386c2590fc61eec3864ef18a261aaa777c0dd00493bb63e887ce9dd701840674ee98e563b9e3ee86e69dcb1f94376c78f0dd93b8e3ee87da9dc30c2c76fc34507053b761a682449db714f43ce87c90f253b661bd8ed78fb61f743954ed581723b4e1a9815c86ff15442a0835709fa056c35180f50cbd0df61bf831506f93b460a9850706ba0592293c4150885149629384bf0a49) (q (ReplayFast.packedGroup 6 0x37a66fd845504d60c9c1c18de91bba358c1ba816314552b6e04a83db20d6171c2018dfb00b2115456d86151be638146ff859b08423edc1e34adb8e0641ac3c685c700ca169c0e6836d1bf611541358327070637a47028ddd06ea19ac56d45c7a0d61c0c2e380948f1b41ac3818095040a171e02c8dfb08aa0efc0c283db080e37a46fe8ddd0cf219ec2c88e051c060f1c2d8878d20f61d142e38e010f660954306506b812a4214835839f0b6a41f42034229813e08a283ecdfb0e06019404a83db0b66420c6c0907d1bd20b3410082cf1ac6073470282c9049e19d40638e031c0e1b643ae846f083610846ff86170afa1a5c1358227043e180a83ec6790cf6381480f8e02818f0154063506b9bee0ff46fe47038e0634323a4c36b07111c0e6e88dfb20fa016404a83db0b3e41ac3a487031bba09440be4f578ad2026c0188233015a3d5c1d5507d9ba2025483e83fd1bed41f604a9085073e0f6c6ee8dfd03ba41f2063c163018d3e6e2108f9aa10f1f2c23750859bee0fdc6f9505380b6414a841c4571ebe16ac700508186d20e1a83fc5ab1ebd3e6602b8f98a0fb164c6ee8df30e231c448374fb79f6e11ba830c03120c141ee31b905c8adb15b41d650798376406c1e44ffd88de16e420d8ffca0ef09440dc507386460b9a808c5790771402e1a4815a9ffb15741dc40959a1a3e0404a4fd3899e056a794c96d05de25ea51ac28b01c91eee27d8158812b37ec79487bb012a37dc6b18d8108aa058c51a8fbb86de05a27dcc4d90a5d1f2e3b0873c8f771f2c03387bb1be60fa46fe4f299e5234327d5c51702d53ca67c08f291bf63eac6fb47dd8fba37a27c0c06707a53ca601e8f291e5715e481c4f299bf63eec0338f289bf3105c0534df1975a138a6bfc36d1e5535866b081631afd379e21183aa88e30eac29c83c6812b025403184710f763e046fd409580c611c43dd8095007a37963e58dfa88e337946fd8095007a3e0403184709bcb018c1e947c59e8641b2388cfb920d911c61e990111bf20fa46f8409580c637ec3e283d31fa602540e78205041a37646e78d0b1bce167c02b825108aa06e47fe900b0dfa0f743b08de50af20ee420d8d7f08e21c4204ac095028a37a27e9c0631bf61f141e98fd320e6024283ad06d0ac600cc3cf8f4f075941ce0a28d0b1f56379a238c17708e141c62c883c6a0df015c1288593037141b62b185b8a017015c12881b92016031a834d01b20391f163e28d80a0c3108c7cd501187c60f746fa4ffd8b3e094478bcf171f8d1f16031809300c60f4c6fd8f810f8a08147e9c0631f770f4c7948dfa9f3341ac2cf82511e2d3e5635a80988f8b0ba40318ddd1a1a0dd43e24f81930e37dc22a8d0c9e6713dc0ac4f299bee0f8c6fe4f178e921c0c0dc47dd8fba377c0ec8dd28fbb07840f98dcc8fa316b40e647cb9bee0f746f947c59bba073c1088dd10f76094402b8df70b3e1c423dec5b307ad1eee2d283d6896b16c425a47b58b263eea3cdc55f20c11e660248fd286ff1a241bf47979e6637023c7c39720d11e361cb90108f070dcc7fe478182f63e0209bc139026d1dfe2858f948efb11a47cc416782a6059a1d7c4fb1e5106560bd8194833305ec0cc41bd871e0eba0b2c15302c905f60be81bc87930e441e441b982fa06e20dbc17d036d1dee1b88f16878b0e441e247258f1e1c923b7c78f0f191d563c7876e8e531e3c3aa46e58f1e1b9238bc7290e2d1b4e39486d2890f1e0c24346c18f061b023a3c7830e8d1d4e3dd87528e0b1eec38245738f8a15ca38fc7c50e3d1c663e8871886431f44190474f8fa21d3a3b1c7dd0ec51afe3da86be8ec31ef43b042838f960a0a36ac7cb0da915ce3cd85728a7b1e6429e47798f2e14f2266c77d09991d963bf84cc8ec71de426647258f02133238cc77b0999121e3b284868d7f1d8c24343218e4a0c82141c7190505001e35f80068d831b04003506b8b3e017c22a83c6a03b017c80e42c387320b0a7f7c1831fdd3efe0c28fbe9f8f017c7e345d187361742350c6850d413e5e2888f968d7b0e5c35e4f2f86d23cba7c1c3971f05190634386408453061c11441cd830a073220cc39b08313b460bb8ed08367060c0d941b1830606c20d6c183035906be0c181ae876f0e5c1db43bd872e0ef22e9c6890ba51a7e342869e8d3b1a1434e469b8d0a1a6a1ebc39907ad12361ce848c8357060c0d546a38d0a1a8a1dcc39707710ed61cb83b4896316bc2584f73872e3dca790c4f91e4141a621d83b8a0cf0cc419682de849b041c0124247848e0c9c126506580ce3d7a7ddc1dd1f75418e2d58f6c9ecb019c7b242af8afe0aba786c36d1e191c0e3948702a0c307cc2dc505383c2414a82fc2c5066d41762d486729f7705f41298fbaa0b73ee42dc4f898a0a3e2282cc08f20af002c0685015a02a16e27fdc4fb1ff541563c387698fa21da27aec0731eb90eb61c783ac837705f40dd505382fa164c0dd4fa182fa3e82828c06d1ebd413e2b1858d0b711b463d187830da201f23d2c6d30f4a16e2824c7a50da512b60a39048895312b425444b1873201c425883d68f2b1724306853d0f621f2c3ca47c98b4a0f561cc806707a90eee00c800907751ea63e587a88db31f2436c47b38f7a1eca826c2330ad2109c819504b8df209ea388c17d0e21412601c80948f73183438187290f71) (ReplayFast.packedGroup 6 0xd5c0ad517186ae3d0421e86a0902b2054549cef712ed205618482e9102a2a4c8b8898e9daf3b5c3545171902a251c48e835d22e20ddc13b8932a2e345c4396517789ea45da386c60b0e1a1ab28c7c0a902ad46362758f3e95d71934575518b81da462624580e49def460477b518786961acc8674f3786d23cda8c2c34b0d660e228c1c4f70a6146061a485cea2a7454c3e94ef186ca3bc28bfc33f031a0bcc151517d81ea055a8bdc581035d45e61b48edea2ef1acc7a85175887a14d22cec59d013145ce33591478cfe43ac3544ef7902a247477b8349128e1ad4872898712b214441b09147131e0d0c30586ab0fbe45c677690f11311451e1a486b521ca256427b89870186034c7a885350c32451a77bc98d02ea2412387c0bd1ded09663878258a2df16040d6470f8dda1c3a8b6c60522c945ae1b38f38a2d310b4264851ea2cf0c7c14f5165837e099a8b1c5850b021a8a8b0c0a91e8145561ab8f508e1313c47c9431986764554396837706360c6411d82a10e3e1c228aac7070e3a45528afc37722bb0c64150515b81ce124a8acc4130859455e28a8532a2ab08ec18f82a0a2a71dac24a5151838e3f8a2f4c5f50bd2156a8a7c35f2257142c895514d8cd6452e1af86a8a2930bac3e751478c1635122e7c3670b9d205640a891ca28b0c141c1510b8a3e1dbc3e34815a21620544bb5143890219ac24a87db0d5145062868ee322730d94895512d86aa44b2898c2850579449e26c84489e2715fc81c48159e2644f4882913906a613dc0ad80f51312193c76a8815102e44c41ae8113224e0a048828113130a13b419c814f010601944998fe305d6256413a912d131e44fe78d8690a24f193c0a79127010624ca893c2eb224e44b44c7513d82ee263289dc1c505b94376277867f21ba1a4289cc35309ee056c07a8968a26f3c1c349512792d20d4c76a84f702b626144c480e709da449a89ac413085144ce27b91319ece056c01f80b101da0092893c341224d44b627a912c9e27442c4bb82e9220a0d740bb898d06a613dc7b380b501622624184830302b624cc4b480e701da051c19c864f1e2644b44c7865d221e1f4c3ec871f0d960a8c1bb81d103ce09d464c81c712b144be0ea8e16a25b1abc889512b8cd61aa2894c2430b0206c2893c2a10e3e44963e98690a24703d415e5121868e4392340c7e10d8e1a0288bc307068e445a88fc64f0cfd2bae3278aeaa23b104c230511b860e3cba88cc06b0049442e1a3910b222f0d9c1c1510b860e442a88ac34722112b16325864d1589442e8858904a22717e47a851118fae1dbc28f510f89de3cfa886c2b50cb9442e0ba898d06a605cc8838976a2130d9c1c446eb8dd61182883c3670d6a0e22882c91d02e62412881c5171df544067fa8238a1ff3b940b350fd8b5e0f4287dc50f08261d6a87cc60b0d5543de3ef90f59dda3cfa3adc6ab0eb61182879c331048943c6277864b0d2143be7988690a1bf437c21550ed8cfe43ae36387e0a1d31c943f250e78ed61242872c3690711438e07390e189ee402a86fc0a921a9437636387d28eef1ddc3f24dbb8b5e0f526b9cd371b76058c6b94f3d86ce3cf286dc0450355436607e866505c1435e0df8264a1ab13dc7a350d389ee0572868c07107a5433e1b38307070d43361b6905f04dd432e2b8908ca19305047f250c7921223fc06188f8a18b15ec861c03b035d3bbe0348eeea18301b4831456d891e15b283cc49b20f11f1603587c4a17f15e40239038a17b01040d750a7808a429a85dcf0d039942e60228585056e06c285bc4111ed942d602183b6a167159484650b18b220f9c01585650f4942be2a885410cbd42b62b2858d20d64232855c0dd056203ea3d2c7a500f942a62c38049207142560219094a02b1634229901487ff15e41ff878e9df3011c77c478f80861e3a7d0c5991f41429e104857b214b0ac40d8456f852e15ba851c57107550fe62d283f88adf15bc0cc4de78ae2379a850c5970052114c3a1509f882a174a84ec28505c1426e36681b887f30fe416150998b66073284bc065011d425621d83b6a1270f8c2dc5015a02a0f1a848c3ab1e8616e2847c061013a2b6a846c02f045e065a845c76b099942262c281b0a10b0a141b682e0a107133c25b507d8a7e3db283dc57b035d3b861b48ee0a0d73dc43cf85b8a04712ac811504388d22422818c58703613ff613988fc9f7f00f420080929e2f161c0d74e0580ce410a700c0f51bd30d3c6c0c4fb02b5358e01a85650b721e7c7a78f710756065c20d822b201d1c462c98710889b164c0f181b8888f111c269844c9a1b167c02f825308a63c5a56dc59f00be035481881b88fa316441f183c70e8a3e7c3b0879d1ff91f1613187d08f1b1f148304095812a34322e7c307070508a619b823f0b9e08a2381c36707091b6e018842308e119b629087190f0d11c6237875f0eba3d3c7cf84708b8f0a1415c40c7844e156a04acd810e06171c167906b00b237ec22a809507b61e340638745078e0f143368e04818f019410085a7039a093c36d80c68f1b37ec2e3906b00b21154381809507b637f46ee8591078e1d1436d80c7049e09547df8e00818f031c1668d628b8f36046fd906b08aa1c0c032809507b61e342e385a708060734127836d15b60b6c7dd8de90c2a37cc6b18dff018e108436c875d08dd))) (q (q (ReplayFast.packedGroup 6 0x3f7c0b4527f806e023a15dc659057549f601b8090a4f719641605279891a138a93bc363225541660309058a4e7087c1328f35017a181493991caa4eb072413352739dca3bc289dc11f22753c2e1b88f0aa42717d49095271816a090a937c0b9033549b619e8690a4d73f645d152698cca1814356419b8336091a933c5810581067e0cf82b8a4cb03f40a446a18bee1a8287cc50f21f1366635b8d98a4c748843f35261822a0f3425c525fa4023b940b2525da40243640b2525b83124902781c34d06e245f478180b1016a133c26a877b050e0092387cef10e1e472a92cc4cf224d09362728f0484471a241118336821b0434126525780c2024a91fc0b9247d43ce0cd85d50c8643ca143c2871e1549160659244a1bb192c86e4e9d81f23a7292ac06b01a1494e170806f0399494607880f90049493e1ae82fb238647c2912c5c3244949367748166a497123c83a4a1b86b60d7450d524987624192923c331064e031a922c0c900490a261448640a4870aec15e8045035d1b963728732a4830a1c01242599f2e0d8412c51f780ca47da91fc4fb02bd48f627d834f075e056c3bd8ffb247703c40125239a0ca002401e8f5f081d48de0ad923502b9031e79380c7066d48d601f80baa46705740ad803f1fb548c61448336a45f0e5c1cc8406a45b1eac3795229869a48a2915c043077941962089065080d48a61229227854a0cda912c1bf011a085a911c223213d48863658378a43f0d4c05c8248a43b0d4c05c8f24a4370dbc19b52198342086290bc2f706f948561a7815aa4270d340d39211843e09128f0c60f0c22156a36dc3dd0db5471e1f191e08987164c8e3426d898609b2907c4e7092940561f19014a1271644849478d87d21e32388c3e90e213fee0058ffaa20b160c88251238a023c3a0e2c08303893b6e2348edaa1630d3c89150ad83d242b26f3c1ef216100be0178de6a0ef015c83b4487872a121a35fc3950d7d0a0e0c08282a403144c9004c5f80ce317a851c035214515b6019856ca193018c864506f83ba41ba906c36b1fd13c2619e8f08a41711742cb82550b9218328f2c58123c931762c18c5c9e2f012478b5177869645da77bc4fd1ded431610590c48f7b01cc3de4fef80923fba904c36b2349481e8b38236a40b3dcc1578242a40705748d780ba9ef7144c3e687d91dce3b8c36581671de209547bd520186ca1aa28ffc1bf1fc53b5e285835f0cd63b5c8f951fd89e647ee23c852ca20b0ed427d9104a3f31414290513386a644ca8fbc06104d147d60e186111e6947ce17d837c967b2cf427151f18a1a040c0b24f558d623d528f7c6b50a6547b629091eb9f0a1aa286bc36d21ad47a60b78764a233099c135809d223143ce1a690f30575479e19e90f0a3cb010412081b2887f10cc21f84e29a2b0dbc0b6444d80a2113262fc3fb2069317602383bc98b7316c62e81f503c6344262ecd2103b6345262dcc5b18ba077462f51e3851e19728f0c05f2029477e0048f6ca0b7416c0dc49fb82c627ea780cf0112b1477601a8571032d3f2600c8fc88e87114c3a151db80a21ed28ecc41b23af158c1d551d587e610e47b951cf8082473a8e9c117029947460a0808ea39f160412081ae8de31bc40cb51cd83ee04c403f51cb8a26059a8e4c7cb0755471e2af81e30b7147167cb91c39dd20de284cc073213146ee16784b6a37342cc865d1b904f542861288a448deb0f9485046d584a6412c7d040ad806a15c405690ca880315fc01e8401237502b637a83aa800b108c1ee803108de1b6c3af80050daa02b23a1c5970e8515462a88602a163014c85851c180be1ed2859c1e9216546fe02983c8a37b172c7e051bb88720ee22a4c5490c0514f6361853c8137026c0564f57884e3d5a3d6c7ad0e7e0eaa8dccf710e2546de2838e8481af013c09580d68df3169c0e6459984a61664028827b0df206e28dac35d06f146ce1fb83f5042541ae0f4906b0f0117ce2f385f30ab546c6194815ca35f3d0401f9190a35b11dc1d98410a2b308941354edb89d245622f2c5f10bca156a2eec6550cae156a2edc5dd0bb63b6a8d5c36f0a3204840b651a98a9614fc32f51a786de043c0b441118a3204440b551a58a3204440b651a386c6182c77951a186de047c0b4519f837e3f8c10b83310c36099a882c5831df240e474ec0b702bd137626e84d9096d3a160b38ccf8dce1482549ce85199e0f8474e476595261d94882519d837e09a289ec53f0a92180c3154edb9db616e277bc3570d3d1d9677b891d0eca44f44bb515589fa45528c8c4fd2321466e2c281b2902b13f440a41c586120714107426d89961074249426984da0cb4134517d869e45f27c9c4e922223e4a8ccc5f7088544e628691388ecb3bdc3b28976a23f06fc171506786da3d960df898ba0ce099a3b2c91d0a260d748cc89890eca19ac8754765923a0d74289919913120ce43b286a90fbe3bb4878898a9ac304540a7498b89ee262c28a85310d5e263a3b2c7650cca262c08b84b9029e3d941714d0b9ac2342a875c6a921d6447a8ccd19512d1447e177911ea32f19ac78747658eca465627b8f04902b03d48c84765923a20543b286af0a69464e3358481082613b487486a88ecb13d40a984650d5e11e44c3898506ae3d0428884131ea202a44c485d509da14c421685150ea6262c2408764a323) (ReplayFast.packedGroup 6 0x27490153778a0a3e4a9bac1db03ea38a29b4d369076d4dce1a88dcca6e30ad49514ae189d6139c570536f9e9a1a423aac7550e65235e27484e711ad4db61a885dd0d4547b628291eca6d723ec0ba8912a6d30d3c07c804302ad4a2e6ee8e1503aa328a659d28b196607740f98c9299674a2c64b81d9196515462a18550990f4da464a81d1190d4da60f381db1ba14d9e27d8442a6cb200c13987faa6c7151c2aa86028a9314fc2a45361922a09dc48d40cd80160024066535f9d363abc1f38ccca52715fc1da522b8afe48aa926c2e906f13fb60a381451fd9489e033803b0125333e2838ccf02c937ae1ae924c9ba700ec92b42ad855a489a644c5010a41077e0ef8dd31912075c0f792929ba7077c0fb81e12525322664181e31b9d077e0ef8c8903a607ac9494c899c3a075465941df9bd6374c0ef8c88a6bb4d749af81d703de32529afcc8703c637429aecdfd19ae0754714534f8b06196270bd353123532966528e0d1c2e07dc6484ca5a69e32940f08c9ca69f078c0ef8e3ca50f01a40359286a68f13ac2748a3a94934d1c5245241869e3c9c92083369b1b09541288d8ca68b1dbc2914a4992ae4d149a78a489c5b09541288e2ca6b7095c72d53598a9614fc32c42bb8306062415d529b867a4a6c9365357922e246c13a8912857715642a382ba8477087432585df04753c768f3833d1e394d567768708a6a72454139891699d333a411a8ddc90d3141c1ae86e78a461b9c0b3485b926205dc489484d90b621343848868a6a31c24494534f84e224c257bc4eb09d2139c57b534da69a05d40bc891aa69b23e40bb89029d0b141c1ae8e84a68f4d1c4a0827712594d2e19d833d12a54d2628084a2a68f09cc13a892aa68b09c44a2470f9dc63b9c10f836d0e1d1cd61af873522554d0e2ab85450cbd129e2538f3ea2df3c5c8b789dd088d4d060c68950a67f040c37491f08227044c0e382e2a67b277486d815695ff0cdc162826495a3161432d4acf959e2bfc5684acf8c9a2b3a99dc06902494b1e00d800d258d4ce605a80f302ad4ace03092b3019d4ad600592b4a66f05140b653358016002406753338076023a998c01b002a0332997c18d1bb14c8e8c880ed2646469a996c18d14d14c9605e91a695b72b6c37752eb89f603cc992410982124baa995cf070f9d48fe1a9923ea5c70db49714acf8c962b3a994c01501f54c9e12b8e1a85430ce41505325816e0562548c33906762a42991d1af24894c8619e8692a63f3d048d792031fb6456298ec0431fb54c6e967927c8c7b16bc31e531981d63c4298bc4f11e7d4c562fd921ea02f152c80b52a186ca4a8489553138016006c07d52fda32246bc07d525f817a4bf28ffc36d037e0d9428991ff24be0b7a149c70706420a4c11c474986921d22988c355066d4c3e0ce824695ff193c57f530d837e0db4939530b837e0db479a4f2386be3c8a984cee71dc61c3a983c339260545161b39144a60b060c0c282109e5b0dac79652e5a5ca1caa981c35f25d94c0639592ff9dc644aa8cdc2112336085a97ec0fd0cca18146bf52fb86d245121c2c367060a0e1297cc5a50ab54bde2408492a52f0dbc94b52f586d63d52979c1bf1afd4bc61b681bf060a4bc437687e524023bc4332860513154bc618283650a26472c0b280bd01fa4bbe86b833123fd4bb61778378a5d70a2c8ff519b8076466a974c2d304c94b9e2bd81b0a5cb3b9c8e552e39dce3b8c92e83310e1d4b86798912a8e1f0d943875031809240c296fc5770cb54b7603080d0a5b7003400a808ea1130924122804121114b661a88ddf070d4b5e1b48f54a5ab0cec11c52d39f9a01b4030840aa5a309ac133806b1f994b3e009800901754b36289836502c9472e1b291caa5970dc496552a9869e4aa2965d2810196018c0b450a387b6428a954c0f5255245f2964c3451f95129e26084a69bf308940598df8a58f02ec0af52c58152039c0af52c38c0a02f4134406f80de09a2960c187030a099a8a8c1c722a201a41344ff59fea1a3a673ce3f1bb208d467350ff9de20d9428990fea57f0ae434a81aea57b070c134473b8d121cea95dc25b1fc54ae67718ef0a56f047c08c8024a4631a1c9184c6d98f231b40eb8c6aa56b002406852b38016023a6efcddf1ded3a7627d834f1d394ac63bb84a2833f0d3c07c819ea55f0cec1bd46e98dd21b8c09d523b869e13ec70083af1ff648ec90a52ad8c86039c78852ab9e6249da954c695217a0ae292ec51306ca4972953c7cd21e149767738ee324b91a5615c8585057908ee1a1823b1fea1a5289dc36f2275486e142921a8e1b143c38652a5868643c2951c4f90bee1a8a950c7e50dda47c294fc35f06f54a76030808ea5373c1c1bd52998842428a94bc519024205c294ac36b1dbd07b60f68e16a527324c63f81ed192d44be38582369bbf0ad48c84dcd89fa464415a86a2990332046ef912f1949320664081e303de3732948c5bb0c551d6e287875aa4e3018403282649bc7044c8a84cab9956386c0ea8de2990332040eb8c90834b0d340d29270a4bf199407e925ea51f1ac42fc9154a51b136405880a6a51707c40fa81db1c390266108862101314a2626a9214998b0f7c662527386ca49ca943c28505b94a160b6806902dd4a0e1a680f9016a055a940c08f24fe00e40ab4d879b0e33f412b8d949fbf)) (q (ReplayFast.packedGroup 6 0x1c0417280d50f3a0acc1f38051276a130c27084db09aa137c0408c3123ca2cf2040c30101010ace56880d50f3a08242c98081039e1a1c34291d528260acc2c3839703063ec42b08c34a3ab4754a09c59318020fb483651d5a82647546095413a1520f6c1f984c3182d3ec67d883ef0b713ec634484e109b613546078c290c7a3ec2837cbdb20de3e84a095415983619d460e5413984e303c8608b58a8231a249f7540f8d0e1a1415950498b7241249db4ad18412073c2c9805103750ace1598ad0a81b2f245ef8689066a0cbc1328b5b0c263e64a05c5ab182908260408209185d4fe63448335065e16ac86082650c2541e61ed90a8a0d34f942d58c3f0456014436a8bdea03b049c7f0459f8d0e19cc24d859e810302040db821681030cbc1999409030615ec97c9079036e4f94609832f0666020416f501b8cd6167a040c08107c2073c343867309362f1c2cfd0691f8902060e786871782167c0408c0b0ce6126c9f4901d203646fa040cbc10b3e073c04087010e8e014c3358c0d07920f943138bfca0f34fe40db8183163a15eca0593e520f1502e19783332813168c16f5079a5f22c545869409164a4fa42cf805f039e1a1c83c8672a8130cbc199866505bd4be6344868707324be2a03c68909c2136c26a8c0b17f60e6431e54058cf630d2a01c58728031a1c3428658a7ff19ec59153fd8b522c829acc6850cea4d645fb53fb805201f29fcc1b70b6a085a9fbc42707554fce1f383ed17f54fc661783e716354fa658d8c1307c230020dbc1fd040e06dc9eb53e398020fa461053d786660cbc16e500797da19ec60d4d0d896e3e020dbc207036e0f6c68684b127aa4f8a686d3e3036e2da61ed90a907850f661ec83e307d22fea1eccc0f07be2ff21e1cc1307be300213ec5850cb106de1058c2f27d203540e781b70786401c5c141b7839e07f41038bdd1a1a1e7c7a781b70b16164c13e93dc836f073c9f480d5036e06ec1e1c1fd178d09f60fe839900761a24343818327ca156c5e0858503422f3c2b68b6902823f820dbc1b707b209f402f8c1284fb07f410393f1039e2f7468687a10e2a0f0c12793f306ea09f21e1cbc327e20ca4197838327e601645a780d306ea46ac4bf83c312f506de0fe8207036e4fc49eb805f27eb19e460e53f39722017c5c653f197da017c5df53ed8a5e3f620dbc1fd039e4fa406a93ed036e2f1a9f6c1fd17ba1a2412793ed17a2094c62793ef8b56184a9f6c20727d719e45f753e9840e082c34293e917be2f5433d8be50b0a19e47a98be6a7d307f40e782070f3a34349f153e78a7e19ca9f2c6890d0e060c1cb85870ab54f8e1058c2ea7c3093c3094d0d8d12138426d84d5030634341cc93db0b0e18f49ea53dba7b62efc5f5859320d94f6e1cc868909c21a1c26d84d503064f6c31e855b0b564f8433c8c0aa7c3413c33c8c4ea7bf311c8278c04a7b716042c2879b0b2619ec5e7479b8f364f6633d8c489a1b34349ec93dd27b641b45f553dd8b22164c5e153db8f3641b4602861718194f66344868703060e5c2c3855b0b524f529ebc67917a14f565f78679186d34366098c330b22413c2dc855f18022f1c68693d39862100461053d18ac6158460451c9884215a48e484728f271e4c8ee53b386964eca9e7c0650402024a9e6c1dd00be416a9e5c231032d015e02b81dd04a2416a672c23119c94f26032803b03fa024a9e3c5a10b5a084a9e2c3dd084215a41e380010755416e2c9905a9af731b40f781e31af54ba619892e8a75f0d7c27593aea787139c8fc4f9186ba141c7c853c182da1d929dfc51706d605b29dec31305c1216e42d893ca083018c01c9040a7774eec7554eb99d723aaa9ddccdd07c23a4a75cce9307ba3ae29dcc06101214ed601493b4a76f01449dac1db00f93f162cf8fc48f5b109c01887ad20994d169a2914aa3d714148f5469d86961a729d9c6b30d3d4ec627b815ea5cb4b941be53af867a47e48f687870f223bb4365926d0cee0de2346c64b09e212042808f8b0f0a1e1c3b48eed09221a443468317083e1d8a9d6c3791f1a14929d5c34b0d621a829d4c5a507a14e8e2928f8d2605427e17787348bd717ac84f52ed86724bb28a9d10f0ca6454a9bec06b0df14d6e1b191eca44b0c24912471183ba1c42944c173274504261848108a1f30d8c87c5119a5824462903c33f240d450e285914288e30f74238519f86da467a875c35f21d50ab615892890559496e1a7925124b60b02712c1e903a23892643cc8725153dee1ad8f7a9f0f14147c385209c5b0e640c2937c9a7732f41f48cd69a2738b46898d3b04a6347a716ce2d26b638529d3c3430d214e9619182e0a71315e49c453a386ba47c29d0c70912894e7e2d9855aa73b4b3c0ae522b888248aa9c2d38326eb32f49c28cd6992b4dd466b81dd19290f5e29f83d6a68b4d143f251eba3d6148a9cdc50522954e662928f8d06f94e5e00d800d01754e1e0c19386a72b1fbc0bc8812a72713f4351539183c62ef29c7c35f1f1142b61f790aca71b0fb4741538b903a11b440b4cb3a4a2056a652ccb319494e260219038a7074e0c74583e11d454e1e0c38244a70b0f7c663538387ce0fb473e538189d2139c56a4ab389d2139c5595361a6c2244a94fc33d253d4dfe2c08602a6fb16cc2f9537b89d2139c4c95351a6a224529bcc4fd1e82) (ReplayFast.packedGroup 6 0x2d1253ac68514e2192c53a43c9879229ee2028c2094d70dd45358a650bbe09fa34ac03127ed11463108c2c8793020434a83c90842108c2288c3114b7473c3108b4888a3108c21080812172114452d80812172473c5f993d91879296e59a8b450cf62cfa228c081217210141df81a70d0a429415885811892114452d43c98d2a101481883bf034e02045368a790792429c228d1e508150f26202903101021a1453d864b0d2a020420290310d0a29ec27781a721722c045838c410b220f2462491cf0f1a2d121e4c5630b2216e43cf879d1e9e3e7c7cd93c50002114422783c90902422c7884a77989a114c53b4b07810221cc3448687065e0ccc0c1857b0ab6169ca044695880a40c40408b7314ba1a5453c80810d0a29eca078fa694bb0204210842316f2473c5954695880a40c45b986950d0e1a1432c840516e60efc0d380810d121a1c19486850666060c5be82bd14b606c4008803b0082156c583840b16561bd42d08b7a8d2b02041948685066616042c2869516f22df42108a7914f6194c52e46d1963e07d45f04405880a1b44855867b17dd15b622c876282fb300c2b6873901aa3e7c8e6858b0b6216a45e48c3f00be05f47e351cd8d0e19cc24d82cf1f8a2f2285bc1db17bd101685b8405077e30bc61b8591239905f6305817ca39b503c61a8c01185e069c9ac92f926522dd48e68b1aa5f31a1c26d84df25f212d45e351cd834e020434290b9056230d48e68a5b94ea29c43298a5aa65330040d3808100760e2c1678c35178e4be45ba84ad0562051c9945359980230bc0d38081081a0e2c1678c35178e47945ba92f9891e41d490cc1dd17b9479601d91d58562051c96d80faa39b07d45ee51b1970e300a85bd0ab216e401e33a9006a16f4fac85550a5808a4292855c405185d1fe6622867518a91016202857b034e1fe4a008c01186a42ac5ba90a70cee2fba855c59b00a615b439c8f9f0cd60f223fcc4df0af610141df80810d121a1c26d8183186e168c25a855b17ba2f1c0ed87f8a0f32f4c0ed8be89733094c5294405963615ec04086890d0e00ec202809300c64f247e485a3173106de0db83e507c22ff20dbcb1707ba2c4a0d3c3db2152069c0db93e8a0d301440ed86d4a063020427084d5088a473c221501d96360f946104fafa7e62c541ef8b129dbf4d34487898102e6249a4fdcfaf162e0f9c60741a7836e020401d81a725ce40c44fd83c3182927ee04081a7206200ec973832f203a018426d806302e2019476f8c0313f62dfa76fc3df185d2e1622a895c93f70cbc19a826517822d545eb8b8f04a207744fd41a7834e02041ed809696d313548d841a7834e06dc5b441a7a03a0cbc030806300ca020419981a7170a168c1734b99865e0ccc1734b85865e0cd413284db02e22d6c5ef8b8527ae0c345cc816382c64d5a0d3c32f066a4074030806504ca006404086890d0e060c2ad857b034e2f7c76f8a48a03b00ec1ed80810125158660a8c0307ba308a0fdcc0118260f7461041b787b607ec0db85609f63020419a8329035606c42c0824883f707ec0d08fb1180606840c1858718a62f240408f1717be076c8344fb183f630049f28fb10cf219d49ac9007a81e30d27d8c4db0732060c26a868909c2161c5fbc63d186d2e1e33c867517d6503c6044b11989e2b2e33a8c4c8ac307ec83c8b1283ff19d459141fb83460fb41ed8b1b036f020491341a3985e06860c1857b25f1020604081a107b6404c0db41a1959602040ff8561170e30540d08c0f03f62fb458881cf17ee30640d1904e97ef187c60f4b8783060204629858503f62e1c04081ff185d2e1ea028bee95972e1c2b0808103f607fc0c18bfb17d6300c629858515952e1e2b0808103f607fc0c1858727ca314c2d88bed27ea30520d0c183010206842c28c53036f158460941a1810207fc0db81a10b664f9429c479b97e22fac5fb924b16d914e623285b300e642da0d0c1a10baa14e45888561010207ec0ff81cf17da30545ec81a30f3523260168f9a8343158404081fb030623240d085871f61068e3d182e500fe04e45c841a1919214e4588808103f6073c8038581034606845f98c0517c231243cd879f0f463d3c172856d239a01fc5bc901d170d401e4648561010207ec0c18fb1a00e314e344868707324e7a464c561010207fc34486870306305461e83990b66314a29ccb110ac202040fd81ff036e1a2434381830b164f9429c88c9182a30f41cc8c538b02156a464c08103fe07ec2b08b110b164f940db81830a721a24343858d119216042ad83991832185c60f48c9a7b22fca29cc4e108ca13542ea84430b161a243438bf9084214e490c855b0732102c4644bf997d6300c565c67b181114e6270846509aa175422185390a7600b421083ab0e7a1eac2f08c350c9619345654b118ac202040fd81ff036e1a243438183163a2c4458a83990b662fe42ad45618ac206dc04081ff163a07ec58886870d0a314c33d86591645314e04081ff036e158458e81fb16222fe62c293fe95a316b434484550c26098c5824561810207fc61780810ac24f942d88ad10cf619e4a018c5295a302042b093e50b6207ec9ac8bf88ac31584368cc3504fb1a1c342827c8ac302040fd85610cf62faa2b0c1cf07ce014c01686d1056716448364209808a42aa040cbc7036e2c6c5ee820915a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa03dc00500960174211808100f6473c30b8b4880f7012c02e8421039a2f8436881f303ba2fcc5e582cf07163b1433a8c4880bb00140d3808100ba01ec8e78b3f015e05f4594407b800a012c0e68405077e069c040807b187a2f7c0018b5b0f8a2f240ed8b1d080e374a001c56900b2115423784710ebe1d7400187a91e9e3e7c36c93c5018a14ec13885e280f7001402e81cd034e05f4057807b16a207d40f98b0516a60b3c1c58b630cea2d820bec1cd080a0efc04087c502fa01041598bbd03ea07dc58642b38082073420283bf0102078c0ee8b0f03ef0184159417d9666077459840af88aa3edc3cd405d800a012c0e6805d015e07dc0d380810d0e2f845ef8b510ad21a543e28739177a3e7c0f181e11f8a2c3c5ea849b071641747d940af80ba012c0fb8031015200140e68405034e0204318817d03ea41840f981dd0e7a1b5c3b0846f08e614747ec80af0f8a2b445a9803b05fe3ec2057c0af179505f63438c3d16b615a434a87c50e722f247cf8fc5093619ac82e8c4280bb001430b84052062160400281cd010201745e9817d03c642da0becbd3039a2fa40ee8b1d039a069c04081dd03b22fc41c590a518821fe45bb817d188507de02c84550db501ee5ad8b5103ba2d3a02ec6870f8a46f4469845516c9001602581cd080a40c404086890d0a060c002805d188e473c2c0860316862f8c211807b164207dc61f81f303ba2fd45e6838b059e2c420fbc62118a101ee1df868709b6137c0fa81f103b630fc5fa8bcd059a169c16784bd171217a462784a111b50176002804b039a069c2b4842100ba2c84029802d07561ce43a08f9f0da607dc5f181f103b601ec5fa8bcd214e0b345bd812b171107de5908c3f0b2207dc0f191bf17ea2f3433582cf189d017602584210baa001420290310c5600ec0d380810d121a1c0c1857b25ce114422a8b5f0067018404084d50cf50016202903100960efc02e8453039a069c04086890d0e1a140c183c5239e1604301822b000a00cc2f488cd11a6102c2118b3303e62cd4852838b14ba2d1424788e28067012c2298081239e101481886890d0a1604301822b000a07342a6803308462ccc0f981f503ba2cd45818b31071616c45a28675168d00ce02584530102473c20290310d121a142c08603045600142b181cd034e2b8c01983ab1e9e0f1a002c005167d00ce2c08081239e00cc0188b2b16f22ccc85281f316690f1e22981a70ebe11ba1e2c4052062012c315805d88a61a2434381830af60f142ad88d30846017421086870d0a0f1c32c8c48878f1a14474864b11c50f1622985a70af6069c34483350d0e0cbc0c185bb08a21084211805d17962f841338253155d01760408a5a80970f24601804b180a1884606404b880a2ff43a28c0708a61d146038597080a0f141e48c030af62ff481881a701021a24343818308a2191421287b7166e1d1c04e83c70096014c02e8b1316fe4ccc08780ce8e8b0f1404083c9180615ec0c186870d1216842ad801103621f145e08fc9039a13545eb81db162619ee78293328c8b0f24601857b080a40c40d380810d121a1c0c1845117ae19142c585a10b4e301c5e085c92049191634486870d0a156c7e488e90bae303430d8c070b2e183412782530df22f02228cae311a62dca1e2c3c9180610145fe81a716aa11541e2874508a22f5a1e2c0590d0e0f1c1e2858b0b36126c3398c0a88a31ecc9058c070c3630321e4c1cd17ae07cc0ee8beb17820b3c32242b3880e024a0e6c4052062069c040868905662ff42288b6f21720f24601859127a219ec59b91cf180a16e43ce87a11f3e1c545eb87e9214a0ac429f90db045609ec12781cd08a6184c60341cd9f8e41c45e0804b03991fa65c78bd706520cbc3428beb070629aa3cdc05908aa41c233dc0a907920204159845116de42e40228fb105622fe2228c2b301020ca426a80e708a230148e7815e88a30acc1e48c030b22069c228853f0b0a1fa4605867b0b3e2f0233dcc091806039c167867b0f351fa615983c9236111461e482b318061144322cb871815114615983c91806157c2028bfd0d121a1c0c184510ab616c42d48bc1238e301a228c40507920acc601855f0b22069c2dc879d20620e4404086870d0a21e43f488730bae1ae4322865918110f261598405034e02040c1857b07922ff4344868710e2156c2d08c0708a629ba1e4cbfd0d121a1c2dd8c0d0ab6186c603845310e90ace2029031034e0204344868703061144159857b07921084536887316e50f26159857b079210140d38081030650043448687185229d4247887716e50ace22883c90066101481881a7010229c42c28a770b220acc9258c2885673e6c7a182b294ef308c6208421091e29e2538c4510ad20f240198405034e1a1c3428a710b2216e483a879f091e3d3c7cd8a7694e311442b485d5079200cc2029031077e069c0408689066a1a1c1948c23084229b443983ab08161ce439e803b0f5606bc1159033187e3f04124940d211e2f22228c3c9080a069c343868514e230942c084511846164483a848f14ef19646144a718792101481881a7010209f45838a771602123c538887718622de604086890d0e060c8e78581167e2dce2dd855a94ef02042118a79091e312453b861518812c1e2c8878d079209f42c881a724962c060408c49239e) (ReplayFast.packedGroup 6 0x392c1cb8e7d039e05146b6805b1d56187c3128ea70a763a9236dc3990db21a5472582e9073237dc0da81cf04220e641cb8e7d0ae200d4755861b0c423a9c75282530462432c018443d817610f475246d987320e5c73e86950a56082c75183e91d36081c0e783db00320044048854500221b640d9839918263aac2618e0108f91b661cc8e6d1c963a8c6d68375072e39f42b18c1304563aac30f862509863a9c752825304f21c4c3d486d7a066106c23e46d39c9e0f7472346d187320e5c6f2469580220064823852a8cf737f41188ebe8c8b08bc679463d884e22322f1c5e31d060f7c75745e387c60f7474545b99d660f74747453b84621e4c7d04539a0aa124a295c397073214e429593830c4e4eea29cc52b0a72189c29d45b191e2193c45b453b87320e5c9ba453987320e5c9dd452b87320e5c2958cbd198e0f74666452b87320e5c29583e507d639f2295c399072e3a0c1f08e9a8a5319ac6e144c387360e74294852b09c5123e02f82530f723e82238c399072e11c46d183e31b5111c61ee83e91b5d11be916903288a30fb4662432182fe0604190444d9dc643e221cc64b1b8110161cc801900220e5c23d8409080e170c04743fb8a9a155c33943c986be0de21e3c5030a0223921d6c477245d06f624781bc85930b2482f43ab80ca12b213ec04d07de01f20ddc0d5037507de029802b0de107ce2b285b883c30db437c41a986924392056c4230159069e2b281e92125068e21c857d0769068601a83ac82fb13d49d94031846207940cb40038062308400190a908ee1e6202ec05d177a07845ea40818c1630ca03dc1dd178d00c600187990062020478b85fb186101760ee81f3177d012e2d5862a8063000c3cc80811e2e138426a85d508ca02e422440038352000c0d0803100ea14e4025403382f24eba001c00303520684018804b034e00cc2af805d17ae2f04028807b0f6a093ca088c0680bb012c00181a7006206a40d0803311923d3c3cf84c3178d00ce6018bdf179200b42b4842102fa0eaa002c1e30b264122001cc31006606a40d083990062012c2329031034e02043438183239e160400285e918a616ac0018423167e2d0c5998b310ac6476a001c183035216040d0800300ba300a019c03100ea06a40d0804b08ca104402584652062069c040803314d9026e8098bca806700cc0d481a10062060c5ef8be103c616046298bbc806706a40d083990062012c23290310d0e060c0fa81db187a2f2400285b30bd100c602584652062000c0d380810d121a1c0c180310af606845fd8b1500764b9c04d8c170842068c60c845100660f1a0d1c61b183d026e00181a10c42307a018c00304fa2c54025800317f630540188c17084200ec2329031034e020419484d503062f6404d8b3903ee2f0c0ee871110e62d5c03081a2878f115c5ab41f7800602040258bfb182a00c460b8bd9084211948188329065e07dc5f681f3080a2e420fbc00303ed026e2b187ad1eae0f1c60c87c516ad00c60018bfb0096119481881a70102473c0028b3917b208ac018842320c21cf47a786d70f3e026c5ab83c70f8a306482781f303ee2fb21e3cbc327ba0f2213ec3c704fa30ba1e4c1dd0f1909f613e83990d12138426d84d5030630c461a85810cea2fda1e3cb1b185e30041e383c90306314c2c28c3487930f1c025842108ca40c4033803b01020f242478b7523aa2e5c5ee8329065e0fec5f7840587060dd453243c9810216cc53c8f5f07920fee5ee81f317dd0f2626d84df059a46ea1e3c04b0baa11940d3862b178e48642c985ab0abe1a242dc879f1e9e3e6c00093e120b5068e04e808f004a03b40ad404b8352012c0d143c580c6474203dc1e300f50ace0fa939080f7014482d404b80963084619861f1875012e5ee8c21010206a403d8c011842012c58d81a701021a1401681f5209e1e7c3d08f4f0e2a0acc8eb438b94de1814305901304ce294a159c93f0bbe24dc305827a8353000c609404b8006012c0d48c1683ef0b3c1c59414839b19d460d41a98c4a307a0bec6cf276d012e0d380810d121a1c0c183990342012c6018c3d239e160459f8c530ab62f7c0188bc90b1616ac61f8253018a01ec58e40c583b6014484d93b680970e6434486870306012c2d5855b0b02187c62540afa0264fe2025c183009602bc629858120260fec36840af810202bc5de81e300f62c3a057c08103ba07d4586807b87f6489a025c07b0096069c04080af188e001423b8932815f069c827879f1e9e30c40d3808122f6001401391d880f7000c0c18c050b0201765c3940680970e640d3868909c2136c26a8183009601749ef904f0b02314c31e93db189e503c565405d87321a2427084db09aa060c5f085810c7a2f9c80393ea8097012c5f0862517d1012e61983990d0e060c02585af0bd230c2025c79d01aa012c1cc8081066a1a1c19484db065e137c0c190990b6601cc62985e903523d7c1249119023a12da025c081066a0ca41978267009618941248bcb18be094c2268b1e8097069c0408bd304a6113452983fb164d0016344868526fd000e53d804b039a069c04086890d0e060c002805d0af616847e4855b002241ec0d88615066a0ca426a861b049202bc2108be900062d943e2907900f62c9a057c61b189501ee782927e80bb012c040805d0842108c03d8c3d239e)) (q (ReplayFast.packedGroup 6 0x11c6335850b21d511860f381d103d2325a153cdcf1bb2076c641425f9c1a075c71e41fd83fa18142d8825f0a0a207440984e910d9097e8c085530a9a184c230836b03fa008c008801f06921d2479c861708e202ec91b9037099e13540b780fb04be0a9a238c36b0a8a00443db821f048a48a418281b088c316c4282846103fa18141cc83970f5236e46d28dab172616741a4861b0e2e1a342388db51b223e242b1835906ca0d8c1c1884f279a087c1648d888d1b1c5c3dc851e8b6307f424ec81d08d22082230c1fd0c3e18643b084650c0a1414230848f1de1118634685b10a0a1a340fe861f0c321d842328605271e3e2429188b910aa0c743c287871dc61d5c35388bb0826118422f8719017a127494b88c0897b133c25e468d8d1a0d1434e46c3868a1b0a346c60503fa11943e2861f0d1a18643b08f8906b23d6a3e2c68d03fa187c30c876108ca18143e285051f12148c1b2878510aa3b8c3bf91ab11811f1630281fd08ca187c30c868d271e1d868aa87168d3b187c2a9854d21ca184a346c6190c3e16c434693430d391a362a285570cb614ec76645b18c32187c0fe915508ca1d7c8d58827107220b4346881c83fb16c420d85530a9a0e641cd83970ec213ec4389367088a185c7448ea11caa3af43e285910ac621346fd91cf039e42440168cd503fa184c713824f279921c62d886050aa6153430f86190c2645540d488391042204c275850310db0d7c24786aa909b158c01a81e9212116c61cd839708ca4d9c2d885fb0baa119423e8839109a1f7c77684eb0d260d0c3ff484d8c0a3bc43fa45b188ca11f42ea85fb0c2e1d24426883909d616c4349484d8c2e1d243e68ee30c0a1414355835f102516c619e8343110914ee29d85b08ff321b44398f9310f11fa600182448f8b0e641cb8e891d420f7c75e47b98f0a1e1c7718eed1de221323dbc003066a0ca4122475f8ebe204a3d9d2891dd246d2238c47107320e5c6d28dab07be36d23d7c4eb067a3e423d4c7f502ea1fba3d0c285257d1e4e1f38cba8ec30e6c1cb861d0c2a4d9a3afc1770fe91d7613b92ae8e8f3e341bc474588d2148a3a0d0f50f0d1cf63c285248e7317dc8aa471789d613a447047138a06141c42e4711a2223cfa381c4fb1e290e1e17f83868b3b1ac477b85450aae16748c846fd8c9e3c4237dc01f0db313f41ab91550d421b62378c35522251b6e0c682771bb111f627c847c8db317e4901444b87360e5c2fd844a84b3087406182588a37146c31446d78cca4272369c5f924211a561af86948da30d5c0af46c385fe1c0a2f0c3450bc11a5619c930126051a066f08dd503b6323233dc33d227d19861a08f1b221d18a634284fd1e29178e1428303216114ee325853a8bc30a1417f82bc8b730a1417f836705b9165e2348f928a771934456444b89f602e4225452b8f0e130e776910e891f3e1428f447d87360e5c8cc43fb89ee0fea202c66b0d0244aa1fdc3a308f614d4357852f0a2a0fec2a28557080a20b4782866b0cc23ef4765446f82e63b5a21ec1e903a238a21d1c031102d09fe1b48fac840b145c8c141b98ad64f2a018c52b07320e5c34a81cf087a00c42f182050da606e470f8eb91d06178c30d86210b723a3422985c9091d082e27a9156837310f41ee803103723ac41cb85e30732188475c41b9887a00c42958695072e178c1ee820d0372082c36886d3039e08c40ca86f30e2a36cc1ba827e837339a41ee8e6e806306e434a852b0062082c703843d08de017c1d181b90d2a00c436c81cf072e3a4c76381950dde03547d0861d1d9111be0dc852b0d2a00c41028e30874739840dcc6270061065611891dc80631b6421e8695039e14ac1cb81b9032a3a2c69b8ebf0ad211bc30f8ec11cae165c2e4845d04aa482c24784c30f6238a41d18f71040207f473a80311bf911be761819583721b6421e839707be34b47468e4708de0e5c21e83df0d2a14ac2c881b91a5a1b64746855f08fa37cc29d85e11c3e080473481cf0de60654147829726863a422f0c695039e0e5c7238251209641da29dc43d07be0e5c2958695037234b436c8e8d08fa37cc1188e4688fb16440e781fd1c8e387c83b86fd08df1ecc905853b1d1d09e61b891a4837300441ed80190a56024436c843d0d2a073c1cb801f08fa106c23c80cf01a2093c23783df1c8e3a342af853b0c523a3c0dc820103fa39a46f9823120661ebc3618717032a0bbc13c41b99d1e17242af8591049e0dc40e78e1f04ce017c0dc83270df63cb43d485e10d161ada29dc61f1d2511be36c801f003211f406880cf08de187c761446f872e3a2c72b8371083600441ed80190a56024434a81cf0a8a3b0423793c91e6a38040d9446f9d7e15a46fe867b08de4772261cebf0b92073c247860d1c521ec40fe87a90cf640ca23ec3db0a761b5c261847c891f165c247463d846a18f236cc6230c4a1b5e761843d07be0e5c749453b87320e5c1e18c2e887b0e641cb8e7d0a561a5429d8e23040a3a8c1f48e9b03fa37dc2b880351c96080473681cf0022007c36b90b30f0200c4677822b08791b5e1cc8eab073214ac1cb8e7d0d2a14ec7118e4b03fa37dc1028ea307b60fa474d86f30f5615c4609861f0c4a130c7538ea504621b5a29dc399072e39f434a852b07b6006400886d91bee1b6c736820d1d460fa474d80910732) (ReplayFast.packedGroup 6 0x169c1018c3b066a186c197826b0df2019431390130d0e1a240c2855b0af230cc0fd80031842304c5d78b1b180200d40f38742810330ec040861b0c4e15143108bdd20521f2419a832f04ce000c19482450aa630cc28d8c2107d62c6a28dc59d10e608c428d8b9917951676525851b10e51516106862117ba30cc0018baf178e2c6c2a28c308aa7000c5e08c0516262eac6038545846241a228dc1d103ce2c32259c003177a2e9c0ea8b0e810330ec30d8c3b0a361514259820d066a0cbc13380110d121a1c31385bd0b8240742ad88cb01022262259c4df09b612cc001833506520cbc30d862104ce09145ee8bc70aa616742d1825314a629541e08a568b47000c5da8231188d1676001859c8aa7000c2a9859d83a22eba2a9ca4d14960f04527454580060cd4194832f175a2f0c2a28003175a073c1068b1517b200ac0288621182e15ac11881970dde03547d0861b183115165ec861b0c4207441338c19048a305c12982311489146e26d84df1fa2146a29dcbd707ba2f6a28dc6870b4619ca25ec0351e9e3dc40d0865303310e66129839888fb00e4031814101210fee5758ac5158d0e76191815a873307a411791b883fb07f46ae8c6f0256353a0fecd4b18c604a463340238046270c17789c080470bd417d8a58803f00442c091bc803300348044011803e008c08b802308fa00441ce83990cca007c25e8f048023199400880190df607f41fd849d119a146c455449da1f23b947cb43fb8032226c28d889283fb004400c849d06be0fec41986fb03fa233c46688a909ce0ce47c38e8508ae4e8a0fec01f0046045c008849d06be0fec41986fb03fa146c45588ad08d6139c9e188690f0a1e4405e870f0d964bcc440875d10dd146e1fd8833093a1bec19c85532745004600f8019093a0d7c1fd883300221bec011885710c2139c9e191ed0f0a1994771811710ba11ac87c884f0a36214c19c93a28a370c0c842401f803e11f61fd8833093a0044389914b0fca1dbc00c835f0df647b429284eb08ca4e2c23e8838803f19ac1fd8833093a1bec9d788f50022146a00cc53b00221bec00c801f019e1674410453b87f620cc24e80110e261bec011839908ca11dc2a285230f0a3b8c9cd86650a76155e08b84b88a7714ec416454587f6235c419453b893a0fec41980110e2645321e3c36f021e0c0c84e401187f6004437d83991b5a008c1fd8833235620541e388af11ca127419c86fb03fa36fc22993a2878f008c1fd8833102a1bec24e83c70d2a22b21e3c02323560f1c37d849d09ce14843c28ee3229612840878d5e8023004437d80230a8a155c35b86591b96178c29d46fb87f61bea38bc66b21d51bee419849d06be00443af8023235620b41e388270cd644ac87587df10163bb440a91e7107118f6142925c8c531dac3a845b18cd615b6285848109ce147c3c28ee30ee21aa435384a3063a15b22cec1fd0ff1008e01185b08a9b192c277914280470044011881288bb36dc3ff8daa8047007c00c854d0fde4ebc41c86290b3a20b428c80cf0fea20841ab835f05f60e64011882725fa139c7428f8708ba1bec3a48d9b0c4a37322cec35f0cd647b427388268a9b00449ca449d8022204a225c33905da0de21d6c60b1f0d0e5e05e839680630d9c01843a39a4e4c9c732425f86d23cd2008c25f222e00421cbcd8d1b0d097e2ce83fb1066097c28283a300223cf42258717072e148a1d1c0111e7a0fec419859d0f5246ac22583c70e2e097c28f83978f0e3bb441c8f3f1015097e00883fb10663b5424e403185fe4272008d18100620e5c0118011003e205c23b80bb206e3cf407d41ed8fba07b40f281e903a238720f6c25f03a607b21cdcf851f150e5e8c083a30a9a18f41fd88330f520dac1cd839706920eb49b3470389f6111231ec3fb106615349d5839b072e4d9c2ea863d0e0613fc3e247f98ff21d246db87ff88ba340a3fcc1fd0e92114c22a8d068f8b1ffc41c834309d61b1636286928aa711ac410454d90aa15142a9854d0b8a1eb6182916a8aa70fec419886d07b607f42a98545073200441cb801f0b3a180c05d87c50816170c0d78dfb0ff220746698ca118ae32ec66885690f5920762a985450c06079c40e8e528f8b167443683db0aa6151430181fd07320e5c7418e9b1d62393c75985690f5a1f1422e8cf1201e34ca438c25b05911fe628287f890db0fec24e883290ab07f42a985450c5e18ac35886028c7b154c2a2868510da180c61883fb1066215431e886d90aa00c4197832909aa0e5c1cd8443102e0eb61d686210711215600c801f10aa034442a83350652136c19781fd0032007c13380cf07060b3468a485590e200c434288750c4a21544368817075a207640e88390bbe1ffa43ac39903fa00c443a88cd16ca307c22e8c5090eb07f443886850aa615141d6860310aa2d946288c4b08ba1f12439c003175d21c6194832f0c4e0e22436c1fd066a0cbc1358c4716ba2f8422e8255114121561cc8c170732000c5d68b5703fa306419a832f04d62f64118825510f918f6008801f0176000c34283970f8a21546fd8bfd0c7a2cea42ac46910391fa60018dfb04622f6a3e2c8e911a6177c44747b9866a1fa23b0c3e307de32e2183c3071f291d260fe83991b56340422b8db08d3b3cc4384468d89de1204075915283fb07f42d8c3fb1065))) (q (q (ReplayFast.packedGroup 6 0x2cfc5818de71671014e00180c50136014c5d98c3d1bce305a029c09b02f6010c001823117622eb40fa855f21261644029879d202a1f442d18455169a013c0dd8ba4809f1a242d682630c25001601a80811876000c056804f013600145d882311879026e0018b0b04622c7a002cc3b010200d4056804f018a000c1f781951766159401580050135065606283ef0006157c1189013174a015c31590c1169903163f48c24809f0efc00180c5032a37ec58b81e90056013c3c04195815a0654860862a832b0314001807f03322c2c0f49013160a000c19a832f042609948508b0c818b031405680030d122ec461e8b1d0ad6079c01581970de61eac38a827b049e42d420d903327de30fa062c0ad00fe138426a844902f603146118c3d167e10944a440c5815a01fc0ca80c483330fbc4a3419582f6251c1f78b1a82f7000c0bd83ab176505ee118822f168103161df80031bf62c5c59d81e92166013e37780d5018a2f140c28c530b06013a062c05120dd02b603f80030d121a1c342857f055e180c30b8e2d042602b40628dfb1676309c1cc8bc4818b0cd4197826702f60774062417b80062c345d28bcd215a2cc2062c0030b2605ec0ca8b0b176a2cbc1f78253005203120cac565045e12b4581417b949629141f78253164102b60018bb1163a2cfc61f8bc908c208bc2cc407f80060cd41948243055e1ee201ac081185e00d4610404f985219d41014035832a30ec0db804f0c2e00d203ec011006e0ccc26f809d1fda024201acc3310e616341f485630d12136c197868503d202b442681f308361e7c3ce8f7123ba08ac301857d00fa358c8f48b9f006a3dc40cc8f4f034205ec1c78685097a192457386070d7101f62b180351ee206647a781a10c9e2d12027cc3b032a06dc1f48563009e185c03e802d03ea001403f858d0e861e3459c9013166101fe0018bb5015a2d0a03ec07d1641013e61d8195036e0fa4027807d0c2e2c8203ec003161607a401a85630d121a142c6904f109a1e7c20d8f4f1ee206848ee81990456180c2be864f1645013e61d8195036e21cc61d808103f600446f381f5005a06141f485630c2e0e2c827879f0f463d3c7b882e50342066413e807f00fa03ac027901316ae2e045b8809d007e3bba1c5d013183107ee1f48003066a0cbc10981fb174a2c340f48de70c2e2f0c1c58bcc83f70fa42b18003066a0cbc0ee861704ce294c1298bb5164200d400241b780062eac2b281b7045e2cdc0fd8bc1084e2c4c256c3ef088700ac00244279782000c5d585650652135401b93e300ae2d540308091028e056a0fdc003175606dc1178b37084e07ec589442780062eac6f3851a836f000c5d58565036e2c4c1f7802b000a379c28d8bc0836f0cd41948003036e090c5d5856503d2136c19780370c2e301c0fd8bc1238e2fec0338091028a4f8c9e08b8e83f700dc9e741bd81224cdc7ee41b780062eac0f481b7162606f41ec86172026301c19a832f1782099c1298940837b0cd41978a4b0c2e08046038bc104ce094c54141b780062eac1f7802b0f02185c7b88c070f3e16340f941958102000c19a84e1065213543428245088606545fe8bab180630140bd856b046207a40de8a9b152e222452585d7084a2cdc0db821316260b3c0158c0b0f02163c333853c836f08040db41bd837a14fc6018bfd07de0f641ea8b12837b300c9f180111806000c5d581e9180a08c42b58bfd09aa13842218335065209143448687152e221c52584250c56156c9e38b371f8206de8078bc100ae2d520cac4d509c2110c0408003032a06f42c481fb1842004421380030d121a1c21083e9036e231c3158bb70ab616a433a8bb8884f004400183350652091434486871762308c1188421152e222c1ee862b2816156a0fdc01109aa13842218003066a0ca412286890d0e162c2ad81fb1762308c1188421111507ee0c2859327c62f1421088c6837b02040ca84d509c2110c0018335065209140fd81bd0b1e164c9f1820308422a5c1188bb9059e2e92101cc2b059e2f120fdc64300060cd4194824501020ba426d832f1762308c1188421152e0f743158683182a181486087bf02de3b8c7788a08837b1354270844327c6000c0db8dfb084226120dbc569006a08c4835419580061a146128bb3187a00d42b881e907d206540db906d0f3e3dc48f18198836f163c2c98ec5059e2f2a0cac011187a000c34486870b1231240ca858b0b26156c0c28bca832b000c5d98571006a41b43cf8f4f1ee2068432781988103004461d80030d120cd427086870652136c19784d5010206142d38203059a0b3c2ad8621201a15742bc861b0c4e091422181fb037a06549e08b8f1736000c5c5823114962a5c0f38421084e2c5c8078b3a832b01ac26a84e10886065425681b70a37404c5fd41958022135427084430d0e1a240c2855b0aba0b3c28d8c25185230ac3198c27000637ec0bd838f0b92165435c87a70dde41340ca8b3b03ce403c58b451b87ba0fac03584ad20262c52256c32909aa12b4807815e875708cc59741bd80062f6c5d38be317c22f5c5f28be702f600d42e48421071e165431987790e7e4a640de83eb16d60eac58741fb802230ec04085a70c42189c26a84e10d0e1a240c2855b0af2110c30d901303f62f6c5f18bd90a762f845eb845308422b8a0fdc0110102) (ReplayFast.packedGroup 6 0xce484f442585f646d2200c2730f9d0f6632791428787443c7a68f8a87570d0c2ef805286230d2427b90d30622056a1ccc50103fd0e367c685208717113c22987190fbe1a9a188d3bf04064832157c33d226e0dea14dc60124390a6682a8494803f087c1328f25003e090a09fc13f0dca0de214bc18d1c050a5628b877a8507145c7f4801102d909f60b9835d04f71ba40b2424b85f60cf411ac1730f6508561a8869e81130d7c8f6400b87d6002a042c089010a0092101c09d007e0042100c16f0646057203cc4f50a2e0d5c0ad90d3235e3fa40b6809d0021013603683d280530134014807881b3036414186dd020907fe273852083f7120428084a483ef010c91583bd0b061a8a0fac5cd01421062008c0111ddd07ce0088cb2839b004492d41c380224db20dec011248106ee0089250836f004495b410d802204320d3c0112645068e008923a8343004491e419780224912063c011018d0656008924682f7004478140d580224462057c011226502b600885e8813700448f040818022179203fc0110be501f600885dc80bf00441c6405d8022156a012c01100490166275850523da148418a936e80a713ac28286c4809f1204017c4ef22a500ae01e83b6800300ac0298001005e1a1c26d84df096a4f52017d0130057014c2da800100060174017821500be013c5e38bef00562c6c001833509c20ca426d84d50666137c1f68baf186a30042c18ef903461e3c15c8b751862092c59e8295046a291a015cb1b000601741f38baf182600ac2b780590dde12c406a90531705017e029802f00062c6c5ee8baf178e1594221402f972e000400180530b6a08449eb9041065e0ca41c1805d005e2fbc1ba8bdc805f000c19983290572296401786850cb90166199832f05bd014e6178c3b0002014a02bc03d2071014e19783290706136c26a8fd90c4e14ba017c003005e2ea45db829916cd00be7d4829705362db2005c02f0d9e4fea000c001010230ba000c001010230ec0018bdd00a6002c03a821300ae01ec499405787ce01ec0018baf178e304c02880af18661b5411886251861002e0058c3b010200045ee8053015e015c19a832f04ce01ec0018329161a084c59082530c4a091404d8a4480af136c26f8dbb00ae0514686405780ce0ca426a80588017015c61b800100ae002c5ee805300fa304c056846501020cd4197826700f62e5c9f88bc700be30cc129807f148902b634384db09be30dc7e8905c80ff136c19782d1060a0c240b68a81138e05cc500405780ae002a02fc003175e08c402f407d80fe0f0a02fd3d30785015e33a832909aa0f0c61a8ef902b5002e5ee805300f6000461d8003066a0ca426d832f0016015c056805f174a2e349e08063028a49f4121807d166102b600183350652136c1978bad17224f04031814524fa090c59c807d845e251a02fcbdd00a601ec80d4057961a406c58a400b80f6000c0058b0d16162c9458a85650b3e47049fe400b80f6000c02b805f001615942b1855f175610045d9405f89b60cbc02f8b8c8017000c27084db09aa137c0058df10b3e47042d48bb48017136c197800b1722017e16893c08017136c197859f2382153c2d48b9d278247a4031814500fa02445a1800b15b6423202bc00317a22ee460e805f0aca1ed430f8c4e80a7000416780532026015c59280ad09b60cbc0bd8b0880af00048098053059e015c5cb832f09b605ee16693c080af0f9c7d78c1d00ae0732056cfaf00ae07fa029c4db065e02b40bd805307864f045cb417b8402051404b40ad840201947df4059a4fa057202bc6870d0a4d3a027cb1b07de3082000c00117b900d69aa872c800b0f642b04001806a00041578b68800300d4000803d032a013c9e78004809f00f426d832f266e0242002c0ad010200d4439807f066a0cbc3b28005049e099c1328605017a43040278231187a305c5e585652799013e87f8a06800b020401a800110e603140ca80ad007a01fc002817b00ae013c02c82511f322a0c1188c1680b32f245e1805908aa1f420bdc04f032d00163b284e109aa0014224817b152e2e6c5c984251659065e3b280c516b62d3c5ae8b570aca08c402f905b140e127454c4195815a000419a84db065e01940318061278205c41328f01169503160f481d11791015e6118bc50aca015a056c081006a0004439807f066a0cbc056806500ce01840ca8265032e09444a080c504622e1460b4197832e2d6a0ccc53f207102b661d8035015a00020cbcb5907c62d5a0cacbc917860f8c5e240ad807a02b404884db09aa0c449f640ad807a024a029c4db09be0b3c25b87bc809f418c315400589b60cbc0de4001806a01fc0408c3b0006001402980ad000237ec5d88bb316162eb41f7855f03ea424c525862b0f3a084c7cf879b009e2d32000c003032a27ec0f485651496084c0cb879f0f3a3dc47cf8781000200ac58b8b15202a41c45688b20832f07a40cb8c0f0b2207ca0cbc1e9034e07cc33482cf183906566118c3d163a30542b581e707ca07da056c05300fe1a24342857f055e180c30b80ad032a308c58e8b3f182a30fc0f386f4832b004405680030d0e27ec0f4888714962a642f982130b16070c0f98a830f3e182c7b890b3168502b6001819480a7000c02982af0c2e02b40cacdfb17622c2c5d68b2f176a07d437a40ad845e)) (q (ReplayFast.packedGroup 6 0x189c1ce8213028602422ebc8350c96208a2aacfe7041d0e760c281830422189c7f342bb8bba1fda107c7f70576026437c87f70576083c3f785470b2615643ae865b0aaa060c2d18e0b1cce001411585d7045e3b3c67b91750c05083e15d87f701321fc43f5818503060844313820f0132153c2ac81890b261adc27b90050ce60b8c16f90c907391fc63fb82bb06121fbe04c87eb901e1fac0b987f085771fdc15d85dd8b260614010818325fa1774107821326e618846ef45dd8042164c97e8185001e005c0c183010422170c048459386ae13f42c985470ab2007440a865f072f4a8c91b42bb8fee0e5c18082ba872f1fdc04c85470ab2196c1cb85a30bb90e5e0c288c310ca22cc19c82ef260e144c374872b1e4622947738605072e472a347c64d114d177604c81831b2e372c6c2800504620d0c6e4868f0c421f6440193050d964934407430b89ee401204cc5470ac6164c2ac80990616196c11580050bba168c73345dd8a8e156432d8563070217743f740998ac60d1c9c3818503060262401c35f101d1ffe0c682a28ff3113439547f586861c242ef91008fdf0d4c79347e9a3ce1f34771914e8fbb13bc3e447d1874234ba3e4d0ef2271163e27b800f003a056c2c78f328f8b1f4c3ec871f0d96457a2b2c34f01ea15948be475d869e1d7239fc2ef0cf516f627582ae85770d3c15d42a7830a060c153873f0b791ee60ce92108b9704c463b42d78c5e172c31842d385ae0b4c19b47b59fa605b2210c421210e4a623d9c57907791eae2c390a4837306e411890ca8f5300241e947a789d619343e18f3e8f470d5c9c9479f85de094a3cec4e7127115ae357856a8abf14148a6445187d21142195c32b25d10f1601c83c480f3157c03c4209828608220cac32d032907d621b81f48bdf17bc911479b80062c2a3c6c00317610a4e19f82928f030db457f41a19c0206820f9c34f03e51d1e0bb88688e1b05dc742433586c61c320cac33503291c4e1b38f548c830a3432046f3a172091a349d1410f0916b627584e714fd157610f931484a71d1c29040058ff6164c2ae82530ff60d4c0078021000a16b440140059006001436884f70de6151c2ac86928de71b449c38185001e061c0108189101e1fac0b987f106e2145c78582670a7a186429946d18da2203a002c18703064e1c2fd854f0a8e0614007801700420ef437986f906e2469479382671ebe14f45dd8bd3181a185430c8005183e15c49e68c448de7151c2ac91950d27196c2d1836d001e0084793853d18a916b687283690a7a16b22aec2530aba1fea2c9c3550e2515762ae824f0aaa153c0c28017003a034430982508abb15742c98353270e1c4c3128fe70d6d164e2ae86f9030a060c1a984f7270e056c310880f04ea1fc43fb8173260a084c0a387ea8abb0d1c9c3855d06ce0e241c18621060a01ec3fb42538ff61e04129869284a3164c6a282511c65094e1a3938710060d9c12946938ff61e343c087fb101e1bcc19183590baa17e42fd883510320cf427886930fb21b2c1bc82e905de0aec40346f38baa17ec379835304a51bce0c481870f1e22743798353066d1e3e34293108de700041af880304ea20d43fb833d09e2170c34993050fb20ba491042539e4e06145c68ba304a6185c379478d86a64e1a3c0c7fb0a9e151c0c281870ab206241a9938706da099c063861717451d7e18487f68ebb0c3c15d474989e24c82374c6e923691d0e8e582551de11cfe0c281830e2b0a9c0e881e719251c4e2fc93868da70d5436945ad86d216b2387c36d05cd1bee30c82688df31fc44178177101d1bd69c3862101891bce0c38189173a0cda377c173249d1ba63958ee71dc61ae2372c1d716191b3e0bb84eb0d9e1b567a68c888da31fac0bc882e8d9f13ac93646c58a0e07fa35cd1cb25863bc2340ceed2319192628384eb0a4117ce28286aa8bd7102410684068bd313ac94d45e589fa1b422b1c3670ac5178e27593a68b2718141d1825504a6345a2b1c5470ab2156c34283291e7a196c2b183890b4600041ed8685030a060c5db8bcf17ca08bc1188b4518924d8c310841b088231046048593109917762d18be48ac7060c79e85470ab2156c342865b0ac62edc5f28185179e074443580010b860c1498240c5830a060c03d8bdf174e075c5de407b830a060c03d80c51761175e73382311c15167e340859f1c32075465441dd9ba207746fe45cd830a060c6f08e0903ba37522e4cded1c7e08bc67545c1854e16f664e81d51c1916b60c38189068e0cda2d1c8350c9a201a2cfc1e703a2326209bc137196204d46324137826e04cc6aa459d8b3a04b40998d4c8b3b31940948c688b3304e40968d668b23145c00b801d1f5605b41b880d08b1f0d4c05d458d9af631b46c581d51b05162e1af8589a21e3c1c225456f8a1a040c13e456b89ea47f423c85f7224d15a623a85348abf1a142af4565801e00746c080ba871b0e341be456390fe193444845619bd60df22afc3571e4d15761b3855b86923c9a00fc36d043e09ac1a9833705160a3400f80b1016a00922a9c92108d2247a2a2c26b2582065a29ec003066a1ee4121861701a914ee1b591848a37470c0b242bd850a0c0c15e44e18c02487a26fc4ef0e3112f621584cb092512d61b88fe88963089c2f544ad8206333a230c48f21f1110e2ef82ae884f) (ReplayFast.packedGroup 6 0x61c0d4838110b2227c3b380c30c161d5c23148078fe210f427793ab106d1fde47393ab11a11a8624b87f1087a1fdc4038349101e13b427788d90d4223ca407c7f70fe2061c431815309ee402c073843d071e0e541c986f4892f1fc40c38819101e1fdc24b8862903310f440784ef1039203e3f886b30fee203c47948038fe210f43fb880309de206435988f3030e203a40cc43d100613bc41b87f102fa190c1a5880309ca10f427687f7071e0e4480580e705061d9c3b886a1037a2362401c8190fe21acc3fb881d11e6125c401481d83760c742d1481988ca14d240bc7f10692433a409c3950726142c3b1443d8fee23ac21e839d10bd203e1ce8866887b061c21e88be90170bd433f48078fee142c2898803830e218a0ddc39507220e4c28581ba8fef1fdc23287f10a2a13dc8f747f78fee1fc41c78395072613dc86a900b0152039c41287fb89da18a6215862909251fde40d87f109ee145435a91fa85b30e3c1ca82d88fe310f440847ef9de2115c8e54755815210aa2ebc755050510f62c9843d0bae1abc41b45d788f213dc29985150e72175c479443d887a237c1af85a311b21d0e28a87428fd713cc23c852e8f5313cc23c8fce8f0701c47b6475f8d7a42d49d8474389ea1d0a3aec3b7076a002483e4737871e0e54887869b8ca63e9221ec737087a1a3e3578204887b209421e84ed09ee1a3c34d87368d1f1a3c43385150e871abc298469b82a60e3c1ca83930d5e3bdc32184910d361d9a39bc825087a20da34dc5130ec5160e1da92930b061a6a37ad08b09251b462eb88468d331ea41db468f8bae218a32dc4b502da177627b83531ece00140ad45d786be168a2e6c0e701d6485445a45a3872a0e44335912b0a164ac22acc7190ab1164e21e88248b1f1dcc2b2c7690925158e3b8876689bf17543d142a78a1a054c1ca839309be0a9a2adc47b200915663ef912a861711d4185454f85f6151e19e91b4854f1dcc15344cd85f63c72260c64b253512fe3b192a6896713cc7b4449782a623ac28982b8887b0e3c1ca864b09de3e948f34421867a49b433b91b483771c640dd42b989de0ae21cec50d072a0e44335831109450e061c7817d0c86438c14143118eea1f8489c42d98c9613bc24842b9871e0e541c9864b21ce1332153c3950722040c25241bb8ee606ea141c4970982126209dc2fb0276436433f41dd887a07720b8c08f02e1083e321868284070a14180819f227600720f9c28522620b0418090bc83db087c192828b048a3c94020801c839b1e0c01141c39dce3b8c3a141bd898212fc0ddc66b094506de887802f0fae131c3b781fe834f0d5c27e931e8347145c086816c8343182c7c4419786ae4de2002c00504050216002808483130014141401f800a007a0c3c005062100460028010830b00140f94183800a07320bdc0050385051600281ba821b00140db40c5800a0432057c005034d02b600281a2813700140d0408f800a065a040c00502f501fe00280ac80fb001404d407b800a020202fc00500fd0176002807c80b700140574025800a017a010c00500b900760028024802f016c810400f85b21a7a002c01d002e061c00781850042073c03d80050702031404784b30626364c3f5836f03790316002838100f6163c010814506da4b0430d80c5073900160c28021030607b42c7861b0ab60614010818303da163c310807b030e001410782f905e60bf441f81891081001600281450456158a107c021039e0a9c0c2818303da153c2a385c507fa100c1ed858f0c36189c3108dd91c7e38e47208e35041e114c21041899dba158a03dc18900f60d342b2407b8b2617342ee81850042060c03d81ed0ab2201c96f82eb0b46390a0c4c183030e0614010807b03da163c3108245031217342ee88070ff60be49974189830601ec0c480f50571173640781850042060c03d81ed0b1e158c1a38621270d05162ee8145112d01ee03d85470ab206240c1834f01ea205493d4145804209c4002407b80420e040a2858f0bba001413888970bae01ec453818d0a8e15641b68f270d32229c01085cd0c9e22f22ebc58f0c36156e1b692c08703163c0108563068e1bd41c041458b1e151c2ac85d70cb6051401081870306230c453855b0c421a3c6f0818d0e6e220a2adc1450bae230c2a385590cb61a3c01081850306378470c81d71cc50e062c783810ab5175e8c881470bad05162c780210a8e06142ac8183028a320431086d10a8e156432f87a28df3063490346d18cb6168c2cf45e3899e05b20a2c5e3028a051c1b9858f0042073c2a78185002e15640c486b709ee05640ad832305ce19cc802847b2069178e0a3919084b3182c12c45dd804209dc00245d7804206140c1928a8b23079c64d41db83b6323a2c7c58f0ac608ac0028e6083b307640f28c7e8b1f3984010800504ee203a1cec021039e003c0c38017003a0c4c1b681bc857711ec29a420f804206140c18ddb1c22074c71b409989d6140c235871080430e7428e82bb041e1fdc04c80210b1e1b446cc458f8a8e0aec2ac87f70eba196c2c7820f073a008440385a305de1d7c721458f8fee0264407455586c63bca010c099101e0264002822b001e061c0109365106a200c1b885050a8a181435587df1dda175c2f1439d905e083c3fb855508f216442c7820508f6061400780170306))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac3028ee7239602f496680fd0d521cc4382872d0e3a1c1c1ab84fd0d0a1994177919d1afe24ec0da81c703f2007c4a741f9831a07e433a917f258a481a089c36512e225fc19c837b0e5a3bb439581130aca253a089c829049e25c44bf85bd1352144c1b2833906f61cac77186ab0c0a3b9c8e580bd0e5a3bb438e87070e1226543268f09233a14e408945658aca4c5c4ca45bd8066144c1b2833906f61cac77186ab0d52165477391cb0bd216f43d786470ca217322f0d2d70bc1196e0c6933d1af917862f0863d9352178e35a81a88bc30abc4d584eb12e2125e79f8eed092d0b0627583690a26087c2ae9309132a1e143a2899c855f144c1b2834f055e26a427b9195121a17844d5868506da0a14786873b066e253c10d82250bc625fc8f982fb06761cac39692e51e46146c7718707017a181407e86a90cca35fc0e481c702f601740a285d50582062c96a45e38d664b622f0c365072625fc94f872b06da0a1492e82e91e3a268a157c2af13561a142f1839312fe0d942f092ae8bc73c344a745e18e661dbc9e189a28b1f1ac42c742af806613ac127851306ca20a4231897f0f5e0abc94d929f0ace1cac7738ee323961aa435586330b2a173622b87948b270d1435a858f85fe4202231c365199e118c8f645659dce0d4c05c899d1f2e25842fd8f24822725c44bf893b022613c42b2899482270bbc3268f3f0f9a1f6477186cb06be19ec13a827712c2253c2bb892524020e44332890d0226016a2bbc36d0a2e196a2b2c97106be0bbc1a085650e5a0ddc13b8ed5129d15961a08eed21e2268a29cced5129e0bbc2b280e70f7602a429c893b04ee1be229cc2ef0a260c24486817307223c8c39586051dce3b8c8e5899d017a14e22b2c2ef06ca0a8c8bf823112760ddc184872b121a3b9c771817323963bc405e8605133a14e68ce90f912c1125e4b8872d0f0e4c1c324897f1352124e1a4910688c7199407e8030873b0d9c17f863c872b16fc318439385fe4b22144c48905110e460b99306871f0dac28c85e320790b6621d81f685730d5c1c991050e6e1792153c1151e8202de05980b7003906ee2bb85750f4500ce0dd86d1054e20ac01987ed05721fcc9048593102100ce415803309d60e4428287f30a320dac81e816d104a046c24b880905b2039c07c8493011e1d9c40f844d10090b6628c836b250a209424b8809015a206c27586d4806700cc0bc8810806700cc275850505b100ce01988be862f1d0429042d985b21482153c1bb10560a9c3688317106e1a841ce84631076217c2738505071e0e540ff85390f0e039c075876910a2124432185e088c74eac350839d0aca1bd21cec7f302ea1fb218bc2a70da214141ce88c5109605e423188df09d20c5a231c50511de13ec0bc85cd0a710e7615386d10a0a464407388110eda05e43f64393808e3be478987a2862f0bec18b42a7854e1b440dd882b08c60e4c073850502a60e7441243938a0a0e3c1ca839323222314904900b206e219c27284fb0152054c46f87630e9a163a153c6d106e61414153839507261d443f8919111de139c33686b717411fc628280e70edb209429cc38f072a139c29c81fe8ea31b440dd81771056118e3f991a506e21d4423188048ea3464441b4463871e0e540738825103e139c23190f889270e3c1ca84ef09251cde91587a28baf0ce432785d706f11bd61ca839302a6141c33646a18a3240f41b58f412322178e002816c8b47140c2cb42b98a0e054c15c882487230e541c981530a0e05d433643818e1209cc99541bb854e20c40dd83910b46206c350919101ce20948b083808b4720dc2d185e30da2140440d86d58d420e3c1c9851f1f261e1c3fe874f06a6463c21546d1854e20c2350c469103d178e41b80f50b46209439b88088b470a9c27584f111b91596153856511da13b446e458f8efa239a2b2c4e709d223521c8c1bb072220dc2b284eb1039159615388f7054e3804458849711d9158e1b8808f02d1125e277873687230e440dd439d871e0e541c984e70de90e4627d8f052322039c1c8881d0b460e742738363092d0e46153838f072223b4458864f103a06f42b18282892f217c05788a2837706ec1538849103a13a442284eb1096126c36893ab10850c5e1ca83930a42125c3c283170ec506ee0dd8824897713ac36a8f3e892f0e541c98253063a19b221ec64307af19ac40541f786ae13f40fb85e5008e31741de857f0f4506ee1538831071e06ec5ff81bb09360e4421e8c1107ae2c6424b8b94887b06ec273850b072210f424b8521071e0e541c887850f0e1dc43b484a50256124a24bc4e7071e0e541c8812d0266163c0fd44638aca1f7a21ecc1107ee2c620ddc4e703750f5e03383d7097510a61b585e320150b663c3876905b10e061c7839507261fea153c7f1030e1fcc3f882a709e6402c07383810d4210f41c7839502a6204c3b38492854f0e04350849710061fc421e842908c61d440c3881710b20a9c422475187021fc421e838f072a1db43a8876b09ee456c805476d90061fc41c7839321bd118e3f8838f0726237c86a81870152219c215815310261d32214c6a110061fc40be864322ee1754285843d071e0e541c8839309221d9c3b6877110261d4c2528153085203f49df885887031a8421e84ef09da142c24b87f107220e4c3fb880711be) (ReplayFast.packedGroup 6 0x205e48b817511fd202e8d588091daa204440b84691016248240bd1ab0fe614149478809101e3b5440884e91016204e3888928901705d44054811920e05d448f480f920205d448c480b8b7a2422404d1810fe516f61b080c30b79021600e80851ac1201e3eb876f1242201628184691f15138628184e08fe746ac3f9880382ee248c48b8ed5123e1414490839b88d20e6c87c47f3a3563b5448d895706c225ec06187f28ffb25e44c183c30ff711a44bd47f78162029c2698ed28fe7255c4bc85bd12f51fc63278ecc8fdb3ef433f45918b22375a3e7c2c90bb601f413347b5802a002407d47af80fa18b23d4c6af0e711c3e0e4870e8f2b0c4c92e46838c9e1a0a3bdcd7f0392031a3bcc1bf05cd1db61b880788baf0bb407585d68ecf3e348fc475189ce13a45794191816a00720c7c18f032219d22ffc5ff0bda00823a6c28b25f90a8632780eb05411d061b691648e7f0dc410f83530e621cdc2b1808f018a4a340b74737820e03b43da442b874210aa398c35326711bd605b8f488633141c18c46758cea1aea375c4eb0a463d3438446d586d63ce2368c3430b1d1b061a185050b1d053607a814c8bb71a1c7bf40338066176a003c033000d1aee01987788d5700cc815467580661b02328c0330d7517a61a985928b3717ec05c92588a8b101c2d7906488bf42d435e8f32850f1824353859b08bd069610f835306e2484c91881a500fa09ac2a280cb019217a41434647811e37e22f4c4d50309177632e8dc08b9f140c4f9459785ea1e9a24bd2310ce50c662818a3c85533b8c90086651dce4b3407e82e3038e497414580b68103193439f401f81020aa4896894f0d5e125c4bf801f12e213d434291911e820d5c77b91550db2039c05486430afa175404f865f05de003c18c827306da258200fc081232a0aa40408351092e25fc00f890d02e6164c49242a993560aa40408597220624922cbc59713560aa4040919512e2193424b897f05de0d7c27b833d06a6016c7b3815b1346005400480e70cc2443c3e687d31dc61c7c77882a30c0a062c0e2893b04ea258410f836d01a9165e4a78513092e25fc4d582a9010246544b882ef06be268c330910f21d609dc13987cd0cca24ec4b08ee306120db477886051ec90aa6040849712fe243400f8173124a0bec07c897106be145c1b78fe902da17744a78593064e0aa44b0899d0a1e165c4ca85df0e123c243e682771dc624ec8b686aa8b2f007c24b897f121a05cc49287a901010aa624b897f067a09cc154459389ee434c0ad803f034503e627b834f242a434c07c81a386de068c04e8fe8892f0d24883808084ff46440028f40810326a400f849712c209fc4bf817702f224944868081015e26aa040c01f133a05e4486835f0a0a13ac040894f0b2625c41778f3f0c9a1f3433d8ee304ee452c355893b0cca181418490668b2738042cb89948103007c0bb8925133a05e448685051daa02044ca89a312e2138623483c2855f01fc0f6427f892e25844d4834904fe253c15789ab09d63cf44b88f3f0c9a1f4c38f85cf0f5a243449d917f01d6268a157c49725ae258213fc27f13563b544ca84e90a0a26742348f3d055e147a13fc21f06d246447a091af0f1e037c058801d2302007c48681c702ea09fc0658924892f26a4282801f09c225fc0bb8179124a24342c989ab092e253c10e8273234e02f48d1899c892f007c0bc890d02ee24944d185e912e2125c88745e99daa26541b192831e0a45f426780b1018a05ac05e899d0b7b182c23490fa8b27007c0bc890d102a25c419c8593129e09cc17782a98f9e0aa439545939346139c2828ed5132a26742c4d0f908d2123a270c9a91e7a25c42708713135513862758f3f092f1f34154cee321f226720c4c4131f2e030c30586ea803f007c287899c803f007c49282a913521a3c00f8925055226a427b8497129e0d4c7b3815b016a02c41b78188892f1384486801f124a0aa44d4818712fe145c4ce85cd12c212d43bd80c9092d138600f89250552440c4d44497803e249415489a909ee06144b8818712fe0d7c4d5858913450b0617d93988553191c4ce8593003e24942f485f90f4616f44bf82c112c20dc4369821f0f1e1384154899512e2125c3a245e98bd2191e27389a28c7b0c4c17145e9803e24942c985bd12fe253c4ce85cd12c20dc41af833b0bd22654234938f0c0a069a2f4c5930b7a25fc00f89250bd246440768f41235e158c05980c48bd324342f0c2fb04a517361af833b21f209cc76c45bd803e4bd449245939356164c9d7897e8583159416045939346163c1a08f3d12e1163e8788f4d03fd1596234860b271d125e3c886cb260d0b0676a8994803f007c4b0849d13390abe3c390f512e106c617490f2803f007c15782c112e206c44a7833f25ae164a0d8c2c106ae17e436987a31e4a01042c2930d03610b06160894f06ae163c2b242c18d0a3c32157c01f13560abc4a782c112e20d0c24b859392fe09dc49d82ef037e1ba224bc9710bc626a4275849685830b042b2c97f04ee24ec29cc285060247fa231c07d25a10b062c989a909d6118a157c9ab036a25c41a082af12fe087c1b2836d261a4c2449d872b05d60de2157c2c10c7906d61a9821f06da3c34939923102271edc0e4807e803f0abc2f0897f022626ac289836512e20ce41bd872b1dc6)) (q (ReplayFast.packedGroup 6 0x172e2748744854f11a44284137826e184a0a6c30d0299042e08582a6839b0dcc0e6412f825e172a324c1750c9118d60bc881886ab0d543c745ed80b2007a29ec06124fd0d1e10f90d684873cbc10f8369068e090a1c5c50f07150cbe197853c8a370d7428d44ad82ea12b226fc3550bf21a8a149c64309be0a4a0d0c4eb0341179602c8948874f0cec2f041a1867a17820b2c16503420e9c0bc8906874f05944c880590342218c4ad416582ca11a40d083a702f224222b2c2ed0672094a1d3c4e902ca11a40d0805912ba215c4a5835b067614147c741cb93060eac4a241a18ff6059642e81a1074e05948d587f70bca15941ae81cb275e21ac5454565942a287428286eb0ac917964ed89b10a0a20e429187870f223bb4365842082cb068455985ed074e17941ae81a110ba072c0b2886b1509059642e81a1074e17942f681cb02ca0d74433833b150d059641c85070a461e1c0a984130e3218d41ae87851dce059407f874700aa1da43a7938f0b2a219c19d8a8910f60b022f6c3a70bca0d742838153034221744e9883d09d2148c3a3938f10721e143c385950cce3b9c3a7876913ae059402a89d508260b0424287188bcb0e9c0d091ab10ba26c41af8867067615960e58a00874f068442e8505154a0e9c55686eb03962a021d3c1a110ba46ac5528a1306ca13a48f5866713a2141429187870e9e1da43c28ee702ca03fc0808f890b2a17b444a8aa9154e0b0627480bf0c0e0e9489a877d0baa02a43d185e50c86039c24c41a1834246ac42e83a70aca1bc416081c30e79159642e83a70342141429187910d961e142b291ab10ba01649a982c08acb070c8f943a7a35621741d384e91452127456943a790ba159428285230f0a3b9c40e43a5874e0e9433a456590ba46ac28285230f0a3b8c87c8a2a834306848d5885d0aca21d4274849d13d921d642e81a12356159428385230f221b2c43087470186072c4e64565936e13a42b289b8836306c41bc486d928221b44ad487393c627ac37589c890df13a427389ee90db1414375486b8676219a434c7091295219e17d93ac90cb09d490b48638b9a2522430c35b04e64aba42fc4e90ac906864f289d113c6217427483630341100619d840090bb21740bb8179235626c44dc8503136e0e6c4dd4381867a0e02402d1e71e9a201242ed1ab10ba05d45158a131452140c274846090bb278c4e889e50b7a26d242cc5050735215e4ae82731295215642a817912f2260c9bb894490ab244447e9377120d1fee3fd8978836705142f240418366011402085e4902700dc40940598396016442b9120855f087c157483392ca46344aa46a5a31a24a2089c92d0c1624da02cc1cb222a072c88b81cb1e7a072c358881b022619742828fbd0a4201643c287871dc63bb48d588550d4a20cc8db885904aa365a42cc8ff12ca257c0db8954906720cc494485783963cf40e586b1022619747de8dc090ab3e1c7788363122d01669ad805912c9214e84c82cf059a12e21d1cf73240a0912128c25107452146281911c909b3894426484f9a1234840eb8d10909b384c0eb8e50855f071c15783369097072442542af851a072415742ad8c9e290a121c2ad04851bce26790188c0318043798f20909719c41714849943a46345084847891219bc32041dd83ba377470a81d71cad211610f834722523d12309cfff18ed0b5e31782d70c25033699880cd01f50926124858104851fde27584e91569088611087f6889b14842268784908746dc061897a9083101c01e840e89f313e40bd483f86be094a41dc91d08d6248241cc505268920de77688269053255c40ecf9712f51ece20787b308111fce4d0846913311b9e7de8d9e8bff0d4c0ad45ed8a0e1b9a091c5ed215e1e8a08ec123023a007215bcff31586192c55f41cb9daa4dec41b8829022647e43c886cb03961fcc40e937b23f21e4436587851dc643e4983896c839720a40b78655106e044c76a937b0112199427e835302b63b4c07882b5056e064409182e3213a072c19685ff1db920de41b8ed510521fcc41048379daa20a43428f0d104120d64b2849d134120ce491910f123120c64c98469133520be821890684470d4c19b8223043e184a416c97d1306443c4b3482b89a2420a414c1131049209e491891b23ce24a2412c51d0d6e3712411c909134225b40db899a904314144be897912f60e6c4ab481f850a0b9a40ed30712a9206e27584e7134d20661af844a8f272a4c22887931cf505c61b88170836f03ac0db481380721792405c7b520ae03ea404c7910d964bb2403c1151011064605881908fe70d4c10f836d0bb617e436987a30b0a197a3c7c5f91e4905be2fc87a2823714641b8816f02da046c04746f189ce13a451c41138f1e05d48d586f11daa204427487f3269a3cbc1b4821f06a64a3c79e8911101e3cfc3e685db1dc63bc4302825f02260b223c7d1ab0de23b5440884e9269a4a3c79e8505101e204c23489208de31fcc88d87f3043e1bc40bb88071306205436985f90f46161432f863b06da1e3a403c6f102ee1fcc398c51d0d161adc3988f0509aa3c32398c97d0c961a2c32e8ecc8de346ac1a987f30e62087c76a891b123e248c40391e7125213f48c88f41102a1bc42fc80ed01621e8c00e9089022a020c184919e9013042c00e47f38fe63cf48d588091016) (ReplayFast.packedGroup 6 0x4a84378420f8b6a1884107438795ee09b61c3826d087b07e40bc865b02ea05e40fc8713145109b61c3826d0a0a0d5c0fc8007087a165c64487851dc61dc424792f50cd644ac3bf8ad5063a1204336934908b22b4a247cc890f0a3b8c2478a290d620bfc93b9081142910f60fc8007087a07e432dd2f512f110f61ab84fd0cb6123c6448a2914421e2435886c7087a1a7a32dc35715ae1ac48844387870e07e4003817901124ebc57c4387870e07e42f2cf3d12f1165e79e8ad6870f07e41c3896b03f2184c4cc4387800e007a18fc345070d0b4e0a2815e855f0b7c145812483db0dbc1a9821f03d905c60868170853b08942de426f89d21d9a0fcc1f902f213a4136c007003e0226335808884af0c7c14e41f9800e095c00f8505055e07e44b3825712fa0d3c2748007003e123c48d865b04da1a1427e8f41246e027c90d426d800e095c00f866b0902196c4a2850509d2147435b89830492215461c834321ba1f4c3eb8725026a1dac13641f984ae001c00f85050cb613a4247891b06de19ac2cb89830d0a13f41ab8f41032e48dc0b487fb12f6027c0fc85e505a618141378956855f13a429087851dc625f48958481063a19b4209897a83db07b42ed85f500fe01f493a41ed843e0dbc1a98f250f6e02c4157833704ca032c0f6465b89d2001c12b801f0a0a123c48d865b12ce0694410465b8cd60bd42cb898302de190c33f87fb221511a6321816e84af1c4c12b8007003e19d479e8505000e007c274865b0a3e11a43f9866b0b2e25b232dcf3d0f121b1c1b58f3905d2196a33ac4e9091e24a433a8f3d101d19d61b38f3905d2192633587a684bf039c07e842884af001c27485050a421e1c776825704be11a443487f284af001c00f86490a0a13a429087851dc61e24363834904ae3f2c17482ff0cb719ac3f64257a4ee095a324c00704bf007c27485050a421e1c77687851dc60d9c79c8f3d0cd61dfc93b8dc30c0a20cc167825e8c2719ac2cb45e589d216222ead1af1fc24642256c1b30625123e1b284ac884b19ac9ad416586c212b2003c165120e001c28e8031084a05e4935805902ca123c27e83571e8248dc9cb82250b7a4bf2247c179275e2662212c03102ca25e2210c33b084900c68d5803102ca2042018c165120e1084350816500621792210c00725ae001c0b2805900622a7450484210c9100c6018899888431e1c7768785153a28248c692e305fe2a320b2d1ab02c9069e19d81a6874f0cec19c89428697185c0bd41cb85ea0cfc3ff41a78a0a0d7c2f04165839623e40d381cb000e016447e934d06d24b5c79c891105d2177c1a187091e7a1eb43e987d5101e4dac38f870b02c9069e0e5834b074e0164003882f06ca13a47c4860506da069a1d3c05909d220bc1b285070a4647ac43987870f223bb4365842112210d2e0e5800725ae016428388fd105e1bac48842a78c224af2124d3a11305072e02c8007039605d49a692d70695072e124805909d2072c153891b0a0a24541af83a6854f001c0e587871dda4b5c02c935083971e4436587851dc63b9c02c8007091e4b348e58ef1240203f405e86050cca0db497981a70a3a1adc0e582a72696421417483c88b7b0db47e1448f8692001c1b487851dc63b9c97192cd0d724c2407e82cf044a016441592368157184405543ab8676280a1c2c6f701f50b060d08a0e841f083c3d141f380060aba0d9c68506ae0db41428337044a1cec27e81c9038e05ec02e81b3028a17c40f942498a0a0922153c3131b420a7e01182f10cc5095605e82a6849313a429040ff843e3dd412480030f9d001e07f80072356204211ec4e90ede1ca48b440ff81fe001c47f81752356245a0b2c18d0c9a0a7c151831f01ce08f4054903681ff059438991ab070a01640b282550b7a27d412a85bd1e7a1eb407f89c5058227821c2c00702ea016412a81648697141449489150aa63e4a12ad1ab0696095451f434b9e7a1eb48d5825501fe27fc51182c1843a09c40c687f484ab13a4281858883f3141424786a68387063411b4031868614142c78992800f001c0b2803103861c4c55a41c38062001c0b291ab0e262bc424e8a3a8063001c0b281f91562140c275868b0a421e143c38ee71dc63bb40e192cd2402463407e866500622a8a0fcd1ab02ca001c1b184eb03f20eb451b41f986c613ac24e89ed0c924d6c66787870cca03f47768031231a2b22003c255058207e4234800707562ae212ac165058207e400391ab08d209541d58a3e84ab0d8c115846909d20eac7c383491e7a46dc3d68acd04aa196c53e42c183f211a402c894a81ff282c4e686490f0e3bb479e80fe83f3001c02c81f904af21b44b241f9800e016429287851dc643e4282894b1f2626820e1ceed23563cf442440ffa31a2a3a055c5bb0c5d001e003846902ca0d2c27491ab00b2154c4ae89090a0a252c1b091b7199e14847c391ed0d62095c07e87870f16095433280310e0e1c74382896d05ea13f40fc83850225001e0b2849b00b2184c8aa86a10baa02ac27485050a461e1477389171282054c00391ca815713a428285230f0a3b8c87c892103863982003c4e90a0a148c3c387690e9e1e143ab8ee31dce257447f89171002104c76d8ef1259a480405f80c10cce19b414380ab01fe0b0435f80068c271ac40b245cb8a06172a150c2fb0541))) (q (q (ReplayFast.packedGroup 6 0x1d9a3bec8370e591d9e3f0876709ce248a3b3c05926a61d9c3be47e1945a139c1b187e10f1e3e1a3f0c60b14551f6e13689bc8f9f13ac2738a428f1f38049a6478b89d6139c57d477d86b64abc1be82fb135d1d6e4aa8345868a46043ad47758d2632223adc75b068a05ac3ba895702ee380450c8a15100a285a3bac75b275e255a3adc965102a0d121ced3ab04d90d164aa816b068a205c48b8507073a173e0ff895e873b1e141ce8916873713a40d043458eea3b544a0895706760e6a0b5c16b068a173c4aa929512ad173e1a2875b0b9e0d144aa45cf8b9e1dd613688fe8eb70d140b58956868b0d143ad816b12ce445c3ad834502d6259c904801f06d60d244b784e70cd649dc3ef87e10ed21dd489180fd085205b482280e7099e1c6491993ab12e91d6e1a2816b12ce0dac1a4890104da3d2427d83af875e402c7f087b51fbd1d5600d92fc8bc316fc924439588ee0e521a2c77d06890e2e1c584a2868b05ac2f0834506d61ac496c45e192060d1413683630a0a0d448d5801f12fa19ac93b84e70fc24d6c3ba9197254604a41c7c64322850d161a28903068a46ac13684fb06c6007c4c1921512fa039c2a64345868a1784018836b003e242c488864b1e761442018c38f0061178613685cf815a15561b582ff250e46821c7c4fb20160e3c0ae43ad8a0611ac28f433589ce17820cdc5010b9d05ae0b5895502d60cd440a88ff073609b419d819b12810e6e282835f11fe05e42f084e712bd0cd60b58965275e05e43be88fe82d70cd40b5896d075a140c305896f07361d6c4b58ed512850eb648082fb04da1d542e689430bda3c843218510866b05ac4ba83ad0eaa25b48d5801f066a250c76a896b100a25ba19ac21d04e619ac9928334875b05ac9d7897482d705ac40a83ad00b2007c280819b04da241c484839b12150eb61c3817911fa24247fe821d1216140c305839b0aaa241c05e91a101590e1e1c384e70c010e1e1ad838704e60eb44a54601933617344a643878a0a3e3c1c3833b11f9066e2fc80b9247e066c30041a199124bfc3c2416b83421e2c181816a8f171e2c9d781791daa24244858805120d1e2e02c801f0a0224440bc826d0172206c1c382750bf6066c49f41a183421df6782867b899e3bea260c2731299080e4d0899910b2269a0d0c37306b61df427581a102f224247fe890b0c96201433d890705f23e740568ffb002a080a0d0c35b098209cc7fe81a11295130627584c11336242c0d0c50303411df69a5835b134224442818179103617823adc50504e60874992855482d703d48be9215016a02c426780c502d64b740a447598bf649ba3aac1791201129e326867f0f7e1f043b88eed094d08e619f91670471182630386090d5508e67fa82388e470c94839470b864a0392382cd3b19990ee602383b883c7336475f81e31c55195e038812489f32b3c73c44b186a24a8c32a86570bee01f442584b109f10966139817304b1062628981888bfb2aac518849d15b917c61b2870485131954144418185de06022b7c2fb0add14ce2fe84f880830d5c27e91630081144633590ed24ed03660a98ee30e46480433380d8885717c432f4283860603de14292a881df03bc07b801c83030be4530417f82fe060439141b5836a243c1418187120e1c2c35a851509ee43542f1855b0a6602a43b2846511f2242c48490c711fe1444209875908551c2e38589068ea7142c3358f0f1e9643c2385c01f0bc6061c285890b11f2242447f815306ca104c305870a8e8f19341a087c88d43182c350470b89da19ac24090e90d591a76209850f02a60d9438542838506240a25fc481097d124634e912a8507243c0da890709220a0c3a38751a356007a3a3c7e912151246488868f0507242c276835f0ea2244432591e70fa61f543b587530e8e119423d876507420a0c24880e709961d5479947518d5e464477b80e70c86450c3a1801e8e8f13dc3f49005003d1d1613b82f906ed1cf60a991928e53087413986eb8a261baa040c35b01011c9689587db25ed1c663258f10885713b4209846708551c2e27685588e0b13b41ec46eb8c16030c2aa46b985de1002350c0c30eb506d60da8493121d12b633589ce839b19ac4fc41b5921e12b438281b5120503fe96880fe836b1a8437586b9043e0db4984872b0a8e06d40e64705921e12b437588ff093a2422375c5e911f11a868968910895b243c35084ad120d08961938225246d12b625689028dd34cd49dc44ad91fa12b41af86eb2256007c374827711f61ae48d588f88dd30d7c95786e90e591bae3ef86e99dda1c2448844ad91fa1db447c86af06761ae447d82f904ee391425686e88d731ae439593070a72240235ccee71dc606fc35c46bf84ee23ea247c48f07a11a9e03d8f508ab312042ac46a1921e1a8447f89030d4e110c47e46a78d4e1a3c48846a791fa09cc47c825912111a864f189cb13a617344f646759fae4b4499a8844888713c42214663a4c6452a32dc36d0bb5165e6e18f1f1b81123e02685ab202609a2011c02305e6198a22cce6b19da108c739444384e60d6c221443d83223d9a202d2e313710e369cb92cf02490e1e17d838c84db0e1c21e800703f209b41c384590ea2139c97a81f727020bec2af835f0fc21f9420287750ede16d40de8525077e0f8c232840715c9116613680070ea2) (ReplayFast.packedGroup 6 0x6cc13c801f015e141415f866b0e2e1ff41a4830d0fe63cdc3d3430d8a0a0f0c2b689a0857f03dc4a1896d12d6168c4ba41b3857e031490481b302d60b0607b851d0cba1adc3f842bf836603140b584fb0a0a139c07b801f0902193c38b82bf2016039c017914306c6259215fc82d2556255a129c50509ce0f0c4b28461134106ce3a882532322039c062816b09ce4eac0d9895684a703140b581078a0a1c5a062d2eb04a6041c32380c484a70dc42b1816d01da1cdc26b870a849b14fc2f042498c0225f211ec69512dd08ee184911e839b1e1c3fd851e83670d8c1ec4149a1ee43e207bc0ef01ee139c2748149039a06cc0fcc90b02ea248a0e6c26d13dd06ce0a480ef0196155439d4149849a03de0a480f701de032c003801f04da20bc48585b11211032e1478425269a1cec06591a0833f0cec39a4161832a174a07bcf05099e3bec0a488151c0203dc282855302c1059619d874482c3059428f4149a3020a3c1c98424821f1f0c9d340f781de05840a4878f021e05dc0ba80f71392278c4f589e7000e0d0c0fc814d8c961f2207bc0ef0292043c07a8177051e260c4be89450686192c3e4830301ee042411d4149821e0a3c28e9181084a0da417f8149063d043e08780ef02ee05d4283815302c21e3c8c888151e82039c4f1800713ce02a40fc83650ab244e439287e5083a107c11e410f902a0a3c96b842481df0a3c077816b089a14040d9810f0f9e067c290410f8366206c147805301de0d14226814d06060a140d985010a421e4408786cb2162218432186cf12a50536029824d051e014c077834506c2333c07e814c833f1e147719277068904261a7830f021205a600185c682cb20dc3c34109861e0d3c1428109053a378c0cf801c81df06cc0778ee1104904ee0878507123503be029881500a604ec18682e901de141c7828e0109ca14843c38eed02d209244bc40ef80a604ec18682e901de4d840b2891a8367205402941698a0e0d749a5825282cb1df41be4149a5921ada037c06900dd04ee07b8052821f1b444c140ef86e2014c142810f078e0c0c6f18fe30392469477d91a709ae0324077814901ca158c01d901f057d036e34f86250d45014e029828f02ca14742c7926b1e19031e1368053069a0a3c0b2821f0bf61edc2de4053818e09b41478165049e05a4003805301b604ec437835f039a06cc13ecf8723da46dc92f8cce839b001c3ed86f10341036e0638007051e0594127816904da4b5c029c3c9070e14140a985210f0e0d947768f8723da333c8db8595039a12b41a180530d220c842ec85670c661aec35587b10c1a116c33680db093e43c424340c7818e0b041e48169051e05941c385070a421e147738ee3259a472c13e9200879313ac27389f685830a3c3b38164827705a44da89e906ca0b02063c13b051e05941b280c709d6333c8db91ed04fb03f405e86651d3a37a46fc80f10791031e09d92a10a0e0a3c0b280c705f60d3c6f480e701e209f407e853309ce0db429c879d0a822a8495182b509622a7a2a0c28505f60d94283833b04ee46d479188670ac21cac22b925d26e21e2a299c50705f609f407e8e9d06ca46dc37191ec818f04ec79e828f02ca0d3c6f487af09ce2b8456f8685254614cc0d9836d050a195415a8541018d1ebe6f480f11d3a0d941478165199e46dc8f680fd0dc702f43328df907930074155c36d038e207a0d3c1c9103d04ee09d8f3d09d6141429087871dda05a49d78a05068643c4516413b82d23cf46f480e7069e0a3c0b281a709ce1f3c5168a0d25460bec19d8643056a0aac1e4872f0dc61b1c1b6813a834f3cf40b4828f02ca1d9c51981a7141d1d9e299834f2546195403e8de905560ad48a8873a8a8319c47be45338a7e150429947599f6a4cea39dc4fb1ff60612360cf6b20a10e561f28ea282d305a46e2434b88ee02ac02f83950f5d05a60b4828f02ca147479e8fd91e1a0d2c0cb86b686970a3c0b2851d1e7a0d3c1b882850e76069435b84fd036609a4308834a8b5b35bc2508e9a82d30a3c0b285ad051e05946fc8e9d06e204340b445ad819602b22c7c2ff051e4b240b2442582d610940b24503936a26ec3f489be884b3cf49a641659e7a1d6c2268165084a140c273890a8a070d6c0d044258eb605940b589b5089a0d84160c9e709ce06820b2c44d0eb605ac13684250b1e0d6c160816523e23b9c39588650b5a1d6428142c1884a09b43e78c890f221b2c76a84250b1e21841ad85010581163e2c78ae102c9163e1368a331daa28141a185010b1e28b2212c26d084a17dc9b982fb1b391096212836123e21bb43f29276884b28b427384248a070d848f88ee70f0a1cac0b2839909d62b844308aa0889b3cf411d4387935e26fc36089ba8633140c235846083f307e44f4423b803e08ec3b3875b063217b41c3817708991d9e18c876712f201641a7800701ea055c40a80a9128a09242ef87d70ff608f23b3c007102a260a368c9450da225f211dc3190eb605ac3b38387268e001c48f8059069e03d40ab80a91c2e248c11d89148ecf24a41c3c815000d0c6600f816b0f1e0c643ad8e01070d1c3606189a0889b206c283870d2696030c4cd858f13410e1e02c838686330c643ad876709ce11323b3c49d15b111361b0884286331d6c0b5878f0ece29042738a3d063211323b3c78f1c02)) (q (ReplayFast.packedGroup 6 0x4eac07785f70f46190c1d6803306ca141c1bd849d0eb6257c47f895706720cd21bdc39d0bee1e8c9d580ef0c860eb4019899b06ca141c27381ff236e1e143c88ee70d960dec863839112d90eb62f6923f0753039c14c83a592de1a544be439d86fa007c1b2937b03410a4e10e836324ee0bd40d087df0a22131414943938dda1f94895438782ee2462077ced501dd0a66273839909020a621c0c98303f625f21bec00700b200ca1bdc82912350a2e01988fc82e30a2c0b84377843e19d21a2c5ed00650cbe48084bb12210c9625d89288643017c23b8448863f014c480431b8c16248218cc70d12c90c3e0318124861b277486d815885d70fd437942c5900e462c00e42c1864a4e9215fc2f50a210aa628081ff09ce193c82a9318850f276425d89da84f31a544e84275831a05ac4d9426f867209d48a4426d9daa00ca065c0cb00a5095e2ce8d50847b0bd4341423986da262a11bc4ef0e31042607a8108839b049c1ce4031869200c20d9c50b232d063e41781b4818f049c063418d851e10920b3c12704d9003e343800e82770ca419740e98976007a05fc349017d03663498398817f1ac48674089a05a007a019d18100650206363868280ab0154674823319c901566ff86451cb100ce0448945011200cc017813b01b202240409381006600bc07b804103ee141448d896712fa14843c3876901d220343c28ee706ca3e1c96691cb23da19a402a866712f6181c05f818f074a37ca074c64f090a03a490740d9810202244bc4033811200cc4c1808112f2168c4bd4033810202240cb8f4109fa0d5c91b80a1005e4644073897901ee03643fd81f70a0a25f407380a902ce1d9434284e90a3e1e143c38ee30eae1c743a787691236259c406864f22fe125449884cb08fe120c04685c3085a138c4bd840d095e0a1c0198d7281b325f44bc84e9003e03644b386fd0ed2073206cc5010a0e28ba060c3ed03de1e92044c1b3018205dc04480d9031a0d740bb880881b3022406c41b3811202044a4418d8b96252a06cc0f712850306044802f1229022604480d909d203dc06084e902ee0634399876f0b9625b20c6c35d02ee21840b2875b125e06fc13e40898112036401780f7123209bc983408981b2022401780f70a3a2464177818d12524d442ef83810c9a1f343e989171dc61c7c0d98117047619949cd41b3a6c206cc42d418d805e036404491911e82248c07380a902ce1d940c6808d045b045c77e418d81ee24641af833b26c2244c0c682eb06ee1cb4383871d04ae08da0d9c18d0471064e34d870882ff141441f416789d211b41d081050f0e147c26484c70c5104163a787690979036606c808126f603dc060896a81b30204017891e81830cec1ae81770365022600f802f0a0a020407b937b011205dc48c80998e2e248a040c099128a00bc04c808101ee141448d89670182260c275882d0f9a1f5c3b7852304f225ea060c0c106ae4a8c321891b06ca1e143c38ee71dc61c748e592cd24023bc489580bd01fa1994302801f105235fc11d836d038e24c47a0917f055202dc07382c5231103060ff897c81330264040802f122a2534283835d03fe03dc40489428133026419d808101ee08f424d80c101b21b144cd40d98f221b2c79491b48183049c07b80c101b2041439540d98a0e03dc0ff80d8820b09e429240c18f0a1e243c886cb01820366983896e8183141c1ae8ee702ce3b8c2f9845b2736054c19d817f017e03041bd91b51da2139c3b184850906041436e86510c120ea40c9930701b219dc33c822d0ae508f600f91410f0a0e6411e41fb8a560e6204cc081005e03dc2828919260e1ccc3b781ff124502060178081128a05dc48a4081810200bc07b8505057e259c4bd833f061a260c187809912fa02cc27592eb06321d9423b85c303f6039c076804f058202dc00f839f079a101a0fdc3190eca02340fd801f100e052a0fdd10f0fae1dbc7c583190eca02343e6877109d6054c25f844f061249940fd431988d60f0a04cc98309d6259c3dd882d12fa039c3eb876f01323e2c160876508ca0e7c04685c308210c3e040830d01ee00bc975851d10b606ac4be898312ce194c0c6865d1c050c3604080f7057e259c4bd802f0a3a46447a0804112fa039c07684e70c9e02dc1b29143003e0c348bf81c510b50c3638d87211dc61dbc90083ad0cca49843b242bf861a020601780f702ee2464187892909d60c6415f93530102245a15fc1cf0a0a05dc491910f0fae1dbc15f8f8a863305dc01780f712320c3c494833b0a3a216c9b0818d05d60c6405489230676443c33087d5063644ba18cc7bb1246039c32987c5221d0c3e0bb89210a0a14748c88f411246039c07684e70c9e02dc38b90eb003e199408592610eca0c641d689170f0e08ec38e917f10b50c36017891a8583194c8878fa309310afe4899225107509e67738ee30fdd097e3e686052571094e17586da8367141c3cf40af84a649da017c02f015e06cc12f894d1326257c4d3836309221d4212fc2bf036706cc057816b005e266c4af89a721f2094e34087de836702bc0b5802f129a266c4af90f90fce1b2c9d586b912f902be01780c5015e25344cd89930b46269a017c1b304f205ac186802f003e4824160402f890205ac28282530fe61c5c1a08753005e097c3fe430d83660afe0cb91a684f3) (ReplayFast.packedGroup 6 0xc60278007005e00cc02c801f02ee1cfc49180310fd224a2018c033009e1cfc018404f8192031c0b580331daa013c4ae895f09c2256a027c0331daa03242758059003e1404027899b0b12264a027c0c700660d4c064816b00b2007c02780e70cf6056a064c02f0066016400f855f0066016476a937b003e14043ef87e50ed21dbc28f87f310624644956816e818f001c0178803006500c6003802f02ee00cc4918059003e140440a8717070d00be063802f000e03bc06483491f960ba4065816702ea3b5407b81231232250c0188343003e19ac86e896e8247032c091803102e1048e003816709f6402c0738ed502ea24548c6864d0fa61eb438f81cb26d5032e0658ed501ee240406584fb2016039c76a83491f960ba409180310c92007a091c28b000e463432687d30f5a1c7c8bf936a8197048c0a481ed0195052648080f706920da410f8243242648c4231412386fa066c275818f0e21032e07b89008193031c064812302ce3b5407b80cb12cd048e063890281df031c01780ef02460524018816b02e3184c00f4149800e048c0ba818d1232245c49090f90fbe3bb488781f8824713ac09188ff02922422091c18d120103be064816b018e032e48187510c2600ba064c0c7269a001a063d181005e00cc39880331daa016400f850109d625e44ab858912f500be01780c70692032c07780c91222059c76a80f712a625d497d933d127e19747de829681df032c4b2816b051e03bc488829902cd03be13682028197001c494817523022442063c983005f00bc94793ab25ae1ac407b80330082059c1be8ef711fe240447e801f0c860d8c19f821d0a22381c61c927705221c9a017d19101ce0d5c8d78505018e00bc08d801f0192240c0b38ed52546032c4a2864312ce19ac17a833f01d30f5c3df87c11dc61c748ae86a881931cfc019402f800e464407384fd123625f49a68365005d031e4ab80c70ea2255c063816b12f6092430590f912061f8c13691a70d9209544bc40c786c6001c8c880e709fa25f49a6802f89ce00cc02c84df071e007a003c0e906be1414017800702ce157406480c7074e0cd44b740e98192001c0638967039a19744b7843912e9032600380c901d214141af81b681d3032400386350e661dbc292846502ce141439786c705da0ce479186050bee1ce4107862a81930c5c0648007039a031c077892900621b544d0801f05d23ef407440ef800e03240e6802f02ce15744a9802f039a141406389a701d607fc3c392f10e3a24fc7de81ca81930c5c06440e98cd619fc3df87c71dc61dc43b7877f1912149422981bc8193260c003816706ae4a8c3218739005e157428280c7024603bc4a2897d003e03ac0ff9297024214643c3878901921c74363917f01d224c2077c007024e031c4be891b0e9a03ba091c0c705260e92077c365005e0db428280c7024e139c0ff827d0f0a06fc3ca40e98c8601040df80e90cca19fc33e82e90b6a466a074c1bf06da0b9c171817105d2204c107821281b303d418185c7000616f203fc21f06da176c03e8053843e0db42ed8f35039207cc03f8244800f001c06c8053063e24441978505231a13ac9d7801f0f9a1f5c48180311dce3b8c3b788f923963bc4291845712110366003802f00660d1439f80ef01b245e4074891881b300bc019873f0a3a1adc1a285010066206c290878517460362077c007005e00cc39f8345064a03a61b2881b0341001e003831f0d0a00bc01983450e7e0a6c06c878526f647e206cc02f1dc63c3489c8918800f03a406c8345003e4eac00340d98a0a0364485890909ce0e64240866b03421e142b6831d0ee20e2a06cc02f00661cfc06c40e981d20d14481890b06720bbc273817e81d30a3c1d4835709fa00bc01985f909be048c10f86d3211246a40ce865b00410366074826d1216036447c40e9a6f632243c28ee301d200cc89c88f881d300bc1b4821f2612460447c402f81d207ec28280e9005e03bc0b582790c6a1ccc3b785ce84f300bc4ab40e981d2126c13c9181005e03bc0b592f5050d09e613c802f06f60c6c019427981de05ac017827881d300bc1a288fe805f00bc07481fb83f603ba124c16706ae4a8c32182be81d300bc077816b0a0a03a42f682a903fe0922154c7850f223b8c36590f90c6a25ea0fdc12702ce05ac1478298836f206c2b240e9851e0aa41d2402f805e06dc077816b006203a20dbc02f01de05ac1ce81fb036e09b448541b7805e03bc0b5839d03f61a2c1c0899b10be264a017c0ef073600bc00f8031a41200c2017c39b005e09b49d58910805f03bc1cd8363072200bc0db4391a51e0e421cdc0ef07360e762f6839c873703bc0b5839d073609b41d4c69512050e6e18d839a873b00bc47e89030b9a24221cdc9831332217c4d0431b81de05ac14784fd09be190c1d4919085330dac27d8349075e3d22149c0eb053103be0778293122d0c5e2758505062d0a4e077839d031a23e448c82930bda245449090f90b9a1f7c48d8eed039a1a92149c0ef06c60a4c49484eb06363e1a149c0ef073a23e40c6891906c60e6c0e689151c2e0a4a1cec0ef06c600cc1cdc5ed034213a476a891e87232bdc0d041b782ce0e6c48340ef81de0e44136818d073a1d6c4af88ff036e25921cec49d10450e4640d837d0eea007a1bdc75b12be07ec4b240ef873a)))) (q (q (q (ReplayFast.packedGroup 6 0x190c24486370c7649848018fcd058a027c19b835903c209a404c885b02262602020c0070082197456780851d990236277810e811303fc0c5408580821ada041c85b2682048a020c0cb0062007c27e835723223d040428083028601040cd8ef68083020c7a080a901960d5c018801f008246ac951864305d200bc1af830902c901068c88083028e0ba404282b91e8202a4065804106ae13f43428031003e065c91b8111013e0c241648089031a187c06d90cd0c860424057818e8113001c3b2858d14e5020e018801f235602147a080a9232246bc065804106ae02240a08083022a024c92b8177259e0d7c0b892a281074644044814101da46bc06580411e820d5c3428083016e00740cb809f02f23d048d7919101da0224041801d013e0284065814100820d5c27e86850062007c04684a90476042471d408d89720b54108408980620222042c031003e464407691af019601047a083570d0a02140a381a1079a02dc00e8197013e04441848781059204240578098810b3d048c880ed235e032c0208031003e021404e8111034a05040468115017e05da0b8c1150c8605960b8885b0227001c4a881130e5a05920b8c17102e905de0038a3102ee342a0d2cf41235e46440768085014213f4342814f2046068620782d9081902fe0038973017e25420cecef706ae13f40658031003e066e8d490af004a1ce425c92cf1ed9063e017817106be05d61bc872d0227001c4a8817504ee24f204cc11301310636382818d1d5e0fac745418d87de4e320c5c0070cba13e20c0d1a90cbe18dc1ea84b882ff0ff425c866f0cbd05e608a92ef0422042416a8e5e82ef001c54a932d1581044e0038113133d05d6003871d0e0e25cc4a886f9127905c60038a9082c703fc0038e6b1ce632dc1f5898c822b001c0c08ac105e629a2089c00714360e9c493896301fe4712084c007130225441398962820f001c4c640ff800e25cc177898081b3036453f864d14bd0366325864f14c5032e8c0804e815f320442d405b800e25cc08389ac80a70fec6e0404f80b6013c018801f0a2a13dc29890050c3e014a02dc031003e013c02d83531daa13dc0ad85150a6202bc2ad90050c4e187c3af910301a6197408a80cb1f7a03640a3830910a603fc08481131e02058c2db89128227350c62d811282c7030c78085b7125904266e38d411cc6058c6bc40ff9a26257206ccef50f2e036417782f9125d03667218d6b02c634aa065c0d30cba255c4be8979123625dc4bd82b701861f42057d12d009f001c05786b7009e1cfc10f835312e626044d6892705de19342ae899709e23cfc3e68ee31de219743028e7906da03fa057c04f06a605bc36983550b0a02c403f404f800e02bc76a897312c626b402787cd1dc643e44cf40af800e46440768f410322039c4b989631302269419c82ef0c9e267c87c87df0fce1c7436582a304de062c0e2893c8133001c2fe4031813202bc0188109050502be04c834f0062087c06c4099806202bc2f18177019602640ba8974819702bc3d48099019605dc0b8835f12ea25ac248894282e302bc04c91910d5e039c15d817082ef02644b3417192d625a44b7835f074213b439240cb806202bc2bb8099019625b448c896b12de14241af873c8197287c55d8abd0d3a2afa04cd18101310326285835f22e5026606580af22060264064864d05de14341ae9172819300c4057836d02e2440c4948031015e0db40b880c880a70d4c7b380b100a5032e05791031236032c01880af06da260c0b8c4f706ae44b43d486af044a003c77b842b22a902be0038973230202ba0b3c66b06ca451a057c0070a1602ba018c03102ce46544aa8167232a00c40b8818721c2039c0bb891912de0d842a6417782e2059c8ca8031230e25d20b8c167220605c40b391950062259c0bac7e912dd05c60b39195006225d448c8967225a250c394896c82d7479c7d1823682cf001c4b191810062059c091834f01ea0af40a4864306c613bc01792e124d9059e0038123102a26b20a4c0071349048e003897281ef3eac0b680ef864648ca018c0312206001c4b180ef000e03dc93b4107a21e269207bc7df09862692077c007006203bc4b1818712be11c44ab40ef8062440c00389ad0a1603bc057c0af130103be00383630a1626948c880e7133e182c335864f0d5a1f7c3b48f1109da4eac4cb40c7893a261a018c031018e026628580988063031c01882ef0c9a14341a087170f9244e427887e713261b2c76a895f08022532063c0c7060e246c01880cb92fa13bc3a340c7851e00c41a080070d162b3c49380070fba2692027c0071e7e443c2788af48063031c01889170a1a013a063c0c7006224a4064c50d0e2e269a063c0c709ee00c414786af225a3d0477b915503ea15f432f863909fe109c38b84c0818f001c01889270a1a02ba05fc253127902be00387171349013e38b895e806300c405f834900661ad48674033800e26b2018c031005e1ea44c1403193064644073897d123617c44bc402f9302001e0188007005e05e40bb88f90ea200c4003802f02f200cc027890080b309dc0e140338062001c017817902ee23e401981a501ed013e003802f02f200c44858107005d00ce0178007006205e40bb827511fe00cc0578910806700c4003802f02f223fc0bb8275084e0bbc7fe84690a21) (ReplayFast.packedGroup 6 0x31404d89de8223031c4a3835f01da00d44c3850f0d521f9c36592af04ee24cc2e68959022214e44b44035827e19940638947130e24743948959020e03b4087891d018e251c01a8985022225a48ca8905021e3a7408391950e763fec0e2811d0555044608780ed06e60a3c0128110827f261c07680c7128e17344ac8371020e145c0b6866b0242007a087c07b131d031e03d80ed131e031c0878111920a162c4c4410f818e0a3c06540c792d208ac076810f123a070c0638958821f0d342c9810680f7041c03d833b225a251a03dc1070d5e044408784f506be03b40e48351021a3d4432a807b130e143c4c2891d1312104c0a9849d09da15644ac801f0a72058c09f8932839304440878373020e02840038969123a03044c441118f52041a087c68f020d03b608380ed0d1e1d92076c765235603b428b910301f21fac003801f131e2624346896881db03b408787e90221070e4a381c912d100d61af81c3006907260008f0c838b0bec19e8235003d070e174870908861f349718958837b04ac00341bb85e2259a0dbc4d90a6106d6285866b05f6047a027d195009d06ce1af8034834f19742cb41a5a1f203ca0d0c6af0415067627b8f3302b649f40308fea8337143c079418786624aea07ac30301e906069af8181030e331a0cbcf6b1ed906562a193e68317062c65581d103b502160428ce68323108c83087cb0225063e2d2913c8317164470d4035867600d41bc418787c6335a0c0c3ef072905fe17d89fd14a212745334177903e18f20bac1750f2611443b0412b8b3a095c63b812b1abd05d63c9817507d60f746644175997e0f9473f414389a63ee209fc0fd05f2146a08fc35f0cc5038e17a80e281f7122c07d410186da1dea060c0eb0c9e0bb40b9835d0672144c98390eb04f61cb439785d7027e19a4080871d0d8e00b4151823d0ae20302086c4f5042903c6021901081c7142c33584a680a3040c89c87770365002e24092a51e96128a002d1ab003e00c41b5818706920014822842902da133c7a3803f013a4bd400581ed011e4bec96580e301e2277412d81430cba167c07f400b803e00c497a8005208a0dac0b684cf1e8e02740c380d100d616e40778123028200cc32682be800b0dac1a480052076133c26d8f47201600fc086809f066e0b1c1c14005803e00c408c811f0dea001c0c3827f000a40dc0c8900f026e0bfc0bb81430cba336c0998d5a800b047c13f801f0062046437a8007030e0d24002815d09aa0604005817f02ea0512005c2ff059a08241828f7902861974717903f1c06336c7488cf51d6a01440ea800a82ff3f840bb81430cba00e40bf418186d60d241c481870692189c36a9145059a08240ee80fe82ff336c09c8e7682ef050c2ee40e386d60d240bb903b02da038c008833709aa402a0bbc36b0692133c26d86f72015003e0bb80ef001e0ba407a41798282127407940f5806203d48e9801e82ef0bec01741758146486a0b8c5790afe18c202bc40300ad051e1f5814682cb1e8c1ab82291e81058e1b68671034d053e8ca8007800e06d20a3c0072391050e0038ace8283001c4b14115800e265a089c00708e504460038ae8821f001c576410b800e249a084c00712a103fe003893c81e7001c4cf40ef800e243a076c00715dd036e018801e817f01c4031840a815f02bc985836d23ea02fc03e8089051a088a05fc5f5261d02be1a3809d06a602bc3dc807e815f17d403f40a189ee3c140124099832a09aa044c6870d120082042c5c9046208cc671408189ee4852029c06d20fd0106018801f022203bc8d24025819600c400f800f0a2a13dc0128111234a0c8c3f59232804b003c0208031003e14543f5845f004a13dc29890050c4a189c02980cb011219747de8085010102260a383091e664b3c81a40858f2e39741ba8e76810325dc4c1894512f225f41d085df1d2d014e0128031003e003c020865d0a2a13dc2988081200a032c3f586270c3e48cc22f80d306460c9c1339013270a1d940294083810628943258a268107193415640818062007c00780810a2a1faa040c081001e13dc018801f200a14543138530810300c400f8117001e13dc018801f200a1454298861f004a1974065814f0106434c191832704d608b418688530101020e0078031003e052c079814f09ee401428a85310c3e010406581550176027c012800f0cba13dc00080cb06120b24866830d0103292472e8c8101b101060078031003e13dc2ad40258062007c3a1800f819600c400f8041001e009404091ab000e431432e8acf1c16372c044820d01050206020800f0d6e0096018801f23223d040dd8141004a3bdc0bf819c804b06ec31087a302fe0602007c041001e001c2da897301fe016c4d280810fa5003e02080cb0062007c27e835723223d040dd91af001e40e40428ef722aa46a485780250e72188c9678f6f02c6050c25c40858082021431087a2810b01040dd91af001e40e4018801f0d2e197c24486370c4e021408586f3096d0216018801f008206ec32f8637001e032c7a092cf1ede155a007d1af008206ec7a0835709fa00c400f80851dee45548d490af0cbe0094244863b24c2400c1628fcd0c2a027c2e1800f03c2001c134825112c502160038031003e3d0405491af008206ec06583570d0a188430d85c30b760dfc3d181150042)) (q (ReplayFast.packedGroup 6 0x20407381f9004f01dc01a4005801e001427d8fcf08f200160028027001e013c27b8040804f003c07c802700d2001c00283130402363a013c139001e068c00280690272009c0078075016a46bc0b34027801e17a4007806109ee04e4034800513ba4b3c9cb8a4901ee31ac3b684b506e205d4047931d004e04d4638824f032e0484639818118ea1874311826718f60b340dc81e518dd059e003813500ee24ac49f8935126224bc17681b282733d040348007000a197418981270dcd01a6119800f01ee03f403084f7000e00140348a490eda12d414a837102ea04d40cb81672356007c09c931d0626064209ec223044904e60b38f3301ce04e403b813d0dc23bb4416827712a62534346894282cf0dd40dd8930827308d40b3413589ee0c3400383130ab619740938fbd003e37bc65a81e7013d01a6119800f01ee08dc034813909ee48cc0aa8061000e00141898134846f08cc00784f71fd6056c98992368403001409340f789ee145c07b4139801e3ccc06e81390402081211ac939005e24d20b3c939090224d4495893f02ce24ba102c205001d08060078f3321a60c8c193851709ee08044058f79011e189c0078061046a065c0194235801e018420692b523561b0209ccfe7001d01860308063078a49fc79940618a2e3eac0b6806106464a0209ac235027204d46304235993a04cc6a942338bd2003a116d22b00b106466588e69032239b2115c1911d5508a67418ccd03223a6a112ce871d3e06446684223844606040cd8cc084473a040de8cca843b115c2298d008437109c1d58734842b1b3401442119d7e3a940d28cd8841f33640e2ce8d038a3afa104ccd91d1a06447524129837a3a32071c0e30252031a101c493001d07fe10f836d1e1a0e120fdc323205d07e623d800e83eb0db410f92708137026c0b641f38b5a3ada0f6cd3f19f2128469841e187f218741344121824231c463c818d18e5077631f8672824304846d481911b5d04860d281c51b45046e166812081a302747e6811b01a104fe871813e834311ec0d0414d89de05320edc13f124505e600c8fe50f4100d60bc8034839b003c28a801f0062240c4be800f0a2a007c3358517123613fc08183111e1d0416298861f0a5d00d60178035020a1d2a0dbc4d3036d072e050800e823f142c335811e8393388472481d11be9044e1ed8112806b0fc401a41c587da00d20e1c467006906f61f5803483530fa401a41a587ce00d20cdc3e50069064e1f1803483230f8401a418d87be00d20c0c3dd006905ee1f7803482f316dc01a410b9ed6042a0bac21f044905be23b824c828f0fa40c8402d805a051a093c127053d043e087817a82d30ca40b440578af2015a086c10d001d059e276819282cb13dc79980391dfd054e7c093a9022105462bc83b882970c6449441499daa001a0a0c475001d04162768104827f153411b864b09de0c543b59124823b211c337863909ba105c08e4049801e161c024807320260fcc2d98f5f0a6e401209bc4f3001d048e2d980730a2a3d7a090c151026e001a08ac14b037904460c684110069043e27a800e82173d74828826482130f0401a40f381e60f4a07fc171077903d628b800e81e741fc9488f5e81df11e4007409f927224fc3f4893080ef01dc01a405b881e060401a4059881605d401a4033a70a00d2017c3a10069003e02c80f500b600bc04f8149001e00cc3f48750801f016404f836f00b600bc1af819b001e0a141a78685243603bc32180ed228e007c33292970242028c84e82e710e24952077c09f00b20d3c342921b06de0a140b792a309fa1a141128164813f016c017835f033603bc007810b1dbe03cc93580e702923c7413d803301fa027c1b68178813f3d0402d802f06be066c0078059050a0d3c19b809f01fe190c15a86d7228d03fe27e8059069e05bc1cb40f380b6003c017810b1dbe0d748c881491e3a00ca02dcf3d00b303cc091805b004a03bc0a4805900661a343a8405981e6016402d80250baa4bf47a081ed002a0dbc7ef40f380b600bc0a48123004a03bc060810a81db142c8b940598292016c017812300b211c400f405980b600bc091802501de0bb419c835f01da03cc08783790e5a1c1c3958ee31dce0d5c34281090292044408592011de2472c2ea92fd1e8246443328605017a037c054836d25e60cdc07f821b00b10446091805b005e009407780eb05da0ce41af80ed01e6043c1bc872d0e3a04240cd8371023e1994090864f054245fc140877901fd043e76f91af023503ce02d802f004a03bc09180330292162c8d58ede81db04240a080f300b600bc091802501de0bb43fc840080b7016c0a0810f021203cc10e800502161bac13880ec821f048c9478033021e3cfc2788ed50229043e02d81410f9a3b8c0d2405b86ce0014085812303521ac401983410c9a016c084855d022a02bc278837704be1a4202dc12303521ac4019864d0682460407787ad01fe016c272869102921f4c075871f0395016e3d680ff024606a435880330c9a4604077900b01ce072c38f87d300b5041e286816681db1eb407f40e9869e0b4a063c2f50cd6142c07440c588aa36c204dc0fd01c500d601a8349220e041a03dc29d262500d64bb810f00f6031c78c835f01da041c01a8947130e143c2e686a9023e25643ef8eed0e122614088891d0a2e) (ReplayFast.packedGroup 6 0x5820aec6f301f503c60c080f100b5034601f80d0827b16a4339863f05b904a6075814481bb0d944bd89a102e60bec78e899a81af28fc34a80c9159902a62ff80bb022d011606e8045003902160428030809b0bf47ce40298cd627a2006c00d006e059200bc029009a005c09e80619e56015602181a8809b00a400b804d199633440c98cde809b01340bd819b1d59013675d81a51d3d011e02a80a88053005c104821107fe42fc08b4017802e0e7c10780170052011c75840298c4e00a2023c39f02523362014c01700521694161901301de187402e81e1005e09444af402982ba4ea200bc0171d7e00a402680ef00c2011a026c017008e1d7474a804d00c304a4743404d8c4e3a62023c0171982337c014c57907763dba00bccd90372005c02386bd0051011e0bd80ef1d6100a60308d58802f05ec2da8eb100521ef40f187bd1c56434487e8699009a35d4762843b1a72005c10a8cf2805305ec75890a91bfe07bc3ae90131c564254679810d093630c409b842f09c612a42558ec51aea005c37f87010dbe0b9406b80291ab234e40238199058506ee1e983d10a7e0eea0dcc5b503890576075815c836f327c6658231190906ce40f8312817b02f472741a9808e045a0d0c91712ae25944af835d099906360d181a1000e063402e402b9f060ed401583b70a7e477c02d418d830201e404b820d031a06a417d897c835300bc74141a3838601720d0c101011d06760848e9a832f04dc0c8c447088a188426c80f6830308a40c88cbd0302331a0c8c229033606f473e4161804201f40b04093807a019c1fb80928227044c3e590a281832924060418d9cda39bc0c08e6880f301e47418e7d03263a2a03cc0791d3606347574079830206a4751400f80f2003a082c105001d048e091800e82fb0c2c007416582ca003a0b3c1b7001d058e0ce800e82bb455c00741599faa003a0a1c143001d053e3d4800e828b156c007413f88be003a09cc7eb001d04d6259800e826715ac00741318ad2003a097d12d001d0486869800e822f3ccc007410f9eb2003a086c515001d040635a800e81fb14c400740fb8a5e003a07bc52d001d03ae27b800e81bf41447ae826880c336f40998cd8808323f435f89028007003c1a984f702b6003c03087b5001e10f400780eb0022032c0308353001a4b6c06f80dd06da07fc00193bd059e01047ba40eb837e0042020c00f00c202e40208006816b020c2b782b68137019c83f4011801e0d4c27b801102b500ce206803280a7099c02982648083026c02040b19ece003a057c79b0dca2c72008c0af001e004405a8f668023003c03080cb0626003c1a984f702ba02c410f836d00c2099400882dd066607fa065c5e3001d031e0658ddd018e1702065c71503e20762063c1d303d63242060c1111e2e320205ecca30336392a052c15902b60d4c8004041808231a2050c06d0149026e2cc8d9d0262357a012c00f232a0c1c012408f8a6a003a040d005001d01e6357808e80bb026c4b585e5013625ac0079195000e028403c891f05f603044cc805d0e5646d419d912d1291017604d896b001e465400382fb018226643428079123e028414292a1003e144c1a78ee71dc64b348e5914b1de203f405e86650c0a0a24040829d0b7a0aac11381630202051402e9267021d020603c891f01423b9c04091ca8183028403c891f06ba3c744c940a1813625ac03c891f001e05cc0a7409b9326080c00780a1000e25e403c80c1123d01e61b7809b133201e4007409ba356007c064896b001e145c063800706de026a063d1ab01b502a61238031801e031c05480c7128a00c400f80eb018e25141af82fb019603dc4a940cb819603e6357800e81ef3c744a640cb929a031c4a280cb12a64d2c018801f001e02a487887d90d960bec1af837901d705cc8d589148197031c4a2800f014223f4018801f0196003c0d082fb001e13d48ab917106ae3bdc882894d129200bc6ef8e6a8197253477b91550afa031c00780a111fa13d4018801f0a2a250c32f90af01d618e40658431129207dc0d0802f08324c4c6ab40cb8416003a063c0c70e26254a063c031003e003c4a691ab122a0d9428984ef018e1f3477186a90cca4354870803f1e7a4604065800f0a2a03ec25b40cb822e3f82063cf3f1e7a250a018c0c7128a00c44a1894d0d86003c359813f12a5031e063894306e6003c8a787e50dda032448a92890151032607c800e818f031c06488fc818f031c4a98339001e0d5c2c986ef1229032601881ca818f1934018894505de0322054c0a111f900c6054803111f902a617a80a9001e031c4a9853b020e2452063c0a9001e0d0487180c68153003c321864d02fa254a047c4f50d4d02064c880c312b501d61b2807480d3404c034407588261a82034cf73006501868ca80ca808304bc65840359d2608ac66e4027801e4654003803502e625f449881cd12f2003c1a790d3015202040739195000e13dc02089831fee07342328ff9004d01064be800f232a001c49882fd12f200d4325806103f213dc8028041003d01860078081232a001c04b936900ee00bc65682b5198501063258106806b003c04080e7232a001c27b80051226248c48d8035200a007c020804f82d624a2020c2f706be03b432186af021900d60079195000e0014489891f124611941a790d30152))) (q (q (ReplayFast.packedGroup 6 0x24a43f4891a803b022c043801c80cb0db47af8f6102160cc438740639eba048c25b405f854a0ac4072403f807e01ec0ff92348093000403c403d8066042400f403983ca07c46fd803d190900de74e834f0d0e04dc155829d01d2060c21b863880434d7400b805b235a04dc091811d1eb9005e0108039006e000402d81cf004a080c02480bd006a18842d0805100663b5485480168093000402d902700a1008601b80390002016c2dd80510af2012421a81610042017c1d98033026e073c040808f0ce6186c2e9807506620cb40318c8700b60b349be8067003d018e0e79253018d005e00b81cf008201dc0188231036e37ec01ec453191500de04881cf004a019401e8037012e018c82c801f25b60c3c01980390126019c82e862b08820592049c1cf004a019404b80630072101a03eced51491019e0f981ed08aa19ac754406380ca015c2dd85bf015d00de08681cf004a019401b403d80c600f40e78025012e425c94e83b100fa09a2031c0670072073c012806500c6101a048c1cf0009019e0e780a080c7019402b806280cb050404b406380c601f403282690b4e0db404c4065826e14f40c84063826e15d437984470a7a49fc032804b84d2186c07b403b839a03ea01cc0670076050401c83f5032d00e6033803b01460ec402483cb0b6600e2024c1370042105419040398076028c1d880670282012492c804b0071012601d80c9039e009405180930092077c189828501220ec403381330cb20ecc219805f0b5e0f3c031801b091a10fc07a865703661c3c19680d3014d018e01281cf00c6077a051c03b00ce043c0a0814280cf012401d81410836073c051802500ce0fdc29e813502fa0254091884d022607240eb81e91c1d0236018827700d325f44c1864b0cd60232033c067014602e401d8141039e04441d884410c5601f484c806880cf073c8c080c100ce49fa064c141033204042d5834b05ad03060518049007604d4091935c815f04dc05740a380760fd42d28141026e028c057c0210bce149a051c3f5028215d43798134812302bc159878d03aa2f22024c1cf012200ec0608049039e3c5c3d5923e8123073c01d80c10282028c1e780910221028e0e7803b0282028c09b80210b020572051c137014503060a081370b4a0fd42bd80210147105429391cf0e0501260e7804900ce02460129332809300ec0a081110092329203ac0210bde06ba01dc0a3039e489c03a803b0121028e03a9013039e4d74050c025012d0246000811080eb073c2d285c50af638148098c868077073c8149013039e024c000803a80d3073c060403b992a00ec72b406383060c4a028c409030100ee651817b1c9d00e609b80891ebe008400a841524f100de09b80fa806700cc01ac001011d00ce01c8033020200d401b803b13361fa40288abd019228aa01dc64d0682038a01bc02500c6279201ac025121200cc00f803502e646ac490403381f2009401a8037006627d457e92a101ad00ce01b803501f2009401d801f0066018e3f489f0807703d41b79285006a0cf4012803b036a1a5400380ad13c100ee00f8037806e00e607c89a0806f00d41af80f9004a0cf44cd8f1d21e200e417482fb0f9a00dc8d5840480730cf41af8f1d21e20bec7bd91ab137100de4ea8ab9099a2ada01ac10112f500ce17d92a1023e0cf451f402f82a2055a000c00101de07e40128005005e0814313803501ea0dbc8d5816d21a20b340198f73042500d610c8069042d00be0b1803908fa4ee47dd4001805e07e40008035202600dc0508268806f03bc0fc90630026174201ac001007600dc019862702cd000601d8037000200cc31381f9007600dc01a800180c600bc0fc80eb0002138c086848e800307e4000406380c6038426b84d1007600dc01781f9004a03f408286270066404c2478269266a01b40688efe80c700bc01b803b00c601d4077806f0122033c051836d0236099a048c063005e00dc01d807501de046c134407583f2187430887830065018e01b80ef0229011e7b1826b22b20c9c05d8156807703bc0fc813e806f00bc01281f90dd2025c07780370122070403186fb03ea4bbc98d8207008d00de0fc8025005e025c37480370076011c30c919c805f0094077800708ca017401780dd040605cc4ab807512f5037648b80ef124200940038203123643e43ef87e71dda1b2c17d8401122a04bc413402f805e0374101891a81bb00bc490891701de0174012800706b643e42e687df0fce245477686cb025e2194225892912262464278833d0e9206c4936402f81de01741018119028e0094003814b01ba03bc02e80eb03f2119407c85831b4e00bc4af81891335052e077805d04060464012800723963b9c018872b0841051e0a3812f23963b9c39580ef004a001c2a78834828f04bc10180ef004a001c06ec0dd0187030c0d0411988ca255c0c4897a822f00ac08840cd839a05cc10d4045804a0c4c2e180cd01ea0dbc942816d059a0464012811702ca4c4c0228212819b007c0a58617004a0c4c09083270e82045c0738f410162170c17481f91f7a44340668031020e350469a8ce11a4a051c1178d2f1fde343a0a5c0250626045c0738121064e3d041748fbd0f6a4c4c88680cf1a92435c083c14b020e076a0d2c5490aa219ca0cdc799008d058602f8160833304043174193854e) (ReplayFast.packedGroup 6 0x3fbc8d9401181ea133c7da93351dfe48ac96940098022005c267810d01ea00647f882d10eb20ba400f84d909ae000c2e183010cba3f8432085ff001205bc0c981a71f7a006c28190c7004600a46a3401b821a007c07a803b1c2e033200bd3730ba9004626c84cf0022050422480b30172005c086801f01ea000c2e180f90036140c010805b077e002e011810d003e13fc4f580291392002c4f34023a696242c0a689108043000c086801f09ae007451a80e7039a242c0b589108037000c2e1810d003e03d426784d70036021c00e81850cba28d40738021016a3702010c10d003e03d401d8923009e073200dc003021a007c07a812b00b644341df801b0076248c2408021025a0c040418cda8043043400f80f509fe129441b87728037043400f801b0206357a00dc12b221a03d46e083010105005e09880118002000c008810d003e135c18080330b8618ac00b832721ae405c82e872300c6019a00bc033021a136c267815b02421ed401f80f3002d004607a84cf01a63ed499a8eff1f9a02747ed806b015200441a982b12421005e80b905d00cd00560d1819c80273b540188ea50462392a007c5c30005002608680f50719000e01380cb0005001622e821d018a341a001c027004a03ac00b8003012e003c002821f0746000408b80091ede0142007c34f06ae00cc00b80030346009404b800700020c4c011865d195e39c403b80d8800b005c075939d000900260008117005601440a9901300da04340254005804a000c04b80170066000408b8f6f031a03c40174003804e03ac0018009000a05147ae8f6120fe08e2004c0050006009c0128071079e01cc1e680df06da04f40bb40058006005c075802706da001403983cd02ea014a002c02506260d3c0138003002e0014075814506da003c0324003804a000c189834f0042009c00a80eb00124a040c2800101560a7404481710b7e0162007c0eb0eb200640928fe5059a099400d815f043e02ea001c027004200040558129002a002400b8005004a010401c80470006008c00783570582006401b81250356183c9cb80430c0615fc026400f804e009400a80050072011c001801f002e03ac01682e1051a003c0094047800a0d3c84e8fe502f205a485d4041804e008400080ab0252065480f81dd011201041a78f0d24850106010802702520004055901f1dee07743398195002a00240128017000e000c01181ad034a18b40208fe304ba176c042900102aa07f2021d3970109010600280eb004e00943ac81251fca0b6c0fd92c680730abc0bb402d824a3f94963401586da009a009c025002e001c002802d1aed00260138129038e005c01c8021000202ac0758025001205dc09e831302ea0d3c24b4009802e00840048041004e04a40e380150026007c0028001004a1d6418780bf03f616fc30a807f22aa41ec0c5809e8083000407f4039804e005c07581c702ea099a010c01700020084028805b0c421ecc021819a806f00943ac801900de3f94023402d820601d2010c025002e03ac01392db02ca0034052900102aa04ec0ff4017802e043402e4017804e15740a780050002009400f80350082005c2a1854b00f2008430d80df005a4b6c02b91f7016e065a016c0410066000401b8ddd005a07ac012803100ea00e40cf8902807300c42378068806f00cc00080390119008600080270aba00140a7801f0082005c2a18079006e0084247805a80f345bc74e81ae808300940204037803e009c2ae814f000a009401b8041808223ec489846f126101069b080411262092c49f4037800a009496d830f2566007c013855d0066000400b85430a96430c04a807926c201040f281e903a2040c0188d691aca35c467d827704620c4c1678f5d08aa073401b8eac80f3001401292b3012e00cc000906524720fdc84b8ddd109a213c22a8e1103ae393202ec00102b101360128007000201740268458805b328464f8453194d009e00280d300660004012808f020203e403c861b0c42009c045935700f604e400380c31a06341c68281a3043a0ff41fa8c59005a33fa03dc07b0002023c080803301a601e430d802701164d5c1b280f9004a043400f807d000e47c4773872b106a151c0e6407d8002023c080803301a601e430d802700fa022a03dc001011e040401980d300f2186c013808b0c42009403d81390de6015c814845d043a3e740f88c7c804f000404780790c42186c08080d30066009407580fb012602440408d1d1a46008c229834f004e346c09086f307ea4e22049c001011e04040129357149200ec0a44081821a034c0198001004a024468e8d231a32114c1898d1b004e0bac9d4407980f2024a03dc025000e040417e817e80f301ec0408025000e0004047810126ae00ec9ab836501d617fc07d80e7021a007c03c82fd267d00ee000808f020205cc075803a8127009403d80070002023c0808d93004e0c4c0938e3a810300040ac8001011e04045248025000e043400f8081202e41742948027024e0332040c001011e04045248025000e034c019808b0122009c18981271a3101ee000808f0202034c09c807b010217ec5248d1f012300cc0008e4f08ae396a045cd9119fa115c6ca40818002023c09c862b00f704040198001004a405c00b859b11f600c4489893104b224b203cd2a126ae3b5c4fe40759246)) (q (ReplayFast.packedGroup 4 0x4608680108027043400f80f5218e0034950400581ea034c0028263266a3ed412d826101aa133c77f4005800a043407a875900020b8a008c00906ca007c1c991ca800b000408680f501a61d6400280f501a604341b68263027900360b981cc8017000c0df836d021a03d488f82df0eb20caa004c10d003e03d40e688f906be0bec07686430012453c41b87de801303e477b40058006043407a919d0e821d640c34001821a001400f8001000600cc01e80090376054a004c10d01ea00547fd8009001a081c1068eeb00920254789801280130144030805a800b001407c8ddf0eaa1b62002c0090002000c2e18011021a007c26d84cf000a088476a85ff06a602c411f8007245609040058017045a007437b82cb0a51005e00185c30002043426781230426021c2a28185034d002e0588241099e17fc88680e7000608842e1800105d2043400f80f50016048c1098087013600ec0c282690106041c69e400b816248ac2f540058012000400185c3021a00142f5805b108248ac2bf83bd010e02b402240058012000400185c3002200d430b800505d2043400f80f5077e048c134801702224194043818f015a006c0058502802f048c0018009021a133c26b8055245646cc7f88eff00be0112002c0030b8600cc000810d000a048c18081a70a8a) (ReplayFast.packedGroup 2 0x2e8203021a036c086801f0012073400080070292053c01140018016002400283650002043400f800d23e21bb43f2800280170024009800e8007000c27f919d24d2002a007c00500120004086801f00220034003814f0066043400a800f02124ea46984015821a3ddc69481951ea5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28533 : (runProg 6 (evenMask 217) (s28533,get4 s28533 0) p28533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3993 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5208,Z1023,Z1023⟩,⟨Z1857,(R (R Z6544 u44 44) u108 108),Z1857,Z1857⟩,⟨Z2780,(R (R Z7548 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z167 u8 8),Z4320,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1254,Z5420,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z6794 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7736,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4738 u8 8) u72 72),Z517,Z517⟩,⟨(R u91 Z1441 91),Z5942,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2383 45),(R Z7073 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4854 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z6260,Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z5238,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R (R Z6604 u44 44) u108 108),Z1936,Z1936⟩,⟨(R u120 Z2877 120),Z7591,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4392 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5492 u106 106),Z1330,Z1330⟩,⟨Z2209,(R Z6821 u88 88),Z2209,Z2209⟩,⟨Z3208,(R Z7775 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6016,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7112 u88 88),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3569⟩,⟨⟨Z924,(R (R (R Z4881 u8 8) u72 72) u103 103),Z924,Z924⟩,⟨Z1723,(R (R Z6345 u64 64) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z5292 u106 106),Z1140,Z1140⟩,⟨Z1969,Z6664,Z1969,Z1969⟩,⟨Z2942,(R Z7639 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z318,Z4532,Z318,Z318⟩,⟨Z1358,Z5603,Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z6843,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R (R Z7819 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z593,(R (R Z4799 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1507 29),Z6084,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z7160,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z968,Z4939,Z968,Z968⟩,⟨Z1770,Z6412,Z1770,Z1770⟩,⟨(R u120 Z2667 120),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4228 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5347,Z1191,Z1191⟩,⟨Z2001,(R Z6752 u88 88),Z2001,Z2001⟩,⟨(R Z2997 u106 106),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1409 91),(R Z5736 u106 106),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2325 109),Z6898,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3433⟩,⟨⟨Z724,(R (R Z4820 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1567 29),Z6160,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z7309,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3691⟩,⟨⟨Z998,(R Z4983 u103 103),Z998,Z998⟩,⟨Z1822,(R Z6476 u88 88),Z1822,Z1822⟩,⟨(R Z2755 u56 56),(R Z7509 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3999 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z5213,Z1030,Z1030⟩,⟨(R Z1866 u108 108),Z6560,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2804 63),Z7554,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z182,Z4331,Z182,Z182⟩,⟨(R u93 Z1287 93),(R Z5424 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1447 91),(R Z5972 u80 80),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2393 45),(R Z7083 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6280,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,(R Z7415 u80 80),Z2574,Z2574⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4025 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,Z5259,Z1091,Z1091⟩,⟨Z1945,Z6620,Z1945,Z1945⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7612 u44 44) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1342,(R Z5535 u106 106),Z1342,Z1342⟩,⟨Z2229,(R Z6826 u88 88),Z2229,Z2229⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7780 u44 44) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z566,(R (R Z4782 u8 8) u72 72),Z566,Z566⟩,⟨(R u93 Z1488 93),Z6032,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2469,(R (R Z7121 u44 44) u108 108),Z2469,Z2469⟩,Z3613⟩,⟨⟨Z928,(R (R Z4889 u8 8) u72 72),Z928,Z928⟩,⟨Z1732,Z6360,Z1732,Z1732⟩,⟨(R u113 Z2612 113),(R Z7447 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z5316,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,Z6680,Z1974,Z1974⟩,⟨Z2956,(R Z7646 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z340,Z4556,Z340,Z340⟩,⟨(R u91 Z1391 91),(R Z5617 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4804 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z6100 u64 64),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2511 113),(R Z7171 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩,⟨⟨(R u91 Z980 91),Z4955,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,Z6428,Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z7480 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4248,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),Z5368,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R (R Z6772 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7690 u44 44) u108 108),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z469,(R Z4644 u103 103),Z469,Z469⟩,⟨Z1413,(R Z5769 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4828 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z6184,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z7347,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3708⟩,⟨⟨Z1002,Z5006,Z1002,Z1002⟩,⟨Z1830,(R (R Z6492 u64 64) u88 88),Z1830,Z1830⟩,⟨(R u120 Z2764 120),(R (R Z7515 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4007 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),Z5222,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1870 u108 108),(R (R Z6573 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2820 120),(R Z7569 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z189 u72 72),Z4362,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1309,Z5438,Z1309,Z1309⟩,⟨(R Z2157 u44 44),(R Z6806 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7751 u44 44) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4749 u8 8) u72 72),Z545,Z545⟩,⟨Z1456,Z5988,Z1456,Z1456⟩,⟨(R u45 Z2397 45),(R Z7095 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3545⟩,⟨⟨Z901,(R (R (R Z4868 u8 8) u72 72) u103 103),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6316 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7426 u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4031 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1953,(R (R Z6636 u44 44) u108 108),Z1953,Z1953⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u78 Z281 78),Z4451,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1347,(R Z5551 u103 103),Z1347,Z1347⟩,⟨Z2235,(R (R Z6832 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u120 Z3305 120),(R (R Z7798 u44 44) u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z573,(R (R Z4788 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1493 93),Z6052,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7138 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3617⟩,⟨⟨Z933,Z4923,Z933,Z933⟩,⟨Z1750,Z6380,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z7457 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4203,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,Z5329,Z1154,Z1154⟩,⟨Z1982,(R Z6700 u64 64),Z1982,Z1982⟩,⟨Z2964,(R Z7661 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4591 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1396 91),Z5645,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2314 109),Z6858,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4808 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),(R Z6124 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3674⟩,⟨⟨Z990,Z4968,Z990,Z990⟩,⟨(R Z1812 u103 103),Z6444,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4276,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,(R Z5375 u106 106),Z1202,Z1202⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6783 u80 80),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u91 Z3045 91),Z7709,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4668 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1427,(R Z5794 u103 103),Z1427,Z1427⟩,⟨(R u45 Z2337 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨(R Z776 u77 77),(R (R Z4832 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1593 93),Z6200,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7371,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩,⟨⟨Z1006,(R (R Z5029 u103 103) u106 106),Z1006,Z1006⟩,⟨(R Z1844 u44 44),Z6512,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2771 120),Z7522,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R Z5228 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),Z6588,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2869 120),(R Z7575 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z193 u72 72),Z4382,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1323,(R Z5465 u103 103),Z1323,Z1323⟩,⟨(R Z2162 u44 44),Z6815,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3197,(R Z7762 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4771 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1473 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z7107 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3555⟩,⟨⟨Z907,(R (R Z4874 u8 8) u72 72),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6328 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4044 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,(R Z5278 u106 106),Z1117,Z1117⟩,⟨Z1962,(R (R (R Z6649 u44 44) u64 64) u108 108),Z1962,Z1962⟩,⟨(R u113 Z2927 113),(R Z7635 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4520,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1354,(R Z5564 u103 103),Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z6839,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3318,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z582,(R (R (R Z4792 u8 8) u72 72) u106 106),Z582,Z582⟩,⟨(R u29 Z1501 29),Z6068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩,⟨⟨Z959,(R Z4929 u103 103),Z959,Z959⟩,⟨Z1761,Z6396,Z1761,Z1761⟩,⟨(R Z2651 u56 56),(R (R Z7467 u64 64) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4219,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1172,Z5341,Z1172,Z1172⟩,⟨Z1989,(R Z6733 u80 80),Z1989,Z1989⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R (R Z7668 u44 44) u88 88) u108 108),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4599,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1404 91),(R (R Z5725 u103 103) u106 106),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2319 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4816 u8 8) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1553,Z6140,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3682⟩,⟨⟨Z994,Z4973,Z994,Z994⟩,⟨(R Z1817 u103 103),(R Z6460 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2743,(R Z7501 u88 88),Z2743,Z2743⟩,Z3879⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4308,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1223 u56 56),(R Z5383 u106 106),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 Z2070 120),(R Z6787 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3061 60),(R Z7731 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4734 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1431 60),Z5805,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),(R (R Z7061 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨Z796,(R (R Z4850 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1629 u64 64),Z6216,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2551 113),Z7385,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩,⟨⟨Z1011,Z5045,Z1011,Z1011⟩,⟨Z1850,Z6528,Z1850,Z1850⟩,⟨(R u120 Z2775 120),Z7533,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z5209,Z1024,Z1024⟩,⟨Z1860,Z6548,Z1860,Z1860⟩,⟨Z2785,(R (R Z7549 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z175,Z4326,Z175,Z175⟩,⟨(R Z1278 u27 27),Z5421,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2089 45),Z6795,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7741 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4740 u8 8) u72 72),Z519,Z519⟩,⟨(R u91 Z1442 91),Z5956,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2384 45),(R Z7074 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4857 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6268 u44 44) u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z7405 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z5239 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z6608,Z1937,Z1937⟩,⟨(R u120 Z2878 120),(R (R Z7598 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4395 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5512,Z1333,Z1333⟩,⟨(R Z2210 u44 44),(R (R (R Z6822 u44 44) u88 88) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3209,(R (R Z7776 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1484 93),Z6020,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u64 64),(R Z7114 u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3589⟩,⟨⟨Z925,(R (R (R Z4883 u8 8) u72 72) u106 106),Z925,Z925⟩,⟨Z1725,(R (R Z6348 u64 64) u80 80),Z1725,Z1725⟩,⟨(R u113 Z2603 113),(R Z7444 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R Z5296 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1971,Z6668,Z1971,Z1971⟩,⟨Z2946,(R Z7640 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4546,Z320,Z320⟩,⟨Z1359,Z5606,Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z6845,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z594,(R (R Z4800 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1509 29),Z6088,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z7167,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨Z969,Z4941,Z969,Z969⟩,⟨Z1783,Z6416,Z1783,Z1783⟩,⟨(R u120 Z2673 120),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4231,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5350,Z1193,Z1193⟩,⟨Z2003,Z6753,Z2003,Z2003⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7675 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4624 u103 103) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1410 91),(R Z5753 u103 103),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6948,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3434⟩,⟨⟨Z729,(R (R Z4821 u8 8) u72 72),Z729,Z729⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6164,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3703⟩,⟨⟨Z999,Z5003,Z999,Z999⟩,⟨Z1824,(R Z6480 u88 88),Z1824,Z1824⟩,⟨(R Z2757 u56 56),(R (R Z7511 u64 64) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4000 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R Z5214 u103 103),Z1031,Z1031⟩,⟨Z1867,Z6564,Z1867,Z1867⟩,⟨(R u63 Z2807 63),(R Z7565 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z183,Z4334,Z183,Z183⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5429,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2122 109),Z6802,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,(R (R Z7748 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z542,(R (R (R Z4744 u8 8) u72 72) u106 106),Z542,Z542⟩,⟨Z1450,Z5976,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7084,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3531⟩,⟨⟨Z883,(R (R Z4862 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6296 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R Z7417 u80 80),Z2575,Z2575⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4027 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5260 u103 103),Z1095,Z1095⟩,⟨Z1946,Z6624,Z1946,Z1946⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7613 u44 44) u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z266,(R Z4440 u103 103),Z266,Z266⟩,⟨Z1343,Z5537,Z1343,Z1343⟩,⟨Z2230,(R (R Z6828 u64 64) u88 88),Z2230,Z2230⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,(R (R Z4784 u8 8) u72 72),Z567,Z567⟩,⟨(R u93 Z1489 93),Z6036,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,Z7125,Z2475,Z2475⟩,Z3614⟩,⟨⟨Z930,(R (R Z4892 u8 8) u72 72),Z930,Z930⟩,⟨Z1735,Z6364,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7453 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,⟨Z1146,Z5317,Z1146,Z1146⟩,⟨Z1975,(R Z6688 u64 64),Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R (R (R Z7653 u44 44) u88 88) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z343,(R Z4558 u103 103),Z343,Z343⟩,⟨(R u91 Z1393 91),(R Z5618 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2306 45),Z6851,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R Z7830 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),(R Z6112 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z7177,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3653⟩,⟨⟨(R u91 Z982 91),Z4957,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6432,Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4254,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),Z5371,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2035,(R Z6779 u80 80),Z2035,Z2035⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7696 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z475,(R Z4651 u106 106),Z475,Z475⟩,⟨Z1424,(R Z5772 u106 106),Z1424,Z1424⟩,⟨(R u45 Z2332 45),Z6987,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4829 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R Z6188 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z7350,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3710⟩,⟨⟨Z1003,Z5010,Z1003,Z1003⟩,⟨Z1831,Z6496,Z1831,Z1831⟩,⟨Z2768,Z7516,Z2768,Z2768⟩,(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4008 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),Z5224,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z6576 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7570 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z190 u72 72),Z4372,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1316,Z5441,Z1316,Z1316⟩,⟨(R Z2158 u44 44),Z6807,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4768 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1465 u124 124),Z5992,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7100 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3546⟩,⟨⟨Z902,(R (R (R Z4869 u8 8) u72 72) u106 106),Z902,Z902⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6320 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4032 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5266,Z1111,Z1111⟩,⟨Z1956,(R (R Z6640 u44 44) u108 108),Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z7629 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4462,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1348,(R Z5552 u106 106),Z1348,Z1348⟩,⟨(R Z2236 u108 108),Z6833,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3306,(R (R Z7799 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z576,(R (R Z4789 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1495 93),(R Z6056 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2485 u80 80),(R (R Z7145 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3618⟩,⟨⟨Z934,Z4924,Z934,Z934⟩,⟨Z1751,Z6384,Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4204,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,Z5330,Z1155,Z1155⟩,⟨Z1983,Z6704,Z1983,Z1983⟩,⟨Z2965,(R Z7662 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4592 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1400 91),(R Z5717 u103 103),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2315 109),Z6859,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4811 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6128,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),(R Z7227 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨Z991,Z4970,Z991,Z991⟩,⟨(R Z1813 u103 103),(R Z6448 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,Z7495,Z2731,Z2731⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5377,Z1203,Z1203⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6784 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7711 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4687,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1428 60),(R Z5796 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨Z783,(R (R Z4833 u8 8) u72 72),Z783,Z783⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨Z2548,(R (R Z7377 u44 44) u108 108),Z2548,Z2548⟩,Z3718⟩,⟨⟨Z1007,(R Z5030 u103 103),Z1007,Z1007⟩,⟨Z1845,Z6516,Z1845,Z1845⟩,⟨(R u120 Z2772 120),(R (R Z7524 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4015 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5230,Z1042,Z1042⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,⟨(R u120 Z2871 120),(R (R Z7577 u64 64) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4384,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5471,Z1327,Z1327⟩,⟨Z2189,(R Z6817 u64 64),Z2189,Z2189⟩,⟨Z3205,(R (R Z7769 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z551,(R (R Z4773 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7109 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3563⟩,⟨⟨Z920,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6332 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7435 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z5283,Z1119,Z1119⟩,⟨Z1963,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1963,Z1963⟩,⟨(R u113 Z2928 113),(R (R (R Z7636 u44 44) u88 88) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4524 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z5599,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6840,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,Z7803,Z3319,Z3319⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4793 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1502 29),Z6072,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩,⟨⟨(R Z960 u27 27),(R Z4930 u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1762 u106 106),(R Z6400 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2660 120),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4220,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z5342,Z1186,Z1186⟩,⟨Z1993,Z6735,Z1993,Z1993⟩,⟨(R Z2994 u124 124),(R (R (R Z7669 u44 44) u88 88) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4600,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1406 91),(R Z5726 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2320 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3385⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4817 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z6148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩,⟨⟨Z995,Z4977,Z995,Z995⟩,⟨Z1818,(R Z6464 u88 88),Z1818,Z1818⟩,⟨Z2744,(R Z7503 u88 88),Z2744,Z2744⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4313,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5388,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u120 Z2073 120),(R Z6788 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3067 60),Z7733,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4735 u8 8) u72 72),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1432 60),(R (R Z5821 u103 103) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7062,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1630 u64 64),Z6220,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7398 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩,⟨⟨Z1017,Z5194,Z1017,Z1017⟩,⟨Z1851,Z6536,Z1851,Z1851⟩,⟨(R u120 Z2776 120),(R (R Z7539 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3995 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,Z5211,Z1025,Z1025⟩,⟨Z1863,Z6552,Z1863,Z1863⟩,⟨Z2787,(R (R Z7550 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z176,Z4328,Z176,Z176⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5422,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u45 Z2090 45),Z6797,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7742,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4741 u8 8) u72 72),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1444 91),Z5960,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7077 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),Z6272,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),(R Z7408 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R Z5240 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z6612,Z1940,Z1940⟩,⟨(R u120 Z2880 120),Z7606,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4414,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5533,Z1335,Z1335⟩,⟨(R Z2211 u44 44),(R Z6823 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3229 63),(R (R Z7777 u44 44) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z560,(R (R Z4778 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 Z1485 93),Z6024,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7115 u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3591⟩,⟨⟨Z926,(R (R (R Z4884 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨Z1729,Z6352,Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R Z7445 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z5313,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R Z6672 u64 64),Z1972,Z1972⟩,⟨(R u60 Z2947 60),(R (R Z7642 u64 64) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4547,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1388 91),(R Z5610 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2301 45),Z6848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,(R (R Z7825 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4802 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),(R Z7169 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3645⟩,⟨⟨(R u91 Z970 91),(R Z4944 u103 103),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z6420,Z1787,Z1787⟩,⟨(R Z2678 u124 124),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4246,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),Z5364,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,(R (R Z6757 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2999,(R (R Z7684 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z455 u77 77),(R Z4628 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1411 91),(R Z5754 u106 106),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2329,(R (R Z6952 u44 44) u108 108),Z2329,Z2329⟩,Z3437⟩,⟨⟨Z747,(R (R Z4824 u8 8) u72 72),Z747,Z747⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6168 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),Z7326,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3704⟩,⟨⟨Z1000,(R Z5004 u103 103),Z1000,Z1000⟩,⟨Z1825,(R Z6484 u88 88),Z1825,Z1825⟩,⟨(R u120 Z2762 120),Z7512,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4005 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R Z5215 u106 106),Z1035,Z1035⟩,⟨(R Z1868 u108 108),(R Z6568 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2810 u56 56),(R Z7567 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z187,Z4336,Z187,Z187⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5434,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2133 u106 106),Z6803,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7749 u44 44) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4745 u8 8) u72 72),Z543,Z543⟩,⟨Z1451,Z5980,Z1451,Z1451⟩,⟨(R u45 Z2395 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3540⟩,⟨⟨Z894,(R (R Z4863 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6300 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7419 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4028 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R Z5261 u106 106),Z1099,Z1099⟩,⟨Z1948,(R Z6628 u64 64),Z1948,Z1948⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7614 u44 44) u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4444 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z5540,Z1344,Z1344⟩,⟨Z2232,Z6829,Z2232,Z2232⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7782,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z570,(R (R Z4785 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1490 93),(R Z6044 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3615⟩,⟨⟨Z931,(R (R Z4896 u8 8) u72 72),Z931,Z931⟩,⟨Z1736,Z6368,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R Z5319 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,Z6692,Z1976,Z1976⟩,⟨(R u60 Z2959 60),(R Z7654 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4560 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1394 91),(R Z5630 u103 103),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6856 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4806 u8 8) u72 72) u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6116,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩,⟨⟨Z985,(R Z4958 u103 103),Z985,Z985⟩,⟨Z1800,Z6436,Z1800,Z1800⟩,⟨(R u113 Z2713 113),(R Z7489 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4256,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),Z5373,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,(R Z6780 u80 80),Z2041,Z2041⟩,⟨(R u60 Z3007 60),(R (R Z7698 u44 44) u108 108),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4655 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1425,Z5774,Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R Z6991 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4830 u8 8) u72 72) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6192,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2530 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3712⟩,⟨⟨Z1004,(R Z5021 u103 103),Z1004,Z1004⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,⟨Z2769,Z7517,Z2769,Z2769⟩,(R (R Z3975 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4010 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z5226,Z1039,Z1039⟩,⟨(R u109 Z1905 109),Z6580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2867 120),(R (R (R Z7571 u44 44) u88 88) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z191,Z4377,Z191,Z191⟩,⟨Z1321,Z5459,Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R (R Z6811 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3183 u61 61),Z7754,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z547,(R (R Z4769 u8 8) u72 72),Z547,Z547⟩,⟨(R u29 Z1468 29),Z5996,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z7101,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3547⟩,⟨⟨Z905,(R (R Z4870 u8 8) u72 72),Z905,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7430 u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4042 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5269 u103 103),Z1114,Z1114⟩,⟨Z1957,(R (R Z6644 u44 44) u108 108),Z1957,Z1957⟩,⟨(R u49 Z2907 49),(R Z7633 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z290 78),Z4463,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1349,Z5557,Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6836,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u120 Z3310 120),(R (R Z7800 u44 44) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z577,(R (R Z4790 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1497 93),Z6060,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7149,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3619⟩,⟨⟨Z936,Z4926,Z936,Z936⟩,⟨(R Z1759 u106 106),Z6388,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2628,(R Z7462 u80 80),Z2628,Z2628⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R Z5332 u103 103),Z1158,Z1158⟩,⟨Z1984,(R Z6708 u64 64),Z1984,Z1984⟩,⟨Z2979,(R (R Z7666 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4595 u106 106),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u91 Z1401 91),(R Z5718 u106 106),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2316 109),(R Z6862 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩,⟨⟨(R u78 Z714 78),(R (R Z4813 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1535 93),Z6132,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3677⟩,⟨⟨Z992,(R Z4971 u103 103),Z992,Z992⟩,⟨(R Z1814 u103 103),(R Z6452 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,Z7498,Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4284 u103 103),Z141,Z141⟩,⟨Z1206,Z5380,Z1206,Z1206⟩,⟨Z2067,(R Z6785 u80 80),Z2067,Z2067⟩,⟨(R u60 Z3054 60),(R (R Z7712 u44 44) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u78 Z497 78),Z4688,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1429 60),(R Z5797 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),(R (R Z7019 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨Z784,(R (R Z4836 u8 8) u72 72),Z784,Z784⟩,⟨Z1623,(R (R Z6208 u44 44) u108 108),Z1623,Z1623⟩,⟨(R u113 Z2549 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨Z1008,(R Z5034 u103 103),Z1008,Z1008⟩,⟨Z1847,Z6520,Z1847,Z1847⟩,⟨(R u120 Z2773 120),Z7525,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z5233,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,Z6596,Z1925,Z1925⟩,⟨(R u120 Z2872 120),Z7582,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4386,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,Z5479,Z1328,Z1328⟩,⟨Z2203,(R Z6818 u88 88),Z2203,Z2203⟩,⟨Z3206,Z7770,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4774 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1475 29),Z6008,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R Z7110 u88 88),Z2435,Z2435⟩,Z3564⟩,⟨⟨Z922,(R (R (R Z4877 u8 8) u72 72) u103 103),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6336 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1120,(R Z5286 u103 103),Z1120,Z1120⟩,⟨Z1966,Z6656,Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z7637 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4526 u106 106),Z300,Z300⟩,⟨Z1356,(R Z5600 u103 103),Z1356,Z1356⟩,⟨Z2241,(R (R Z6841 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3320,(R Z7807 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4794 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1504 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R Z7155 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨(R Z962 u27 27),Z4931,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1763 u106 106),(R Z6404 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2661 120),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4224 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z5343,Z1187,Z1187⟩,⟨Z1996,(R Z6736 u88 88),Z1996,Z1996⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R (R Z7670 u44 44) u88 88) u108 108),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4603,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1407 91),(R Z5727 u103 103),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3424⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z6152,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R Z7296 u80 80),Z2522,Z2522⟩,Z3689⟩,⟨⟨Z996,Z4980,Z996,Z996⟩,⟨Z1819,(R (R (R Z6468 u44 44) u88 88) u108 108),Z1819,Z1819⟩,⟨Z2753,(R (R (R Z7505 u44 44) u88 88) u108 108),Z2753,Z2753⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4316,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5395 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6789 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7734 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4736 u8 8) u72 72),Z512,Z512⟩,⟨(R u60 Z1433 60),(R Z5826 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7070 u80 80) u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1631 u64 64),Z6224,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3737⟩,⟨⟨Z1018,Z5197,Z1018,Z1018⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,⟨Z2777,(R (R Z7546 u44 44) u108 108),Z2777,Z2777⟩,(R (R Z3991 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3998 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5212,Z1029,Z1029⟩,⟨(R Z1865 u108 108),Z6556,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 Z2801 63),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z177,Z4330,Z177,Z177⟩,⟨(R u93 Z1286 93),(R Z5423 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R (R Z6799 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7743,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4742 u8 8) u72 72),Z539,Z539⟩,⟨(R u91 Z1445 91),Z5964,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2386 45),(R Z7078 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z6276,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z7411 u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R (R (R Z4024 u8 8) u72 72) u106 106),Z35,Z35⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6616,Z1943,Z1943⟩,⟨(R u120 Z2883 120),(R Z7611 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4426,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,(R Z5534 u103 103),Z1336,Z1336⟩,⟨(R Z2212 u44 44),(R Z6825 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7778 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4779 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1486 93),(R Z6028 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7117 u64 64) u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3596⟩,⟨⟨Z927,(R (R (R Z4887 u8 8) u72 72) u106 106),Z927,Z927⟩,⟨Z1730,(R Z6356 u88 88),Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z5314,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,Z6676,Z1973,Z1973⟩,⟨Z2953,(R (R (R Z7645 u44 44) u88 88) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R Z325 u8 8),Z4554,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u91 Z1389 91),Z5615,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2302 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z605,(R (R Z4803 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1528 93),Z6096,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z7170,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩,⟨⟨(R u91 Z979 91),Z4952,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,(R (R Z6424 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2681,(R Z7476 u80 80),Z2681,Z2681⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4247,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R Z5365 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,Z6768,Z2031,Z2031⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7686 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z459,(R Z4643 u103 103),Z459,Z459⟩,⟨(R u91 Z1412 91),(R Z5766 u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2330 45),(R Z6971 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z748,(R (R Z4827 u8 8) u72 72),Z748,Z748⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6180,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2527 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3707⟩,⟨⟨Z1001,(R Z5005 u106 106),Z1001,Z1001⟩,⟨Z1828,(R Z6488 u88 88),Z1828,Z1828⟩,⟨(R u120 Z2763 120),Z7513,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4006 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z5220,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u108 108),Z6572,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2817 120),(R Z7568 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4340 u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1307,(R Z5435 u103 103),Z1307,Z1307⟩,⟨Z2156,(R Z6805 u64 64),Z2156,Z2156⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7750 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4746 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1453,(R Z5984 u88 88),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7092,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3542⟩,⟨⟨Z900,(R (R Z4866 u8 8) u72 72),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6312 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7423 u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5262,Z1107,Z1107⟩,⟨Z1951,(R (R Z6632 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7615 u44 44) u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4448,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1345,(R Z5543 u103 103),Z1345,Z1345⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨(R u120 Z3304 120),(R (R Z7797 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z571,(R (R Z4786 u8 8) u72 72),Z571,Z571⟩,⟨(R u93 Z1492 93),Z6048,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7134,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3616⟩,⟨⟨Z932,Z4922,Z932,Z932⟩,⟨Z1737,(R (R Z6376 u44 44) u108 108),Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z7455 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4200,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5321,Z1148,Z1148⟩,⟨Z1978,Z6696,Z1978,Z1978⟩,⟨(R u60 Z2962 60),(R (R (R Z7660 u44 44) u88 88) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4564 u106 106),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1395 91),(R Z5633 u106 106),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2313 109),Z6857,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z7847 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4807 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6120,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),(R Z7191 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨Z989,Z4960,Z989,Z989⟩,⟨Z1801,Z6440,Z1801,Z1801⟩,⟨(R u113 Z2714 113),Z7490,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4264,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R Z5374 u103 103),Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6782 u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u91 Z3041 91),(R (R Z7705 u44 44) u108 108),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z488,(R Z4667 u106 106),Z488,Z488⟩,⟨(R u60 Z1426 60),Z5781,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),(R (R Z7002 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4831 u8 8) u72 72) u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6196,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2531 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3713⟩,⟨⟨Z1005,(R Z5022 u106 106),Z1005,Z1005⟩,⟨Z1837,(R (R Z6508 u44 44) u108 108),Z1837,Z1837⟩,⟨Z2770,Z7519,Z2770,Z2770⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),(R Z5227 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),Z6584,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2868 120),(R Z7572 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z192 u72 72),Z4378,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1322,Z5464,Z1322,Z1322⟩,⟨(R Z2160 u44 44),Z6812,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3195,Z7760,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4770 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1471 29),Z6000,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z7106 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3551⟩,⟨⟨Z906,(R (R Z4871 u8 8) u72 72),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7431 u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4043 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R Z5277 u103 103),Z1116,Z1116⟩,⟨Z1960,(R (R Z6648 u44 44) u108 108),Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R Z7634 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4464,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1353,(R (R Z5559 u103 103) u106 106),Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R Z6838 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7801 u44 44) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R (R Z4791 u8 8) u72 72) u103 103),Z579,Z579⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6064,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7152 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3620⟩,⟨⟨(R Z958 u27 27),Z4928,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1760 u106 106),Z6392,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2648 60),(R Z7464 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5334,Z1167,Z1167⟩,⟨Z1987,Z6723,Z1987,Z1987⟩,⟨Z2990,(R (R (R Z7667 u44 44) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4596 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1403 91),Z5719,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2318 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4815 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6136,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2518 113),(R Z7256 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩,⟨⟨Z993,(R Z4972 u106 106),Z993,Z993⟩,⟨Z1815,(R Z6456 u88 88),Z1815,Z1815⟩,⟨Z2742,(R Z7500 u64 64),Z2742,Z2742⟩,Z3878⟩⟩,⟨⟨⟨Z161,(R Z4288 u106 106),Z161,Z161⟩,⟨Z1212,(R Z5382 u103 103),Z1212,Z1212⟩,⟨(R u120 Z2068 120),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3056 60),(R (R Z7715 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z499,Z4703,Z499,Z499⟩,⟨Z1430,(R Z5800 u106 106),Z1430,Z1430⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7035 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3496⟩,⟨⟨Z787,(R (R Z4849 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1628 u64 64),Z6212,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩,⟨⟨Z1009,(R Z5040 u106 106),Z1009,Z1009⟩,⟨Z1848,Z6524,Z1848,Z1848⟩,⟨(R u120 Z2774 120),(R (R Z7532 u44 44) u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z5236,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R Z6600 u64 64),Z1930,Z1930⟩,⟨(R u120 Z2874 120),(R (R Z7590 u44 44) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4387,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R Z5488 u106 106),Z1329,Z1329⟩,⟨Z2205,(R Z6820 u88 88),Z2205,Z2205⟩,⟨Z3207,Z7771,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4775 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1477 29),Z6012,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7111 u44 44) u88 88) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3566⟩,⟨⟨Z923,(R (R (R Z4878 u8 8) u72 72) u103 103),Z923,Z923⟩,⟨Z1712,(R Z6340 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z7441 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4070,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R Z5290 u103 103),Z1131,Z1131⟩,⟨Z1967,Z6660,Z1967,Z1967⟩,⟨(R u113 Z2934 113),(R Z7638 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z315,(R Z4527 u106 106),Z315,Z315⟩,⟨Z1357,(R Z5601 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R (R Z7818 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4797 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R u91 Z967 91),Z4935,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u120 Z2666 120),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4227 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z5345 u106 106),Z1190,Z1190⟩,⟨Z1998,Z6742,Z1998,Z1998⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7671 u44 44) u88 88) u108 108),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4615,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1408 91),(R Z5732 u106 106),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6156,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3690⟩,⟨⟨Z997,Z4981,Z997,Z997⟩,⟨Z1821,(R Z6472 u88 88),Z1821,Z1821⟩,⟨Z2754,(R Z7506 u88 88),Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4318,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5401 u106 106),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7735,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4737 u8 8) u72 72),Z513,Z513⟩,⟨(R u91 Z1440 91),(R Z5845 u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2382,(R Z7072 u80 80),Z2382,Z2382⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1632 u64 64),Z6256,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7400 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3738⟩,⟨⟨Z1019,(R Z5200 u103 103),Z1019,Z1019⟩,⟨Z1856,(R (R Z6541 u44 44) u108 108),Z1856,Z1856⟩,⟨Z2778,(R (R Z7547 u44 44) u108 108),Z2778,Z2778⟩,(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28533 ok28533)
