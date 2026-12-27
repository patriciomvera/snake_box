import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 864776895597117468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027432077) (lf 9150449851752004452406) (lf 14027432077) (lf 14027432077)) (node (lf 136905641320629) (lf 2097275) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731907717) (lf 864791188510081078) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 105563719991326) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 9298122893429356281928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 114360350015526) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 783713206178758790) (lf 105564391735360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855784546461073558) (lf 123156577386574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990885) (lf 1130484879725854732) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 237595) (lf 13422952520) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 100067235512366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 1204363) (lf 94567664025635) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 9371954881531346681884) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 123157516910646) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298276040563618382004) (lf 1153051256106614792) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13624254603) (lf 1144019866924638272) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 9298113863140357341214) (lf 3691421747) (lf 3691421747)) (node (lf 1663131) (lf 14362001486) (lf 1663131) (lf 1663131)) (node (lf 141304224719069) (lf 1153055658313941062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 94567664304172) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1144052855092527228) (lf 516147) (lf 516147)) (node (lf 1908965) (lf 1130533258238197772) (lf 1908965) (lf 1908965)) (lf 3178773)) (node (node (lf 10551960982613777399830) (lf 1144030863249358932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125358554284164) (lf 11677581358) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104127639757) (lf 1071947981182058534) (lf 139104127639757) (lf 139104127639757)) (lf 3457359))) (node (node (node (lf 1220741) (lf 94569275613228) (lf 1220741) (lf 1220741)) (node (lf 15772000427) (lf 774706002561171486) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 9371864829330008408128) (lf 14295916691) (lf 14295916691)) (node (lf 113038991888536552793096246) (lf 114358739402766) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112710479093899) (lf 17046683715) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 918828893258481708) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523604055) (lf 136353804124246) (lf 8523604055) (lf 8523604055)) (lf 140204310257855)) (node (node (lf 14295670933) (lf 1135002773273673774) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 864785691690139692) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 1843393) (lf 86871887822876) (lf 1843393) (lf 1843393)) (node (lf 44535120453641) (lf 9371765743541136310324) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485231) (lf 13288824902) (lf 140203773485231) (lf 140203773485231)) (lf 3473761))) (node (node (node (lf 10134610055) (lf 819750793317302307) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 138551351017536) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 91270471270436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603750411) (lf 1144000076923781148) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796951) (lf 1135006073419169844) (lf 31339772796951) (lf 31339772796951)) (node (lf 141302345490641) (lf 137997836550152) (lf 141302345490641) (lf 141302345490641)) (lf 1157564759124410560)) (node (node (lf 12282224791) (lf 100065222443062) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 117659287601196) (lf 8523341879) (lf 8523341879)) (node (lf 13282196222757368004680) (lf 16845553686) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211569)) (node (node (lf 10773348927598900822020) (lf 7895981168451274506268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181295691) (lf 954862082686828596) (lf 7181295691) (lf 7181295691)) (node (lf 9224480056519836713138) (lf 1071971070926241872) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 100616656707719) (lf 9298023790048298139676) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898132620) (lf 7896107283534492270646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028069) (lf 1130534363923857512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11342585993) (lf 12214255651) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 900806792127774750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810643) (lf 139651399532616) (lf 1810643) (lf 1810643)) (node (lf 140754200477928) (lf 17181229094) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 9731956873) (lf 117659019640918) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220062870) (lf 1117009267095699540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 747682759690207244) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 1302683) (lf 13691387980) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 864786791201767470) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1130538757407031332) (lf 15906726091) (lf 15906726091)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 100065222246435) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580068) (lf 9372080982320913285148) (lf 127554691580068) (lf 127554691580068)) (node (lf 1513254010252525640) (lf 138550679928886) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023543) (lf 1153011673955860492) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 963886874261880899) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 14832804045) (lf 1144037459110920270) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606910172) (lf 135253889826896) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 46731190509573) (lf 1135001673762045996) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 1130538755796418572) (lf 15906676901) (lf 15906676901)) (lf 3277079)) (node (node (lf 12819095695) (lf 16912613500) (lf 12819095695) (lf 12819095695)) (node (lf 98531217785703672605851654) (lf 117659421818926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 140748629696550) (lf 139104127590573) (lf 139104127590573)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 100066832965686) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 9150359766565317345310) (lf 1417261) (lf 1417261)) (node (lf 1089988771796639890) (lf 116561118134336) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672231) (lf 7305649324896429572116) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 112711552868493) (lf 774704907478728732) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 1116987276863143980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8523603999) (lf 138553498501216) (lf 8523603999) (lf 8523603999)) (lf 9445881521099197104318)) (node (node (lf 117110136283269) (lf 900818891184865332) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 9150449846254446313516) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 738675560972320788) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 352291) (lf 774711505353801756) (lf 352291) (lf 352291)) (node (lf 14027399367) (lf 7896071253637961613364) (lf 14027399367) (lf 14027399367)) (node (lf 131407344877742) (lf 1130533262130511942) (lf 131407344877742) (lf 131407344877742)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 7527091324072197799966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672326) (lf 9372081002112122585152) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150697582724241866934) (lf 108862657576996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 43433863667727) (lf 810734804009386014) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 1008906383364194358) (lf 65424767508503) (lf 65424767508503)) (node (lf 843877) (lf 10402988040) (lf 843877) (lf 843877)) (lf 1157563659344150720)) (node (node (lf 14429905047) (lf 1135007171320184886) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 136904835915945) (lf 1130534358420930582) (lf 136904835915945) (lf 136904835915945)) (lf 3277107)) (node (node (lf 99517145063557) (lf 9371720694350722990108) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 8265105214304626065460) (lf 15772246155) (lf 15772246155)) (node (lf 68727597867093) (lf 140751448006736) (lf 68727597867093) (lf 68727597867093)) (lf 3260783)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 9150503880653881835548) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806735) (lf 112162400469046) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205941) (lf 140754334613612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7379454313395251101828) (lf 954868679756505152) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 9298077834343338311710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827027) (lf 1135019264605536332) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1153056755678101542) (lf 2072827) (lf 2072827))) (node (node (lf 936828446616682632) (lf 138549740568700) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023607) (lf 1144031964371599446) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 891797947766325260) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 1279038238836817932) (lf 116557896908878) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758963845) (lf 9371810776238875213870) (lf 13758963845) (lf 13758963845)) (node (lf 9224444023324234301610) (lf 891803996086911014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 1179683) (lf 2483200005) (lf 2483200005)) (node (lf 127554691563656) (lf 92369580572702) (lf 127554691563656) (lf 127554691563656)) (node (lf 123159329734800) (lf 109964048269376) (lf 123159329734800) (lf 123159329734800)) (node (lf 66528440148023) (lf 1153035863212032012) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 42333143932933) (lf 14362001443) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832738461) (lf 123159530176596) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 1153052360450097232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925139) (lf 864786795630952494) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 738675560569667598) (lf 1892455) (lf 1892455)) (lf 3440925)) (node (node (lf 1302673) (lf 1144052853481914492) (lf 1302673) (lf 1302673)) (node (lf 127008023044231) (lf 138550143057966) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413930598572) (lf 1269816) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424599))) (node (node (node (lf 2617368583) (lf 783720904101576748) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 95668115193886) (lf 59926403964941) (lf 59926403964941)) (node (lf 186922681647124) (lf 117660629778496) (lf 186922681647124) (lf 186922681647124)) (node (lf 136905775440055) (lf 738672806019235862) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 112711552966797) (lf 864776900026302492) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 95668786544686) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038111) (lf 139654889193596) (lf 14967038111) (lf 14967038111)) (lf 141304359002305)) (node (node (lf 47830836371475) (lf 1008905282241953844) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 7822320301741961707564) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 1071941933398343700) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 1400995) (lf 11275567132) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 1130538759688732742) (lf 7986913395) (lf 7986913395)) (lf 3309923))) (node (node (node (lf 145136138895364) (lf 864790088998453300) (lf 145136138895364) (lf 145136138895364)) (node (lf 3154468879) (lf 100066161770526) (lf 3154468879) (lf 3154468879)) (node (lf 135804653068487) (lf 954873077803106376) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393785) (lf 1153030367264423972) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 96216999387271) (lf 86871082909726) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855654) (lf 1008911880922333248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 1130531058946473992) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 100615985488007) (lf 105562780581952) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 9372062976718496792620) (lf 12819292335) (lf 12819292335)) (node (lf 128108474212521) (lf 90170355810340) (lf 128108474212521) (lf 128108474212521)) (lf 3424567)) (node (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495254455284244554) (lf 136351522422836) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 68727329169461) (lf 16846258284) (lf 68727329169461) (lf 68727329169461)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 116558702215196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100948774286038799349235726) (lf 12214452278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664330421) (lf 140754334695542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5033287691) (lf 12886237248) (lf 5033287691) (lf 5033287691)) (node (lf 167130062766124) (lf 1116979577060179998) (lf 167130062766124) (lf 167130062766124)) (node (lf 1728715) (lf 136353133035596) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 2097208) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 819749699845537836) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 16644374648) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 16845471756) (lf 7315693605) (lf 7315693605)) (lf 3293453)) (node (node (lf 14832345229) (lf 139647641436238) (lf 14832345229) (lf 14832345229)) (node (lf 15369674885) (lf 9298077843139431333934) (lf 15369674885) (lf 15369674885)) (node (lf 68726792429613) (lf 16845684774) (lf 68726792429613) (lf 68726792429613)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 139647641436227) (lf 10000375941) (lf 10000375941)) (node (lf 7181017131) (lf 1144006674933071902) (lf 7181017131) (lf 7181017131)) (node (lf 5839167571) (lf 918839882334961728) (lf 5839167571) (lf 5839167571)) (node (lf 69826975162455) (lf 90169483231246) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9887797121271134789636) (lf 15033172035) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412501) (lf 810742502201393196) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 139652204838996) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 17181802604) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12147990677) (lf 954858788178526254) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 9150404810258172526636) (lf 2056363) (lf 2056363)) (node (lf 7986864231) (lf 1130512367651176462) (lf 7986864231) (lf 7986864231)) (lf 3359007)) (node (node (lf 1581213) (lf 6715326497336932417564) (lf 1581213) (lf 1581213)) (node (lf 1035945575462789254) (lf 7379517383576880857140) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 130852286480440) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 810734799580200990) (lf 7315234829) (lf 7315234829)) (node (lf 16443482325) (lf 123158187999296) (lf 16443482325) (lf 16443482325)) (node (lf 135805995245751) (lf 114359276273686) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7527046286980976582794) (lf 954848892573876252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098977826827436180) (lf 1135002774884286510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 193520556818512) (lf 1130485978969063432) (lf 193520556818512) (lf 193520556818512)) (lf 141304224751841)) (node (node (lf 10671546515) (lf 1144013271063314484) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 11543363628) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266164902) (lf 891797948437413910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)) (node (node (lf 55528894341157) (lf 7084324429206577840156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747592) (lf 109963242962996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662515) (lf 16846028880) (lf 16443662515) (lf 16443662515)) (lf 3228009))) (node (node (node (lf 145140366778372) (lf 12080144436) (lf 145140366778372) (lf 145140366778372)) (node (lf 7449468943) (lf 7527136360068471586846) (lf 7449468943) (lf 7449468943)) (node (lf 999917328870719638) (lf 1144024264971239496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693419988130267192) (lf 134151425392676) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 711647915559436422) (lf 1134993977180651550) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968418967) (lf 1135017068535447624) (lf 135801968418967) (lf 135801968418967)) (node (lf 942147) (lf 1107970729612066824) (lf 942147) (lf 942147)) (lf 3326211)) (node (node (lf 1237141) (lf 1135012668878323776) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 1049465172316979368) (lf 11006861348) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 7379562420672666271798) (lf 13758980237) (lf 13758980237)) (node (lf 112434528969722038816768052) (lf 16846323828) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 7822284264148849655836) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576213) (lf 2097403) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92918464454789) (lf 900819985864613942) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 9150449838557864919070) (lf 131403384971407) (lf 131403384971407)) (node (lf 778323) (lf 123158724870216) (lf 778323) (lf 778323)) (node (lf 1153058410315284712) (lf 1153035864956862502) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 79724190736521) (lf 109962438246472) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220161190) (lf 1376334) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 698140415009931276) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 253979) (lf 1135017066924834888) (lf 253979) (lf 253979)) (node (lf 17248559295) (lf 9150404811357684154414) (lf 17248559295) (lf 17248559295)) (node (lf 7315742763) (lf 1071946881670430756) (lf 7315742763) (lf 7315742763)) (lf 3408193))) (node (node (node (lf 729663413244969092) (lf 94568939913260) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447402121) (lf 136349911810076) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 9150593966940080570422) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150688575524852891828) (lf 1153003977374351372) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11476787339) (lf 13422362659) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 117658348077086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956932425629850) (lf 1144031961552699470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 127557308317776) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29139004465171) (lf 954857688666898476) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 6715398563727063498796) (lf 516123) (lf 516123)) (node (lf 15638241445) (lf 1071941932861472780) (lf 15638241445) (lf 15638241445)) (lf 3195157)) (node (node (lf 10551960982613777399822) (lf 14362476630) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125358554316932) (lf 8265096203806836424750) (lf 125358554316932) (lf 125358554316932)) (node (lf 139104127639725) (lf 1130534359494672422) (lf 139104127639725) (lf 139104127639725)) (lf 3244369))) (node (node (node (lf 1351813) (lf 95668787241006) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 7822194193255813709854) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 12885540928) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672243) (lf 1153035863346249742) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 112711552835723) (lf 1144052852273938467) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 963864889532268588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6376054815) (lf 138552827412566) (lf 6376054815) (lf 6376054815)) (lf 9445881521099734106334)) (node (node (lf 99516339626117) (lf 1144009972528431150) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 7822284272944942678060) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663)) (lf 3522847)) (node (node (lf 1008911880251736208) (lf 9150296715071022415900) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 16845946950) (lf 140203773452463) (lf 140203773452463)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 864786790262095907) (lf 11208351879) (lf 11208351879)) (node (lf 95119165653132) (lf 9150395795362336374814) (lf 95119165653132) (lf 95119165653132)) (node (lf 47834326425623) (lf 139650862661696) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968363734) (lf 1153012775078117412) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43432789794827) (lf 92369581113374) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930791) (lf 1144013272673927220) (lf 34638441930791) (lf 34638441930791)) (node (lf 17248821471) (lf 891797947497889800) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856)) (node (node (lf 14429708439) (lf 954863186225037366) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 9150548925446248644652) (lf 4228243487) (lf 4228243487)) (node (lf 1621361843598311496) (lf 1044920335768289302) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3244337)) (node (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 1008905279020580916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007157) (lf 1098992668690514000) (lf 2007157) (lf 2007157)) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 9371810766343270563868) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 109963377180726) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028053) (lf 1099005862830047336) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13490069641) (lf 1116992771199623222) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260774) (lf 109961766567966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810635) (lf 9372062992111659581512) (lf 1810635) (lf 1810635)) (node (lf 140754200461544) (lf 1153051258119880742) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14026940559) (lf 123156577779808) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1135023665605214292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1130494775330652172) (lf 1925283) (lf 1925283)) (lf 3227913)) (node (node (lf 1269907) (lf 1117004867438575692) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 140748495478820) (lf 15906726059) (lf 15906726059)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 100065222352950) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 774711505488019486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724066449) (lf 139650191573046) (lf 114912724066449) (lf 114912724066449)) (node (lf 69827109511283) (lf 1153012773467504652) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 24740957888523) (lf 14227767331) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282388627) (lf 9371954882630858309662) (lf 12282388627) (lf 12282388627)) (node (lf 16980353237) (lf 16643981390) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 17181573200) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 46732801187861) (lf 1144008873016803372) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 2007269) (lf 140747891376140) (lf 2007269) (lf 2007269)) (lf 3326231)) (node (node (lf 122606218043535) (lf 17046831230) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 140754334040102) (lf 130307497500845) (lf 130307497500845)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 1376419) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 9297933719155262193694) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 90169885884436) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95118293049477) (lf 783712106733486108) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 1135001675372658732) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 139653010145376) (lf 15101321431) (lf 15101321431)) (lf 9408965512754617893054)) (node (node (lf 7822230220957683957892) (lf 918833289694380084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 9298023798844391161900) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 747682760227078164) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 417827) (lf 819747501627588636) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 139654017663150) (lf 1071965573368102982) (lf 139654017663150) (lf 139654017663150)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 129753983254668) (lf 819741998834958366) (lf 129753983254668) (lf 129753983254668)) (node (lf 12617996332616565440534) (lf 7822338331533634011208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372063017957162926262) (lf 8781541981979301953572) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961448981879698046982) (lf 819742003264143390) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633258007) (lf 12215189558) (lf 65424633258007) (lf 65424633258007)) (node (lf 942181) (lf 16845438984) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 100615985488019) (lf 1144014370574942262) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575599) (lf 136350985551916) (lf 12953575599) (lf 12953575599)) (node (lf 128108608430249) (lf 1107970730551590934) (lf 128108608430249) (lf 128108608430249)) (lf 3391797)) (node (node (lf 125906229469349) (lf 6715398554930970476572) (lf 125906229469349) (lf 125906229469349)) (node (lf 128656552321162) (lf 123157382692916) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727597867061) (lf 15570526312) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 9371864809538799108124) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 9298077847537477845046) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 1108016360619688046) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1138699) (lf 963875879145439267) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827019) (lf 116561923440716) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 13959299128) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 139649252196478) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 15033761888) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 1279055281468424212) (lf 1179726) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 14295834757) (lf 7822320302841473335342) (lf 14295834757) (lf 14295834757)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 1335440) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 963862689837924382) (lf 1400875) (lf 1400875)) (node (lf 123159329702032) (lf 9150485886046581620800) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975260759) (lf 17181016076) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 42334217805837) (lf 1117010363385823299) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9298275992726942973982) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 9371954912317672259668) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 1153056758496673872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408787) (lf 900815592649981998) (lf 14295408787) (lf 14295408787)) (node (lf 1466523) (lf 819749695416352812) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 747682759824424974) (lf 7449944167) (lf 7449944167)) (lf 3473693)) (node (node (lf 1581215) (lf 756691609286066204) (lf 1581215) (lf 1581215)) (node (lf 126458200129735) (lf 139649654702126) (lf 126458200129735) (lf 126458200129735)) (node (lf 1067481769849749676) (lf 2056248) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539287))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 9371729702649489375262) (lf 3020201997) (lf 3020201997)) (node (lf 1531287650685304852) (lf 9150548936441364922432) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775308983) (lf 90170020102166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6346382602072256233604) (lf 900805697045331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99517749035156) (lf 954858789789138990) (lf 99517749035156) (lf 99517749035156)) (node (lf 17114587295) (lf 698134917183275016) (lf 17114587295) (lf 17114587295)) (lf 141304358969569)) (node (node (lf 30238650327047) (lf 12080775220) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1130538756333289492) (lf 16577781959) (lf 16577781959)) (lf 3260711)) (node (node (lf 1466531) (lf 1134999475544096796) (lf 1466531) (lf 1466531)) (node (lf 15638077641) (lf 9371810779537410097204) (lf 15638077641) (lf 15638077641)) (node (lf 7986896979) (lf 140750777180230) (lf 7986896979) (lf 7986896979)) (lf 3342691))) (node (node (node (lf 1188989884648439812) (lf 900818886352986164) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449468971) (lf 9150404802561591132190) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 963880277192065096) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440295481) (lf 114360215797796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 96217938911371) (lf 954849992085504030) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 12886278208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843843) (lf 1071941932593037320) (lf 843843) (lf 843843)) (lf 3227907)) (node (node (lf 118209782210711) (lf 954868683783176256) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 9372080991117006307372) (lf 12819292319) (lf 12819292319)) (node (lf 136904835670185) (lf 891802896575283236) (lf 136904835670185) (lf 136904835670185)) (lf 3178809)) (node (node (lf 6641602578041397330052) (lf 7084369465202851627036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495239061920104460) (lf 138550545711156) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 112434676557187077582389332) (lf 15973179502) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9371900838335818137628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134705544077493) (lf 1152998479547695112) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5033517067) (lf 12885450816) (lf 5033517067) (lf 5033517067)) (node (lf 20401471532) (lf 1134993975838097438) (lf 20401471532) (lf 20401471532)) (node (lf 2056403) (lf 139651667968076) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756220) (lf 114362497499206) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013723795) (lf 864785696119324716) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 16912810108) (lf 499763) (lf 499763)) (node (lf 7852564517) (lf 1044920335097200652) (lf 7852564517) (lf 7852564517)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 14228258900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554317000) (lf 9371864819434403758126) (lf 125358554317000) (lf 125358554317000)) (node (lf 68726792233005) (lf 1044926383417786406) (lf 68726792233005) (lf 68726792233005)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 6715389548831227346974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 7822338327135587500096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975162423) (lf 8781388847497343172622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95117487743115) (lf 16643981379) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 819749701456150572) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338127) (lf 9372081013107238862932) (lf 6510338127) (lf 6510338127)) (node (lf 141304358887615) (lf 17181868148) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14295474325) (lf 963865987433283630) (lf 14295474325) (lf 14295474325)) (node (lf 2056347) (lf 9297978762848117375020) (lf 2056347) (lf 2056347)) (node (lf 7449927751) (lf 936833944174329870) (lf 7449927751) (lf 7449927751)) (lf 3408159)) (node (node (lf 1843357) (lf 7084261378811794538524) (lf 1843357) (lf 1843357)) (node (lf 126458200121478) (lf 8264961099116549947444) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438324271) (lf 138004682096696) (lf 69826438324271) (lf 69826438324271)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 1116987273641295907) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 9150593972437638709312) (lf 14832803989) (lf 14832803989)) (node (lf 140204310323415) (lf 1153035863883120662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7527046286980775231620) (lf 10470162460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134152566636692) (lf 819754099502661684) (lf 134152566636692) (lf 134152566636692)) (node (lf 23623114846) (lf 738675560167014408) (lf 23623114846) (lf 23623114846)) (lf 141304224751809)) (node (node (lf 12282159251) (lf 864791193677463606) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 1144008871808450604) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1130512368188047382) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 10773132750418740527108) (lf 7379472334386467536924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302231115) (lf 9150485879449511854132) (lf 5302231115) (lf 5302231115)) (node (lf 16577880275) (lf 1044949473161969744) (lf 16577880275) (lf 16577880275)) (lf 3309929))) (node (node (node (lf 9731907719) (lf 1135006070465789987) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810447) (lf 864777995108745246) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 9298113886230101524552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956300021) (lf 135250937036836) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 783705509597364358) (lf 1144001176435408926) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015642742935) (lf 13691584588) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3416479)) (node (node (lf 1237129) (lf 1144019868133081152) (lf 1237129) (lf 1237129)) (node (lf 17114325151) (lf 7822239238048180518958) (lf 17114325151) (lf 17114325151)) (node (lf 9150634525732254580904) (lf 16845668388) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391803)) (node (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 864791189248278582) (lf 130305886871693) (lf 130305886871693)) (node (lf 112434676557187076642734132) (lf 16510050422) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3277175))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 105563585773596) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611405) (lf 9371810780636921724982) (lf 15906611405) (lf 15906611405)) (node (lf 139104664576181) (lf 1130533264412213352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11342520453) (lf 954863182198366262) (lf 11342520453) (lf 11342520453)) (node (lf 105015105872015) (lf 9298023791147809767454) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696389844098957338) (lf 136352864600136) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 140754200477940) (lf 130853024677926) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731956877) (lf 11275468878) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161174) (lf 138549740404814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 221195) (lf 1144024266179592264) (lf 221195) (lf 221195)) (node (lf 17181450430) (lf 9371765740242601426990) (lf 17181450430) (lf 17181450430)) (node (lf 7449960523) (lf 1098968479434702884) (lf 7449960523) (lf 7449960523)) (lf 3440961))) (node (node (node (lf 1089541) (lf 95668451541038) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 138548935098396) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 9371954895824997842998) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298262528114529304756) (lf 7305649320498383061004) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13624270987) (lf 1135017065582231587) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 9298122870339612098590) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 15033172046) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606975724) (lf 129756331606096) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 46731190509587) (lf 11543904300) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 95669054717996) (lf 1007679) (lf 1007679)) (node (lf 16443613413) (lf 1130534357749841932) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 86441664369572064459407374) (lf 15033565280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 1107976778201088038) (lf 130307900154029) (lf 130307900154029)) (lf 3277139))) (node (node (node (lf 1105927) (lf 98967321337908) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 7895981169550786134046) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 1135012667535769664) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538391) (lf 17181032462) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95117487743109) (lf 711654512695427100) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 1008900885806055468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523604047) (lf 139652339056726) (lf 8523604047) (lf 8523604047)) (lf 9445881521099734106302)) (node (node (lf 117108525670533) (lf 819754097892048948) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 7896071249239915102252) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 140747891392526) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 303139) (lf 9297870667660967264284) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017663206) (lf 1044943975603830854) (lf 139654017663206) (lf 139654017663206)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 95668451000366) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303844) (lf 9297969747952281223198) (lf 129753983303844) (lf 129753983303844)) (node (lf 65426781003799) (lf 9298276011418640646208) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363702) (lf 11006312484) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 25840603750407) (lf 774706006990356510) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772698647) (lf 100066833055798) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248821457) (lf 891787501265010696) (lf 17248821457) (lf 17248821457)) (lf 1157564759124213952)) (node (node (lf 12282159239) (lf 12214992950) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 9298122878036193493036) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843598295112) (lf 1130531059885998102) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3309873)) (node (node (lf 95119098552453) (lf 9150359765465805717532) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 12080234548) (lf 15772262603) (lf 15772262603)) (node (lf 68727329415253) (lf 1107999867945271376) (lf 68727329415253) (lf 68727329415253)) (lf 3309933)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 127004935774343) (lf 109961632350236) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806791) (lf 9150485880549023481910) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028021) (lf 1108013062084804712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 110512261177481) (lf 1135007169977434147) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 9298059819944828796958) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056413) (lf 954875276826361932) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1153052357631524902) (lf 1024123) (lf 1024123))) (node (node (lf 9731940489) (lf 1376400) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 1144030864859971668) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 85221546852364) (lf 1990819) (lf 1990819)) (lf 3260681)) (node (node (lf 1269899) (lf 1135019265948090444) (lf 1269899) (lf 1269899)) (node (lf 14295867593) (lf 9150449847353957941294) (lf 14295867593) (lf 14295867593)) (node (lf 16040943819) (lf 140754334023716) (lf 16040943819) (lf 16040943819)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 10939924558) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 819747501761806366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159329734856) (lf 9372080996614564446262) (lf 123159329734856) (lf 123159329734856)) (node (lf 69827109511255) (lf 9395699724) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 42333143932939) (lf 1117009263874179139) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 136350046027806) (lf 16308953267) (lf 16308953267)) (node (lf 14832803997) (lf 16912449614) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 1153049061915164752) (lf 2089087) (lf 2089087))) (node (node (lf 10182981059645083369476) (lf 810743600102408238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 140754333827084) (lf 16443547813) (lf 16443547813)) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 1135043455203901560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 9150593962542034059310) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 138001997414456) (lf 139104127393965) (lf 139104127393965)) (lf 3539285))) (node (node (node (lf 4764803079) (lf 136350717116483) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 7084333437505344225310) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 9298113881832055013440) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 1153035863748902932) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 112710479093893) (lf 810733704497758236) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573477) (lf 1144008874627416108) (lf 134702322573477) (lf 134702322573477)) (node (lf 17114603743) (lf 138555109113976) (lf 17114603743) (lf 17114603743)) (lf 141304359002361)) (node (node (lf 1237015) (lf 98965710815284) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9371810775139363586092) (lf 4094009373) (lf 4094009373)) (node (lf 16577847527) (lf 891797948303196180) (lf 16577847527) (lf 16577847527)) (lf 3309861)) (node (node (lf 1351843) (lf 954855490448949276) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 105565196386356) (lf 13490512009) (lf 13490512009)) (node (lf 139654017630382) (lf 1130534361642156102) (lf 139654017630382) (lf 139654017630382)) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 1135002771930857507) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7822239229252087496734) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 112163608428616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372058511608756486326) (lf 9002902910864219226148) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9961593105863866925062) (lf 864777999537930270) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424633159703) (lf 1135007172930797622) (lf 65424633159703) (lf 65424633159703)) (node (lf 827459) (lf 1044920334828765192) (lf 827459) (lf 827459)) (lf 3187075)) (node (node (lf 118208171532435) (lf 900825488254632000) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575583) (lf 138550008840236) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899593) (lf 140747891458070) (lf 136904835899593) (lf 136904835899593)) (lf 3424565)) (node (node (lf 125905424130181) (lf 7084333436405832597532) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 16846225512) (lf 66528305913909) (lf 66528305913909)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 10469621788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556239) (lf 9371864823832450269238) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664461525) (lf 1130538762373087342) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1006739467) (lf 963875879145463872) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 963857187447881758) (lf 4362461229) (lf 4362461229)) (node (lf 2056415) (lf 117661435084876) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1071971067906097208) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 783720902826508332) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262908980) (lf 1117015864165466208) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 1279055281468424204) (lf 136349106503758) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 15369674957) (lf 109962840309806) (lf 15369674957) (lf 15369674957)) (node (lf 68726792478797) (lf 936839992360697894) (lf 68726792478797) (lf 68726792478797)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 1179715) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 11275583518) (lf 3154485291) (lf 3154485291)) (node (lf 1008921229187940496) (lf 9298059838636526469184) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975260727) (lf 1153051256375050252) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9887797121270128132100) (lf 1144031961552699459) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 9372080983420424912926) (lf 31339638579221) (lf 31339638579221)) (node (lf 9298167940976408625308) (lf 136353669906516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358953199) (lf 17181769832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136283283) (lf 918829991159496750) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 7822239236948668891180) (lf 2056371) (lf 2056371)) (node (lf 7047274567) (lf 85221681070094) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 1843359) (lf 6346391615862070296604) (lf 1843359) (lf 1843359)) (node (lf 117661167575174) (lf 9298276001523035996206) (lf 117661167575174) (lf 117661167575174)) (node (lf 1135037413930401964) (lf 138004279394360) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 94568939372588) (lf 2617434119) (lf 2617434119)) (node (lf 7315234853) (lf 6715425577628246376478) (lf 7315234853) (lf 7315234853)) (node (lf 16443416787) (lf 9298122889031309770816) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421719) (lf 9076536757075279380502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7526974222789667537028) (lf 918820095554846748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751396) (lf 1008901985317683246) (lf 134152566751396) (lf 134152566751396)) (node (lf 1144037465621446814) (lf 1130481580922486792) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358969537)) (node (node (lf 47832447049751) (lf 1116991673299042356) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 738675561106538518) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 1351717) (lf 1144006674798854172) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 7527172400960118521908) (lf 14027399305) (lf 14027399305)) (node (lf 16577896691) (lf 140754334302278) (lf 16577896691) (lf 16577896691)) (lf 3178857))) (node (node (node (lf 1188989884648439812) (lf 954862082686738484) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154436111) (lf 9297978755151535980574) (lf 3154436111) (lf 3154436111)) (node (lf 135804116066455) (lf 13422411848) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 127554355527716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 96217938911367) (lf 10604380190) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 109962437705800) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 1130534357481406472) (lf 942187) (lf 942187)) (lf 3260675)) (node (node (lf 118209782145159) (lf 12886081600) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 8264952088618760306734) (lf 17114325175) (lf 17114325175)) (node (lf 1117020816129425608) (lf 1130512369127571492) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211577)) (node (node (lf 8412490009117514285188) (lf 7527091322972686172188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027432139) (lf 139650057355316) (lf 14027432139) (lf 14027432139)) (node (lf 112434676557187077582389300) (lf 16846274670) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 9298113876334496874550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298276040563618513108) (lf 9127264264) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9597722763) (lf 1135012667535654947) (lf 9597722763) (lf 9597722763)) (node (lf 20401618988) (lf 1144001175227056158) (lf 20401618988) (lf 20401618988)) (node (lf 1728667) (lf 14227767374) (lf 1728667) (lf 1728667)) (node (lf 1711436586065690684) (lf 17181491270) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14161207443) (lf 900814493138354220) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 17047027838) (lf 499739) (lf 499739)) (node (lf 15906709733) (lf 1130531059214909452) (lf 15906709733) (lf 15906709733)) (lf 3244303)) (node (node (lf 1302559) (lf 1117009265485086804) (lf 1302559) (lf 1302559)) (node (lf 116561924391044) (lf 954858784151945262) (lf 116561924391044) (lf 116561924391044)) (node (lf 13429788191944845590572) (lf 1130531060959739942) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457357))) (node (node (node (lf 1155205) (lf 89620801503262) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 112163071557696) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 1153012773601722382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112709673787531) (lf 16912449603) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 864785697729937452) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523620447) (lf 123159664394326) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 17181884534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12147925125) (lf 11678122030) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372394033306) (lf 9371765739143089799212) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7449927719) (lf 10403037198) (lf 7449927719) (lf 7449927719)) (lf 3440927)) (node (node (lf 1581201) (lf 7822131141761518780444) (lf 1581201) (lf 1581201)) (node (lf 1646665) (lf 100067638165556) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 138005219033144) (lf 69826438094895) (lf 69826438094895)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 1135001672419213347) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 7896017198347805163550) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416725) (lf 9371954901322555981888) (lf 16443416725) (lf 16443416725)) (node (lf 140204310323383) (lf 17181098006) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7527046286980976582788) (lf 1116978479159509020) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 1008905283852566580) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 1130494775062216712) (lf 193520556818512) (lf 193520556818512)) (lf 141303956119745)) (node (node (lf 14429642899) (lf 900819990696493110) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 1621361843598311524) (lf 936833944711200790) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3326251)) (node (node (lf 10773348927599370608674) (lf 7527046286976412385308) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7181279307) (lf 918833285265195060) (lf 7181279307) (lf 7181279307)) (node (lf 16577880243) (lf 1062963869524000848) (lf 16577880243) (lf 16577880243)) (lf 3342697))) (node (node (node (lf 11342520455) (lf 1144013269854871604) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 7822284265248361283614) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 117661166649416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554793) (lf 17181212708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 783713206245908618) (lf 95668787085358) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802505322663) (lf 1135019267558703180) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 140747891343368) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 1220745) (lf 109960827093064) (lf 1220745) (lf 1220745)) (node (lf 9371810785588483047582) (lf 7896026214343152943150) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1117020816129196200) (lf 1044925283906158628) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3522875)) (node (node (lf 10846928735012479320070) (lf 9297978754052024352796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832771277) (lf 8265006136212335362102) (lf 14832771277) (lf 14832771277)) (node (lf 139104933028083) (lf 16846340214) (lf 139104933028083) (lf 139104933028083)) (lf 3342711))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 9150449837458353291292) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906480269) (lf 900819986267308086) (lf 15906480269) (lf 15906480269)) (node (lf 134706483601589) (lf 1071984265065775208) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13490004101) (lf 963870381587324982) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827037) (lf 138551887888456) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 135251071254566) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 114908697059469) (lf 116559508013140) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 14228455508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 1130493675819008012) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 1286299) (lf 112159850348620) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1098968477287219236) (lf 16040960235) (lf 16040960235)) (lf 3506497))) (node (node (node (lf 872488965) (lf 98965710725172) (lf 872488965) (lf 872488965)) (node (lf 92919873962120) (lf 139648446742556) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750395977) (lf 136351656640566) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298276040562678857908) (lf 90169349013516) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7453250302387237781643) (lf 138546787237923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9371909846634584522782) (lf 12148170899) (lf 12148170899)) (node (lf 16980386013) (lf 1117015860944044110) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 134154378182736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29139004465157) (lf 1116987275252531244) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 7084360466799689891884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1941733) (lf 1107970729880502284) (lf 1941733) (lf 1941733)) (lf 3211543)) (node (node (lf 10671546511) (lf 16644178040) (lf 10671546511) (lf 10671546511)) (node (lf 47834058006599) (lf 8265105211006091182126) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590605) (lf 1130538757541249062) (lf 139104127590605) (lf 139104127590605)) (lf 3342675))) (node (node (node (lf 1006706695) (lf 100066832859171) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 94568603549726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 1144019866924728384) (lf 16309182611) (lf 16309182611)) (node (lf 136905775538359) (lf 1153052356020912142) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112709673787525) (lf 92369446895644) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 11544100908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6375989279) (lf 136354475212896) (lf 6375989279) (lf 6375989279)) (lf 9445881521099733975230)) (node (node (lf 117110136348821) (lf 864790094165835828) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 105564659515436) (lf 4094074925) (lf 4094074925)) (node (lf 16577798375) (lf 140754333843470) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 319523) (lf 9371657643955939688476) (lf 319523) (lf 319523)) (node (lf 1477237857281687560) (lf 7822284277342989189172) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1144045712696983726) (lf 1130531063107223622) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 1008901980485435427) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303820) (lf 9371756724247253647390) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426780905495) (lf 9372062987713613070400) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968232630) (lf 1107975676205924388) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 43432789794823) (lf 783713206245113886) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424767508519) (lf 954863187835650102) (lf 65424767508519) (lf 65424767508519)) (node (lf 1153045214564942032) (lf 1130512367248523272) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157564758855778496)) (node (node (lf 14429642887) (lf 1116992772810670134) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915977) (lf 1071941933532561430) (lf 136904835915977) (lf 136904835915977)) (lf 3195187)) (node (node (lf 125905692598437) (lf 9297933718055750565916) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 68727329415221) (lf 140751447654427) (lf 68727329415221) (lf 68727329415221)) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 100617059360903) (lf 112160655638556) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523106831) (lf 9371846809433940754486) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641205973) (lf 1130534364192292972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13490266249) (lf 105558351282211) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664260750) (lf 112160789856286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810587) (lf 13690847308) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 1153055656166457382) (lf 1040507) (lf 1040507))) (node (node (lf 14026940553) (lf 136350717313144) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136309) (lf 14362673238) (lf 66524279136309) (lf 66524279136309)) (node (lf 1089999768121016482) (lf 137998104985612) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3293449)) (node (node (lf 1286173) (lf 1144026465202847820) (lf 1286173) (lf 1286173)) (node (lf 15369609417) (lf 9298023799943902789678) (lf 15369609417) (lf 15369609417)) (node (lf 16040943787) (lf 137999849816102) (lf 16040943787) (lf 16040943787)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 123156242235488) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580040) (lf 864783498035593246) (lf 127554691580040) (lf 127554691580040)) (node (lf 1008921229187940496) (lf 900825483825446976) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69827109511223) (lf 1153030365653811212) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24740957888517) (lf 1144030862041055299) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 16980353229) (lf 17046683726) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 1153051260938453072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10537312403) (lf 819750799357165614) (lf 10537312403) (lf 10537312403)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 1876133) (lf 698140415144149006) (lf 1876133) (lf 1876133)) (lf 3391773)) (node (node (lf 1302685) (lf 1144050654458658936) (lf 1302685) (lf 1302685)) (node (lf 118210990497927) (lf 136351119769646) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135037413930598604) (lf 114359611818040) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 139649252048963) (lf 1543626759) (lf 1543626759)) (node (lf 7315234859) (lf 8264925058224903012382) (lf 7315234859) (lf 7315234859)) (node (lf 186924762046546) (lf 9371900858127027437632) (lf 186924762046546) (lf 186924762046546)) (node (lf 136905775440087) (lf 17181081620) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112711552835717) (lf 819740903752515612) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 819750800967778350) (lf 134702322573461) (lf 134702322573461)) (node (lf 17114587351) (lf 139654620758136) (lf 17114587351) (lf 17114587351)) (lf 141304359002337)) (node (node (lf 30238650327059) (lf 954862086713409588) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 7527172396562072010796) (lf 8389107757) (lf 8389107757)) (node (lf 16040911047) (lf 16845537300) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 1368227) (lf 963862689703706652) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 9150449850652492824628) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 1107994370387132486) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260771))) (node (node (node (lf 1122313) (lf 819754092724666420) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 8264961087021922041886) (lf 3154468903) (lf 3154468903)) (node (lf 135804116164807) (lf 9298077857433082495048) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 9076689887159191650340) (lf 2039929) (lf 2039929))) (node (node (lf 96216999387275) (lf 918821195066474526) (lf 96216999387275) (lf 96216999387275)) (node (lf 93694038668630720082395158) (lf 1144014372185554998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 827427) (lf 1044909888595886088) (lf 827427) (lf 827427)) (lf 3195139)) (node (node (lf 118209782145171) (lf 918839886764146752) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 139649520484396) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899561) (lf 747687708499165220) (lf 136904835899561) (lf 136904835899561)) (lf 3359031)) (node (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329300533) (lf 15838961772) (lf 68727329300533) (lf 68727329300533)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1144000075715428380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 140754334629998) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885804043) (lf 12885426211) (lf 2885804043) (lf 2885804043)) (node (lf 167130062766124) (lf 10603839518) (lf 167130062766124) (lf 167130062766124)) (node (lf 1826971) (lf 123158993305676) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 140751447654456) (lf 2056427) (lf 2056427))) (node (node (lf 3422740499) (lf 810742500590780460) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058732695604) (lf 1144037461929738336) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 7852630117) (lf 10403020812) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 10537312397) (lf 138548129792078) (lf 10537312397) (lf 10537312397)) (node (lf 14295867525) (lf 112161863598126) (lf 14295867525) (lf 14295867525)) (node (lf 68726792429645) (lf 11141341222) (lf 68726792429645) (lf 68726792429645)) (lf 3244363))) (node (node (node (lf 1122437) (lf 136349106503747) (lf 1122437) (lf 1122437)) (node (lf 3020251147) (lf 1116985077168799774) (lf 3020251147) (lf 3020251147)) (node (lf 1728595) (lf 9371846814931498893376) (lf 1728595) (lf 1728595)) (node (lf 65428660084791) (lf 1153055654421626892) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 9887797121271134789642) (lf 15033172003) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64325255864371) (lf 783720904437121068) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 138552693194836) (lf 1826911) (lf 1826911)) (node (lf 141304358953183) (lf 135255768875116) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10537312389) (lf 95667175931950) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 891797947900542990) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 1286289) (lf 6420178592157042720796) (lf 1286289) (lf 1286289)) (node (lf 126457260597382) (lf 7084369478396991160372) (lf 126457260597382) (lf 126457260597382)) (node (lf 1135037413527748780) (lf 138004547862584) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 954857684640038947) (lf 4765048839) (lf 4765048839)) (node (lf 4094009357) (lf 7527082316872943042590) (lf 4094009357) (lf 4094009357)) (node (lf 14295916693) (lf 9371909865326282195008) (lf 14295916693) (lf 14295916693)) (node (lf 140204310421687) (lf 1153030366324899862) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046280383705464964) (lf 85771571281948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134152566751380) (lf 11678318638) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297)) (lf 141304358772929)) (node (node (lf 10256777044238822162438) (lf 1135006071808557108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9371864818334892130348) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 747682760361295894) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 29140078338053) (lf 6715389547731715719196) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638012041) (lf 900818886755680308) (lf 15638012041) (lf 15638012041)) (node (lf 16443662547) (lf 13959913552) (lf 16443662547) (lf 16443662547)) (lf 3211625))) (node (node (node (lf 145140366778374) (lf 963869282075697204) (lf 145140366778374) (lf 145140366778374)) (node (lf 7449468967) (lf 9371765731446508404766) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951430) (lf 1135017065582280776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1693419988264583224) (lf 130852890460196) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6420178585566483398790) (lf 1116979578671136798) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418983) (lf 13423149128) (lf 135801968418983) (lf 135801968418983)) (node (lf 876579) (lf 1098953084124430344) (lf 876579) (lf 876579)) (lf 3293443)) (node (node (lf 7896026205551422750854) (lf 1116998270368809024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425576) (lf 11007123492) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277113)) (node (node (lf 8412526037914533249156) (lf 7822239228152575868956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480331) (lf 9372080995515052818484) (lf 15906480331) (lf 15906480331)) (node (lf 112434676557187077582258228) (lf 16375570548) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3211639)))) (node (node (node (node (lf 1335431) (lf 11275624592) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 123155772080156) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 17180983304) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476770955) (lf 1144019866924613667) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 1008923970718318670) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153052359779008582) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 918828891647868972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 1144050656069271672) (lf 1007677) (lf 1007677)) (node (lf 16443580645) (lf 1062934733606715404) (lf 16443580645) (lf 16443580645)) (lf 3326223)) (node (node (lf 10551960965571011592206) (lf 1135023663994601556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125358017413252) (lf 1008901980485697582) (lf 125358017413252) (lf 125358017413252)) (node (lf 13429720636300764741676) (lf 1130533259983028262) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 9150503900445091135552) (lf 16309199059) (lf 16309199059)) (node (lf 113039213253971786519593014) (lf 9529917454) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 95118293049483) (lf 17046683683) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 900814494748966956) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510338079) (lf 9371954913417183887446) (lf 6510338079) (lf 6510338079)) (lf 140204310388927)) (node (node (lf 14295408773) (lf 1116988374764159022) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 1044920335231418382) (lf 7986798663) (lf 7986798663)) (lf 3473695)) (node (node (lf 1843345) (lf 7895918118056491204636) (lf 1843345) (lf 1843345)) (node (lf 57729796874311) (lf 9297978767246163886132) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 936857584546742342) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 1144008871808172067) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364884) (lf 136352327729216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 7305658340891777351716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171471) (lf 1134992877669023772) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 12080971828) (lf 31339772796967) (lf 31339772796967)) (node (lf 23623114832) (lf 85221278416904) (lf 23623114832) (lf 23623114832)) (lf 1157564759124410592)) (node (node (lf 10671546503) (lf 918834389206007862) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 1621353597059760200) (lf 10403102742) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178801)) (node (node (lf 10773348923200854310916) (lf 774704903049543708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996939) (lf 112162266251316) (lf 5167996939) (lf 5167996939)) (node (lf 16309182643) (lf 1130533262801600592) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 13490004103) (lf 864791188308672547) (lf 13490004103) (lf 13490004103)) (node (lf 96218744414351) (lf 7896071241543333707806) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 9150548940839411433544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956300009) (lf 1153030367398641702) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 783713206245908614) (lf 100066833596470) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135801968320663) (lf 1144026466813460556) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 10067542152) (lf 954873081829687368) (lf 10067542152) (lf 10067542152)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 1117020815994978472) (lf 1062939682415673380) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 9371765730346996776988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513101) (lf 105565330604086) (lf 15906513101) (lf 15906513101)) (node (lf 136905641320661) (lf 2097307) (lf 136905641320661) (lf 136905641320661)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403e28380228f230e1c1768fff202a403c3c8502f8a3a00f41e5902d880e0e7a810c521204140ae23784a2a053065c01c80d4a04f1d3c4018707000140962e282fd8c86143a17bc2f705fa0cf210dc1cf0435408e290857a9f771e442df87b90fd901e62a08fba80ef161c2d9400180ee000403c5021879615d280fc5870b9140762a285c8a01340242d7501b8e5e1cea80cc2450679405e0e3854105da080280ac1c70a860802803c1c705ca0804803874ea02709d40ff501184da04023eec7dd0ead403e3dc8754a01b14242e7500b84ee07fa804c5090c39401e401870700ed3e8633285c10a1d11fe1e68fa088fb11f4248847e9e5701ac7955005887a11ea801c5d50a56143a800c039032e3f1a7f8c2ed1fe11f763bf87dd0ab93ffe29f846707553ff67f2804d1ff71f6c03a83098f721c3a183c30706520c227c6c1c51f193fe630e82a90b6d3fc60e38ff09fef09b407f4ff5838e0b9c1008fa70ac51c763fc871c9fe7071c0ff8faf00e93fc629b805504011d4e0ab87530e531fac3944fef80ca0eda0a4c1e902920b6a78bc06b1e2d3fb60b184d108f53fae09d84ad08bd3fa61e985210ae92cbe5978bd1069e2c9a597c345067e0d045974627891a121c1ba86c68c4319347b045b78c4e140431045b58b6e13fc2da4fe78bd617b46264fe58a6a15827f1c52f03f1115e22b84a29fc302740694fdf8baa14ac30f4ea786e20c02751cea71d453f763bf87dc83bf0714017825b03bd3a9e75386751d253f6e2ea8fcc9fb3051c16b4fd7813a035a7eac6930d221b8a335c4950679199e33385050cd508760e7855504393f4e1b58f229fa303ec11f809d04d11df6193878b0ef93f3e17988170ee320043b84fcd8a9a1ad43324fcb84ca09ac11f80d49f93199433182ff08f13f1e04e80d49f8b06340c380d49f8710fc2f047f3900a1fca7e0c09d01f13efe0e8823f00453ef6026878c9f770b9c1004fb98a860ea61c383a89f6f0e1c02b83aa8feb1fac3fa4fb5854a0cf27d9c33704c53ec60e785510a1d3ebe2e587069f3b0f047ce4fad9f5a255c2f4894e9f5b17ac2f6899e9f5701cc3a3c747100a1c227d4c7d90ec71fe43b14fa78b961f527d2c8030ebd3e767ce8fa500e51e361c383a900e61e347d2c8030e0d3d5e00e8f569f4708f414447ab90021eaa7d0c03707413e7e28786950bb6128a7cec387038e1d3c3c682010c620eaa404c5450aed1bee40486fb1f371ef426d47ff86860e0237ec6fd0ffd3e66401878c9f2f07140ef4f95851217227c9c5450ae93e3e34a8f8e9f233b5c2e44f8f8bae128a7c6c2bb0a2a00c40f04f8b847a028c07b4f898c321a9a7c3c3db07e53e160b184d103590376269837b0d91036606c801501b93e0e34984cf0cbe1b1a7c0c18306c603a40d14f7f8c2a180c2874f7d8d1e18b43574f7b869e166c34e4f798f861f143c34f778d2212ac30586aa8f630dbc364446d88da1ec439e46a9895e1aa27bac6910d4e1aa42ea85250a1d1bc6020839c8ddf004437886ee9ee716341f54f6b80d23daa7b8c6930c861b1c24885e09edf13743598f6d90221eea7b5c4750aa60eea7b4c3790d953d9e29182210af13d9629985629ec714540ef4f6186ea1b127afc45508b2128a7aec18f1eb7135c0e14f59814609fc07b4f57804203e27aac2ad06793d4e30986869ea30f3c7a7c54907713d3615283029e973a4c75186731d513d2679e87748337061c0cd46cb8d261b2a3bbc7eb0eed3d1e0e6804300453d161e58f389e873d042b04723900a1c8a6a0cd431a82128a7a0cf3d0fad3cfe2978043073d3cf640287469e770f3c79cc549076d3cde08c833c814f06340534f0d814a03e239ccf0d0e713cd62a78f338aae0a2a798c2cd0a5a17643124f2f83ca008a792cf250e713b562dc828e8e7f1bfc39f47058e0a1ce23d0ced50f413cb6349821d0aa215543654f2b8aae0eda794c55504353c9e0e7821c9e4b204c3dd413f826604fc0114f23847a0a3a790cf0f09b93c7e2ab83ba9e3b073c2ab821c8e2f1fe438b479f90261e7a392c7eb0e491f8e3fc87e29e37175430e4f198d221aa278bc55704353c563dd87af90261eba789c72f0f791bfe37f87a08e0b1c14788c7bb09b93c3e76787bc9e1b204c40347b18dfa1ec2784cf09150e06e44e34f0983663c22785c76d10021cc2784c1af14153c1e2b986888d8b1a4c3624f058312063407c4f0386b60d945c3469b8bd60d2c34d4f01847a0a2a77fc23d0b56079c132457f89fa19922bec57d09fa15fa77ec5050a12171277dc4fd09fe171277cc70110193bde0548ef58b263ba2779c811100d3bc67678ee386923b8a777c30b1ddb0cc41494eeb83a2074c19e4ee9847a099a773c6910b5a1aaa772c68d0d353b8e34685eb0d353b863e483809dbf1e0c397c80b0e5d3b760f182628ed7202c3b54edb887211b276cc2a51daf08f419e41938302064a3e4cecf0f051e2615082f28b9b14ac1d045cb90061d3a07fc5cb0a06173207ec0fd003603fa381c7030f111bb637687c909f53b563f888189da710f422f4ed183d208b2767c80b10113b363c08ecb90261ce2764c81b0e831f143a0481190262042763c0a904cd3b1640888130f011cd625d84bf15311c0638087349317249c059898a9d8706041a181929d83060c25f835903413afe64c84231955) (ReplayFast.packedGroup 6 0x11547d08e5f15ea39ac269883d0d81138e7398e750a423994729817d09c60b6c22f84910eaa0704273871d0a8a15d433f830712f91c767328e75105a39ac33f871c8eab389c212840f12a2392415f8e6c89c739d473284551f421d5426684e315ea0c1c3e58e7095eb151c33e90468eab1d540ce8e751ca613543608e5f15e91b0673a882d0a8e400c33e85d50d821644334833106012bd67258e7b1c4a39a24bec96502aa268a38ec94d132a0c4c4b846f38e3a1bca2a0c5411c7115961cf839d0a56117a2a0ce550a8239cc4be840f1cd1158e2b284e90ac525f64be808915e939e604a86ee9cd710442078e6a9cc311742e64e5580be0ed2400c673100115062a08e38905f017c7a745418a82017402f807d00f63e24290817b1cce20ba728c17d08bd20be4178e7292172414212890a905f05f4728882d0a8e19f4811482d9cca0c1c73487cb881e398472a89608a833e242a0854b0f951d564168425105d15067c48f4f02f615043aa4e678a8a15e23aace730a421d54572c5470af11d5672983071cd2103c73d8e6105da2b922a0cf891e9e00dc290839f074205ec044817d0a82399c3aa4e6f89a606b2733c4a90a42151472f845f093210fc2048587203e1714287837903a20a2272fc5450a423f222a0ce530a8239ec7258e259cc2119e08984668a830c1c7128e491cbe39bc08985411ccd1d562908e730eaa151c7e48e519cca0b6c728840f1c4f392c7138e789ca339247358e6d0822389e15f894c8eab394c18387551c4e39ec7258e61012a14fc0898e509f9319f42ba4755860e38947248e6b1cbe0254089802d0a7a1d527d0cd771af6128a7c4ce731f12017c73a4f9d87ce029a6bacd731aea128a777c3711ddd3e2673983b51ce9399e04a8e51805a1d560288f890eaa39441768e669f1301443aa8e5585ca0b9c72a4755838e20ac10086f70ea93e1e02890569efb14dc0ff4f7b849a0ad419347578eae3ee27b1c527073d38ee207840d1c7539d673483bf1ce91e4e02990750a8609d43abc7930eae07fa796c55104313ca639280109027155c1dc480b8a823e72402c54d1f41200e2aa8fc8900314dc7fa47fb80963fca3fcc3c31ff91fc6288855e8fd714dc794446780ae119a3e9c1cf1e591f4602390568f9f012c80947cd80aa40d23c8c0570f211f161c38ffe8f87015c81f47b9838a3d8a3dbc68d1ef51ed63488f888f4f13047be478b88463e1a0d1c183034507760e281dc83b707140ed41e1838a07820cac181032906460c08190834b060c0d241a1830606820cfc183033d07f60e381fc87570e1c1d541ff838e07fa358c68f0d611abe34786ae8d371a3434d469d8d1a1a72359c68f0d651d0e3c587428e6f1e2c39b477f8f8a1f0a37ac77f0de91be63bf86f88e3f1dfc38f47118efe1c423aec7b90eb91bde3dc86f68e331ee438c479d8fe21e723cac7f10f291db6400876c8ed3202c3b4432790160c9a3cdc80b0f35121640984848edf204c3b747678fd61d9a3adc7eb0eb51e963f587fa87c71fe41f1423b8ff208ea3d1c7f90f450a8e40282a28eb320143ac4715900a1c52375c8030dd513ee3e984fa8f331f4427d47978f9e13ea3bdc7cd09f512163da84848ed31edc242443b8f4e10ea3b3c7a508750f8e3cb83e28ebb1e641f143278ef60c9a151c76705451d6e3b482a284771d6c11d47598eb208ea37ac75d0475004637a80108de71bcc00846eb8dd6004237bc6f700211be637c8010a0eb150c02b840f0751410e0299042a02b015c80a4fe3839a3f8a7e1c6951f85077e28c81de9f73015c7dc4f8583123e12354c6910d513e062638f808f631a4c3d84f678a963d9a7acc0631eb1047e0c5811e8bc31a542f0424783a2091a361c6930d851b1e34986c68d931a4c3644219839e086210bc1cf042d07e60e681f883ef07340fb41f5839a07d210ac1cf0429164634b85908d4f1a4435346a58d221a92351c6910d450ac60e982b083e707340f941ad831206b2355c6910d5541ce1a88ee485ff019c17f504f8aa6413a7c1c3751f05037634980dc9e3b01ac78e4ee7895e3b9a838c401073d41be198832b060541b621e8476a0d705640115069879a0eda833c05f076d41962a783b6a05b149c8164ed986e23b62831c1a701ed1d5e3bf8756a0b7153482d4fa79f4e157a830c4cf1ed1417e2a685870a1d3ca633980791f4e158217fc1cf05fe3ca282ec44f0f7a1ea640587a888b706740e1445788b6115a100c1c7040140ce0e385372065416e35a8662a0b30104011500b838e402a82bc537202541562c386b50b89414e2c484a29e3f01ac78f4fdd8e223f742af50519f5e01c2815c47120551c3e387829b0f721d92827c06908ea0ee2826c4a908bd412e7f581c29edf12f47b7400d8a7200323f0c8050fc11f2e29082230af11c6e401871a8ef31d3c14d4753820209b414d446785da119c3a990148e57204c3bc8326801b160432087f70ffa20143bf87cb0e5613ec0068156a09315bc28750218a924082809c1c72025411e2ea8662a08b147403b50438a76105c1d450418a12172281fc2e520293c5e0e78f16a07b194c183503b8ca611f23c7c0ed0e3a1e3a81cc4ff0b913e9624c849308ed1d3e7d2874ea06f1404331502387ae408a81ac4ef09d240ce1728200a05b00f48164079838e01e2818c11302ad)) (q (ReplayFast.packedGroup 6 0x6340c48ffb1e4e204c3858763230a16728c4c4bf2299204e00080250942125c247849d077a01c402680491aea35540b48812a1673fbc6ba4ffb8a62155c2a58d731afa013428883c31ff516760808d3081ef345c8ba916d2306160468f851903be1d243f1859f07de1d8c8c2859d05360a7413b80f707da347c0c681892166040469d50b3866e099c1bf8699030e125c19690b121661b2c3e986c90c9a139437440f7831a06246998d95021603da8c3c03722e9461613c829aa307360c691802503be1d34184803719e6128424b848f093a06340c490ab020235028b6c18b031a3d1a6bfc54b04311d3e13b853d00960a6c3a781fe9a3f35fc8b68d1e9aff094c12c8d7ea303460413c82751b4146062508497091e127469982771a8145de0c68189020145d68ba818b031a45dc12a825922ff3d1c682517d866e0cb47ca4ff3831a0624080826d1fe545ee1ac838090a7062c0c68853004545e60848f04a2ef0cdc133818b031a216401151758316063468f8023039a35fc129833704ce21628b9c55b045d45c629a8ffaa2df062c0c68851004545b612a8d048f6b12ac3da516b816606528b4c203045d459e0a0817ea2cb1344329817308f51e163b88784a2c71a5c2c684a2a2c307440e78288a2bf12f434781810ed14576121828ea2b7181430b850ea2b312f486191579eda136a8aac50509fa188a861c3612185454e2958e6107424546066819aa29f1264249847aa29b068c8a5cf2509b5452625e84bf150d451e1b6837b0dcd45167b984a2a28712cc78c514182720b6a89fc205044d44f61bc82918c96133c363428d85220cac146512d84060c1a5edc65f22592ee689e8bdb06222ee289ec313061a303289dc203227341bc14551378c5a3b6a89ac3790d9144ce76790caa263155410b512f888a047a896c169060944ae1b384c90d65438e09090e2a01b141480651298bba429276ac0df1da9449e32686c6a24b0a8418782c4a24714b429486aaa18712f486151218db2447e30686a6a23b083c75350f3898243ca88dc5e320e544661ad86b0a22f203c8655115869617c4772511383c60a9c16950f9894e133436783751e321b1c36485a321f102ee06280baa22308f41bc828e9cd339a4183510f83c60b4a05dc0bb004544360f18226a2170a9416b51098a4e0e82883c629029a0c1a882c4c92189440e36c84a70d4d44061ed83f0a1ff050422f41a586be130c0aa8631034a0bcc87ec7710e7943ee295839ea1f315347ba50f790221aca87ac441023d1eb639b87aca1e718b435850f1898e03a40d250ef84c643b629481f6a1d704e416b50e98d3e0992873c1e305a9439621e8478a1c7178c16b50e180c6008a86fc77f09b11cfe064826688371cfc20d50dd86ce1ac486dcec9034543662a983b28f4313141ed87a0a1af02a486ac59304cd434e2de86b2a1a32054767869a8f431acc3d0841aa19f0cc413250cd8bd23b92865c5e920e53bce7798ee4a1930dac14750c78c7a1ac2862c361218718bc35850678aa6419a860c3eb094542fe13190bd848216ba85dc0411ec542e628485aea16f05343148304a16b080c14450b3964a16f45b750b196b2323c0598a14a15f2c0c0748ad6a15b148c417c03503e90f461e8882e9e9341f415e8f48a143147c85050ab808e01c2854c54303fd429e8448562a14b046415850a3878642227d5c02b1f564252850c5450d0215da84fc4cd0d8d427603290649cd3018c73450418a0a4102846c52f2119078628d82c100e21d1c0f0509b844207da84cc5d90561425e01f852d05a207da84ac5152065424e297804307453dce0508f72a1231d8c14d458f8a6a0f0c01585151ff5091e2c782469f13142427f86228a6714542998f892065423e013804700e5423602183a0a11701d43848f3d206542263ed9087861200027fdcffb0abd421629083d320e139860208e60a0e300f48384f2d84423cb2805c53d20153f860cb81051fc1420e0358f44a0fb0af483e50818a3e1a042ba507f861201c21e7c549079d41f628d81e0a0f7050416b507987ca164283bc2a506093d267a48314a0c7018483143cf879e3fba82dc0671e59415e1e5839ea07f155c10c478d8a760134013840d0f1940d638980b4a06700bc1298f96a04701541728200a02714b40fb4fff854a0dc41824ffd890e11ea7fac1411da53f260ae811e9f43148c0fa4f899e7a1f5c2af4f4f85560c12796c54b0a4639ee10d821903ee3b640fa4e778a5e07da738c32b04cd39b629781f483e700d40f947578a86015c13b840d0ead39ae14385511e4d39a61438f2c9c7319b4223c4470bba047a1fcc3f91c7139962fe850e8f971eec26d43f987f2022c73987cb081e264a3c7c4db0ed21ef2029c053208609e43c74e5f854a0b4a729c55504311f2e73987cb07f2022c1fc808f1209392e122850e9c9311741d14e2784f224da712c5450a3a15da3e5ce6900be1f2a4a8c375067920f62a783ba905b015481947cb88220eec2a78e768eab161c801471d826a047a2b0c5130cea1582379c6f301d9150601b8521073d0fe61fc8541021a2602271c0a101a90fe671c8541205a00cc0bd8e73021a395473a852107420e7c25483f909c61b06111805d0121138e7398e751cca05f4271882d0d820b6c22f8755092210fc0e084e70e3a19fc82d46c19cea) (ReplayFast.packedGroup 6 0xa240c5818d006e3524011850b0b924604428886504a638ea299d179000101de000818b031a01dc0e68035004501de03b8d951a2a000419b832d04c639cc1298109051234ec13a8ab7010645ba07bc18b031a210401140779e0a365468a8001066e062c196818d051234ec13a8825004600d41318e7304a62452000c5331bae000442a891d0a7e108429983ed00ee3d143a9800709420cdc0c58497091e12740c68f4704c64114429870f1aea372c12980f7210e1d92387c4a1092e123c24e818d03120134206840f1b063504129810100e609b4387485390a6344248ec18b031a3d1c799453f90aa3d1448e8d11078214cc00083ed000e01dc3a9851d091e3ef4298853b0a8614fc6918d091a4e161c0e789dba0aa3dd42d7491d80020fb419b818b030e06347a382632161215600083ed00ee14cc7a28753000e0cdc0c5818d19a6338c7a3826319b641141298cf3081a2d62000c18b031a000442a8f4719b5215619b81d504c600046698253000e01dc2998f450ea614740c5818d123a335c42a8587208a16c48ba80410046089c420485599c6062c0c68cf3081a215482c491d866e07541318cd304a6048466f40018a663d142ce800081ef06340c491850536404469b40018a6601dc7a28753000203dc6884853881a348a07bc18b031a45fc02680070a3a0cdc0ea802b04c601cc383870b1f321e8c8c78d230b0e41142d891751a1241d42a18ff319fd00062998ced231a0cdc0ea8263157e3d140c3800113ba247c4298b4f022201041c98b5301ee2b046a6400183aa062c0c680010046076e0e7822680030cdc0ea8263004e14cc7a2818700820e441cb891d13b62d440888ac11a9a04ac000874703b52b06013818d031201343c6908b00e613a43848f3d03b604047f9812b1a9635441018e6a957f062c0c68841158241fc55f518d8a6601dc7a28753000e128419b8497091e12748b682631aea0134013851d0f1a01cc6c187070b0e41147cc85b122ea46328c7c40d08514636026918e99db00043838f9904a609240138533000e01dc7a287530a3a4634676878d22da360c2c390450b6245d48c7cd6f20ea150c7f98d30a2eb15140c5848f066612740c681cf1f62008c1c891750ae933b6129818b031a33b28c6cf45031606340268ced9e8e35ca3a9cd1b19da376c6e2804d0782009c0c5818d03123d1c6be825300e6422c38584e90ec63ef420787531a7d3d1603b8f451bd5462e2fe85e099bf335c1998cdf05a60aec596518780e63ebc80551838096414480551758bfa178433f86a68a6701dc2998dea965334246d08d91216634ca299c18d03160cdc2998b29000d3fee49e89751fd30a544924faba3022b5a594c51d091e12741ff83d321760e6c2d985b50a062ca47f44f338056009c68245339e8e098a03bc007066e062c0c68f330a663d1c13180768a6714cc67483c51bad3cce29983bd22da33a41e18d171b8237cc7998d771a7a094c84a8ffb23093cce19b832d031a06240808f331fdd35c638480708a6745b429940778a4e01da299cce91a2e35dc7d585330096011c6f98d971ae234f28b8cd051a22163e026858ea167025420b8052a11f153482a507f8722008a03bc3ff00ed384e70985510a9a3692709ce130aaa3682807c5871f613f762938d8a9e7707bc1314d8b87fe0e7a6a4c18b031a403a56dc2e715b52ca6305845e800f001c6f7475185ba0c5433785768a33012403840f7830e0ccc07b89dc800f45d401b800719d10a5e04a80b481ef2d4c09582d31651001e68b80f722ea009400382970a3201346a48d8b1a7e45dc13682871b36150c0ff87511e7a077c0218d7c9b17013428883c322e1352602680251a92010c6be81df1b0b41fc3a64d498a220f0c29a8fdd211d1466012851904b235243848761053609b48bb90ab1a6d3526250818b092e123c24e818d1e7a077c7a38d748a33153c1e483b6852f001c12c9175004a0a5c1f78ddb008639cc84a87490e9a1d8c184829b04da45dc8558d3a852f12842478409066e099c12c8b5484330ef41e2909d1b89001e07b9175004a086428c90330e9a0c246a48d1f0a3240cc3a683090e921c5c12c80251b0a0ef40388007008e02d41f782969b0b1464819874d06121d2438b82592116423c00380b507de34ec6df83cb2139352610c91751e761464819874d061200946e08d1f809a01c2409c0b5000e01c22cecdc10782375a14bcd3b213a36fa10cc18b031a086414b8f4700de089a14bc259066e099c563421981ee45d419b82670316063468f859d1e8e151410c826d0436096419988131b161c2c8508d490ec60b54564829706262ae22cec0f7044216746b8c18d03120a1c080459d84b201bc8ba80251a62167404a8d850e121c5405a83d31ae1361601290aa9ae30fb421684e51b15352633782dd10261c343bb80411a920c5415f8d8b0d02361268fc18b031a3d1c6b8459d866e099c250848f0812044473983ef123d03de07b826d22ea167468f803719a53fee79e87609a3f096414d87611e7a077c021803719b5167619b832d01ee0a2c147826d22ea00948b68d1f0b3a14647cb90910e91167601284a1092e123c24e8d1f1ff60a6c3b28309000201c41de804d216503de8ba916d1a3e460c8c380f719b616743a78d6e8b3b45b48c380f719b645d48c18d1f004a))) (q (q (ReplayFast.packedGroup 6 0x34f24edc04d00e61c1c2e5800100c637cc8058d9690a714ec2a18da0908f0e9459491812151210e00f851d0b0e151428785750b8a208e24b832d0666127432186c7210217823e8c3d31fb91f3e009803d00011ee60828fc087531c243838f3d1f320ea4274853b1f2e360a3aac48f0b8a071642181c48b1f012c0fd80730e0e172c7cc900b169e41d46e541078b5e033c2d840779bde01dc08383bd2059100e0e6803b0045041e6f58077007a01dc6f78407020e336c2018077030e063406d8fc50492163c3dc874d061201cc0258047020a34ca2c7cdef031a061c06d826119b635bc02580730e0e172c3e8858f1ef9100e20180768b1f15841368b50820f01dc0838403804a00ac6f78187031a101c06d82611aed041e2c7803d1bde041c203804d00e61c2479e8def030e063406d824904c21ee46bb41079bde061c0c68dbf0806352c08380db1a6e092413080471ae601cc3a387b88b1f107c0378def07b240b2250c4a1030e125c247849d031a08646ba4561830e06346988219880e098406d40eb880e036a03bc00101d6018c6cb800101d6018c10c80771f5e158403080450a6e163c01387551a05163e000804500e61c1c2e58f7d04ee37ca2b0c001008a346c6cd8e07004e461a10cc0771f5e03ac6f78587000201840318077008a158410c8d111b22356401380730e0e172c7be8ff104da35046e742198002011403b80eb00c601846f785870432158429a858f1a0634243aad0071a19163e0c4802700e61c1c2e58f990b1e355c7be826d1045163e6f785870f8a163c7be826d1a8237ea2c7c5b91bde384c6d290551b5115866e28d1b1b36358c01385430f2201cc706870719fe350210ccdef0b0e0004075806100c601dc10c858f0ac237146cd8d630f223504706456180ee03ac10c902700ee03ac10c858f1bde161c000806100c635042b08d911ab23fc46e74561800203ac0308063008a15822c7c00101e201bc1ec8980843308646ed83c31b7d15862b080270b1e3eac6cd8d630f2238322c7c3c300e61c1c1848f990fb6158c2c78d571aba202c6b5458f8f8a37ea2b0cd1b1a06342469383c30f2103ae03b80eb1b81071624b832d066612742f0869f0d8d03ae0758001008a07141e185350b1e345c01380731f7a1c2438383090e2a3e643ed8d3d0002019c6f78529003e004c199849d012a103c20b85611ace161c2a88fb10b92171410281f703ea092405a83ed0b5e35b48ad86b50bc1158602281fb1bde14a400f848f0f8a384c2b08df31bf6161c1ff89da8ac307ec70985351bde37846f285872006378c2b08dae8b1f163c0138d168b1f34f41e18001008a01cc38385cb1f0e365a0e2c001008a346c69f80271f5601cc38385cb038a358c0338d9b0a861f3a0e2cd3f1a360004075807700de05340368def00263eac8598e070aa2161c0228529003e071412481f5075708142e441c59bde161c04a8027091e01cc38487070e2a3e6405a87c507da276c70640eb80ee00040228337065a06247d98f331f5e01cc38487071e7a3e6442983870eaa09b4144820f00ce08140758d7d1a3634fc6b181c52116094c04a86ef09d228ac0a883aa81d70e1c00080451e6601cc383871b1f3214d41d5858f1a6234146aa809501d605440aa88470dd5214e6e280830f7235ca3aac00110a601bc115820d008a3ccc03b8faf00e61c1c7cc87551cd6163c7a24755800201bc115820d00ce01147998def00ee3ebc03987071f32007c6be8d1b1a7e358c84590b30f8a146c7038e0d0eaa382a7d7cdc11f570f0c6f54f459a62410c6c1485380ee3ecc0c48853158e28d412990af1a613ca61e48fdc80ef0004035806f045e01da735d01f1bdd01de000832d00ca0cdc03582891f560cb40008065066e01ac14480771bdd38ee2a785c89baf365413a8d3a9b1700ec294826103e93546086807b0001353600980330001352e2018fc49a93062c0c6850b004535062a685c899ff09b42e581fe99e709d417290ab1f5e07f2676c7170e15338e01e84011f89337e19b8187031a035406c803b04c9336e0c5818d039e01ac0114cd7820a03f2669c1051f892d4e26481a296a301948bb4219878208625a7cde120163652568c3510d392b060aa863d1ad52afe7668380956f2474208840f1b952776035903e923b128424b848f093a34ec6a0840d1a6d21960c38189038521561bf81c290a745c468d478d87821e32421d0551ee9210613b8b808ef309dc3bc900a9047042c07e47659e5204b2387c411126d01de2a7901e800f0ffc1334001800e000407b80768a7f11ec72a40f78a4e00dc1ea8d8a80ef000403b81cf0a7d01de03b8f0500ee042400040838942125c247849d1a22094c6ba407780ee0cdc8b682630002001c196828901061c3c8c087530eca00bc1298825212a1d2438b8527006e14fc41180f7011a0e7c1f682971a6e00dc6a49068904b34fc13a8d9a8ecb35bc13a8d308ea7161c80e470f81060cb419b828900ee45b413180010e1e141c428825320d235ca387c0010a7f062c0c680370045020e1968337051201dc0008d111a1233fc13a80828a671b3435340838316063401b8d4900460edc421808d104901de03b8001066e062c196818d0a660a2429f8d0919fe103c13a8ad110ca24dc04180228a7f0cdc299916d04c601dc000832d066e) (ReplayFast.packedGroup 6 0x37ae76b8eeb0552143a6f2c4b10335378e2f182d88caf197432b4de187760f626edc2430525375e7758e4b0679374e1ac835514dd372e031821a9b8b0aa419e4dc18a0213f43344dbf9a9a0b626dcc33d1dd609042874daf80ce1f4a6d2c03d074536862ed850e9b3701641d54d978f26350406e4d9589a60dec3654d91828e066a6c1c5c30a1d195e32b850e9afb090483c4d7786aa3b826bac703070135ce1ac81a29adf03441334d6b8b8241e26b3c0d11dd1358e1b9833c9abb05546acc4c30341355e0f582309aab0a940b083049aa3143c69f82110605353619882689a970b2c1344d3f8c8e19442874d3d83c608c20f0c23d04c900c601881e09a771a3c7b74cf3809633ca69bc04b00e934d6110905a99d3184c67449378a5624da699c4b91db52f6e1ba8bda9a63132486e476787161d9a21dc38b08751d6e0e5875a8547072c15146f583921bd211dc1c904751d660e4875887c70e241f1475d87121d72697c34d22d52d462648b5094570d845154d2786a20652691c0572151346e291909a82330b3c08c41c58a56071268cc0431cd9345e25986a69a2b0894856454187ae1502688c0431fc534361b787b120be1b1a684c3671d9620442648b51034218a40a6847a9a0b0de42e182071e01340e1c08edf22d533fe79f902d04c505160a2819a99d30a947ec4cd78992201c76588110346334e13c912a96a30d9c3584b4f86a21cbc767819321c641ca594c1410c320b5a55bc2031d4d28ae26090c693b713341ba86c6926f0e6c2589152923b1324765881103420ba43584915897a136a429c61308bd211e25c84da9087346468b84a288db11b40d0482586560992411c4d306f61b2c0b08e6907551d9604a802d0ec91f3e26d87c59eda1ac23d1c37121691e4e269837b0d8d1d5624384910ea3184c87f470b9ef213722cec16106e60c022c7c60d0d49158619881e304c914ee145828f013a4382286d0cf05a912860f190cf21cd10a61a290cc882f192c34244058b5a1aa2201c4c70d8e1b0c1a985b90836068a17ec64905f90eae1bd8e6e87530fdc20284a284330414800421783520de407e4119823242620e2c0411c9103ae0c5818d0805036e2c3854f0b89034e29290088107004c1db40779f4e07fa029c5c50c964362022c60b0d4d007e00f8ce91aa235346f780450002101c7e2404580fe0114000832d00ba0cdc02c828900ee014c02f8def104a020c03e8902810703dc6eb83bf1b8101de03e88fc80a70114000805f092e127402d8479065a017419b8059051237bc421918100a6089447e40538002017c02c832d00ba0cdc144918100a624cc49d8937074e020a029c337122a23f41128262803f37bc3e7801f00a601dc3e8859c80a71f3c03b806f1bde0cdc1968cdb00a6000403480650512034c8c080db022224dc0758df300de0444196833705120ccc180892f038a10446ae82e51b5d071669782e51a6903ae6ca8d330822368206dc0770f9e1f446f74053803e0ef4022d02d1bdd007e6f780770f9e1f4402987cf00ee37bc00f80eb038a14ec6b9802b042e372c0e78def0316061c0c684070046036c0228063049201cc69b870b04f2424210bcdef00ee007c0e2854b039e14742c384070a1e105c2d741c580a603ac00f87cf1bde07140ea84a0838b03ac0298d910096007c3e78def00ee35cc01580730e0e172c8058dcb0b0e15142038cd322f903ae00f8077205e37ba069c549203d007e10b87cf00a6000407580d3008a007c6f780770a3a01bc688802700e61c1c2e5821900c636448058dcb0b0e15140e24219866e0cb469b81110756372c55b828f1c4d085e3e78053000203ac0698def00ee147482b40eb808a36fc68a8cdb00d201940138d951aba34ec6798dae81a70fb4000801f0f9e37bc03b851d00de0cdc19680eb01a6152466d80650512044449991810b0e171c28788232041034e000804500a601dc6f78d111086009c03987070e16172c3d180d281d70fb4000804500a61f3c03b8def0796344401380730e0e1c2c2e587a301a615141d5806300c236446ac8dd320aa405c6e740d3808a372c80584291b22018c55b405381a6009c68b8def00ee1f3c06987d10056000c28e80eb1ce6101c7e281050ac21e4c20780531ade360c0e7854b0b0e07162e285af038a143a075cdef0f9e061c0c6821881a71f3c03b8def0fa2034c10b804d074a1f3c03b8def0a1a14ec2c780730e0e3e64075891d156e410c6f040eb809a01cc6f78187031a0ea412480ea8b1f062403187b88a7708846c5450d866e0cb40c4828b19ae214c1d28fbd123a2adc2c78d9481a7085c6f780770a3a161c06984070b5d034e03b85451bde161c10b851d066e0cb420b85c901a63ec4144429b84920a6a069cdef0f9e04140c3818d01aa16b406944178a8a161c2868754838b161c24781c4842f00046f780770f9e085c1d5806100c615142c3804d00e61c1c7cc85cb0b92171413690a91aae1f146d286b51b510eae2a28587066e0cb47ca8001003e14742a285870a1e0ccc24e83ab1c4a105c2f086010bfa426c7d985b0882f007c28e85450b0e40921d5c5450b0e0eac0004217809a01cc38687770e0e3e642e587cf1bde01dc28e8337065a276c14788470a96105c274853b1a46422c7a282212136085c15987511b71105e7de8df3082e)) (q (ReplayFast.packedGroup 6 0x485a5fecc5b061e2ff291fc2ad060548f61018371216548ee10183711e01415e1ad90569e8348a4359455d9e82157291cc2b10bba1a1a91bc695055e0cf2285c5070a16171291ac021002e0352919cecb10223b52262c4c1098a327a918c33f243948be3058ee6a3f7064c839812123f548b68ee8ef9222948a61a89228a45707940428230a453205440e8d75a3aa35d2913c1cd039e08a2022c4ab008943868708ccaa44b1b6c1c24f0b82563c2a911c1e5019e09aa870d0e11755488601980d4a43f201c396834903260ae4839521d86b6486e1898380a4331e0440890f297db0c341888beca42f0c4c61152119d9620445a9912b01be4842128c2510e55485617e920b895e482a909c4c3197d48462dc8292a41f05841d5520d8baa1992905c5a70c121a8a84dc3752135399625786a90d4e16842d38e64a4130da41c242c7825617b416352078a92143a902c60b0d4542c636690b0a407004c07d519b86e6466a0b8c2030f460a341988170a40315cc11751ff86e2080c8ff874110362d4489586290b7244e28ffc36709922d4c0d080df23fb05348fcd1f90f4547ee2f18ed29ee3067c0a6912d156e1ad47b851f986622ada8eac35123a90a0e1558ab681470a0c0514fcf86c218f47e78a2a9047193441151f7841e0a228fac2f5051147ce77d81f6a3e30aac19e51ef8a4607da8f6c5ff1f8547ae765881120720cc476a51e9847a3bdc40a873b1da9479e3298169207a277423e51e58a4609aa8f1c5e30d09478630785ff1b05477e01a817e85830b0483951dd869204ac0c951db86aa0e0276ac3671da935761af8d5ca1a3434488251d98a8e19b28ebc72f032539de0218e76a3ab1cbc767819321fb0afc83942f382aa130c17990fd0341474e28f861ea3a30dac1c24f0b9e160b1a8e7c60f0a1d468e13382650076404a2fdc03b00720b4a2fbd1a30f0113ae2fd84eb0bed360e2e08d82a39b469c35551cb85ae00fc16a491d86c2247439651c989920d9c0d051c78c3212ac35551c586ce24725a9c36716a5470e80c803505a5376e2a68ddb004515de2bb91c18a46147c16d51bf8b72037c14651bd8a12140c33451bb8a4a16c28dcc5550cd1415e82b86b282e31ad40b851b783a2073c14551b5899e1b2a86dd12b06ce132486d51b3851e0a2c0318fc0a0330b4c8d581f48d5f16e43574d51854a18443008d5085031a5c80c417185020c0a0b5c17102d6008a8d8c53300ce0a228d7c2a520b50bae1b084c916a20bac0d04dc58d2a37128d6c03900760b6a299c28f0512154410d42478c1a14ca051c0a3048d41d630686cd1a2d3e862588fa08aff17542bf861c8287050c83a50ad86e642b28d4c613095a46a281cc4c906ce3b2c4089038a24f0dd489351ab85a614b416b4d63854a358a8d4c1471da5469e16a85291c154696114823100ba3c9a8d1c81116a141ae09e906aa34313440d6519f8c9a0c128cec7c920e5466e2688173035946662a98664a32f197c83b51958aaa19928c9c2a517b546460f19140a2a715148a9518f9dbe0e02236c6310872130c236518d80b20174144511d82ca44728c3c331059a09928c0c2d104c2066a8bfc1ef215d434e0f790d2a2fb15442e351798da20e128bbc6170b521a92821c629029a410a8bac351032545c622186450c02384a8b7c6810dbd40fe1b384c9207e44aa859c36721653bde1a88ef6a2d70a941804d9b80b6366a80ec35120391ade33486b721c9454e2a386caa2a306cc07e45778aee20242a386c4a28b151c332511786a2064c39b9116a263112425150ff89860d9c5158155207d438e1b290f2a1c316f465250dd85960cf286bc12102fd405e1a89016a1a700cc13150b3847a0a2478080df0b7242cc5a950c7851e0a242a890b780ba086a85ac2310452017410e50b39d9244aa83fc37920fd42c63268792a15f032c13150ad8ca605cc1824d91895a36421f7c3ef0d3908568988f1d042a42ae033847ca12b0a948038ed90d2a4252854c3451dc9426e32f86caa12b0a9476c83710d2e3542848c6132117050416d4d4d9a9a0b4a843c1e304d541fe2e185c11bd5189e366864d0c4e1a9a2cec61103d60b6a13fc371031205842ce833d04fe0eaa83ac1e905a541ae0f482daa0c30de42e1828b20bf15546ca505b8406167282cc4c521a5415e6ba881ca0ab059c1d7847ca0872d4481fcec9034140e65a890b7034140be0a082a71f79409e0bd83ab038540960e98deea0030d6c8004ed5a2563b545a9501d8d3a3be46934ef79d9e1cbc6938ef70d39405e767872f169e349c34e833121ad404609c8de4a0131a5c120833ca00f07c430882d4a003201c4078ff3923a35d27f5c15f20d53f8e02c80909bcb03446f24fdd83e2184416d4fbd82b243d27d9c14d20093ebe21e8fea9f57062c1538ed69efb0d447be81929cd303d47344fa783de04f416d4e5b9d06396c1728e969f43050c8a84f7d9df241ca58acf7d16293e5e02f817e9f2b066406891449f0f187416b4f7d86222ba27b8c33105153dbe68c82da9edb161c1324f4586620b2c1314f338ae63e8276dc4fd207139be0548d269cdb0cc419b8dd69cd70cc416a4e6981e6008a725c1eb011e08c2724c1310045389e1ff83d89c4b15cc3454e1385521782705c2d505ae00fc0fa4e07855218047b84df38c9641826f7c2a70045) (ReplayFast.packedGroup 6 0x38cc337867d0a424c648c180311d12012c049806105ba193480a820103fa14f413680ff1d3d024e0138e8900963aec1de908d1cfa361483e40618fc219fc8428e33004e19bc33e85212632460c0188e890e9a0ffc1fa83ed00963aec2a3844b072e061403887090e1a1c543918f3d0fe61ddc83e8e7d00160acc0fc8249066e0a5c05a809304de348c3e18e031cba3914136845700c206ac080426f8096375473f84570d7a3bf433680ff08e609b472b82e503f9002e00581ff09d213c42fc400b862a0b8c16f826f00150616225867f0cfa3aec98c866f1c9e012c0138eb900e2145c15f87090fe617e427a87d0801713ac18b868d068a0a5405a80b9030a002c395812d0e5a064a3a6cebb077a0e7c79f80251cfa41f43a68309004a012c03847e18cfe387a3e8c2590fc2167a018d085077a088c7b38e7d1d7600c402083a1073e1f4422583ed0fc600ac83e87490e9a1c5c1848d1f005638bc12988128fc70af428d8e1b1c42077e0ef82530e921d2c3f187f50bf213d42cf40319c3e3a74727804d0061460e1de8ae58a422b9273fce7f23063a7a953ce1f1d3a0f047554ea19d4239fc9538e56a63b0b742e590149f6f3b4c1d945438a863eda98dc5f909e2408a86fc4bd21be446298cc67f1d314c5e2198eaaa62b26042138988a6270d84973c4bd25cd4b8e9718384a6231294769530f89b23c3c83950538a4e16bc34b9052a61b0d1448a87cf0f7a1f1c7678703215219c41c0530b854a41ea984c60d0d55485636692050f26168490a5307a5061e1a982c6db00891b161bc86c4a607137c7bc921ca0f3168483c53018b4e185435550f386ce43ca97fc33f24354b5e1a48192a36f0d943e750d586864b5a262c4bd09893f6e33d8fda9f7b04cc7de4d6b848a35aa82cc36520b10cde19b90d5003d14ee8db853a9017015c4054b7986c22de28c7c343231d48de0c5923699af0d5c66b50f7897a43dc26d52fd869e3b9297dc34d032940ee0b4903aa5f31edc4ec52f78cda1a1a96bc34d25ad4bd65a691591661463e8c781949f9304c47e44aa7897a12fc25c8aa6a5e712f425f88fa9df33be43db493b8e5e2d3c69383311d8d1ffe1ac87fe91cf24ec473457b83b615ea978c7bd09b93c9679284dca5df155c28752ed966243fc5a24dbf88be186c01e839e946f101c51b439d9b7e0e72975c4990916117a974c34d0325437e86f881aa5cf1f1426e50f7a1ee1eea972c4bd22314b8e19482d4a5c3012c40052df8042005c06b52dd85523f0a966c1cd25994b6e25986aaa5b30d6c69d52d786a22d2a96ac0d503de433c2fd471d88821c72958c2a92561358e0c48d629a070d3468152d384c24502968c0a9259f0d0c0ca52cd83a209928d6d1ad1fad3f262228fc8a597095473952c982d245aa378cf3f07361bc429582daa58f147c29182d4926b24d44b752c58c5e18f462952c39256250c14a897aa5830da41b58f1c9b7f010c6df52bf854e05da95ed15b0d551f3e25e87cea2630a9c19a82a922614aee0a692a883b707340ed4705897e1c140cf4019873e006428740c7818e008a95cc2a506ea0c0238ec2a70e393f261538fc8a56f12fc8a5819ea56b0bfc146493b925e357449d52b38c360b52958c6071f8530fe3d4844e940f30fc5a48d2f140d392601c8e489b4b149c1cd4a378a4e3692517ca2f146e0c4451652af868a0e024f3c34306820d144f352ad82aa4aa2955c05f006a0242792cf2503414aa625f914b03414a9e1728f48a54b00d47f149518d260a944a852a3834e05fa6dfc03d008236fa950c8e511d94a7e19882d8a53b07c428f850ca537058c23c529980c2018c8b54935926a0a5448f52979aba256a6f7ceeb1bde0cf2742c27904ea3a1294ac50509fa1872949c06100b205fa948c429068a3b82472c8e5052a239a947c4bf06b24a3626e8f2503454a2e55f81a2a51328ec1888a48a50f12fc1ac914ca50b0b5c2ea8f87a3563e1a941c77f09bd11a625c84689dab2044765823d06e23b52939c0890ad249ca80dd1dd20363572940c01d0026052a8e7c5ff239d48162559204a4ff0d6c1ac8aaa95d3062457481aca4fb12ac7bf86a6a4930d443978ecf1a4e1a7405492489e1717b4785527b82ca083c18352799f82066a341c51d0a4a1a0a93bd129067949d609d819aa4e7082c1174f599eb20bda857c20320de1e8a578c0671e4d2ba608d833c95bb2ba456e830d15e10be60f290ae82370be408d5271a02607dc29486a4a4070054901526f802a004c07c4da19b42128a936c2b1067949ae2d486090d4949a67348d40a4cf133c89a411b8236498a932c1e9010a089a931c5dd0561498615082f386be0bca92fc2bb1ce50a0e0ad8282a4bb184c83d4fcf82aa3f3a0a2c4ad019605128f5c37123d5496e1508f0aa4b30d1434e42ef84de0bba7cfc5531f3d469627e85292349410e1b8820306ce132455b90430605495e6108d5d19791e16150835523b61e14178525583ca4912929c5fd0d4d0b0616081929e170d2478591dca4a33b9c2d686b50cb635f47bf524f814a0faa926c021003a03ea925c64b200949262c9826a8c3f176430f52478cbe4012922c0cf04c5490e1b786d50709490677b87828bbf177c22282b0a42f16b48d18ee6a3d3468c3524c5b86d647a25fec62f0bed2f2e5fe8bcb17da2eea5fecbfd17da)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc20f80551a320924239829303fe0a7438ac3d90e290a762a2854b1bea1d3c6cc429380de107c02a8d19049211cc2978225039a156c288871507b214dc2a7853106720cbc348869305162c7458d855f16062b5c3ec85bd06ca41643b18293103a0a7438192ae8e2b089402a8af68ddb09f46e642df84ee1fea149c5570aa6368c16f8e1484fb00d42dc822500aa0ce419782011fc6364c69c829304fa24ca31bc69706720cbc34985c501fe1544144454384ee2e820e3cf990b960e1c0e390150a8618dc31e86ed1642165457f453f8a7e2c6235ec7571c1d17e663a85bd191114fe2b3850e844b0ef4846853f044a015401f814123dd0f061e08dc28a7f08941de80550a7e15f21e0cceb0782376229fc0551cee123424d8852844b17e429f822503fa371a2fcc53f044a33ac1e18dc28b9f09e45d0453f8a7e01ec197805b00ba015419a8db3060236646b082e511fd14fe02a8035077a024408783bd00aa00d40488225093e123424d8d191cee3cfc84680c90ea210242be85931b8637b41df80f6844b01541d2832f039a346429784730a6e153c78082250a7e36622b1c28b0a7f09dc56b41ff862e073429785371b3a01540ff8d1880f333d466e8339065e0a2c03c4317839a148c275407984ee2b3a02ac07900aa0ef479583171b85015602a831700f208840e6852f08e614dc2aa8dad1b8e374429ec673214d14de34b869525dd015602a8cea862f0154675831700f208846f6431780f20f0c23985551b66428c18b451b8d2a1a4c2aa866289eb1a54349919886131c1c1848f990fb6150c2b184610cde199a1e7c26d079d07fe239854f1c1209243a7407980aa08bc0ff8db3092a0cbc19a849b039a148c27584730ad2151c2b58545060601e423b832f0d2613d41c2851b0a6e303c604862d1c3114de3498311186e4b1470c451b8d2630346458c7f0c7a386227ac69109e31a4c36f81c10dc10f965dc8bf917860c3c6194079866a0cbc18181cd0a4613ac24a849b07ca374423b807887cb0f0470186910d261b7c2728dd883ff0f946d9805519e211cc66e8339065e0cd42a38545060633ec14581ff19e913ae34b8695240d115e33a8df887fb14443fc4029804e00a468043f58a9208ba1f2c05522e50b7e02587ea844b370c6fa854f08e507f66f683c319d501e619c832f05161a4c6c98dcd05ce09dc5c18b7d0c5a2e1202ac21f00aa0ef422b817b00f2419c19a832f06020ce434a84950d26126c1fa84790cce19b4337854d051636cc0fe8d931ab63734172884083fb0efc6cc80f703fa015c3e1900b1ad101e622b8055043e08941fa80791b8508960bd8055077a125424d853e83ff0b9c4204079877e36646d98dfd01ee015c339807903fb14443ee4055844a087c0ff82df0b9636d46ce805502f6359202ac6970d26015481182e5201614c40fe83fd1c1107fe16f85cb0d2e1a4c0bd84eb0a6e358402a90231fe207fc8058dbb1b7a09b41f244eb843e3662274c6731b650b7e112821f0faa0b7c6f644738d2e1a540e6852f0a1d115e1128dec87fb09b42e742df8d2e127c19d8495091a073416f852f1f3e36cc18bc5630ce637f216fc31705bd0fd629a85371b250f962a685c6879f1a4c07f43178d2e1a540e6852f0a1e153418b8d8f1b4e19cc2b143179b860b8e02b8db3100237f216fcdc31bea14d42af851104df36643ab80f79be203dc6ec407780ae01da028c05104ea01da100c05d006a087c04841df9352166c4c441ab8a8a154411540778a6e01da0c2c33123e9040648a8f7923b5024e1ad930c81071a4c83f4061894e4482029c7870efe136a018c31123b5009676b90090b9100663a3907c8017460c33f800b00323a241119083254d006633f800b00324a9c1de9183044a4c6433e8ebb1d3a39f415e851b004a1d142e587c302f63972012c1dd20660954719902d1d71006633f8dff0cfe19f400c8ebb004a0ef48278e5d263214842a3866f1cfa07348468f3f0896014c15f8e4f0766191423880310a1d014e17283150ee6014c2e587cc804b4c6433f83bd209e397417285210cde0af428d80250742112c18a80538eea1dcc3f985cb263500c61f28456804b00947a440198cfe380a005c3bd0a42151c33f908500160f3c0308031065e1a5419c86971a8e014c28780191c2e07340e783ff04d236346d582931c22096c13e88508063018400583cf077a413c84293190cfe00c46b68d45210636a40418cfd00be0002041c02719e500c61de800b0062002c1de85470105018600590850cfe01848418e2a80c3421433f9319077a002c8278e231a5619f471b8d2d0cde0b94018802500863d2471440318062148433e854707420e7c1fe83f508ae3eda018c47121b1002e84291832632148433e867f0cde00c4030822501ee002c71b8e2f1c5238d471582bd0a3609540ee87450b961f0c0bd8e22801714841de8061006e0e84225854107da03dc8c182250cde19fc33e93190062002c7478e631d160af428d81de801701848c182250cfe002c0178e7c801714841de8061006e0e842a083ed230619bc33f867d263200c40498ebb089619bc15e907d0e961ddc3fa87250e921c5c3a285cb001605ec750400b80ae002a049d183044a19fc73e40618cde19fc33e85212632460c01890850fc23a240258e33004e41443f0867f210a) (ReplayFast.packedGroup 6 0x37b47018495065e0cd424d817b02fa1024019810d0d820c0412a847b07a2119a2a0c68123a5119e6a78dc31ac236642338dfc8813001c34b83390d22098c20484e58a3a16c2204c48d0936127c70186910d2615042048521006e0e84272916f08bd204e2b490488ff7001c6c482bb1aa5095633f87fa81ef001c6bd825501ed0f1667583c51bb1200612a8df08acb123424d85648ac7158c6ef4253800e094c4008d8084a709541298d209017001c19c8263205a150a400c2591a0d17e62fc8b948ff71a5434991448ff3099c132809d1e5d1fd61b8823d054a3b647d5818d066e17ec011929923ed1fbe1b791b48fd70cc416947e39dd23462063c0bd018d1f86294900e8fbb013463647db884e108c63a47d98272443a18dc31b07011f560908ec282030cfc18681008fa341647648f808f9b0cfc98147c3a3d61eea3d8c60d22811eb6151872a8f231c0c3c6c34300611de631691188eef0a9481c47738c5234ca3b1c6e708091d5e48a8f790e951d3e943827921ed1d3626686c28e970d0c03c47498db610123a3c36920ed1c7e1b791788e2f0dac78047158242064a383c6d10f611bb636d858e8d7b48cc78846378bd64c3a2e7c6fb0d39158e00392ca80030414000455f824202a40c84559869a09640ca4543800e0ce4132453f8d9a101229ec79d0f8114de7bc83808a5f108c26e451186f60a42274c0071cf513861b98d5488ff47743d6845288e704ec6f244598f9245ea206c35b0819115630682d6881f0a941ba919e881b0cfc90c921c85e70a84187863105e50ff676f819287af0a941b4830087a7078c16d419f81be067a1e7c35b0f9d0f2625c839b8df6445218bc6e50d090c2e1b58fa286131fbc38f80ec85c719ec06e417186ea05c216fd28310190a4e26784a284fb12fc1af8f2484df0a9488742259df234ba0ffc1bd0dc9071e0e481cb064d040e39787bd09bd01e61ad838080ef134494d40758bc604847be40738b0e162c147405589fa140c2d94049809200ac03a40518c324c2a026c427084a323a025c3ff0a4a0e6c22c84550d3e414c270842c8053154c80140078096376400384e51c05001e00380551cee00a430986910d260132014c0551cee001c84b86950d220cd484690931f0e0f541e983c908020ffc3378ceb1bda370c6f8802907f9013636f8e02800f015468c8339009a424c2008006809b015473b833520f5012e239804d0aaa15342a9804b00a208946e1826f1be901be2748dfc80b70d447708ad0809b016c02a8e77009a156c7a98dfd09d22c6202dc04b00aa14bc34b869508fe016c7d88b031bea10346e1405b80aa0ce4197805b05161a4c58e8b0315ae16f46fa405b8a5e012c23f804d08e608942a68dc305c6366202bc68716310136025804d07ae37b2026c0551cee42340a0833505ae184c2be8dec80970134239852f00aa1a5c24f833b092a0cbc2468335039a012c6738ce10a6e3e7c2a78cdd060633ec173807880970134239852f044a1a5c34a804b0a96155c7d885551b8e36b46e68dd10ce642247b2404b809a015468c824908e6015c0ff8dc71b26151402587791b99015e026805108e614c4112805500ae362c02d8d131b5a364c01387fb0096200413b8dd10a9a373202dc55b08e614c402a8d19049214bc1128697093e0cec24a848d039a3e7c2a7805b00de36ec16f8d8e80df01bc29e8da680df012c40087791c29015e02a8d19049211cc6e48d9f0a9e012c3bc8e0e809b0e9420f8473009a152c38a404d844a11cc026805700a214c402a869300de15142a68e051b3a362c02d8ff70ff501be028805500de0144239852f00aa089434b8695039a1d5c7078e091b16151c0818e15004e202c29f8af680af0ce41978cdd19e215141458cf5081a150a026c22500ae013466e875719e901362ad83a508e615640288055044a1a4c0268077038e01cc01381031b161af20e3c707263a0c22081c7571a4901de028805500df367c6d18d8b0f1a342a02bc0571b320134239854d00a201dc112806f1a6d01de2ad822500aa016c6c58eb7100236da037c7070b960f3c691405b844a009c149405788e615341128cdd19f6015c4008ce080a311cc2978055039a01bc081805b00a2339a02dc339065e14dc2a78cdd0ac633d2028c0551a32164c19c8267044a14bc239806f00b6040c678851100a2027429886910d260e9413e8cdd0e2e01dc2a6855f04da33ec3ea8791038e3364064906284fb0e9402d806f0206107c29782250d2e1a547d88cf5081a0f6463a405199e21a5c19c8695065e33540288cdd0aae3ec46738cf5051e103c2e7410380aa34642c9833904ce09f4081863684fb015468c85930672099c13e8103081e04344c9410380aa39dc021833509360734081427d80aa34642c9833904ce0c2c13e8dcc8617015468c83cd2556032479f427d8b26015468c833904ce2c0c13e83cd00aa39dc0218335093607342088d3902070164081809d1f823d1c7f58e49023d09f602a8d191e7e0324955827c80b7015468c85930672099c03784730a62010c1128495065e1a4c19a83170a8a151c2a5871707ae150484680c901224a9402d9005035a0c2c3a386ed081f103c2068d428e8f31cc63c8c0721fe2a2238bcce719ea33742c0840d04ee3eec7dc429d88f2199a149cd1d1a1634a49708d0e80df)) (q (ReplayFast.packedGroup 6 0x17dc3a541cf83b6207c0e781d1108220cc0848289051a0de4285484190d6216414a8898905b204439582730d6509de13c82771c79207e416881f011220ca416c1cf039a089c40fc1bd103d204e2b98686901705a481e48038c163b4a400c4cf24951fee3738f188fe312fc26484c719511e2618692608d87195c7b046318cb613c2167c30d24b50b2e04281e5044d0a6630c8ff4843326040efc4251325041e1018f4c81d7077c4924033837a09b41bf8249020e0cdc019836b1f5608f419985fb0a760e1410c82d705a6078c85080eb231a1b0c0e687f51fb60a641e182cb0daa2c3c5758631121d0b2e7ed85b9030e125c199849d03120b2c1678a3915de2c446ae86310e762c7c5a786db16410f0e24b849d08ed0b3e7ed8497093a06241678a2d0c7a11dc5194299803e33e47068dcf078614d43f88fa905310b3e2dc8497093a40fc0a6848112122b0447f42cb93aa26cc4e5903f21fe053424089ce820f00cc1b58fab047a3b5c167810704ca461c0f8803b0a76020c16580c901a23b9c0d988f511b626ac62d89a8859706f411e80331db20b3c1b58ed7020e1584132803b03721e22083c36b070a0864167826105b608f46e2852500661f5c08382cb03661ee2083c09d04c20b6c292869f047a161c08392931bdd1f5e147900f05111e267e3801b0a651d962d686de859f0dac11e82631dba07bc0198ed7059e409476c853301de24323a2c8f1084623ba167c36b047a3714165851304324a4a165cfd300c61c5a10cc23d00660dac10c8f4504370cdc19e421980660dac7d5823d070a00e429d821904ca4b340f881e305961fd419e821b01920b3c404867f02f236c46af8dfb05d223fa167c36b047a0864132803305960cf407586c30436032467182ce8d8701940358288859f08f410c826506d600cc165833d01d646340f8803907b205041d0421b86d608f410c826500660b2c19e818d032e06f496a42198066164c00f8ed906d6065c11e82cf09fa16ac10c82890d86086c0de801a8d870b3c28e817d1a790f464d2842313250b3e1b580330b26007c76b82cf047a371401c8fab0a760e142c381971bd6020c7d8854d0a8a0c2c0828fc70b5a1a1c1e840338672001c019854304c628dc19a800704a70b4c22e82d48067070419a800705a60b5434b83390d2a1a44349836b070a094c019828f05123ec430886de84a70cd400382d50bc60b4c34b86910d260dac1c286df22de46ec30882530e8a06e43614745800e1a5c34a8229244e081c28746c382421a445658f7d1391006e00d801301a91b060aa830f0c620d7c3c445f9957e06822e7cf3f2121172e10f90b68b631a343b4457d891a1cb22bdc24520f115e60db89648acb12cc097819a8ac73b347c0451f8a3e3c6a2aec3b50d8d05b6222816d08f5150632d86550a1d14c62d68d66873712f41cd4513847a144a28ac23d1e46144e1448ee90fc2098a184c3090b7d0ff61a183fd0e95141e3978ecf23f513d67658ec087e314f41f844f1899e1b0a275c4a70996139c902860b262243940208f2889cb1b3c353449f88461256074928e891b3b2c7c0447f899a129c36383b50d91119e095847e88af097c19e44098a8e177428743c5810e01fc01143c18d4e121c24786c71dd60bf21dfd25324d63c642d1850e876b153478c85871ee90cbe32689da857b01941da425b8b0e153c28740719f1e3d7c3124047808e009c0384255822e0b84151872702ad07f68ba87651a4d077633489510cc503de01e8a37074614ac35540a18b1202841f5406f80be41a202bc5151e863e32025c4bd0b9d00ce01c8fe0805f015c0258033000e127c24a848d093635ec6d9851501ee370c0378fe50fae3cf47c68d4f1cc237e415e907d03ba00bc421902d100101be34a84950d26126c337880300dd03de795804a80af00cc02580570bc60cbc00385131af60af47958dc30a6a15746e183bf0ab607f40038d7b01ee077202bcdb31bf2001c6bd8515039e1a5c34a852b1cc2143c6a785310aaa3e34037855c809700cc2ad8e03000e015c11683c1078a36646d98255000e0ce424f833b092a123419a849b1af637e42958e61009641c41698d4f1be209a442182bb04b62ae212ac0070ab608b46758007066a178c16a83c31af6370c01582bd20fa09543a2904f0b9620b46b043c18066156c0038057045a2bda197c4571b650a7638181ff861a476a02bc0330ab6380c003822915ee00dc197833502f60c04003855b0452125434886930936015c14e83c108f2017c04881bf03fd0f0619a8037065e0c0434a848d0d26126c33684fd0781015e2ad806f00ae126c24a847b006e202c2ad80070d2e1a4419a8e6123760b4c2b28e551b66102412984010ac6200473a44098d262aec5668ac3157218f43fd429d892a1a4c24d867b09ea0a7215ec2bd1b650f0672883a084ab0cd419783031b66366456d8dfc806737b401986910d2a380c12a8541000e1a5c19c840908ce0f0428e8265000e36cc6bd880115720af615e8df887831a5434b84670782141c2bc43c18d2a1a5c2338e670d2213ac287880b09ca202c34a869708ce13c41e0908504a62b1a278c54b06720cbc14586930bf237d2233c1db1025102634884f11c050f460e086de84ab001c34b8695066a0b54963868104aa143c2a582270af90956283857a8067) (ReplayFast.packedGroup 6 0xc42278da5110d0c8e41d88b91b0a0c7c25f84db0f7a1cbc0c98121064a4aa40a687c70e061ea43dd87af07160e1c3a184690c520c8c448888524360dd483b8874864722e41c583231b46113c4408da510e11c2645c8389114230fc45a4671917212fc6da8671112a362c18e46719b6a112c45c84bf10760e2c1c38743108e36143dd87bd0f8e0c9418f87af0e5e1c0c23481930e1222041c0921b0ce221bc4248d710c3220ac0448cf68e1336d445c883b1b0a0c9418f88470f8e1c0c3de872f03260e1c1c587bb0f5e11a495481952312112c02887092436226a384c0a90c52053406f831f064a003c002838710e204b41c087230ce61c2418388450a32209c044820919de33947a881109b6b22e41c48d851b6a20e60de88389b6b1b44700438991720e2c1c4883b0d1e060425e878e9b6706c441a4db18bc64c2a6d6c4ab0a1e1a8a6d5c3bb1ed601941d54877855a462a3d5c8a910ee114641d91dd02561cc43d584509b53193c32281ce9b4f04844014da58bc6442a6d1c83b0716119a6d0c4ab0d4d367e1a18155098617e2680c4431c2533ae3498ceb1a02128c2c48f189b3b0a841878f0a9b3316a43554a3782c620022b2c81f0aca04dc0114041808224dc51b881e9b27059c0668d8f82f2207a066c0c1019a008a3c5c6b5076914f6297853d0f1536362f589b29afb13746be86b288a30e2c22840418082398488492da946f28dc96d4147896610f430c814708bd362e1888313110e014443b4d898dd21e4a6c2c38b0712060c25f878e9b070dec7c2483b907606dc41a48b99aca22e261fc8af064712e41c584db1b060c743de8671187d0c761c5838909b60c8c3dd831f063a1212484c9090d350c8e1c5838908fe0c8c192878e81ef12cc07b881f008207141d1852725b5360e1c5838708d23c544234d81a25635f62088b5290a33b3c397917510a241ca6bdc4cb200935de1cb80229ae3003c0048005025a1c8c6b84d6d8aa63fba13ac32d04e935a61bc827488cf17b42334d67868a45ea6b2c1bf1069358609087b3811605fa3a1c38b070e055423587b30e8635726afc37504e9356e39d8f809aab134487246278c1a189a037c55300dd354e25d847e835b342c0d64d5184ba035a6a7c98d0846265a6a3c37104060a2c19890429a8b3b2c4088a889a870dc489d4d3f8ad2078c1328b1f0a1a090430081ce9a7316f469d4d379dce1b9269ac3291dd934ce1bc8f009a5b1b4c3a64c5b8a8e19fc2ba41cd839a316a63fc1cd18fd15760e6855c95ff073457f4b11839a2c42361c1cd0d850f160e683c484b7073412d4541839a15021dac1cd07690efe0e683be84eb073413a47f5839a1fd23fcc1cd0ff1031e0e680c6805307340144d2b839a4852694c1cd257934960e692689a4707346d04d21839a49f268fc1cd239d2e160e68b8482d707340b54d1d839a3faa689c1cd1cc92f0e0e68bc2970707345c14d0f839a360a686c1cd23c1342e0e68e689a0f073484a4657839a195a680c1cd1ee90bf60e682fc99fb073469f4cfb839a343209fc1cd027d33e60e6915a8177073405d4cf5839a43e2402c1cd1009212e0e690028a1f07347bf41cf839a143a011c023039b212c0e681ce99e712ec2128f210d3533c63258d9499d70cb424b86c899bb204476584c919ba0682673cf212229338e77990f299c33b2c40891c919bb441c5a84cd983ce078266ac4af0d550bee02e80350a5a13a217ac2fb05ea0cf2669c113009e1baa379c04f012a1bca654c2ab225d01260358408803300640244c8f8c8e0ab4182400b8d0a002c3454c7f831602ec19b451586b612f47a0421b86e2458411e8289041e145463c8c7f0435322e73b826a98ff0dc48b0823d0512083c28a8c790176062c19e4c7986e21a543498f230d2e08f41448efb1f6114561b882ab055a02ec28a4c5b86e208f4144820f0d22316c05d818b23e1316e3488371047a0cdc7aa8514986f0c4c23f4c0f82560ff2606c32908a91f762678c0c8f0b0cfc3c24457800e115a236c35f08d91f6e3ed87dc8ef312f43bc418586520612606c169248d30262b88e4a980f001c69a4409800e3cb20e9c1d30811200e255880282db13440b649f9895e4c0219cc32b06710fee2bc89f8865f1b4c19740a187f602825fcc5a51af91ade35b8664978715546ed4bb9830e3e525c2d25108091e16186878485830d241604b8386e2354213fc69304fd0e766d2839c96fb0ccc8984b218a3a469258fc51d25390ce619c8e6c9623133c7b4857b0a812bfe26785410d8d1576267836f0da215743834adb8c163eba567c6cd00892b0e8f58780906704ec7bb838d205a207a39fc36f0daa0a4229bcd19212111fe29b84da84ef0aac0ad8ea684eb1b3c23f41db8b5a1cfa0e8c2771c8e09d474641cd83a207341318833021a076c4254ac18d220cf255fc37906792ae6082826293ab27548bd4a8999a62d4a519c2a11f9d17be35486ab0d021b9a27dc5ef0bce13ea428c5e310a128b60bc847c93b704848eb49d58f023b2c4088858939f0c344d9c3451aee3b9222cc3450626116434d4933a15224267878846913346741c0446d82aa11b2435c34310a521665a991bf2255214e25f8381231e1e043c380a91d961dfc0d184dd01be107c088485182424c42421c1a301be0442420c4bd0d65207e259819a8a17))) (q (q (ReplayFast.packedGroup 6 0x11cc80892f30dc616dc26d8ebb0f763eb440889af16a223da45dc8bb004524164969231127d0a1614281af0a6203f2142d0111bca12c40c384d7050a019448281af026e04bc372802307ce2de4017902b187f39843424b7980ca3e2c06884b1030e098c0038e7720563c1a482d01101be06bc239890189ae1b8c2db8ebb1f5a25dc94388f6850b37940bc901101be061c0d7817d08fa03f411e8905000e39dc6b785a512023d6414292769203079c31492f3045e074c22b835312021f2a482c23d01a2098a480cecb1022068c35888fa91fb244c47e8901120a240c2de842525b124de3068ee6873b24dc1ce4ae9800e4372572c0a7229e0fa46d4456d86ca2de22b3c5670ada073a45cc6450cf622e20d6c3770359247615890089183458c5fc48bd872a36a245dcfbf1f390be611e82f8916b134407988b51a1522e63fe92da8bc3110c2f048b5888a4302459c0bf115f0f14456c84902fd22a6765881123922d440a6862908fa3c5c42c489b8272207c05f8fc90196008c26b886f1136228637391429137204476585a319f2084c42c4873847a3b74448917f10e522560b48ffe9123078c03e913e9117194c443c16922590f361e6817e83ff0cfc0ff410194c60404539484982ce2122442c1791107066c0ebc0bf03ad22060c3823d06e21e5c3738d17228621f62d4862290f3029c2b2487585562b02439c0bf004500364088b511d963b0485492591ace174428b91c5001921c61aa8d5290df1b9c68b4853a2b2300a427c30d0be226ca3a8c43d09521d42426c42709b121260ae8022908b12ec297444992620d8c4b880e9089120fe131826b0a3a42f2224c93112f625bc22489708d5f18a4357828c90771fac87482da9073078c76e826b0d3e39aa08cc4b302311bde101923e8d8b08446eb42eba4d60bf2161c2fd0d8907661b8927b1071075e0658022829f0d1c408912b0a723b2c31a91c505d6053c16181d703b21bda41cc565060a032c1558022905712cc09c860d26124b4c40f4119906a0de40c3869120ea1b344158d17228617f430480551a1e375c310811905624b7c40f482b8d9a345c9058d130bfa20aa41bc203257120d6366926b077e494c415cd0f0c921b12413c1570e531ca400847fd8b52168c0e745f78bee1e3214ec7c7067e0a722eec34523aa45ea17bc2f70bba46e23fbc34903291fce3428ae50d151f0600d8fc08f573bf4936479982c2208c326912c8f2b12fc3cc46f78dee1e523d0c4dd1e1e1eda3ccc4bb152908ee11d877a8f2f1a547aa4017802e0e82002c00519a51bce00286f289f7001427d41fd800a07f2008c00500211be600286f88dd70014375400d800a00323bdc0050ef51e5600287988e8700143cb46f7800a1bda377c0050ddd1cf62dc905683bb37140ee4723a0122ba492682b08e233bdc3de470d854a2d3a0b8c20302e2037c7b844498b7a108c3d042ef8e761cf4193877105dd106e25e842307b63e0407485bd0835005e00b84488e131bec8664675884616f496c444f8f7a1cbc767844e8ce3037c8a6463f8f6e17ce787852e8abb0d9c34781831d962044175872a89f30a9482144f3868a4314762803088a31cb4403844f8ab22b421f7c367231e247496743c7865640e21c5c0050bd6013c7718f7d101a044c093870102ae349c73c872687131cec40a8b51239218a40a68746870f154c6d540059b660012191c72d0f76201c69383ef09b9001641f88b9000a3612007c08902210016346800511790026802817f00de11e2002c323000a10f42558009001e133c18e85270d4e180c18f84f10c6233aa18fc3b504b611da18ec4ab1e3100261c488c1063a0d64191800500120c7c1c58ecb0f02486c01887dd070d0e2e45c883b063e0c8c2678359000a3b040a6900521ca197c1c5831300de214c41a438b887a12ac41d83870f1a1e0c39781930242117c30c8878870f12ac14c886e863f1b3445d431d86460014255800f0aba226a007c38911810026255838910760d0c1a480090da20a6443e400989560a64438400591720024002831f1b09002645c83251b09001641d88b9097e136c3de872f032604843e387032552053427c8323033a063c6b285f3038618fc36688bb000a2244018921b110a21d41ba9196800b22e425f8005063a226a002c89b117212fc41d84db0f7a1ea41c5844f0cea178c228872f032604843e387030f821e541918461001e002400283870062055c394870d0a320f1c2798883221621ca279c7bd0e5e1eec76584f28c7f0e2442785f5811205fa2f9c3890da220e227cc8b91c023612279c19d117220ec0c78d6506fe3b0476181c309db05346b043b98c1a442a191c32311720e246c287090bea112c41d88b91b0a0c7c25f84db0f7a1cbc0c98121064a4aa40a687bb0f5e0c8c34c838909f200141c584f309da0e1c3a184690c5218fc3fb87fd0fe61c442f9867111160c1c4268519106e0824105808919ca1ecc1dc46718c1637da2fac83b1172361418f84bf09b61ef439781930f521eec3d783230d320e2427c838b09e60e1c3d5874308d218fc3fb87230fe617d48ee88af0ce222b22fac4f9001e00141c584ed025a17d422747ab87121c2645a88b30ce31b347004323917212fc41d838b0ce2361426d831f0f7a1f1c39787a90e06064c0908db50e120c8c3d588951152) (ReplayFast.packedGroup 6 0x6bc267818708fa11ec10b8f2b0762110c22282b11d523aac72c8e810d760bb46f9884c8333192c0d784cf0912122c0cc88af08ee059c0ae884920ca3efc6f980fd014d032e32584cf002a004c09b80cb0aca066c2448477076e3ce428284fd0c4a1a1a426c96112b624bc47587c581d24a1a3b1d0090a811aee34986bb00491c3e27e850109fe0ac47c8464f89ae1ba421a93151d55191625f928c842f06bc32584cf0d26061c457847b229e220c221844503ae066c09b80231f7e029c10b80fd0d960cf4143880b214917ce2f9847c8c6b410448e85c88c3f090413345f39b2a42741d54557842e03f436585c30ffa3ba2278c16702ba075c6c744498b463e2496d43f1810614ea1e8c58d249d01ae32a865b0ffa34a4035900883b3133c27886c906524a120a3d1910fb214ac7fc410189761c22013c027179e31942f88c4a804f3f9c5e885e9178d00364d5800d004e2b6c0068027028e25d448a87c70e06269c9188952804f009c25e84d713120f440138975001a04044c481af089220ac0c7827b047a0fc40b4903b10160dc40ec8557191e02fc237c7fd04cd1126259864f11720efa1e8c3d109b90fc61fd88f507e2254a13dc9930cea24f2080c975001a135c48a87c70e0606bc13d8101032e220448289150f8e1c0c3dd881120b22534918899482030f3c48a82dd0c5e04044aa83f1867e11c213dc1af12ea0f3c48a87bb001a12cc26b813910de09ec1f882a505a6460445043f1801a23ac4b0889b0fa224ba13dc62f134d065e4b39231128904be1ed83f0801b009c097827b001a263c4c2842708de25644d889a1035e4bcc673400d84f604bc0068027032e06bc23784bd0892263447c895713060cfc42687bb08e235144b491eb12811126224856da07614f6795880a88931124427447186b61eec7f987c688930d141ad84bd122a11fc2248963073625120cbc4bd04f604bc01384d712f225b44a3896f0696109c26e87bd1d9e0a14772843d0bc6412c13d84bd004e25bc097896d084e13743de8ecf050a10f400684ad12f2251c1a58ee50bc6117c34e859322ca065c774856c889347143dd427b804e003409791a9073904be0068027025e12b40a291a9035e04ec7d7819b25e6178c05480bf109209ec29e90a908e22034224898e8a7b263429e899688e342a4403881125ca18a41e6847c84f725e44a3896f12e20d2c2f98ee4825f009c09789b1131e26840d792f304f6256488a880d08931dfc297899884f704bc01381af11f63f24238899901d2250c4398912825f00340138249035e1124322835b116604bc4c688f912ae0cfc13d8381061a25a44888169225a25043e8899684f712f43c3877f0ec504be32288b306b612f426b812f04f60c5c2f190a9100e203466b8ecb10221dfc8f58b530d661c3c26e427b91de23c42f987c4825f1914459812f109e0d141ad84bd0c3e23f480082e90c6a18ec85492590702415c28b87810b023b2c2ae8b53039209ec04b823a91fb257c4b1894512c217cc88a484f91e623ac42788e8916718a4329812e8f8b23cc88a88e88c8b12f44b78285101a1dfc2978970889312f400680270892191482a88830912121c457814d0c3e263447c89971a121eec297461f8c3e23d2322c1391fba12f43148da925ca090440a881b1d9e1dfc322898d0ec714bc4cb46459f9204e485492590bc6164c7d388b304cd11260068027030e23b43228d070891191601386450c52415444188af029a23b44b7895b12e2108c13e456d92de25c42b68931084634e2322c4bd12de256c4b883610f8a14ba30fc4d723921cec76790a906fb178c18b428592e625e488a8946845b12ec4cc412f8f9e0f3c1b0895a801b009c097846f09ae1b8c23081af25e60df426d87bb0f7a1f1c76588111d9e1c0c142876316a24724314814d009e0034322822d1f5a16dc75d422d830e04e488582a5060e05fc3ec82d3252a0bea006c811225625dc00689ac825f04bc256814502763ebc295819b017e21241168fdf0c3e415489781d6845b0514256813b033602fc116412f835e4bcc26b86e309b61eec3de8ecb10223b3c142876316a24724314814d20aa22bc44185b7025d220e09c8fc9110522be2448ffc8ec725ec4d889af08522682322d15912b6024c4b445fd92aa44544ce45198b22073a238c97b131e2664211928e825f04bc75d446f828a43ec7d7437da5e6136c3dd87bd1d963b3c142928716a625ea142c8f311da23dc21488f8845b3f244574215878a05fa097cfad135a25541cd899c80d70cc46a5402789ae03446f28285004e3b9c03587630bfa182429880ff026e04bc5fc88bb0762073a035cee7080a3794373867b1459009e26b86e50492063c1f680d1035e40442398de502fa05e410a8285026e04bc45d806b075e009c1d884b1030e30fc322822d0b4a3ba2116c47108de191446081cf0a421a2c296822d11f9009e26b86e31202387c72e8e33004e146404a8ced016d085606882851bca135c0d78137025e22ec0bc817d202211f40368555125a40ec32285a5042a3ba437285550c8a40446f29129030e0df480481cf0a42398434542159bca05e423e85550c8a169481d912901a22de4372821496f308f41028e7704d116962d585a5039d085681d8555030e0df410a900910963892496cde509ae06bc0bc847d0c52)) (q (ReplayFast.packedGroup 6 0x1ad45fc8d28804b0dec34981630be61e4c01286e881f703ec0e1406b80d6002426b8077028e070a04ec98f08462662035c09d09ae10c403580cb1d5601dc00484d70386058c7e484d1035a04f41bb8f8510ca08f46e286e90dce08ac043c08702fd08ae0b1864f0be6122424c86b50cb61ff42c88d2880d7027400484d700ee09ec03580cb1d5501ae0e181631f9213444328fd50dd21b9c8a38d83004a195432d87fd24063f1c11586a10c2e01ac6dc82cd1a9908ae90186ab091211e41d78fbf04cd00960b18d95115e11f482a854f203e009411586aa84f71bc403b409d89ae002403b81c302c63f24268809d047a0ddc0d68f85027a434c951409d89ae002403b809d131209ec4d5409da2e2070c43286930a22192c6c184b51b2a027468785c1116a04f47ee41038d6a040a217c43d08ee01a48024029895210f40e1818909a2230421e814102c63fb482680291aa910666c1879301ba49349018d24879b459c0479066828f10f40a081631fda051c6aa43c586b60d5453b43b18906136a16fc54908f903ee6c1809da40649343258d9502c6010423e90550a9e03ec7df901f013a099a115c2cd1fa105b62578d2882072fe42a0407792ea002426b81c31326040c0b6843d04560e3416f87bd0e5e3b0c0908163079a01da16fc4bb0a5e2622142c4bb07b6108c20c422b8012236a0b6c0090206264c25d8953050a05b411587bd05831cbc8ee899a845712ec26d416d867e237446c83b10626136c23f87bd0f7e0c841ad835906aa0d5c3b586fd11c2231446788cb058a19e42698d832136197c079828703aa156c0b683c50456231a142c00909ae070c14285110012264c4a988db13364774396872f10221e0c0ff89ab12ca4164405893d04062432142c00903b109a66878b10832f48b465641038012135c081896d128e23444b88425097613743de81970d7e070a0cbc72f23ba25cc767834910f225e41608507095210bc79f8e7282e71bac38941038432002426b845b0012040c29e834312a605cc07b88f709ba0c4c3e687bd0f8e11fc47d872f0e060d548ee85650fba23ca0b9c9530012040c29e84d709a2065c0b18173087a12ac6aa90050c9e154c6c1919b241a1b9c35341738012137c3de87c70e5e1c0c8ee8269133a05cc91889a0832f0b7c25d84dd0f7a1f1c1428703087a07fc3278d832336065c4b542df932a265c16f8ee28a7b233446288dd11ae0cfc18984bb08fe1f341aa88e1119e05ce0b9884a820700242bb8953110221e408184bb09ba1ef43e3872f0e0647740ff853d11e5040e0818990910315dc26b8881097613743de87c70e06070c0ff872f23ba14f421e916512d228dc8ea874b12d514f629e8962910323c44cb922d132210f48b2896103fe1e1c3bf8a3709ba12f44cc4577919a231446b84bb09ba1f1c38181ff119e14f6329919b0a7a15da43ececd25fd21e630588031eee3b9c85d4873819e0032437c47b08ee059c832484f989e2f4c8ee8a0a909b2fdc65d91dd1451212e32f85f28d7f10cc0b181891d561b9c37491471b0617cc32786550cb6197c24487fd0bbe1aac804884a8d77122422186a710fa3c62327c16309a23fb46b684788c6b454c2f6c5750a46089a288c6cd0a2115de0d3847c8aaf00ec7e3410382064772278c4dd09171ef43e387030bb9112639d8ecb0f02177210bc21713410be6067922319150a163978ecf050a0be446f899f23ba255a1d8c8cd0bda2372176c8d123ba251a134c97311b226743c68962842f23844ac922d136107664a9899b11b648b44d441998c9619ec69b41458c123662020c64b0be5003645d80c30045002600684cf008210f425681450276066c05f88490011051e037817e8197264c211898880830034020919306ea3e0c32f84cf2136032c0c384d70dd211240a385c9047a1e5c0e787fd19b2468c96d414782d2153c23e40f7897e12ec47840d39d020b9474940418082404407b84d7001a0104808843101961ba40cc814701a6220c00983af00fe0f6429083a281a7076432d8fc9035e133c0c38489091611e41d781d7042e08f489a808303e209a40699140842f075c07e82170d920cac053917f0045085e6a0901f0c3d076682a88af1105051e7e4813902ce075c0bd81d9042e11d435f83d9028e15da10bc4cf07621b1a0ccc2170083032c00680410332112417686550cb61ff442592da85db13c425981af099e415423d914f088611140eb82ed0aae21e20ccc0cb035e0662020c0cb035e01040cc45fd8d2608f455f456592b625144758967073b0d6497f4199833212fc26d87bd0f8e3b3c381828506b20be44d692ff12ad0be62fe8fad215104de01181d7026d0bb60eb8fbf026f04dc0cd4217a022032c327419991da213c47c40cb801a032c81d81691016085c107820913b9032e006864b09ae06640658433086241546f28179042d066632584cf22e204e47e490111fba06640b3888303ae122423b839d075a073c12082ec833304e4325847d1f2e085a065c00d0c96032c82a821702ba075c27881af099e1a4c0c381791bca066c2448477075a066411e83791ed2170419e870f0b5e4264134868705f215cc0fb42f9847a005407c82f90a6506660cc86cb07630cac176d09304c5066631a901f1ce1032e00680cb03320bb40b3815d11090bb610c800d0c96) (q (ReplayFast.packedGroup 6 0x135c21a805f20ce41940bd80d48027004c28f8f1d0196135c21885af01ee00241ec854b04423c9c03381b9003611f40bf84dd107e20e431481210f761ef43688ecb0e5e00940c992d706324b9c4ac451f80260024117856b044e078c0f281e72402135c218838300c62194849876301fe1b7c44084ab02f20714099851f08fa1aac931916d08ad1d8e267847708f215040b38d490ec526165dc88848ec7046c3b148658026480443240d593063a4c7548e5905d224ba009c9850012135c4cf8013073e2c840f380d504d5267e115898d9e7e08c24c2cf3f044d260e7428e40928b152c3fe48f191e2115a496d26f0f8200cc2ef491d82f605f403e912f00192286450847c920b09047b648ad86d21e5a439c47502fd1c3e11e8fcd056211ec24e833c8be7040c3f7401d9fa60c2c2a88033047a007436f8efb0eca3bf477392171dd2099431187a324aa081406185cb027e22b200ec30b1fa60dac00e820f17b60ab415588730a2500761b58fd3061617cc2a8823d003a169422185331e2e059c48045f3847a4954482401d9fa60c2c2a885f300660dac11e8ee904ca033c0618849120a14cc78b81f7003a240424e870e920b08f477f82051a1e48dc0064901899e1ad424048f1a1720ac2330c2110cc1155e11e855691830a1c18348bb8b26337a45cd2850e8d0a4e3498292916b14748f24885a03e2212459c4cf213520261ec85211011198633083069143110c33246bf8dbe16b491186be91371fac76e48858c3e172234bc1ab0dbe3b9c2d6922300521a5c33080fb0a1d0fd606780c3109205fc09f8885075e0fd2442d0e508fa01b42678555241a1a52441c4ab0ffa1aac2c8850e910312ac21e845f0d3e21941ec856b0a1e48341208fa50b21219678e9021045d052e21e811b204211da009c01303ca052c118854b044d14360b480850a1906ae267909b0cbe06ac425c0290d2d06ae0f292230356407a41dc16702ba1bc40f2800c8f9b0cc412083050cb2073a378c231044e15ac7934697860e1a5c18246bf8dbe173477346a183ce08c234bc2ab041200322a3c1e310750a662678383046208bc69e81e70fa6040c10683c305310fd678e83f48a0b0c1c1828221219d03560dc801b005e0e0c0a585050cfe1a5c2a385450a960f0c3f782cb044e443436f80d504ba2b0401082b08d2f06e41c1922b046234f47e280d504ba0084936467f9e560fd228fc3af00d9143603e867e8907488c061884902fe120c94081e31a7a44342868f1d0a3e11f2241c0cf001a0874113800704ba120a34acee70dbd052e793814a87eb0fd40a5467f82fa32a400645ed837248820a5c5ed045d00e60dc816902fe00e48148fcb0042078c0a54679844e148c7c94445888a3efc16645579dd2155c132429985321202292c52508b517ce34a85a50a85018e24e829880b3018c02c822e8bc3079411445df847a43bc77445d98a7a0dac11e85731dfe023c118822f000e0a1c103806317f23c140e78da9067a1764343453d86d600cc11e873f1fa60c2c2a884091dfa3bec2e287d70a261a5c13280cf018607dc4248205011e13a60bf8483001910261858fd30aa20dac019823d0db61cfc296801b1dfa3bec2e287d70d2e337c132803b081213a43d1853c8b8f2abc56889c08b5f06cc0044577897a12fc558445d892643921ffc573011e08c40f3822f1a7a48ac36d873f01fe0ffc78e92c10ca605a44098c8f02fe117431243ff87b210c42008bf907fe36a4133847d20aa05747df4565893a0b322adc0330e7e15b415890991dfa1a1c7b3871683c305740bf4073847a1e8c185836b006600bc36d852d0a7a15bc7b3807303c114f69158fc501aa0cf40109099247114b61b5823d1dd20bd4039c0730b5d126e13582630b4a0cc42f0448383163cda22dd0bf04d510660f18e6b1db9100e307839e843b3c7410e847c871f3c1c7128573216a14b46d442f584ce14a41314175a01a171c2d2861e81f3083c0ba903c802b08f407c8fc1002a098c13390ed0a5216bc2c3913a859b126c2ef833c8533110c2ef9009039d09ee6d49263201105be0b78fbf05e908ae78e867f0a962bc423e41a986960d24504419987b603a42014009801225d20a3c0e90c8901fe2688163035901de255829880d7133c2d185a9010615047b4402982ea05bc006402591ae232c7c088c48013002426b81c3004a01dc11e81631f9213440d681ef248a01aa012c06b004a051c26b800900ee00a40e1816309a2219407f8bf903321b9c202822b083211e4221827b0cc2169433080ff17f23f2403f81a925320e3a13dc6290afe09ea03fc16323360b348ca807f00d9106626b800900ee01ac0148025028e03fc5fc81990dce08ac202862910ca070c2a983af071e16ac78d827a871f3f2416681a924063f447df81f11b8a073a166cf85001a033c7384199833236a430885210d1509ee1e78ebb134226bc2f489b0828f135c00481c302c601dc26b8fed08fa110c0a386e701fe2fe411583ad071e073a115c4d7042b086498b41479fda110c0b1847d126e1b9434286890c2215240e780fb81fe2fe2012c4d7001201dc03581c301f60dec6c181631f92219401286550cb616940a3822b08320904133826501862ba410a422b8dd21ad45fc816c828f195432d85a509ae360c03b82190866193c75584890dd2) (ReplayFast.packedGroup 6 0xe02061c7910f8d01ce97c8a0880cf10a4787884480b302ec76e403f930e166c490402992de108c4b8401da2e218440e7401b83f200fc01d881e802b279c0d48b2e802743540ca40098012004c1b583850012004c1b5823d09ae06cc019801b02d20054014801d1eae017c36f8765242e3b9c1018eff225a1fe402c80d518b60e34311405f899e426c32f88c0805305a433081b903660dac07c8c8f0ada169429e87b91dd100560098009003605a433081b9006606cc1b5823d09ae00a407d8797002a1b7c3fe8ee90aae09948d987a3007647ca00ac1b9006606cc1b586db01f2194c00a84088073097447940298012004c00d81b902d200cc0d9836b099e1b443ee909b0cbe2f6c07b80cb225a0ab426e892d0a261ef4054872f0052349c01c401b8026002426b805f0036019c01981b306d608f436f8765003a1a4490b8ee91eae1fe48d9807302ce3bf424b870e80cf06e401981b30db6019c93781d9087a030c0c684971e0a21240328478818706cc0338f5724de06e4019836b047a01cc2d5827b018646cc13185df08ae17642ad40c39dfa036c158866b08ed01ce1b5823d1dd2150c3d591b280cf06e4019836b047a3f4c185853d1df63bf42a8802f0b4a144c17c8265018607dc2e58849040a13a200dc05f0012004c01981b306d608f426b81b90862032c00d86df00ce155c9378f570f82269c34f833704c62b041588efd0e2e346c751406786d63f4c1858efb1dfa403c2898cdf0205006e01981b306d608f436d801b0aae3d5c3e0833705ea23c4131401b8db60dac11e852d0a7a006c039853280bf0024368873f002606cc1b5823d09ae017c00e926f00ce063424e83371e0a21248d980651201019e00481b31eae06e4267801300660dac11e82cd0bfa498c23d909902f241340ec405f8026017c07d85fc80bf002400980330da206e40d980f70e7e032c26e87bd1d9e019c02f84cf0296037c7ab870524c63eca0a5c009002600cc36881b909ae06cc07b873f019613743de8ecf00ce017c21884cf1fa61ad4802814d029609f47a5896680bf032c004801306d608f426b84b500be0d7c32280df1fa614b47b9816f1176007a0b7c2cd0525040e1b5823d1dd2150c91a926c81f7007c45d8336819f405c3de406791ee23a434d88f880c723dc8ac88ea80bf23f44b44025927e03a44ca4013921a00248a880090026482402f806303660e14195836f004a101492a806703c60e349718fc90afe41540064067880a00240dc838d03b1018e02f80090026482439f838f070a0db407d802480bf002400984d7070a0dbc10c843301fe24f472182791d61009647a893d1356264c20d8988802700248a8801300be1434009802500be466c07b800906d2135c0d580630eca488c4258629127a136c8db87bb1332123447d406386d215cc329823103ca212a02fc025011e004c012800909ae017c03180ff17f20ffc3b286df071a019c0f1816d041a1bc2033cee722aa3c74793920d2155018e1c18f1d099e36bc3e98299041a15c4110816f0be5017e00980250012135c1c19201044e08bc00381e703c615ac031805f0dbe3b9c90683cb107611f202fc383099e1b4408187ef110a407c4c283f509050096009800909ae009402f850d06d2082c03380cf0ca61a5c35f40cf9096033c0f282312102126a033c3690355017e0128067004a004c26b805f02ea08ac2a590810d2905d602f80250026135c1188d3d03ce079410e8175043210cc4c98965127a26ac4d389530b7a0c3c74a41758dbe3b9c2a8917d02ea0fd47c4421d9e3a03fc5fc8da92156003401088490439017e0048383004a3c7400984d70e7e133c3688daf0fa60a641068575163e22d41fa80d103b100e63fb89568053233446f8ce711b1009600980250a1a089c11781e703ca316c0148306804b135c0048013004a00e407f8433043205ec02f40398706133c01c84fd22a6196c11485e10fde078c2a783c300fa11143b140398e7e00e411485750b56488c1328331123900e6267838303ce078c081806310de1fba012c0090706009410c893d01fe135c2198982804b133c117873f0c69004e2d780fd0072023c01c80090026135c21a9315004a082c10f822302de22cc13086df134e0c6434f8ea286330994135823f0bd909862b68012804b16bc98a8013004a18a432f84df0f76204447a8b511355035632c923e80730024009836909ae03541058319007208c42b8857302de22cc36f81690f9a09942c987fd003e1e5a0b7c9050b9100e6104820b06d2001c0f381e522da05bc3e688ad067a073c155802307d2029c130859100721f7407f4319802603541058009131a0c641d7856d0ae90ebe004801306d214740b48505127a18a48db89aa86330da439f865f0aea14740b4850484bb23a48ee88c481ab0024009836909ae089c11781e701aa48042b5831901fe1b7c1d7846f04ba09840b48cdf115a073c01c845d0b2111be28f8659039e1ff430f43af845e15ac11381e503ce0da41d7916d08de097413088ad007206e4271888288df147c23a86590f9a11ba28fd23f20de11ba18cc65f0049035662d802582d20c1a009c5af01fa004c012806780ba05ec10e40258026023c00984d7086a4c54012817b00ce03fc02f40d39e7e33fc132406788fa1ad402fc9831cb2034c4974025a62a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fac18683fd079608720fdc4c903f6331a010c60d1122016401083d28a773f2402c402180420412289c35b036206dc5b48aa9143e02cc26492fb0e5a3b2c8e481a3029a037c8fc83ef184107ee0fd83110e790f1e0d8806b07072aa45d587d119490c6e19883c685d715bc35041f18d9a16ba041c23d04ca3ba41bc86931f5607c429d85c30b82020c2478d28858f0d2416342618d9a0982165c08905d50976101828305960972175cd3f1a7907b6326927b011242bc1018283044e0ac46a180ef03da008a165c0f101de0b2c0114059847a016212dc47d115e096c78c4185a012197467c4105826204f4011406b98b201ac0d881b7143e0bec6658aa9194a131c2898bab030a30841bc8693199204141758beb1f562c4c448838285d70d0c186922d043a0bac658814d100232f2082c10505e106160d88aa919920de41ac86930fea2fac2ab8cc70c9a0c6c8ea8b130e760612289cca519923e0476587810e763b3c92c85dd0b2624ec5f543cb829a435a18fc64d06f208f464783051a1e0aac1e5431b86f20d641a18381231e08743c080a9029a3b2c64781a301be144c88842fb96d20894664406b80d631620d2c14d01be11ec35a911080d7182466581b106362aa4652806b0d9a01141668cb117d647743968ecb1f022eac000913d1842406c65e406b83622aa465284c70d22331c0d2837900020414610823d06b20d0c3488381231e08742f087830152053465e872f1dd20bd4267806b0b462fac2a091dd200a32c20d2ccc7155232945d58f8101d21cec765872f0f024b3c76180a90242188458985f317d60c4c8ee86311962308425582a1034a3c643538cbd0b4616a4301850f099e0bec18f4631a3ba32c42558b131e321a9c04485a30b52180c3618fb10ea608ba310c3430bbe0c4c589854717d50b36366858f0c1a168c16686848b5f0de441a8487226a1b1c2e082cc863f0c7c3184105847a2f2c58a8fab00b3224402c4001847a0de40e6810501e2000477482f50f2e1ff468782111a650c6e0d885af16d22aa46528d2f0e5a3b2c7c08bab0636331c89e826124ad0c6e697872d1d963e045d58379098e0d640d0814d0346037c399879d016618846108d5d197a499c58985c115fe115c6588d9d06362fac6048c828c4347e4589461f9a1e44d22d7c1b10d9a2da45548ca5198e02cc69785af06b2131c8c7872d06f20c447658b1302e23082304c1b7143d0986893864d0c42124424385c30b8209840e786090d061a8a2fcc313251517de2d78b688be7078c44d45ed96fe2eb452785e186220baa2efd17b07020d5c52745d98872119a07cc0f90259072e0e481cb0e5516be5d5829518b110862f5834b19c51076231841c83df07bc01143f38eb6004218dc3db08420fca178d2411acd07ee26483590c5e0c44698911901be205c40e828d0ee21c0c0fd831b05e116ae1a89117219a04a44038ecb10222d4c07083b280eb078c76e841900ea1faa2bacd450e590ece8718574857b0af41d944fb868a09b418681ff13aa1e040fd8ecb0aba1e145a980970c761bd427d455f97fa48c22a3c8390abe151a2cdc30d05d515d68e48b5316a2044c072862f104d156e31785f6857b0af42ad4571847a0dc443a455b8a9e3cac14641fd822607f22abc5eb0626088a2a1c6d3227914f63258d2c8a5b05346bd452b86aa06a2271c68f06ca46dc3be86330c72138a292c243004505d60ba8a008a3f16e46a1451d852a291a286c593220100ee01d853a8a0b0a94804850486df0dbc0b891d083db07b4687450788462852114c6930d9a18342c7926b0b4608a206dc42301b51416152837521ce33e432e820b1e9908fe121840882d70a941b98189158208fc804816a89d7178c85444e986620b5a271c75b0e851286767834521521a742f18593094224ec4e544b5923634bc468449b84061abc857449783c610642af82da82d7183480391cb19fa05ac83b4483945626e223bc4b90976328a237c451068a40042ae824f15a10cee683833b0fe9079e0f3803088bb1b6c88f438b9dc6201c76591c907162d4a22bc527063911161a0833f122d10d625d84bd188d067e09381230de50616101912d060605340cf818488130dc47da43ff81de0fd60788022811b080c046920087e30de426791350b822bfc36386550b861a4411e806b0ffa33648f4406b86f208f47d5806b091e007c19b8593018a0994355853b03e21814687406b86f208f40358ee904ca03140f883f0828f051c505432386a20c8a1e5c0bb05e90f16213842318ed0f0e1a78708878316f42128d3a875f26a43db8924871f12ec789852e870b12ec25e8a9c8707078c05d90870a4a10621b6c3fb1a5e2cda195c9ff1a5e2cf218cc42719110c3e47080b312550c2e7c08cae85f710f435d42eb86be367a166c6cd05d50ac61b886f6855b05746c9402b86d23ed200cc02b0031087e10f82fa85331b64275429386b20f1213dc00913450986323887684bb08f43d1404999b60122083c371020d01c6295807084570d4428342298d9a0f02111c343113108761ac85f8841b0d5c1ad835914a507e61ab835914a1079e76290c283b303a48c441ab868a11fa0d4c34308fd05d66978b4082df33e4353414b987a108c62141479a5e2d32081c4bb152d03e6392801081ef12ec25f8a7a81b70d8c0a340d58e16) (ReplayFast.packedGroup 6 0x29445d88547097e082c26d87bb0f7a3b2c3978631036e21a45c58b97176627bc1ac92871d823b0c96780b1015a43dc69780050ebe4612105c4d70a8e1b9c25f84af0d521a9c2d08cf917162ebc5d9835909b645643dd8b8119ba082c56b4547a32612fc26d87c70e0618c40db8b8b175e2e043c689ee841302242a38497221a34f4104860512891a5606481108d0712ec0d4466b86d21dda32ec34d0e29195e257845c84831a4c0c48d9704821c8a32ac3a71d350e1e1c3883d1b2918ee3de8846889f113c26d463180123fea315c1eb256504d60d881348c4b16f4621462194562ffa09ac1b3026a25d2304c1a70e3916ee25d84e3884a13620b5c72f22ea04847b7411586ca1a3c11a834d0302211c87b91b700961eec3de87c70b7618f42cc872b0e5e071c2718115032504d60d8816a823b1c7409a811d209917be983878c8bbf12f425d8a168b930a545b64563895e16b42ef4505814e3472114c29513c505ae49e8953045205ac2828562845b12f411645058012268c25c81af0312136c3dd87c710221c0c4d38779121a236c4d5878d06f614144b244a18c5a1f3a114c1af02d626a41a283571fd209ec25c8228879b10f40b18d55079a3fb2114c9a70e12211c3de81ab1d9e0c4485490170942178c98588d882d724f42e4856312a605ac114835704f625944d5863d0f9d17b60c48373054a1384803900919f917264a9856304f606bc4d4857d11b51716309925d26161a2c34282a923b115f606788468ac70dfc7fd422986f608a2289c4cf1be6192c31844fb86c643c2128c68d08a2016c128918e8707056c7a7431ba0823b6c3124209a2ee078c78c86a50ac22094243848f0c0a402436486c70a9a073a0a7c691039a3b640788c7e804308240a78021019216b477481b10705082601082090636053c20286d118b10c6e0de8c5c804306f401042098362158c0a7831b036e082449b80c90b5a3b9c2028f771dd2178c3668cb3155628842898bee8637158c1048aa90c120d0c0a780c90b5a3ba418d8c23194e2eb427d8bed210e2c5218dc343029e10141bf86e7019216b477483ed1ba6092418d8b9f10ce2dfc2f684c706221e342be821d0f021e0c0a68ecb0e5e068c07185c517464b3c0c98129000a40d22e2c4cf0b550c6e1a1814f019216b4774831b210e2c5427d8ca48637053c06485ad1dd20c6a2d5cb852009158e0d88563029e082420286cd1995158e2b18cc6854722cc8c987dd0545158e30482091552053c202866f06fe1b9c0008bab029e1014337837f0dce00042d680c90636421c589431b8686329427d831317d50a8e8aa8f890b9108261bf8020818f3b2c18d8cdd16a6082406f80c71f3a008a08bc11706ce132487986b102ae18ac15187268abf205439d8a88855702047b1426981de457211cc2ab026643d211bcd110461053e0a781bd18b1089e84792dd1a1d054e21e8395099e2c4413486550c61053e32b85631842089c66585ab192e12bc5b4837f036e287c0a78beb0bbe43fc2d085a7197a054c1888cc7162618346d491710d0e15a40e7415396d2089c2b18c21036e287c665835b0682476c8c78781049a15720a7c55f198e0c345198cbd09920d0445b91db043a1e043c1815310221574397876b16a208e411b91dd029e369c65845638362158c1138ccb1552171427c8b128b8b2aa42d58c970ac6089c6658b6917d618841898b13198e49cc0449169095e0dfc6a385c50b4217ba310c1b7143e0d043108cc709920dc41ad87ff20ae08743c087830b72053466e872f0af6323c10891dd039e27e46584621899210349189057043a32f43c087830b72053476588110e5e2d4c5a891dd01be18a4658863b08f9089e2b18b69068216ac64b82271842195c257865d036e287c3ff82c3198e1e043c18ecb0e5e357465e816d0c422fac6ce8cb0844f195c2d58c970ac632941618cc716d20d042638b130a46089c5f5814d06260872323c6471b4216842d386031a1e1b0a32ec30d06222fac1238cc68caf06c455445638ac62eaa2efd3090ff5148e25782a50a461aac8e685df020d148e1bc86170a45191e6b58da11b5a18542e186c28c773bbc1c68f2a8c6b13249094631871a21ba0b6c16d0b42169c13485410c0a34020b6c4af0d5635ac0b686170b862c42310c715087a12bc22f83950c0609a22fbc125104d148e30285f71a1e3d342bd821119f10cce4fc84af0d2217042e1878b1a1e3484287843f1f861ae466a83330751089e0448203225a08bc11385230bef12bc3c5857b0cad0b0e366920b1a26140c2e182c28bbf16842d386568b5f169c0b645ab86fe0fb4010457d833a2e9c27d8c9e803712cc891801a8ac70a545b44513859e47745bf857d182d13ee2b185de89e70ca41e3c33105521f5a129c2431a3907ee561838080d71a3c0c188110e562d4431582548043325c62c81b1155206dc035802103f6094c124823d116e332450f8b13068a48f461083ef200202a434e90731dba165427d8bea85f70164098911284a70bec50f41fb80d61ab401086e50bee07ec58981b7143e33245d58cd70aea42a492c8d270bc6164c0548e251e7e09aa0fdcb13099206dc50f88b719922eac663845909e616ac5f58c211962078c15282528043316458981b7036201ac04483c70a2609745548a1f184213241a181fb0042)) (q (ReplayFast.packedGroup 6 0x2a5c2de8ab0892f10945454495801223444bc82251235105e1a884bf231219ac954432392360f0c4b942e1852a4a1c07483630e9e2d6a104c363097e462426d92a901d21ef45008c45111e1cbc86a81fc80eb08241698135082e268c6288aa306ae060c25f8075192a1254661868d068a0a545b081b7143a0c8c7658d45202e068c7608cc50f0609c40a6840f0ffe1cac1708c1e892b18340db8a1d06860a545b082cd198a15d40ca8b0f0152106203ac495198606dc50e829516c2032403a8b0e892b24dc14a8b60891b06dc4d1441784120b4c09a86970a3a1a7c20b85a7091a09ec24a84970fb6022c357849f9606108c57d4497897e4a3c26e80e90f7a405c6564495941e141c24a8a14891b04d416982090a3a105c34b85a7091a1a7a12ac2550e55123625f8229052a17245aa8b59091a0c8a20dc507141d105e34b869f0c1a105c35c86bf0836127c3e88575092e2c0a24fcc9b093e32ba20dca0f144e106c50a46bf8d3e183420b829516b21f445b746b9836e20ac7f4469f951e1a7c2d389c1052a291c5578a97019e211234fca8f052a291c1668ab10cea2a5a28ec13505a6082434b851d0d7e45c4361869f0de21ae458d89d11606405c6ad46b981120b2c35c8d3d0a961692378c4bf052a2d64363d14b1f011b0e26b86f103851afe09a86bf05a5169e0db869e85bf03a44c942ad8c1a33542d385a11b5245c40e782ad05be1a1a28ec6970d7e27043618aaf0a3a0a5452380c900ea28d228ec0090a391b0e49b84108d7f06dc34b869f80123fa234bc6bf150117de7c08c428ac7201c4068ecb0e0206841e59174882f1b3420b42098bee0b4c0db8563097e0d8c34f8c51143a3304458834304121a5c661420986c612fc26d874f052a1ef46628b0f04122d8234fc2d30ac617dc0db86c70d860d8c25f86f7250e0a540748cad0d3e2d6237bca25144606ac0498311144e464c1fd46c78ac60b4c2fb81b70de21b1a37ac1570e4e1bbc4449193117d1bc63788363097e4a1c26d874f052a03a43de8caf16062d64104c72f04111bc63e28a148d8f158c361c2d30d7f0d8c352d18901d2310a2b1c135154604d416985f7036e135c2b186e915020d5c55689c1155e024c5588f8314e20c443c6822325221e0c3c385e3153e1cbc3bf843d22ea04848268683951e211454b4563826a0b4c2fb81b70d4a0d5c2088aad13820d0c2b18a8f152e0d5c25d867508fe2ac4188919314e1158e26b80c90b5a3b9c2b1908705462a5c51786828d4b04d454046a1951615862128a968823147454042d380922dda063c34306b212fc26d83ef250e11fc95487bd01ce038c188872f05a60652059d15923922d4c027854680931a8402481350166031c20885610d4a06dc34f89ee8d5f15cc69e46a584f61a9442382a50d3e1ef476790a90bc643ac4654561818e04d402480b30822294c25e8561036e17ec4db4561897a0d142fd804b11c626dc2c985610fb110465269149172224c40db89ed22ae44ac80b873b0f7a2d4c26e84111711031e1058049026a02cc5288b8b018e06dc35f86af17011afe207814d1d821cec38689ee8d5f0d6435792ad17511abe32586ae8d73022488646af85ba0d6425f92a90356053417482e508fa3c7474346a584f60d649548155125d031e13d83590d4902ce357820b009204d405980c6862b0d641a284bf03061a3442381ab25521eec3de815502a23b3c18a90a924b21dd42f2824f0f59031e5c583591ff6031c5d486b9108e0a943de872f1d9e42a492c85e321d62c942ac89ee818f12fc7e481b713de014c3ff8b2506b208942288bb3172e3b2c8e28ad71d822e04044814d018e1aee09e817e8d5f04d452840b394a23fec5c5835901662ea4352c6b90c4f4aec20740b3971606dc8c98359068a12fc0c1868d164a27bc5c0845100a61ffc7658ec105c21cac127824d2039012610581350d4a02cc0248bb087df0d6425f87bb0f7a3b2c39783ee82e705cc14b4049859a06dc52884bf171601244f78bb30c4e0ee409086311d85189e5c090ff1751012625f82cd036e24dc02489ef06862ecc5cb8b8108e214bc5d043ef9d82068c1f78ec2816704d410586af14a202cc5d843efa59e04a409286f281672e2c31386bf175227bc35d8049164a2e5c5c08bb301660fba024c60d054a40ec329880b23960b5402486868d77183466a85a70b421aea35fc9ef06b2211c35c87bd07721cbc3ea46bba2e236a434381cf0ad22b5a313c3590c1a1b34313841717521ae6954815517011abe0db86a5826a3d6c7fd820b10562502351c6131fb20aa46c891a919d242440218acf238e20cc81680551e664bda105c20b0d4306f449e420b84162eba34fc4bf0bf7033c26d420b826a082c52884bf0bf621a45c589ef06b20d1434bc7cb0e123b2c76081a30cd707f4318c72f1f3507f602781fd032517ee0db893c8bef09ec7fd420b826a082c5288bb1037a1c7c2fb84bf09b61eec76589430cd6239a2fbc71f175e06e403b81bd097e136c3de872f0f763b2c230800912860d9c8ac87cf16a64724314804f029a1d1c4f58b7b10c2151c59140f9805a03e22a3c34d25f602ac169c193005a17da105c1350416294449e81b717162ea44f78359108e4aa43de814d0e5e2b5c761808921ad027e15281870272207c4a882d30bf6027c6a8420b826a) (ReplayFast.packedGroup 6 0x37040f483ab02f207d410a86e901ba343c30385db20d613a482692eb1a3a0364053421583d20eac0bc815f09ae362409e81df1b820ddc0c48f1b20d60b6c2748d1d0dd2037441e8215180e0a2210ac4d7042a0f6484984010de107d600c81e9075605e40d981df09ae362409e8dc106ee0bfc8d884e90baa343c14641e981e603d408292a2827b0a940b0911d07564a8c07981048123058475382870dd20372043d0610cd1015e152827e803306bc04382570366135c00c817d027a094c04382a520b6006409e81611d4e42b478f866f223a05f410884e1031219ec10f867d006e02441de8e991d3a39f475a8e4f0a6a015a09ec2a520b605f40b08ea70422138409e82db006a20bc03f9036827b0a940b08ea7042213848238131806e01fa00cc087054a058488e8257003242b44d1817f026204f408281ad1a16090c24980a7015207a44234019810e0a940b08ea70422416c27082570366135c37181df02fe198c8238141027a14040fa8e991c3e397475d8e7d00320ef41d041df82c61aec03f4087810e095c0ef81b304ae0e920efc5b509ae032c21880eb1d5d021e04382570366077c11882e684a70b6c68a86e50d1508c626b83a51c4a08520efc08705ce184c0ef808f010a17320efc1b3010e0b9c309825709ae077c12982310d0215cc10a425386ee06240038f3105a20cf4129817e83bf096c4d186130bc6135c37281df0a9a0e444bf425b82c601fc09e825a880f30745158cba874b135c37242e785ce11dc26d85c913450b9e0b1807f027a00dc0bf408785ce095c0d98377010e41ac03f866708ee1414817838d2562422c30481eb080e110c1d2846984321372221c02300fa1dc2203c2210ebd01fe7e4807e879b40bc68e802300fa459a1d2c6f1015207a639187bc810f095c173808708ee199c0d989a30bc6135c37184db0f761ef44088ecf080e3af431686c31361021e1bb84d102c63e147e483cd00fe15fc94a813d010a07a40438fef0902110c30e91c104610b9e173825703660e94234850588ee199c4d184d70dc6160426d8ebb1d7a1eec40884070bd218b44d8446982823dba203c9af1456259a1d2c2e706ee058c7c28fc900fe04f40bf8087254a0b6a173c2e7074a0e3438e43a58bc6095c94a83a5134615342c043a586ee13440b18f851f9201fc09e80871fde1bda12bc69104ae0a940b0911d1ac63a9c1218211020a1cf212bc2570c1a243483583a501b2101c06583a504ae18342fe89a3121a41ac26b843108d215cc34386bf0745101e81787550282497430481ad25d60cc428243a584ae183448684fd19aa16841d2856b04310e960d982570c1a17f44d184b909ba24348358cd5080e135c1d2843308d30af44c08e9b074e264a1d2c7bd0e5e1eec3d7808f0ae61a1c7138629074a3dac234817f0872048446c8ec312e5101e81787550c1206b420386f11a3915ae83585fd06ee062404785730eee15ac343813102b238e22fec4d102c63f240d6813d23be0b6a0a3c1471881177e515877912cd17263dd88110e7d16064ce896322b226822a6c8470872417225ac4b512dd0d8655e8abb13921e3456442e789be1eec408890f1226430c47f42578366135c37382571346243417384d7019610c475542e7895e1a9c30284fd0d5216840e7820709ae1534173836104310b9e3338eb31d063a5c17385808a9b181427e85a1039e10cc1b0c08f0ad501b60be806d0209095e26881631f9206b409e825704b702140bf4257836613447e48163035a04f41bb8f8509ae1b9c348818904b6032c21880d91bd2379c71885fd1b8a0cf414f854d0bbe172426e830f119e1eec34b8361049a095c395454d9d2e262c2a691951b96152c75986731d59153672d88fe84b713447e48163035a04f426b86e7095e13f435486a70b42181467c85fd06ee3cd40b1825b232a11f212dc28b0a9a096a2fec331238605fa2c0c9670c5a25aa1e3c69306f23eac06483c7066e17f21e3c23d019202f41c3826705ea0f1c01143e38306136c3dd8ecb0f7a0d9c87b87cf16a647240e385810a7218cc232877b0f1e105404c83e28ee705343b9478b89762902109c9f325d22cc2036c21300d902f612180ef07ce02f405343c781e20f1a3c2c4b90f291df65b78b3722b22daa2d7cab114e2456455644ff8b86196c3f744fd89fa13fc2d74777845e15ac10281cf0046090c6e24775a3ae1ef238acc7d084a328223bc4bd08ed18263048d0a8c23184438a4771840a08ba3b2c5cb0221163e366858e8e2b1c5468780dc8ec7081c2b4822e85030a045c1475f851a0a242a283388eb70cc49638e0a8e2b1844300867b0e291d4e0f58d0e8a4b14cc29283312395149629285328c570cc4315833883bf135c1de81df262d1c8e397872311b51d0e19882a91a1e0a2a39fc8ff1456244a39ec37703120a0467c82d68ad7081c2b5822e8e674ad46ca47258422411a38ec4d70e391c8e69392fb12511c7648589028e2b343c6ca470f850e417c6e5470b840e3b4237bc8a108f10e1e11e8f3a80d301a41c346f184863e72361d0732152282a35fc50109fa19b235cc6d10f691abe2b982308d3f06f44d1469793ae45644f2466b81b6264a2e4ca13142245644fa457580ea06f42ba45a7944e1f4450a457585a615d416fc36305be46222bac075026a14760de88f48a0f))) (q (q (ReplayFast.packedGroup 6 0x21472f91ab0c0a0cac01a82111bfe375a01ac2a5223a0dc418182770c522bd401183cf006a3b4451c432b8d2204f415291ab1cbe0dc413f8169105e05fa0b6c125002e021c081816d14e2464c291816f0603211c551416f8f7a1cbc6978a8e82db005c5568355062206a4681878502da2a3a092c017010e040c0928391074212f426d87bb0f7a1ebc3978d2f02de23cc0de8a7c82df005c19584bd06e20a9426b83a5037a1b9c53c86a9095e16840b7821106024b240a6913714fd0e961b8890d04a609fc4d143a1802e2ac21c8c103010e005c09285ae86572a0c0de88f6824b005c0d58a80822f0a941b8910b1ffe1c9418040878206049404381170656093c1a084bf144e09161fd847109b5045e04381250206091408b424f8d2204f41dc42458c1a12fc26d92870f761ef406f872f25d234bc090845505b613a419482a9051e0a2491987e119aa326a08bc087024a0d641a084bf03060acc26d928708fe4aa43dd87bd01be053402788110e5e4bec12681050d1e11c48f5872b022e309a082cccf163a0c448fc8c2a810f021c50281bd11b502ce4088ecb246621641218245040e081467c810509d1021e0438c49037a266a043c1250206021c30684bf09b61eec3de872f25d234bc090845509d20ca405981bd2466318a059c9750cae2622043c125002e021c4d381bd18bd021e04381bd18c60d9c8ac84a1049d021e25f84db0f7a1cbc3dd88111d9626ac41880870165093e25f84db0f7a1cbc1a6818323124aa40278547049e227a10ac37104fd04960818247024a0854195c359068212fc26d928725521f1c06f814d0e06288c4e891f900620fea10ac1030356049450181250206091c25f84db0f7a1cbc10a81bd140904960818247065604941ac84bf09b64a1c95487c701be05343818cb5160e1e348fc8c1a824b0cac0818359069a091c25f84db250e4aa43dd87bd0f8e037c027814d1d961ebc397870325f64ba469780af015604840928391074200c46ae8cc102da32621d0c14d0d5a0e841d28c951822094c57d43a58a4617d457543a188c21bd21c8c90d134e47e43c689648657040c1958390848f0de4366860d048e0b0c2c784870d9241143454391872206f46244391835625ca195c379097e040c19581bd07221b3430682470586163c703848702961b2426e8d0f0f7a14a4397865d05b50e4625f84db0f7a1cbc3dd8ecb02060cac0de83910742281c62985231aba30021d0c7bd0e5e34bc0de8c3d18a2148c2368bfe87231ef43978d2f065606f40b68c3c865712fc318837925d234bc09082150d9a183412382c30b1e381c16d848712de14a467d4215835612d44bb816d0a46268c236895a83571b448e841038206085408181ab13c50c8e2b78d56835706ac081826d05660c8c094c35906a21a3425f818309b64a1c95487bd0e5e3b3c0e38193032a07f4772869d07de04a404a8517089a00142d887df07c20f6c2cf4323820624940de8b4683572db4081c0170356270400b81ab0646040c22743238356005c5574317897e136c3de87bb03064aa48c481c70e56013c1f942559186093e34781c6835706ac51281ab135232dc0de824f18c212fc26d87c70e061eec76592871d82037c0a68ccd16361e348fc8c28849f12fc26d87bd0e5e4bec1a687bb049e093466891eb0aba30a2127c4bf09b61ef439792e902421eec765801d049e3b040a68cc3081e3574614424f837a12fc26d87bb0f5e3b2c0c18c4518aa10e46ae8c03081e053423592a9256e0c94209878e803b45c43258df30b861704687801d23821a1a0d5c4bf09b61ef476787bb1d96060c159868d069e4bf434e832311b60c5c50c81bd0cde17945028359250e06ac7608315049e013c12a4323897e113a18bca230e12286217fc08b062e158c88d42e78a2e0f8a168c01709ae1b7c143d1d1038509fe10192c884b712fc26d87bd03061a341a88709038e105a12bca43136a292c52483510f161c22129c2a5020e1dcc55b423f9236232449189271042031a118c7c70e060d82110c0cb043f0e3410c41e99d9e05ac2f181e8842b005c52341f594fa28f41e18a8283d341cc97e89b483bf178c7b741dd86be4ab20e9c155043904f6152911d010a0412098cd0f06f21a4c8b686c5051902461958c14810f23d487989aa810b063411f407f86520a2a00cc977064625e200bc1b106ee006400b879900ae01fc07980f5020a0b6c27480851a2a1a1c34586490d6a172c1454085802e00640f4807f80ae1e641bb83ab02be05e416d84e90a66167414782890b82088417e868680af18043084017835e006409e8d9b0366135c81380f3010e041402b8091011e021403f8d1d1a160f34812811f23560b5c2eb8016812303cc6cd83770e1e470c8128743006a185c16d4087827a04c400c813d1b3603cc08284d70366362404391af010a370468e8d0b079a111c78d866909d24182043c1b3003204f46cd80f3020a135c6c480911b8220bc16d87eb0baa021a048c1b30032135c1528090827b06bc00c81f5027a077c0f483ab02b2057c0bc821503a636542e185c119f21cf416d82a90ea5074e1d581791b8246f40e981dd20d61c2c67c41dd82be05641bb81891a3a2f0c12181dc83a7134c1bb915303a61cf210ac3ab06ee149430b86051a1e1cca0fac4d7036600646c4813d03be) (ReplayFast.packedGroup 6 0x112c03b81090262279c5638b1b021a27440efc359097e11440e7c20709e904360a08737101e077c85441099f9205041528371223a05a444a86611ede05fc32c861b021a02040848339039e008c147858d014d04c6159803500fa06dc0de8077087a12fc0a0844b168e31841a78131100e2034765870117fe28141af821f8342081e765868d0306068c0e581fc82634bf43db85e3209a30f2066c03500fa06f425f81410112033407781c902fe053409840ef854a080c141911d24ca008c07782430f45072625f84db03371eec7658bff1aba31420a4c1bd028218643da91c71652052484584e90dce0ca415482a703d6343c3eb826907e9033603e8089006a12fc0a0821502fe05340668131a2963b02066c07d037a00d403b80a109ae1ba421e84bf028213745a38c61069e0334826814a819b178c30d86071dca201c76581a123920d7c60284cf0c3d028625f87bb1d963b040d0835f17fd01f601a8131006a01f430981412216135c01a807d0a6e02444d187bb1d9635744b2409182821d442e78573011e3d4c0bf847508620f6203ec90d012200d403e80cd02ae081c7d780a10bc60534760873b1d9e42a44d440cd806a0504486807d019a1eec765819b02ae01f20cdcec1029a02844d18d5d0af102866c884ad028210f4050817f011e36fa066c0cd000e397a03ec07d121a024401a801709ae072436f86e90336081e42389a28393005c26b82868337066c0e485b480fb005c26b88550f763b2c4868091097e005c26b807d09f2081c1b781c2840f135c36f91d118c501f63dd8ecb121a12fc01a8141040e25941af8d5d0342268c0a6843d099e05fc23d8479011e01f432d83b6840f024416841c98d2610f4267819b0b26007c1d4419b828213fc0cd81c921160b5c97581eb0552343c28c41c986f2186c3038d0f039e0a2c8648591040a3c320cdc62b0c0e13a2048c03501221a8c01a890d165218640a084e90122091c6c883290372471c3da801709ae1b9c11391b282874c140e14091806a005c26b813110aa0242098c13109bd024648680350c32422c0a084e916520ca415481eb00ee268c02891c70f763b2c6ae80910b42073c103921118561ae44ad4091806a01dc4d187bb1d9635743de872f0c3205042748b290652014404886b90969024691980908263087c035c0cb09bd00d601a81b700d5041e53a8ab514562a92035c01700d623d2066c2a50506021488e8143004503060ee8c04813f0d64956406b806a06dc01a806b0182027c0e489a3031e0d64954815507f5030609c8187054a0dc4140910a813f135c00b803500d6027c0db80cd1f9204e47d084b101420302066c4bf019613743de8ecf075e2622060d01903360ca419880c1019a21248c6817e81433f2409c8fa10962066c06080cd109204c204fc139096641d440f81b70c1a1ec422a930909d20ca415485290142027c15691ad0fad027e26a8b7c80d700d40db823f04a601ac01a8139121a041c127406b847e0d64122806b097e00d404f84db25521ef476781b7029a24344d18155106e2cec59a84291671027e11f824500d600d40db809f13460d649548155123108fe01a81b704a608fa083c2a5250a041a129c24500d600d40c781b71346027c25f825309b5027e0db809e84a71eec7658d5d07f5027e291809e848b01ac01a9193039209140db824f868212fc26d87c70e0615e401889a6848f07ac8a04245806a06dc492423f897e00d40dc8018839300d40db8157837225d2098c07d02fd045e25f84db0f8604c2081c85318c901ae0358035031e06dc4868103022e13e4098c341097e091208bc359068212fc94392a908fe037c082c14d0209040e0dc81b718c613e44ad915918bd01ae01a81b7121a2dbc27c877c806b005c01a806b148d02ce04490c6810f032c26e407f86ce1282035c03513c612fc08184db0f761ef4765872f00d61834127807f250e3b0476180df029a048422a82db09d20ca414782890aa2172c0bf407f820601ac12784bf09b61eec01a807f166e3b2c6ae869f168901fe081806b048e12fc26d87bb006a2d1c0de845d0db6195c06c8489090e38cc684830f16ad01ae25f84db0f7a1cbc01a810300fe4a1c76180df024201ac04382a5223a442c72f91ab0c0a04c2043c7c70e061eec7658035010e2cdc3c68d5d16c5021e01a826d06fe118411f87c70e061ef43978ec302421eec7658ec1029a17d41b0406b868612fc26d87c70e0645ec3de872f1d864b3c0169287012a1eec7658ec1022604840a6804f06b20acc043806b08c2045c3be406b82ae1c9c37781c910be01ac42d408786861f1c381878d08e22dc203fc4bf09b61eec3d78035020601fc04380b3054a0dc481c8b5f169a2d9c0de8253121902ce05992ed169902ce0de836b121a268c05981dd1679021e0818035097e136c3dd807f010e09fc97a8103006a01fc25f84db0f7606f41b5890d016624aa13fc2a506e209fc81c8acc810f2d245b881bd06d602cc486407f806a040c0d58b46806b005c04389c1010e040c01a8017049e091c13b8a8f00fe2a9c26d87bb10222a8c5588a2b14e109de697872f156205b63de891480ff45c430684fd19aa16840e78da90d0e15142b4854b0eb601fc8d341258a3a2a0201ac12506fe005c04381030d22135c0b686e70b5e0a941b8813d2216)) (q (ReplayFast.packedGroup 6 0x6403e862700fa00d400e82b3002e01242ba84b909b60b843de8b4b0e1a276201ac01d0566005c2ba884706d20a943dd87bd20722dcc38689e88057490c00c401d80320acc00b85750092007409c81b9036e0ee408e401d8056007400c82b3002e15d401a804880a31884505403586c612e48c492a909b603a40aa87bd0e5e0a5450292e902420ee45fd402b8566005c0248363231203a44ef82b3002e15d425c84db0f7a1cbc02483632552055400e8019166e0ee40908ec3168d00761598019002e15d4230845d091e121c32b86db0dda183434886850d161484822870700aa16cc284858b005619b200cc01d0566005c09a801900920a5454081bd0566005c09a801911e9007601a801980a20074159801700920d8c00c85750972136c95487bd02aa3b3c05081b702120a544bc895b1b624bf2084c919123624a4275930a81430acc00b85750972136c3de872f00920d8c95481510f76462407280e101d2014400e80190896028408440f9a1aa081c97492fb113a03e2084c3630566277c86a82070326065442e80f881430a541044051837a0acc00b85750972136c3de8ecf00920d8c8c480e9003206e400e844b00a24c2c2f180a125fa265a050c9291192208420b405186c64aa40aa8969021220a420b401d8566006400e81b70142014400b804906c6112c2ba84b908c2462426d92a901c21eec3de81551d961cbc092829513e6084c97d80af0225049600c805100f904761b192a902aa256c14a8918814306f400ec2b30032014400b8049003a15d200cc2b3002e15d425c81350032049408e812d026202840db88e482630acc00b81350aea12e400c8125023a06e4096c9bd138626d41e189c4824b00641598017026a012408e8125025a06dc4dd8295136904b6092811d0566005c09a92a0824b0acc00b8575026a047400c80490372270c42387bb1022438c38f89c6823b0acc00b8019024a06dc08e804906c64624074812d052a2802096c2b3002e006409281b700920d8c8c480e913bd04961598017009204741b1918901d2248414a8970823b06f41598017009200640dc8363231203a446b410986c64aa40aa88ce814307d454240198566005c09a80a1009210440de8018819b18cc18b40a18566024400b801900920d8c0de82950d490246159801700920d8c8c480e916b101f615980170aea01241b192a902aa46240748b328033063c15980170aea12e409a807d003202441a688f711e61c2447c40918566005c09a8256803301f415980170aea12e4024836301220a94050884725521ef40a6872f25d20a5409088b90031028642387bd1246249c899892881230d8c42392a90f7a0554767896912c6432c4b3407d8566005c09a88f5031e0acc00b813509ae070c048807d0566005c02483630aea118442392a90f7a053439783d70e8e1c7c97485550242411c88540918566005c02483630aea249c250892b0e3e3fea03ec2b3002e15d409a8049003a23d201ac2b3002e04d4523401d86c64ab48c480e912c1005e00b807d003a0424050401d806a033429b909103d6050430992eb09d2005c26b818f0286007409281bd025a03bc0988177023a173c2b98e251ea61b942da82fd0c86343c2c8401d803a02420a1c5370282014403b814308aa04b409892be819b01f400b80a1036e03344e04109836e2702066c0350142033408480ef029206dc03e8017155e07a43de8300819b01f400b8aad02d6052405080cd00fa005c0db8a710f1a1e0c3978ecf0ab2171a0b5c149019a00d405081b700fa050400b8a4b148205ac0778109148a211c0f487bc82d712ec1a19289147607248ed89b3087a1e1c2f1904d0efe14bc51f4149819a00d40288077238e1ed430c84ab0d2202841bf814109ae05240b541c9948a4a2451d84b90a550496066837f002e3d72066c07d002e0492050c07d002e23d203ec035002e135c25f807d019a184c29b812d02f603bc0a68763026202847608ecb0f7600740bb811d0b9e13742b9841f1bc1007630981bd028201dc3a8801d0b9e1b9471240a1806a01f40668537026204b40778613037a005c0508177023a12fc0cd814b09b904c60a0861309d203c4102828906524972050c537025a053425f813101421372098c7510295042610a8108825b02248b3410d900e20347658701043d033603e81b7019a274401a82b300fa06dc0668131025a072402881cf13ce112c1138231021a077a118c8471985089e4f387bd0e5e077c58d41cf93c6279c1ac84bf0566050422582271ede178c1188ee5021a073c4034231908e2d92113c9e70f761ef4765872f1d8208fc56541c9825a04c406682b3006a01f40db844b044e279c11881c90f021e0c765872f048a0fec6ae8a1c848b077c6148ccd0bc2330a118c12d056600d403e81b7044e279c09880cd037a12fc2258b6d229608c4760810d047e211c4f0423f86b212fc10387ca844f04c4066803500fa06f40a084d70d2212ac30c87b5238e05ae0b586e68393274458c878d15d505ae1bc845f1a32149c248849d087e4a7c16c8d0f0d9646f417b85b31a6a02f41cb80f1204904b625f84db006a01f40de81b7019a04b40288b470f7a3b3c63092fd0bc605ac502412d826201f40de81c88227068c0d0804f022604b439086eb10fe05544494131819a0acc01a807d036e) (ReplayFast.packedGroup 6 0x479a089c0f3008103e62d389ee807f1eec3e38ecb0e063b040ff814d007d03ce03280728083010400a801314c201bc03e868281d721145474041802a038400a804100de03ac54f922d01462ab41618aae81d72a7c8ee872d0e5e20443c181ff070a28d4558849b14e103862088a5081b303645a191dd164d036669792e9187604ac5e2405f80be2cb2052c359097e0fb403281a9250e136c9548313061a1ef4027872f23aa3b0c96791dd024e048c04a80a510ae05ca052c295183632dc65a8261174901f63de872f23ba2a7a037c015138101961ac84bf067e4aa423f814d061a00fa020c01314c100fe00c89d123f20fea01bd27b06e20e0c0114015836603840d781b109ae00fc00a8431019616d40758ea4802b00fc0d880d9002a134c34980410312135c2558431159e00dc1c9811300ca03cc03e8d0b034e03746ca8fbd0472110415784a307d6140c35b806f254501a60ba8c3880cb134c089837b1b06409c1d580691a3a0f641219153014e4bac1f4850e806f01040328037087a193a01bc015008200fc25581b1159e019403e8d9501ea03cc09f80a5006e3f8c685839f05063702052d2a300c901f6269869303120f442518441087e342c1cc8d0e80cb00fc0d880cb002a004c6c183ab13460584034806b0f8e1c0c032403f8366010400a803f01f2360a01fc0e1002600fc00a804109ae04541bd84d30d2601f41d580f301ea04fc0528fdf1a1a0b8a08ac4a909a636546c48d0d072e044c22f8395087e343a089c13302f206b201fc1b11ff600542698041007e0eac07a80f3027e029430a86031a1e15ec28783971a163ef41989060807f00fc00a869309a6062402084a91a5605846e091bd02be056401584991a46155421f8d0f034e0a32070c1b11ff50296254845f08820e5c0d6407d8312046c19e8243072e3472032c07d09ae10cc74d83a700c901f64b8894d03fe2582032c96d129207fc4ae403f802a365402081b106663fea015c4a909460f9c6bb40158366044c020802b0362268c0d78065002600542688163200a18a4070807d1a9e00a41ad92e5102a2044767869d007e108c48f894b11aa06048ea921f04a101f60898041005606c44d181af00ca13440b190050c52038486f849512dd019602084ab005606c44d1843d09a2058c23c90050aa618a40d7811301c212f4009811d00ca46848cd811506a60ddc90680290d62117c222807d13b62052032c4d102c640140c4843d08f212ac348902b0aa6193c03280a507d614241c986650472008a08ec43d22ca032c9898964822706cc08940f9887a03e2089c041036200ac4d181131ff504560b191a106a64b9a089c43d06ee3e1407cc38d0c9d03860d889aa812325e402a896880f30d1c347835b1ef601e2015c1af036602440d880cb0972236c26e802b0f7a25943978161096a4b3c07c90df0c5203847fd40f9861e263a072c8e1119a234420688dc815f25d420689a6813747e45634091836206cc7fd8041036202444b2816104720e5c68591f9121902460d881b3005700ac4d5805512e901ce00989f080bf34bc5ef4041835e02bc04881b1002603940d98d8300e6017c04d80a301f201044bb40f98366360c00980f912ed017e03981b101ca02446c1801300be04d402091dd0e5e1e0c0518109821224fa051d1dd0e5e1ef4051410986ae0a5497f892680bf01cc07281b10122360c00980f900bd028e1d8846680bf0d0c0b1802b23ba1cc4397876d0f0607fc02f838106420b1c4b380a3121d017e189805f12cd028e32f912c8083058c1bd85110c9633c40208fed01460c6c2b28813104503e61bd87991be6192c05185651fd903960d889a3108e1ef4397801311b647744a94091812202be0d8899a812306c404881b312e9026e0d98013128d0246039818103620d0c048813523ba04ac39687310e5e20443b687830f7a07fc42389a302c602bc34784bd06b64b9491884dd108218a429c8fed086e12142c2840b12c20dcc182829f0e56026c13985bf0fce1fa43ac87a5049619042e882c8815f0dfc961409180e606c40578161012200ac8ee872d10224b9431480e1a25a2432048c01301221cbc3de822d09b502be057802b23ba1cbc0b640af802602443978783015e03360ff896a815f004c4ac4091a3ba256203ec8c9052a232a039c1b111b501565158ec503fd00d6186831313f500ae0098952803308a44f7401794563142009c2b3002e00ac0098135003100ae0de82b3002e004c00ec13511e9006620880488027024400c82b3002604e400e801700920d8c2ba84b92552136c0aa87bd1d9e0a540db897912b6369497e40198372004e0158013006a0acc00b804906c600642ba9189255203a40a68155081e0a545fd402b8056004e01a801d0566005c024857500aa01f416e84b909b61ef476782950026282450580730d1a0d3c050c04b0b320f8a009c4b909b60a543de8ecf0e5e1eec1b192a902a2462407280e1046a435400980f9015e0284634868d20e6179418b40a186c64aa40a8918901c21a3c06691b680fb0acc00b85750092007401a805506c64aa40aa8295180a27cc08a8c0280ab007400b805506d20a9415985750972136c3dd87bd207206f4470870d1361015601a801d0566005c02483630aea4aa40aa81bd12d2233c08a896a806b0acc00b804906c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f407b811f1352254c4d1866f025a266c09d84b1002a3fec48681530c9a42bc93d927882a712fc1a0857912fa0c3410e414786b212fc1a0847f25524a1c14a830d029a037c488894123f225a2096c3c90629023e0478236823f01f407b80110026135c372895313563fec08f813b071a10cc10c8d111ce6393415d8e96823f03dc070807d002226a44cd85f1222a273c40391eb0af103de07b807d05863fea07bc01100fa03840c78ffb022e26aa070c07d01b3005447a408d884a339a03ec1b7002101a65e481dd176d014e6348c4f245a2f4a01fcbd3006f0d9c8c4401986ce0d8c5c8401180a6060400c801101be005400980f700fa00dc0a5864509ba1c14192836706be1eec3de81470f3e1cbc03480d9007e2cfc59883db050a1f743b48463168900de00c8975023e014c00c8013179a310c630922d1892023400c805300262f3408f8c61245a3124070807d002a03dc00880df0c8a13741af83630f7a2ffc5c58ecf1dc600dc62f411f81c201f400c801501ee014c00880df00262f34621811f084a30c40968143871a3122096c0a323ba317c39682c31d963e045c5411f8c8a13741b187bd17161cbc8ee816518910236212808c81c301f400c801501ee014c00880df00262f346218c6306ce063432291dd084a3124046c38d186101f600c814280a7281400cc01509ae070c008801901be4a1a00cc01900a6005454b8a4702de03aa03cc15b0471014e00c8011002a038400a8a47002a004c0298a6100f201f43c187870e5e3b3c3bf91dd011a2a645498ee3108e2a6c0a98a9480fb005454b84bb09b6004c00a805314c207fc03c807d071a29c451a8a8b0fba022433f8aa30216047a03cc013002a298403c87830f0e1cbc3bf91dd152e023625d812d09b901e6009801514c200540ff8a7103da28d2029c015002629841c2807915620d6c029808c825b10940968a9e811b4bfc5564079802a0e140098a6100a607fc1c28a97156229c451a8079011a125a037c6290a3d006600a8f5b003201ba0c9c9fd222a27da00cc4bf0022037c1ac81a30e82206c7658781002627c40ff92ff003227440c9819b87f607b4511419380320fec513912b0b72351a008c01509ae00440e1418d8e5a1cbc0b892f080f3060426e87bd0f8e1cbc3818ec300f24b3a0bbc177170e30cc7c087390d3505de25f811d084a18dc5c64175988a2e3c08e8c34828f051c620838f188d05ce1b283c082e33b2c4088d8081431a3c050416da51e09e496c416b9f0236045cd4159884e2f5a0a4ca57108a296208fc4250ca9008e52c8a9503fe15b4535400f9d864b3c09080a9001e044403d808102f6008c11c8441023e0ca4198853280bf30f406d8c42802300440a484bf00be019626d87bb1d9617dc5c5401182b2052425f805f09b61ef43978011168e00fe6978c3c802300440a484bf09b61ef4767805f007e004c5e6816518c21a6c62f8065006e066a0b2c4bf09b61eec3b78ecb159e054c62f8c510d822ffc323815115e500de05e864d072e00da008c159029209b402f803f089612fc26d87bd0e5e1eec7658013179a225c5a38c630fee4b5c093812306ce43dc3e791c916a602ac02786f3002210548af84650ba61d9a0b1c16502fd056602f8a0482a30de40b84149802a017c5404143802a2a02098cc8918ea1f445ca4125831a00aa08dc261182230641c7836c822b211450a40f3897e330c38a84f0814b122c271409b884a2f92032c43d0a25017e032809b024a0d6425f80f309b64aa43de814d0e5e3b0c098805e8137019401f811506b212fc26d92a90f7a1f1c0a6872f0e0603cc02f81ff014a026c59b405f8026017a08ac015002629840378a47151e09dc697872f0f061ef40ff884714e21f74551406582360d6425f84db25521ef408a814d0e5e01947618131824205fc0528089158d046e08d8125802a038208dc12506b212fc26d92a90f761ef43e3814d10221c0c08a806503fe4bfc2ee811b014a2dbc59b849b158d0456009811513e1049601f8125002a04b61c68a8a824b00542b084df0f8e1c0c3de83bd0e5e00540098a61148e27040ff81811d864b3c5388a3500f202241018ab122d20a340f68678823b0d8c07484250c8900fe01f8c49007e004c00a8a81097e136c3de872f023a47745e6411d807e2812089c4491f0102961a18359097e060c00981a92552136c0a687bb0f7a1cbc0c9819502420ad415d824d02fe1cac04481f31af101ce18681d280830a54169403f8082029401f807302262d545ae91dd0e5e1ef44228b5882270104052803f00e60d640898c93052a340c5838ba506260c3408e8cb5183607b465c4113807e01cc25f91dd0e5a1cbc76587830f7a0a5476081ff09ba0534089849f174247e460c4113908a127c5cb91f9182101ce009811517be21145f2403f80e612fc01f841b09b9029602080a50225047609288ab06860d6425f826d023a1e043c18ecb0e5e3b040d18193033e0652092c359097e0a545d2811d0f021e1c76588110efe35f208ec1ff160e306c82183310f45046e08d8b1923f2309a08dc2c3163607b461441158686004c3dd87bd1d961cbc7608193029a04842fa8ade814b0d0c1ac84bf002606a495484db029a1eec3de872f032604840bf808903e6043c56f80a506260c348ee82bb16122b9c58683f923d6) (ReplayFast.packedGroup 6 0x6c426d87bb0f7a2044397812d00324aa48c490f3016e038c0558bcc81c720445a8912b1d9612f434781810692028c3fb92d70396025401681230766038c379412d897a136c3e387030f76204454081030ef2049e2ba8a608163156c2508343097a1a3c0c083132462463c1fe821d25161e0405680b10246013c81881cb0e51046e533811b097202da092c4bd02da13742458bb4815702ac169411f9dee2aca073cef71569038e20a80e701c6121437c84650ba610ea07cc1b1006a3b8c07c8c69073a2ad207cc07d036248c407c8ed51509046e55a85fb14cd040e10692fe81f348c408140d5a5fe1f2434d408d86ca1a3c4164083884e04bc26c4035837a06dc50280830362270401a8a2508b203540468a0f01f204944f741158d1a0d6425f8183067e4a3c26e82710f7a1f1c1938ecf0e0642a415b917a81f3285442287c70e0607fc07c408d811a27bc50a8f81023a1cec5068ecf0229023622c8a23097e0cfc0468a19022e287403980f983362742046c07d142a0f242f8808d143a273c5068df30c960fec82a8169063d03560d889c1010600d45128a2701f212fc19f807d01aa137420d8a15084a05c45068807022b0e3488a8a18806b06c44e0808300fa045401a89ef02360494507411b86b210143668a15144621f47c04115944e03e419f823d03b6283c08a80d58f7611c476a83fa806b0d6425f833f047a07c400081db006a106c06a40838106047c507812701060d6408d8a2513e201f40968a230126051c513412d80fa27c409681478d260de47d5805913a104b603e89f106760fec08f8a0f01060d6408d8a25068a289c2388114823f020c1ac811b144a27c403e80c9023e02dc49985e30832274208fc0c9068a08f41e38ee9066e098c5138593000e4964204900107f5046e4f8807d0236283c08f812785a6049606d8a14823f01f400f814f144e0fec87f8a1d0a760fec87f8a1d11521eec08a411b819216b449b8ee901c2076450a40838362270200fc69306f203147d5808307fe164c2d484f3003e3b5a08bc693099e10f4400815d02ce04946bb408d89760232084c371227103de18c8c9a80330d6400c40c5818a0e1a070c2b30415036625f863481af062c2b840b985a62dd2008c249002102de159857480930acc02440ab86ae1d3a050c35d05dd000e05c8003016d01f603e801112490056868838a8023004403e801501b212fc06584dd0f7a1cbc69789888023035c1c6801501b201f425f8013015600444a989a70df63b8a008c0ab002a036403e80d70022004c25f8225069a254c4c480e11346028442389ab0f7a1b548ea8e9881c312a411587bd08d102ae03e80e11352004438f8013002a01f406c80f712a612fc1a689a70082136c09387bb0f7a3b2c408872f25f602ac41889ab21860ecc4b291ff127903de03e890c81c3035c008930500fa26a206cc011037201f446d4015802a01f447a40d7802206f449280d700fa266a06bc07d002206e400a801311ea254c1a388db02560102060c95521e6256204fcf0907362712047cf09090626fa03ec1bd0021010625f877509b500f691987ca802300440a9401b8182315a008c07d124a047c03e809f0026004400d8953007a1e1c3bf8845132500f614a81ff127a2434445857880570d6425f8c36804b12e461b401b8036004400981b701c200944a9401b8082027c01e801b159e01f425f802b002626a43d0890d262a15cc047409f805601f44c440418022123400a803d003612e40208acf005601f447c87450f410106015801500fa23ba012c359097e0d0494392a909b611fc06f814d0f8e0c4c38181088037004424680e10022006c04f8041036e0d6425f8341250e11fc1898024813f0384008818f036e027c1fd8359250e4aa406f91fd1219006e070803d0022035c24680110036004c06c80f7036e266a07bc66f025a06dc0a340d9897e03645f3863f17c10366337812d17e5006e01580110026006c36680d901ee045c0db82951271045e25986a70bc60d6425f83410872211c23f87bd0f52114c15d8e7c81ef06dc08c40d986b24aa414a815502360b4a06bc0e1007a0044246866f0056035c6498359025a4a1c95480df052a05340aa8afd173247e460940d7805600440db8119126901be47983c911f100f6009807d134601bc06c803d01ee211a01ec0d9007a26ac87f829501ae0ebc49e896523d6201a06bc02b131100f6008813b00563ddc40f8527007a0a542d980d71fae161c4d590ff127a25941b8915c80df01f44d18015154e01bc0158011022e26ac0b7899a822f063c08b406f802a004c47d88e906b6015447590f7079e239403788e282df1a3c1ac8183108e10e43dd84850e9e4a1c87b83cf25520f6c1ee83df009e14e41844117852a326c08b8b9682cb2a442118a9a82b716142df875d0fd900ae015815380fa25d2015c02b00fa2492015c02b023f038403e811f06b212fc00987bb0f8e3b2c3818ec10346053406f810925fe254a084c01312aa243c0ff801312aa259c8fc810881ef03dc3dd411f897e136a07bc7c7052a1c0c408835901ee43cc2ef91eb127d03de4d792ff12b100ae0088187023e1a4c0a984cf0c9603dc400843d085e057401540f7823e054c325807d01ee26a403e80110026254c4cd85f1139e3fec48688870af1054e07080130022)) (q (ReplayFast.packedGroup 6 0x13403a803501162e2c055c359015501d60de804d03622944540803501462a7c1ab92ff0f0e1dfc1c6868280330d5c0124015837a01d400a82d3003202dc5fa87d117c9006600c819d0942211c3de87c70e5e1c0c08180b2802b01d400c811f18c601d400c80e3023e00d426b86e700fa006400a8405029634ec3128b8a823f00d4026808b0155038e03a8019006a048c059407581c606c4169814700ea047c1068365150d051e0d88a60823f06c42508ab081c7038c08f81b11501047e08f80350aae04b60d88aae82470d24012411f823e038e09680e306ca048a096c1b10419047e26b86e700fa101408f8435029613743dd881101c61acc31281238362293208fd2ff0f0e1dfc0d8868281c706c4543401581c61f4444780151889038e4318015171d02ce00c84a123122e440748c4681570c4c43540a594ca024c533404d809a321402680a5015604b40de80e3016630c41368035002204a464340b381c630c401a80a3069201f41bc823d06b20c4c091811f10d6037c059412d8156013405280e3097e01f411e80350002007c0ed87db09ba1f1c38181bd07ca1ffc6184123897e0d642fc40a5809a32140528035009a051c0de812305a60d8c12d8c86824704b40918c34825b0acc0964147837a029402680ab02ee30c41698147016e2f620a3c0350bc2211c3de872f028e2f620bbc04d172a30c40528363006a028c1a4807d097e0134055839d062600943c3821d25161dfc0a680e909ba31cc2678c710b561f6a0bac34306c612fc7c080e90e764754945412382ee30ba08fc459004a31ec3ee8c80816331c45c980db18d50296071804d837a00d408f81b1009a1cd40588c5f014a01f40d88735006a2fc42fd8ccc814b33340528caa8163013408f8175024a00d403e80b1036202ac39a8379047a135c00f81db024610b426d86450f7a037c39791110512170c0c280a9259e1fdc5e74185847a1d941314175806a047c03e80b1036202ac026873504da0044000817518be04a4666417598be333424584da824b0d7c1ac8c00823f06f4055807d016206c40268a99084a1cd401a84dd0f7a0494531801f023d0496058804d00fa06c439a8a99084a13743e38703150607fc539825d146901360de8125015602c41bc802f009a05d40c68035097e136c3e3870300fa00440b481851f5601620c6c17501620494026803500fa004412e8185897e136c3de826d030a062e77b8c60830b04a458d4175824a013401a84bf09b61f1c38187bd1d9e3b8c1ce8c60809b02ac0588125006a12fc26d87c70e0601f4000801f009a05a65e6878d1779013603e823d03b6013401a84bf09b61f1c38187bd0f361cbc3fb80a91dd20e740b3cc3d0a1a310a092c1bd00fa06c401a8167024a05a20b8ca850bde29d20b4ca61152e2abc25d85fa82cf02ac0d88035024a059c0b48cf30bd629ec4e78a6a82d30d245428a9b14ea0c4c438416789ae1ba4097c1b11f062abc4848aa2824b02ac03e80b10362000409240b1837a04bc0588baf023a32aa097c0b1020b06c455640b1806a02c4159807501c2211c3de872f025e04141b1825b02ea057601a82b306c6096c03e92cf1d8602a409085f3163504be42387bd0e5e02ac09781dd023a054e6218147806a0d8c954814d00fa4b3c76180a902420cdc2f98aeb06ea0a94885818520ed04be42387bd0e5e04160d88a8101ab01f40d88035259e3b0c05481210be628d2058c0350362041406a812d179a02c401a412d897e136c3e38703068645ec1ac831304b62fca06aca81155e07e406a8a60820b00d4082812f025a12fc26d87c70e060d0c8bd878d06262ef2097c1050362049601a812f0f8e1c0c0928a80825f16ec54b41258f1a29c2082c105024a04b65c5811d1885049601a84bf09b61f1c381834322f60c4c169811d17c904160d88a8114c20c4c01a8343015601f40828ee705461e140fc847e820b013426f87c70e0607e497f40b1897e136c3de8ecf1dc605d2055c1bd015632240558c8509ae1b9c055810500fa06c401a8c3115160d0c0f3809306b6302c643814f016104160de80ab191202ac64280ab1e06135c373803500fa041425080b7016312844518c3117b200540588c87080a31b2082c0ab01c706c454540ab837a038c05581b1006a318c5589287097e0d6495480df020a06a2071c1bd01c503e625e86bc807b12f401e40e38156038c01a807d036212f462f8aad068603e409784dc81f31eec2388ed5184d038e05584bd00fa06c401a915909b61eec3de87c71d9e1c0c03b80f9018e0d9c76a825b1851031e5408093155d01de01a84bd00fa06c426d87c70e061ef439787bb10223b2c8ac826d024a0d9c76a91c921e62d4c4448bff01c6307c0638bbd00ee306a092ca810b5e48c408dc14f14c102ae0de8125199e0494055803500fa06c4631820d025a046c12d8cd0825b083418980d5035212fc5574125815600d409681b118be2ab409282d302e632aa092c125025f1094655412d897a00d426d87bb025e06c41698d45025904be25e84db0f8e1c0c3de8ecf246203de7718c60815702ac667807d09ae1b9c20280ab01ee137c3de87c70e5e1c0c0d88c63020700d403e8103259e3b0c0548121163a17cc5fa40ab80fa135c3738405015606c40918aad18be05b45d74123884e3262055c4bd006a) (ReplayFast.packedGroup 6 0x19e03e823d03b604b425d84db00fa1c4401a402380fa08f40ed812d006a06c4000838d0d423bdc3c187bd09ba12e425d8577078e008a021c03500fa00fc0d88043152e1c44075405980fa3cfc9244043808606c454b807d006a06c40758a9f0f7a1cbc8ee8a3505f62982021c05903622abc0d88a97000201f47bb859309560514305808b006a06c411e80eb0f7a1f1c397879b0e064b3c76180a90242098c22f8043088210fc1ff87d7039a04441948a71083e49740ff910114ad016601a807d0362016454d8a91151a12ec07580830f7a164c39792d11dd101660d88a9700fa00d43ed81b1000207c42bb84dd0f7a1cbc96780a91dd2164c5458083151d013611e80d2807f00fc0d88a81000200d403e804d0a7e016425c84bb0f0a02dc54d811714b248b4549405980fa0004026853f006a294402c86a100ce00d403e8aaf0bf62982033caaf245a0e3454f405989ba016455780cf14c101661ab84dd01aa2aba026c035000201f45288357152e03ac3de872f146a4b3c76180a9024217cc53080d523ba2abc5678a9e807f06c454081b1041a294428390f71561009e3de87c701aa1cbc38191dd03fe307200fc7c701aa1c0c0ff8aec802b0ad40464001837a000400f807d002a013401a802700b20fb41e3803e80b3007c75f801f18be00d402c84bf09ba1ef439787bb1d960134029cec109da3b0a013c001003e00d402c807d002a0134045802707da0324215811101be00fc06d8125231100fe03a8bf0804f007c02c807d002a08f40138ebf06e203e46674001837a000403e8015047a076c013c01f00b2049425f8ebf09ba317c02c87bb1d9600d425f81a1029a1ef4397804d0116435c761400180fa005411e81db003e01640008371039a3afc06f80f9251e319a00fc1bd00b212fc01a807d002a007c01f8053004e0f1c0a584dd03161ef2013c01f004e014c02c84bf006a013463083510e12050c25f814b09ba1ef43e38ecf0e063b8c0b4402780a6005403e801f00b200d402684d701b61ba4033838d0b6e009c75d4067979a12fc0a584dd0f7a3b3c07b405380b200d403e8015009a022c1ac886b0622014c0348035009a022c033805880a7016403e801506b212fc338821a807f007c01f805318c6016401f801f00a62ffc1af807d009a022c3178d3125ce037c20f86950295014e01a805900fa0054026808b06b202ac435831100a601a617d8aea80a72efc0498bc0807f007c01a805900fa005411e804d01160dc412e80db007e014c1c6814b097e137407c87bd17a63bc46344053807a014a01fc0ab15c6024c570401f80b201f400a823d03b600fc1bc801f000201dc0a580a5176e01a41af827d099e0fc42b281a50c89029601a8059097e005403e823d03b601dc0a584dd0f7a1e6c39787f70152059c774407780fa005401f8001009a007c02c80350116019e1ac80ab10d60c445de403f80fa005411e81db007e016425f8067029613743dd881117fe430c631406780fa0054033803f014a0bec02c804d011600d41ac886b00ee0c44577407780ee0052052c035014a016201fc06700b201f400a814f039a037c943803e814b2fd45e6855b1779019e01a8059009a022c05180ab189200d4026808b00fa005402c80ab047a076c26b84ab0dce3c6435385a30bc634840338349097e052c26e87bd0e5e1dac0ca80a904c607548928bfe80cf08f4045837104ba07341088f35021620241454059837a06c455681b11502031c03e8015036200d41a180590186029405983c701b6019c3c687831dee05940b8406794da29d4535806714d102960618035018e01f400a81b1014a039c06dc23d0fea001c55c8c78818700d4063807d002a06c411e81db01b6000400f81490186295206dc035018e01f400a81b101b60a4c2bb8a71062206a206dc1b102350166063807d002a06c411e804d011600d406d81030d260de40708105018a05047d583ff00b246c40bf410594aa0e343c68f7902910386081803500fa06c412e87dd01c2297453288470f7a39dc9244103806a01f40d880a501c2039e073878d14ee024c53a40e78f021e0c4088ef701ce430c53a40e1818a01e41ff8c790fe9036e063807d002a06c406d801f14c1036e26b86e70f6a2982063c1b1150206c401a84d70626028c06d80c70dd204bc0708aa11b1a29b2070c0db018e135c374812f036201341c680e0818f036c0d880c71561036e03e8015036208f40ed80db0002038654b8a71053a03aa06dc4d70dce01f401a80a306260d241598015036208f40268ab1153e0d6c0f384ab231e29c478c80a9072609748774075993233341c6922d196900560de801518be036c00a8cab01c21f1403a40db802a2fc40818015195600d403a8015009a3e0406d873b19321cbc8ee838d1969040e00a8bae81ab0d243de8d750f8d01d60828015837a005202fc363231203a45f24015802a017c169807501aa02dc1b184bf009a022c03e80e317be032421581018ce20442071c0db17c903561b18035108e096c8c487bd01d21cbc5f280d502ba311206ac363231203a45f288470f7a1cbc0ee815280eb06f403a40b394b229940808a5a80eb017c0d88a810362049c0d888470f7a1cbc06a8a60808301041e592a880bf06f403a80b3009a00d4051808b015631241c68035011602ac02f40b3837a))) (q (q (ReplayFast.packedGroup 6 0x4477b87bd09ba010c621401180fa003411e800f03b60014630400f80fa0134006c005004612fc032400b8016178c3078d1f20e633f440386890a963382002c023097e000403e800d001e0fb4064853f003e0f1c002841f22960de411e8359097e3b040d1814d01be00bc888400584da12fc01a807d00224a3c26e80df0f761ef43e380491d961cbc3818ec1259e3b0c3ff802d012a0a5c389800510f60c3410d888c803f004401a8023001a003c1f6807d000214fc00f83590686013c041804100be014c2308059016e32749168be480830b4c5d88041245a2e72027c023002200d4006800f07da01f4000853f003e045c027838d00bf014c02c83591942211c06a80cf00bd016608e81751f022f6480b873a80a732b408e8c86809f0e345d08041884a2e5200fc359068612fc0c0928f09ba1eec3de8ecb0e5e3b049678ec3005a025414b8713000a071c346886d1f02229a007c00100fa003c020841f0fb6022c24f85731a0a480400f820507b20eec3258df31a1a1a1a020c07d0002003c1bc823d097e00d426b928f09ba037c3dd87bd22223b2c3978ec1259e3b0c0a680a902421ecc216802f8222022403d831f218d003e007803500fa0104027802f00d2014c052857d016d014e029922d02ea02c42138c8c80a70b4c91680b1084a2e72027c041083e00043ed808b093e15cc90083d91e3e1f7478e404180b2003e000807d059a1b34567800f005f12fc01a805300ce1372007c4bf006a135c21687db251e137406f87bd0e5e3a5c9678ec301520444044808124e2497c049400d80460d6401a84bf00fa0044007826d047a00341f680c903b600bc20f804101160402020c011006a09b425f80410092136a020c07d002200d413683ed047a076c01784bf09b60d6425f87bb0f7a3b2c3978ec103464b3c761804f012a00b414b87130e3600140768425114900be1ac8343097e060494784dd0f761ef40248ecb0e5e3b049678ec3012a00b414b871304aa0012006c07d001a008c25f8035000201040458053005e1372029c7bb0f7a3b2c39780528083003c01184d7008210b43ed86e51d5501a61e28c6f084a3242024c35901aa04a2020c07d047a12fc01a800109ae10b43ed928f09ba037c3de81cd0e5e4b3c76180a902423ba41318111011201ec0408533181a43b2007c0230082008c006800f00d2107c03e80c9006a135c07f80710dca01d4024928701be000408881d1011201ec7298d7f0d1101d60988425193a065c5f24071800201f42d68ee7126e0be42e6406987da0d6401a8343097e0604008928f09ba1eec3de8ecb0e5e3b049678ec3012a00b414b8713000a071c34788be801f003c033c0010fb6022c03e802f893e007e17586af03ca0e8a007c035097e13743dd87bd1d961cbc7608ec3029a04843d98035097e13743de872f259e02a43e387030ffe3b0c3dd8ecb251e037c26b842d0222022400782d302da0c2a007c343030204ac15a8b0d011a2b4a006c023000201f426b800d005e08f400780c90ea2076c372838d0ada007c20f8067011202043f9901304c5019e05e811101e235dc09f81e0803f01f411e81db07da0d6425f803500224a3c26e87bb0f7a3b2c3978ef71d824b3c761814d012a0484016817f052e0224389801f10f60012007c02f001a000401184d7001e107c03486e5093e1f6c71280890ae607141ec88730d1100be0068023000201f426b802f095203fc5fc88bd00ce107c03486e5083e1a2434285ff1a3e159c2a4813108fa05ec9534067806a12fc26e87bd00ce08ac5d8816d19a100be011802f0083022c1ac803506860102017c7db005d01a61ac84bf006a000403e8f77100621e42d485a3024204cc0458da91d86415439680bb1d96210a017c4bf09ba019c02c400d804601d426b806900ee1b941c684d7033a135403e80c9066e003420f80010b8a01d415e802f011209749538c8918fa43fc605402f805e01f40648337001a107c00087f30c1e026c0648337095202040fb826b07ee01c204dd2a715ed01de034838d0046135c0ce84d500d201f40648337001a008c03a800109ae01dc37281310b8a026a03bc035026203cc2128847091632b2006c07d07da0d6401a8343097e0604008928f09ba037c3dd87bd1d961cbc76092cf1d86053404a8121005a02d40bf87b30e261c6403d8081021e00bc00287e5001a13dc27781c708820ea42cf8ddc80d3008c0008077001e107c3ed849f011601a2052c0a517ba10945ea40a588460562007c07d047a000425f8035251e137406f87bb0f7a3b2c3978ec1259e3b0c0a680a9024205fc3d98081021e0294053800e814b100c9754077804601d400084d70dca171403b809385a6038c5ef407780ea01641ac8035068601dc041c08b008101de25f84db06b21eec06a8ecb10220f140b58c9080b312fc01a84dd0f761ef4765872f1d823b0c0a6812102fe1ecc044805915f22c1408e8ad880eb000403e8f770b5a019c25f84dd0fb6022c20f8001093e01a62b9822f1e3e0f62033c07d00023ddc2d680350f761ef4765872f1d823b0c0a6812102fe1ecc1554043884a30c201fc07d1eee182c1a181810f761ef43e3872f0e063b0c1c082bb056a0afc069823304be361c395402383622a0403e803f036208f401a804303b604b40118067152648b452c82fb1461) (ReplayFast.packedGroup 6 0xa4015835b002223a48088d0711d618f43a292e6802300a401190ff004a00442bc4025804600a487f8015030e01f40d781b9000e00ac01284b9005a4044683895f02de258a016c02d1d9e1a3c25c8957129e0d1434e8ee502de0b9a015c94711da341c87f895a8053005403e81b9000e008c0d781870002256447d90111a0e25ac0aa809d04f9009603e81b9000e20ac4a94007835e008c0128007005600d400880550af1004603e8011017e04ec2568015047a00a201ac02300de008c02a807d002a00d41e48963247a241a01ac02300fa0054048923d12210096015800700fa06bc0118035004a23b2015c007004612e400a807d035e08f400089b111f60d2c1e489a1095a06e409d801112f602fc039896b00530dc403c8137231a058a003c157035e23d403e80150a62008c00e80550972032c26e87bb23d62592001c005005600a40dc81af030e001c26b80010dc6008c25c807d09b61eec7018002800f005403e81af047a008c0c3800112b226c44bd8049027224cc19a80071bc500ae002802b03721a440c3801500fa008c11e81af0092000c3dd8914800700540008ecb1022000c76c80c111d1012600a800112b223ec20481dd12d500ae00280298372008c0578001135e25ec0d7833f005623ea001c5df0005008e03e800504f50056002893d009a01240298023026a00a4011813500a60d9403e800504f6005403283c900d201ac06a884680d7235c0b9838d11a501a646c89910b7a1452032c023026a014c00a800500fa09ec206806480bf237c91780e4802b001425e805f002a021a02fc8d70cea2352014c365000a017c4b885bd02e634ec4b6838d0051019e0b0830680cb09ec4d488db134e0064917899a802b060419f83650f761ef43e3872f0e064b5c00a838080bf001403e827b11a200644b9405d800200144bd40598002001434c821680af00045134053800a0072027c0011342238400cc01923b901360d98022809306bc011c005004500b625f8f9a804b43fc008813b12b601e40eb816300ba211c67087ba804723d416f893c803f1f444c9401d800226aa001d29711d9000600f869309ae00741bc800300263eac11e80010012008c024802500590126349801d0006004c1bc8fab0046007c000827b059a00b40d788470f8e1c0c4b28975008f236c3c689a6805b000c0098693003a0de47d58023003e000413d8965108e1eec7658d5d11e900960c484d31b8a009402b8fa71a1606b40af817907a61492012c6e91b1203746e088048047021409e82a51cbe44740f74003800a000a00ec0050039000e0018952803b000c00e800305be0b4a001c01f000201f401680030566011c0118025009a1e644d4807d04f60f2425c899b12ca0d54024404d804a0acc001807d003e000401189a900fa09ec1e484b9133624f41ab80498442035426e4025803e000401288da80470dec36690b103e21e4c3218022805b00140248025800a06bc03e8025008e002423989a3097200b447a80cb09ba1f1c381833f0f7a3b3c34e8ee50d1a09240c18359022a4a3c8bd82b7064e025c2c187590ec20a6a016c02500062b3c4d440258086268c0268003134600b401289a8805b00b44d4804d8792266a016c003023200b2023c005009900d64bc83c912e5009629f807c8007001400140198e5e18ea001c9a7000a011c0278003006a0134029807d1dce178c13d85ad06260cfc00c8025108e0c843de87bf0e5e1dac37e82c50cee0754314826b1b2a02a419992cf1195014e03e8035009e010c4d1804d067e000c4238019004a1ef41aa872f0f3624f425580cb0566014c1fd896112be1fdc054850d1dd1014e11e906106f6062490780d70f2e03d43fe86ab0ff2468a027c005008e236c051899a808f06bc001c005006a01240268313009e01f41f6818f049214c40688de502fa03f47168e1d1c7e000c6768046809f013447a839d0f0e1dfc035404d803e25d2024c01f1eb5010e004807c80830d247638194806f0bb44b9403580fa007c0008034803f001403e801f0066254c00f81ab248601f401ac27b135224244d3401f8366001400f402f84f601f200fc01f005b24f44c4866b11e9007e00f86d1080a01f2011c4d30481007e0d9807d003e008c92180050012268c1698909175d008e03e80050012268c25c800513261b1c47a401f800a26a200dc54b060d005e67e8688802312b493a400f933636744b2400d9aba05540c1833f061a0a840504005837a000600f807d001a08f400280350046000406481db0022022c215811101be003c1e38c61189248b45e6400f806e318a000c07d001a001401184bf006a052c26e87bd03160004007808b004612fc01a8005029613743de872f003e01f4006823d031e07c400b884f018a0cec5ff801b04fa45c47e4814d07fe05fc090819101520bd47748ae50ffa0eb40364017804612fc01a8005029613743de872f0f76204400f807d001a3b546248bff23ba005c45482fb1799007e008838d00fa00340028023097e00d400f814b0e22137200fc00518c2008c25f8005029613743de879b001a000403e81f11eee164c00f8c412202311a00fc00100fa3ddc0068023097e13743dd88111d96004411e800506ce4b9c07c8ed5239218a41948bff029a47b400b847d075a1ff2008c07d001a001401184bf006a)) (q (ReplayFast.packedGroup 6 0x6fc0d8927f002a00940108aa9143e32f45f58c970dca332c06c90ff071a48a46108c830d66002c2dc8bf916d20a540194015800200940df80210056332400081b124fe00540118add162e1a341a18181098a089401b9229231e0ff41c0905700b6088c88c80ad05721e0429c80350b2e16542f3872b039608ea011c02300022c5a011c001036249fc1a184c5004e48a43598035007200040d8927f044a2aa41a1802303f500e60008ad4806b00042de8b00804f000411284c500f2112c5f48a5f17c62cac086802715a202e42c983712166083c05d87e304d5005600083430042022401a803917de32fc5558015184900e6000927f098a00dc91491190c520df40009073139e158c537403780022fa452f90ff177500d60008ccb000249fc262802d24521acc88c85b90c52350c87040238002475439d8ac50436037c011403389821a3c0c08451044a3b2c40891c916a62d44895863908ca121404c841502b5009e34684c303060f6c82c88151032206c3b486ff0e82009a017c001143d00b60008bea804b000401281bf198d00960008025005a06fc664402d805200ac0df81b100020c4c771880f0e061ffc554402b800206fc50f4029800206fc5f54027898213ec2de80e90839009600081bf0041008e3f88d72803b47e47fd401980022c4a00ac4c300e5004e0008cc8802300045d540098376001e00089a4800b0004665400398b2000600c800300a600040098015047a001401180071456205439792cf01523b7448640078002004c00a823d000a0024003837700222592001c005000500660008013002a00140198974802317b46b1816109c2146c8b54007800200140098015006600aa000c0050002254a001c00311b50006002800700220054000807d0046002411e8025108e1eec4088019004e0dac00e9233006d009e0118025108e1eec408801914561ef401391d50eae256a013c023108e1eec4088019145630a200cc0250046211c3dd88111d9601f40048001003200746168d5d006d006601188470f8e1c0c00c4025804a008c25c84db0f76204451583fa804b008c25c8003000227fc26d87bb0f8e3b2c3818d5d03fe3c2200ec01504f61c444234011803a00541b8800700fa008c11e81b30022211c3de8ef7004a00f447c4025800226c2008c0150366008c25c8003002200bc26d401d803a001c0128023108e1ef400a802912f20d6c1e790f70c5216e46a18910804b0074001801511a20d6c1e790f70c5216e46a188c6803b001c0088023108e1ef400084d7136247540134007803a0094003801506d601f4011823d108e00f43dd8811145606cc4754007800e0074012807d004612f4255800309b61eec3de88110e5e28ac467895b25ae0d6c1e785df024218a4305922f1eee117c34385a3007e10fc2b34025802a0dc400e800700fa008c11e8025108e1eec3de88110e5e1fdc054802d260a3ba40d9803d066e22b43fe82110e2e16e43d388f6805b01f400a8023108e1ef439792d702421eec11e8371095600b43058f77028a168c22f8cfd087e1a1c3fe854b0ad2019c90888e2805b02bc0114025800e008c00e8025260a06cc016402f8f7647ac4e0402d8006237403f88c4804b008c03e801d0d32001c00180150002234402f835b079e43dc31485b90059006600080cd00b9001e00a8001000e009400c84bd09b61eec3de88110e5e00bc1a480230fee4774054840700fa3bd4025402f8006001c00c84bd09b61ef476787bb102200940c98a2b004500960038019097a136c3de872f004a477400a807d006a00bc1ad90f701aa16e491d8b0a806b005403e823d097a136c3de8371007a3bdc0d98aa0805f001c00c84bd09b61ef4397802523ba3134014d1d50002135c013c6e51d31009600c8007002a01f4011802506b643dc2dc923b0069009600184bd09b61eec00a8025140647ac0d989bc804b000c00a8001073628248f581b3013d00660038001004a008c00c8cb8804b000c0008a1b14520f240114007804a00a40138023000e01540178019183500be02a83fa800f005401788470f7a1cbc3fb80a9000e01f2017c4bd09b61eec00a807d047a11840018001102201441b592330366023a013c023002a0094230802700fa3b9c2028015047a000426b86e70cf600ac0b0912d242d00ae0018f5a805300bc25c84db0f7a1cbc012801500fa08f42d680410021009e000807d047a1d2477385ad22aa468c66c90470562188a012c003002a010c01289a30972136c3dd87bd10221cbc7678029145601f4015835b21ee16e401c923b004e064a01cc035003203545854035800627341e489d28057005401280030086268c25c84db0f7a1cbc014807d047a1eec4088a2b1d9e000401a836b0056064c9198ef7006f06cc0834035800600da015c72f0052000c01540298006000402c884c804b009425e84db0f762044014835b079e43dc31485b9004628ac4b28015005b0424108837100fa0e0c11e80fb0f2e1ff4133803b04c900a60018025097a136c3de872f005200dc00a836b244a005403e823d097a136c3dd836b246606cc0314029804a00a40018025097a136c3de872f0f7600ae00a81b323d600e2014c003097a136c3de872f006d0096001804f004500460018056800f16b47744003800a000c0c3801500fa008c0d781b9000e) (q (ReplayFast.packedGroup 6 0xc8c16581e31a7a013c00985690e7616943978e6f08b5003600e81b7007e00bc00280290096000c0008009006e0c4401a801901120c8c0058011052a00f480b801a8017012c004803705f600f42288ecb1aba01046f991711a1d001600e804d00060acc0258001031e002c0d8803f08b248b401a8039100205340048037061a012c1a2801e800300140008011000e008400e86e5036e012c00181b1007e002401b802f0ab600d4237800f007a47143c080508003001c00081b1007e03a401d400184da0004003804921b60012004c01d00460024026804b0042008c01f801d00060d640068029031e48b42ab8015007200d481d880b0ca61f7479587f105fd0036003804d003a000c1528023007e0d6400b8025001a001426491c916a62d44359814d0c523ffc13c8010804b001c0258b4f1029005e003801700950036003801d0006012c15281b1232606dc01f8041005e0d64006840f029a356400bcb4f0e750036003804b036e00bc0d8803f23260104261801d00060d641a282a5056600d4006844b021a41cc00c85e301de439c00b40238362001a00fc21d098e00ea00ec1bd000d006e39d804e801300240e140138552180416a400f86b61d2c11187830bc63b3c013868a801b06fc007800d005e008401c801308da176488b80370052048400c80ef04de005e00882950079003e0df8048801b063c0df804c800f003447a81b5000d003600381c1003e001c4ba833f001a26ac264800911b6003c4d38313081a08742858c0f134605343148d7b1335003e003800f13521b6400789a90012236c00689ab12ea007c003801712ca0c3451989a300360a644cd82cf0bc6440a00dc00f1352007c00689ab002e25944ba830d1466268c00488db09920d640a681790342200c160873a802f003c4d48017008a266a00bc007001e26a4253800911b600344d5801f23ba1cb476591c916a6053406f8017124a243400d893d225a080c0298ab680370a544ba4017877e051428186510036005a007c00911b600744ba400d803e001c266800d1346003c4d386d30a8614f432581bb0522236c1968ffb004626a4916899b094a10f483691631c75008e00386d30a8624f426684a700563c640a2841f00a9003e00689a312ea0d6400f80070012236c2ab89a90d9e3e0c021800e801b001c4ba8359003e002446d800d134e155c18982f30bb226a44b2899b0d9e33d44928ffb0c8e340c4c4400d8012236c003801f065e1b4c4b28789203618a44cd8023127a0114006868d1351007e0168033135600944d3800911b6156c4b28029121a13e400f4033800e07040dd897511b6011c0038029038225d401984cd004a269c25386cf1ad23c6430c86171abe24f44cd896508da268c273841f1fd2015600386cf099a10142d189890a8206644c94047803a26a2019c007006607044ba4033800e011c01989a8808f129c27240338066001a012c029000e01844d4802512ea00ce0dd801d11b5007e00f893c805b25d4012c1c1000d007600e835906fe00b4003922d0aae266c4d3805913561334893896503fe166c3c18851134500761a8802900c600a41ac837f005a063c003873b0f0600cc3ff899b00aa06840d1814d01be011c4d5802512fa0cbc4d39117121a0484137801c808f1cec1ac818f0f0601540d0814d102a0dfc02f855f0d62011c49e86291ffe2592012c14d000e3e0c4b2804705ca0ba432586891d2211f40128f2a806700cc02ac4c7132500ce0148359031e001c0d0814d00aa268c0198d7b1356192c8c9804712c901561ac81a1029a068c00384a5089600a40168351106211844be810d03fa0504839872d00aa05fc2f1805d09ce422c4d583d504024ae2016c351000e00b44d586d30dae269c4ba84590052019439d878300622594152890d17b6268c26181511ff6015c137814113350196003802d13561b4c4d386d712ea1164014835100c71cbc7678d270d3a096480b8924805b1a64003802d0dba017e02c899b245a00a44ba805f124a24347fd846f09f2259202fc05f1ace0bc43c08d451279017e1b384c9202e205439d855f0d62472449e82e90676259202cc975000e00cc4d190ff12ca0164014805d0e5a1e0440392d721fa1ffa02ecd4523d624f202cc0070066268c87f8965054a4972016c6ad13520d4400386e1134e01644cd80331346338c21090ff0bc600b4985896480b30d4491690cd0052201c7678811071244144b24057a45a00a400386d30dae269c4ba911706b24a440908311121a09bc4b240558896124425b845f021a446a029c3b51a690146028802905f60062028c1ff006e097400c404f80223e0401d404d836e00ba025c021002501260d8803e808710f42538691099609d418e8457094616242a08d210e9a153c836402d838200b2000c00121c1008600080208083000465e403f80022aa201ec00116d100ee0008ca48073000465840378002308201ac001198d00ce1b384c910a2205439d8b51034218a429640298052254a015c4a70db2139a013d31923c642a2012c573037e2432011c379213d00560008c59001700040df80211992000400581bf004a06c450f8cbd155200045f5859b1842000400a8001194a2fac0898baa802b07b4589400b800206fc0108cc90002002c0df8a1f17d648b4658400b800206fc0108cc90002) (ReplayFast.packedGroup 2 0x1c0df80070362012c0db802f000a00a400e8003068a002401b8355001a000401a803100b6463c3c18259202e00f2000c0190002003c0db803f005e001401480890646002a007c01d036e00fc01780050052012c01080030022006414a8089007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31991 : (runProg 6 (evenMask 217) (s31991,get4 s31991 0) p31991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h76 h80 h92 h94 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z960 u20 20),(R Z5140 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1963 98),Z5660,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2976,(R (R (R Z6651 u44 44) u64 64) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z178 76),Z4471,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1187,(R (R Z5264 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨Z3089,(R (R Z7605 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4788 u8 8) u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1407 u92 92),(R (R Z5392 u20 20) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2508 113),Z6036,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5528 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3989 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5186,Z1019,Z1019⟩,⟨Z2031,(R (R Z5698 u56 56) u120 120),Z2031,Z2031⟩,⟨Z2995,(R Z6877 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z227 65),Z4551,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5296,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3196,(R Z7795 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R Z4805 u8 8) u103 103),Z459,Z459⟩,⟨(R u29 Z1473 29),(R Z5417 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6084,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3412⟩,⟨⟨(R Z747 u16 16),(R Z4888 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2768,Z6434,Z2768,Z2768⟩,Z3684⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4254 u20 20),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1077 93),(R Z5214 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z5724,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3023,(R (R Z7145 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z282,(R (R Z4719 u56 56) u120 120),Z282,Z282⟩,⟨Z1327,(R Z5318 u20 20),Z1327,Z1327⟩,⟨(R u45 Z2394 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3256⟩,⟨⟨(R u76 Z501 76),(R Z4824 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1502 29),(R Z5456 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5069 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1825,Z5597,Z1825,Z1825⟩,⟨Z2828,(R (R Z6574 u44 44) u108 108),Z2828,Z2828⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4373,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R (R Z5243 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2189,(R (R Z5748 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3045,(R (R Z7494 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z314,(R Z4767 u8 8),Z314,Z314⟩,⟨Z1363,(R Z5350 u20 20),Z1363,Z1363⟩,⟨Z2469,(R Z5988 u92 92),Z2469,Z2469⟩,(R Z3312 u120 120)⟩,⟨⟨(R u76 Z544 76),(R (R Z4841 u8 8) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1566 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2652 u20 20),(R (R Z6268 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3546⟩,⟨⟨(R Z907 u20 20),Z5096,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1885 45),(R Z5625 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2942,Z6614,Z2942,Z2942⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,Z5146,Z970,Z970⟩,⟨Z1974,Z5666,Z1974,Z1974⟩,⟨Z2983,Z6660,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4497 u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1195 u88 88),(R Z5269 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2314 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4793 u8 8) u20 20),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1411 u92 92),(R Z5400 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2515 113),Z6050,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2713 113),Z6396,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4001 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5192,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5703 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2999,(R Z6958 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z247,Z4651,Z247,Z247⟩,⟨(R u93 Z1287 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2360 109),(R Z5831 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u94 94),(R (R Z7801 u44 44) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z477,(R Z4811 u8 8),Z477,Z477⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),Z6096,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3427⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1788,(R (R Z5573 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2778,(R Z6446 u64 64),Z2778,Z2778⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4267 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z5219,Z1095,Z1095⟩,⟨(R Z2133 u97 97),(R (R Z5734 u56 56) u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3030,Z7206,Z3030,Z3030⟩⟩,⟨⟨Z289,(R Z4753 u8 8),Z289,Z289⟩,⟨Z1332,(R Z5324 u20 20),Z1332,Z1332⟩,⟨(R u45 Z2398 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3261⟩,⟨⟨Z505,(R Z4828 u8 8),Z505,Z505⟩,⟨(R u29 Z1506 29),Z5461,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5073 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u98 Z1845 98),Z5602,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6584,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4405 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u94 94),Z5249,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2210 u44 44),Z5752,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3049,(R (R Z7532 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z320,(R Z4771 u8 8),Z320,Z320⟩,⟨Z1370,(R Z5358 u20 20),Z1370,Z1370⟩,⟨(R u49 Z2490 49),(R (R Z6002 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u76 Z548 76),(R Z4847 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1580 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2663,Z6280,Z2663,Z2663⟩,Z3559⟩,⟨⟨Z923,Z5101,Z923,Z923⟩,⟨(R u109 Z1917 109),Z5638,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2958,(R Z6627 u64 64),Z2958,Z2958⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,Z5162,Z980,Z980⟩,⟨Z1987,(R (R Z5676 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2987,(R Z6688 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z190,Z4527,Z190,Z190⟩,⟨(R Z1199 u88 88),Z5283,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2318 109),(R Z5794 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7632 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4797 u8 8) u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1420,(R Z5407 u20 20),Z1420,Z1420⟩,⟨(R u49 Z2523 49),Z6066,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4876 u8 8) u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u98 Z1751 98),Z5541,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2731,Z6414,Z2731,Z2731⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4033 u8 8) u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5200 u20 20) u103 103),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5713 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3009,(R Z7015 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z265,(R (R Z4677 u56 56) u120 120),Z265,Z265⟩,⟨Z1304,(R (R Z5309 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2364 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),(R Z7814 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4815 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,Z6114,Z2575,Z2575⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4903 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1811,(R (R Z5582 u56 56) u120 120),Z1811,Z1811⟩,⟨(R Z2782 u120 120),(R (R (R Z6506 u44 44) u92 92) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4314,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R (R Z5231 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R (R Z2158 u34 34) u44 44) u46 46),(R (R Z5739 u56 56) u120 120),(R (R (R Z2158 u34 34) u44 44) u46 46),(R (R (R Z2158 u34 34) u44 44) u46 46)⟩,⟨Z3034,(R Z7309 u92 92),Z3034,Z3034⟩⟩,⟨⟨Z293,(R Z4757 u8 8),Z293,Z293⟩,⟨Z1353,(R (R Z5332 u20 20) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2421 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3294⟩,⟨⟨Z525,(R Z4833 u8 8),Z525,Z525⟩,⟨(R u29 Z1510 29),Z5466,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2614 113),Z6218,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R u49 Z2895 49),Z6596,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3773⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4427,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1151 24),(R (R Z5254 u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2232,(R Z5761 u103 103),Z2232,Z2232⟩,⟨Z3056,(R Z7538 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z332,(R (R Z4776 u8 8) u103 103),Z332,Z332⟩,⟨Z1382,(R Z5368 u20 20),Z1382,Z1382⟩,⟨(R u49 Z2496 49),Z6008,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3320⟩,⟨⟨Z555,(R (R Z4851 u8 8) u103 103),Z555,Z555⟩,⟨(R u93 Z1590 93),Z5507,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2670,(R Z6358 u92 92),Z2670,Z2670⟩,Z3575⟩,⟨⟨Z927,(R (R Z5123 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5647 u56 56) u120 120),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2965,(R (R Z6636 u44 44) u108 108),Z2965,Z2965⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z5174 u56 56) u120 120),Z985,Z985⟩,⟨Z1999,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1999,Z1999⟩,⟨Z2991,(R Z6712 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4538 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z5289 u103 103),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u109 Z2322 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z440 65),(R Z4801 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R (R Z6076 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩,⟨⟨(R u80 Z712 80),(R (R Z4882 u8 8) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u98 Z1758 98),Z5557,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2752,(R (R Z6424 u44 44) u108 108),Z2752,Z2752⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),(R Z5207 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z2084 45),(R Z5717 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3016,(R (R Z7088 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4695 u56 56) u120 120),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1317,(R Z5314 u20 20),Z1317,Z1317⟩,⟨(R u45 Z2383 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u76 Z497 76),(R Z4819 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5451,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2586 49),Z6136,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5061,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1815 u97 97),Z5588,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2787,(R Z6518 u92 92),Z2787,Z2787⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4354 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5239 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z2179 98),(R (R Z5743 u56 56) u120 120),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3041,(R (R Z7370 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z297,(R Z4761 u8 8),Z297,Z297⟩,⟨(R Z1358 u94 94),(R Z5338 u20 20),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5968,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3302⟩,⟨⟨(R u76 Z539 76),(R Z4837 u8 8),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2626,Z6258,Z2626,Z2626⟩,Z3519⟩,⟨⟨Z901,Z5091,Z901,Z901⟩,⟨(R Z1869 u108 108),(R (R Z5613 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4455 u56 56) u120 120),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1158 24),Z5259,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2237 u108 108),(R Z5767 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7549 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4782 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1402,(R Z5380 u20 20),Z1402,Z1402⟩,⟨(R u49 Z2502 49),Z6022,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4857 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2677 u120 120),(R (R Z6375 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3589⟩,⟨⟨Z934,(R (R Z5134 u56 56) u120 120),Z934,Z934⟩,⟨(R u98 Z1957 98),Z5653,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2970,(R (R Z6644 u44 44) u108 108),Z2970,Z2970⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z5141,Z967,Z967⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨Z2978,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z179,Z4475,Z179,Z179⟩,⟨Z1190,Z5265,Z1190,Z1190⟩,⟨(R u45 Z2302 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3100 u92 92),(R Z7611 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z380,(R (R Z4789 u8 8) u20 20),Z380,Z380⟩,⟨(R Z1408 u92 92),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2511 113),Z6038,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4866 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1642 80),Z5529,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2688 49),Z6386,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3615⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3990 u8 8),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1025,(R (R Z5187 u56 56) u120 120),Z1025,Z1025⟩,⟨Z2032,Z5699,Z2032,Z2032⟩,⟨Z2996,(R Z6931 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4573 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R (R Z5299 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2328 109),(R Z5827 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,(R (R Z7797 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z465,(R Z4806 u8 8),Z465,Z465⟩,⟨(R u29 Z1475 29),Z5419,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2552 113),Z6086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3413⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4890 u8 8) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5567,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2769,Z6436,Z2769,Z2769⟩,Z3691⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4258 u20 20),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1082 93),Z5215,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3026,(R Z7151 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z283,Z4729,Z283,Z283⟩,⟨Z1328,(R Z5321 u20 20),Z1328,Z1328⟩,⟨(R u45 Z2395 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3258⟩,⟨⟨Z502,(R Z4825 u8 8),Z502,Z502⟩,⟨(R u29 Z1503 29),Z5457,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3467⟩,⟨⟨(R u80 Z827 80),Z5070,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨Z2831,(R (R Z6576 u44 44) u108 108),Z2831,Z2831⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4377,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5244,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2204,(R (R Z5749 u56 56) u120 120),Z2204,Z2204⟩,⟨Z3046,(R Z7500 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z315,(R (R Z4768 u8 8) u20 20),Z315,Z315⟩,⟨Z1365,(R Z5351 u20 20),Z1365,Z1365⟩,⟨(R u80 Z2471 80),Z5994,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3313⟩,⟨⟨(R u76 Z545 76),(R Z4842 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),Z5496,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6270,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3547⟩,⟨⟨Z920,(R (R Z5098 u56 56) u120 120),Z920,Z920⟩,⟨Z1894,(R Z5627 u103 103),Z1894,Z1894⟩,⟨Z2946,Z6618,Z2946,Z2946⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5147,Z971,Z971⟩,⟨Z1980,(R (R Z5668 u56 56) u120 120),Z1980,Z1980⟩,⟨Z2984,Z6662,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z185 76),Z4503,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1196 u88 88),(R (R Z5273 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2315 109),Z5787,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7626 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4794 u8 8) u20 20),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1412,(R Z5401 u20 20),Z1412,Z1412⟩,⟨(R u113 Z2517 113),Z6052,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3353⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4873 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5538 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),(R Z6398 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4003 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R Z5193 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2069,(R (R Z5704 u56 56) u120 120),Z2069,Z2069⟩,⟨Z3000,(R Z6970 u64 64),Z3000,Z3000⟩⟩,⟨⟨Z255,(R (R Z4657 u56 56) u120 120),Z255,Z255⟩,⟨(R u93 Z1292 93),Z5306,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z478,(R Z4812 u8 8),Z478,Z478⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6098 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3430⟩,⟨⟨Z768,(R (R (R Z4900 u8 8) u56 56) u120 120),Z768,Z768⟩,⟨Z1789,(R (R Z5577 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2779,(R Z6448 u64 64),Z2779,Z2779⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),Z5220,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨Z3031,(R (R Z7208 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨Z290,(R Z4754 u8 8),Z290,Z290⟩,⟨Z1341,(R Z5325 u20 20),Z1341,Z1341⟩,⟨(R u109 Z2409 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3263⟩,⟨⟨Z510,(R Z4829 u8 8),Z510,Z510⟩,⟨(R u29 Z1507 29),Z5462,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5076 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 Z1847 98),Z5603,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6586,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4406 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5250 u103 103),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2211 u44 44),Z5754,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3050,Z7535,Z3050,Z3050⟩⟩,⟨⟨(R Z321 u8 8),(R Z4772 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1376,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1376,Z1376⟩,⟨(R u49 Z2492 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3317⟩,⟨⟨Z550,(R Z4848 u8 8),Z550,Z550⟩,⟨(R u93 Z1581 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2664,Z6286,Z2664,Z2664⟩,Z3564⟩,⟨⟨Z924,Z5103,Z924,Z924⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5643 u56 56) u120 120),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2959,(R (R Z6630 u44 44) u108 108),Z2959,Z2959⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,Z5164,Z981,Z981⟩,⟨Z1990,Z5678,Z1990,Z1990⟩,⟨Z2988,Z6694,Z2988,Z2988⟩⟩,⟨⟨Z194,Z4529,Z194,Z194⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2319 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4798 u8 8) u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1426,Z1426⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u98 Z1753 98),Z5544,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2734,Z6416,Z2734,Z2734⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4034 u8 8) u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R Z5202 u20 20),Z1042,Z1042⟩,⟨(R (R Z2081 u103 103) u120 120),Z5714,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3011,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z267,Z4683,Z267,Z267⟩,⟨Z1307,Z5310,Z1307,Z1307⟩,⟨(R u109 Z2365 109),Z5846,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),(R Z7817 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4816 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),(R Z5446 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),Z6118,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5057 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5583 u56 56) u120 120),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2783 u120 120),(R (R (R Z6508 u44 44) u92 92) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),Z5234,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5740,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3035,(R (R Z7313 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z294,(R Z4758 u8 8),Z294,Z294⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5333 u20 20),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2424 109),Z5954,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3296⟩,⟨⟨Z529,(R (R (R Z4834 u8 8) u56 56) u120 120),Z529,Z529⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u113 Z2615 113),Z6228,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5086 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1856 98),Z5607,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2907 49),(R Z6598 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4431,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1152 24),Z5255,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2234,(R Z5762 u103 103),Z2234,Z2234⟩,⟨Z3061,(R (R Z7539 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z340,(R Z4777 u8 8),Z340,Z340⟩,⟨Z1383,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1383,Z1383⟩,⟨(R u49 Z2497 49),Z6014,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3321⟩,⟨⟨Z557,(R Z4852 u8 8),Z557,Z557⟩,⟨(R u93 Z1591 93),Z5508,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2674,Z6366,Z2674,Z2674⟩,Z3581⟩,⟨⟨Z930,Z5127,Z930,Z930⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z5648 u56 56) u120 120),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2967,(R (R Z6638 u44 44) u108 108),Z2967,Z2967⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z5177,Z986,Z986⟩,⟨Z2001,(R (R Z5689 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2992,(R Z6730 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4539 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5290 u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2323 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7769 u44 44) u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4802 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2531 49),Z6078,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4885 u8 8) u56 56) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5558,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2754,Z6426,Z2754,Z2754⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4175 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z5210,Z1065,Z1065⟩,⟨Z2107,Z5718,Z2107,Z2107⟩,⟨Z3017,Z7091,Z3017,Z3017⟩⟩,⟨⟨Z276,(R (R Z4711 u56 56) u120 120),Z276,Z276⟩,⟨Z1321,(R Z5315 u20 20),Z1321,Z1321⟩,⟨(R u45 Z2384 45),Z5852,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3246,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u76 Z498 76),(R Z4820 u8 8),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1498 93),Z5452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2587 49),Z6138,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5062,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5593,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2802,(R Z6520 u92 92),Z2802,Z2802⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4357,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨(R u98 Z2180 98),Z5744,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3042,(R Z7376 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z298,(R (R (R Z4764 u8 8) u56 56) u120 120),Z298,Z298⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5340 u20 20),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5974,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3303⟩,⟨⟨(R u76 Z541 76),(R Z4838 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1557 29),(R Z5487 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,Z6260,Z2628,Z2628⟩,Z3521⟩,⟨⟨(R Z904 u20 20),Z5092,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u45 Z1873 45),Z5614,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2933 113),Z6606,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4461,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1164,(R Z5260 u103 103),Z1164,Z1164⟩,⟨(R Z2238 u108 108),Z5772,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3079,(R (R Z7550 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z349 u103 103),(R Z4783 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1403,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1403,Z1403⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3331⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4858 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1595 93),Z5525,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2678,(R (R Z6376 u44 44) u108 108),Z2678,Z2678⟩,Z3591⟩,⟨⟨Z936,Z5135,Z936,Z936⟩,⟨Z1960,(R Z5655 u103 103),Z1960,Z1960⟩,⟨Z2972,(R (R Z6646 u44 44) u108 108),Z2972,Z2972⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R (R Z5144 u56 56) u120 120),Z968,Z968⟩,⟨(R u98 Z1967 98),Z5662,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2979,Z6656,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z181 76),Z4487,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1191,Z5266,Z1191,Z1191⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5783 u56 56) u120 120),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7614 u44 44) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1409 u92 92),(R (R Z5395 u20 20) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3341⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4867 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5531,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2693 49),Z6390,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3616⟩⟩,⟨⟨⟨Z35,(R Z3994 u8 8),Z35,Z35⟩,⟨Z1031,(R (R Z5188 u56 56) u120 120),Z1031,Z1031⟩,⟨Z2035,Z5701,Z2035,Z2035⟩,⟨Z2997,Z6950,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z233 65),Z4581,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5301,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u94 94),(R (R Z7798 u44 44) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z466,(R (R (R Z4809 u8 8) u56 56) u120 120),Z466,Z466⟩,⟨(R u29 Z1476 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2553 113),Z6088,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩,⟨⟨Z750,(R (R (R Z4894 u8 8) u56 56) u120 120),Z750,Z750⟩,⟨Z1765,(R (R Z5568 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2770,Z6442,Z2770,Z2770⟩,Z3703⟩⟩,⟨⟨⟨Z88,(R Z4263 u20 20),Z88,Z88⟩,⟨(R u93 Z1083 93),Z5216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),(R Z5730 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3028,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z285,(R Z4751 u8 8),Z285,Z285⟩,⟨Z1329,(R Z5322 u20 20),Z1329,Z1329⟩,⟨(R u45 Z2396 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3259⟩,⟨⟨Z503,(R Z4826 u8 8),Z503,Z503⟩,⟨(R u29 Z1504 29),Z5458,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2602 113),(R Z6166 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5071,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R (R Z2834 u103 103) u120 120),Z6578,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4390 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5245,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2205,Z5750,Z2205,Z2205⟩,⟨Z3047,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3047,Z3047⟩⟩,⟨⟨Z317,(R Z4769 u8 8),Z317,Z317⟩,⟨Z1368,(R (R Z5355 u20 20) u103 103),Z1368,Z1368⟩,⟨(R u80 Z2481 80),Z5995,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),Z5497,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6272,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3550⟩,⟨⟨Z921,Z5099,Z921,Z921⟩,⟨(R u109 Z1905 109),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2952,Z6622,Z2952,Z2952⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,(R (R Z5153 u56 56) u120 120),Z972,Z972⟩,⟨Z1983,Z5669,Z1983,Z1983⟩,⟨Z2985,Z6666,Z2985,Z2985⟩⟩,⟨⟨Z186,Z4505,Z186,Z186⟩,⟨(R Z1197 u88 88),Z5275,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2316 109),(R Z5789 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7629 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1414,(R Z5402 u20 20),Z1414,Z1414⟩,⟨(R u113 Z2519 113),(R Z6058 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4874 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1749 98),Z5539,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2719 113),(R Z6400 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4018 u8 8) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R Z5196 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5707,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3005,(R (R (R Z6985 u44 44) u92 92) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z256,Z4663,Z256,Z256⟩,⟨(R u93 Z1293 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,(R Z7807 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z483 u12 12),(R Z4813 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),(R Z6100 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩,⟨⟨Z776,(R Z4901 u8 8),Z776,Z776⟩,⟨Z1799,Z5578,Z1799,Z1799⟩,⟨Z2780,(R Z6500 u92 92),Z2780,Z2780⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4303 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1098 24),Z5224,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2146,Z5736,Z2146,Z2146⟩,⟨Z3032,(R Z7271 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z291,(R Z4755 u8 8),Z291,Z291⟩,⟨Z1342,(R Z5326 u20 20),Z1342,Z1342⟩,⟨(R u109 Z2411 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3291⟩,⟨⟨Z512,(R (R Z4830 u8 8) u103 103),Z512,Z512⟩,⟨(R u29 Z1508 29),Z5463,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2612 113),Z6198,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5081 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1848 98),(R (R Z5604 u56 56) u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6588,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3769⟩⟩,⟨⟨⟨Z139,Z4413,Z139,Z139⟩,⟨Z1148,Z5251,Z1148,Z1148⟩,⟨(R Z2212 u44 44),(R (R Z5757 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3051,Z7536,Z3051,Z3051⟩⟩,⟨⟨(R Z323 u8 8),(R Z4773 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1380,(R Z5361 u20 20),Z1380,Z1380⟩,⟨(R u49 Z2493 49),Z6006,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3318⟩,⟨⟨Z551,(R Z4849 u8 8),Z551,Z551⟩,⟨(R u93 Z1582 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2668,(R Z6290 u64 64),Z2668,Z2668⟩,Z3566⟩,⟨⟨Z925,Z5104,Z925,Z925⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,⟨Z2962,(R (R Z6632 u44 44) u108 108),Z2962,Z2962⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R (R (R Z5168 u56 56) u103 103) u120 120),Z983,Z983⟩,⟨Z1993,Z5679,Z1993,Z1993⟩,⟨Z2989,Z6696,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z195 1),Z4531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R Z5286 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2320 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7708 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4799 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5409 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4880 u8 8) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u98 Z1755 98),(R (R Z5547 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2742,Z6418,Z2742,Z2742⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4035 u8 8) u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2082 u120 120),Z5715,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3012,(R Z7030 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z270 u8 8),Z4691,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,Z5312,Z1310,Z1310⟩,⟨Z2381,(R (R Z5847 u56 56) u120 120),Z2381,Z2381⟩,⟨Z3242,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z495,(R Z4817 u8 8),Z495,Z495⟩,⟨(R u93 Z1495 93),Z5447,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2578 49),(R Z6126 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5058,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5584,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2784 u120 120),(R Z6512 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4338 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),Z5235,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z2170 98),Z5741,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3037,Z7318,Z3037,Z3037⟩⟩,⟨⟨Z295,(R Z4759 u8 8),Z295,Z295⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5335 u20 20),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2433 u103 103),Z5960,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3297⟩,⟨⟨Z531,(R Z4835 u8 8),Z531,Z531⟩,⟨(R u29 Z1554 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6238,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩,⟨⟨Z883,(R Z5087 u20 20),Z883,Z883⟩,⟨(R u98 Z1857 98),Z5608,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2921 113),(R Z6600 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4443,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1154 24),Z5256,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2235,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2235,Z2235⟩,⟨Z3067,(R (R Z7546 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z343,(R (R (R Z4780 u8 8) u56 56) u120 120),Z343,Z343⟩,⟨Z1400,(R (R Z5374 u20 20) u103 103),Z1400,Z1400⟩,⟨(R u49 Z2499 49),Z6016,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3323⟩,⟨⟨Z558,(R (R (R Z4855 u8 8) u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1592 93),Z5516,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2675 u120 120),Z6368,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3582⟩,⟨⟨Z932,Z5129,Z932,Z932⟩,⟨(R u98 Z1951 98),(R (R Z5649 u56 56) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2968,(R (R Z6640 u44 44) u108 108),Z2968,Z2968⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R Z5179 u56 56) u120 120),Z988,Z988⟩,⟨Z2003,Z5691,Z2003,Z2003⟩,⟨Z2993,(R (R (R Z6832 u44 44) u92 92) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z221 65),Z4545,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z5291 u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2324 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4803 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2549 113),Z6080,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩,⟨⟨Z724,(R Z4886 u8 8),Z724,Z724⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5559 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2756 u56 56),Z6428,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4222 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,(R Z7106 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z277,(R (R Z4715 u56 56) u120 120),Z277,Z277⟩,⟨Z1322,(R Z5316 u20 20),Z1322,Z1322⟩,⟨(R u45 Z2385 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5453,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2588 49),(R (R Z6142 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5066,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1818,(R (R Z5594 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2807,(R Z6528 u92 92),Z2807,Z2807⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4361,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨(R u98 Z2182 98),Z5746,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3043,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z299,(R Z4765 u8 8),Z299,Z299⟩,⟨Z1360,(R Z5347 u20 20),Z1360,Z1360⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5980,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3309⟩,⟨⟨(R u76 Z542 76),(R Z4839 u8 8),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6262,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3525⟩,⟨⟨(R Z905 u20 20),Z5093,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u45 Z1879 45),(R Z5617 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2934 113),Z6611,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4467,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5261,Z1167,Z1167⟩,⟨(R Z2239 u108 108),(R (R Z5775 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3080,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4785 u8 8) u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1404,(R Z5388 u20 20),Z1404,Z1404⟩,⟨(R u113 Z2506 113),(R Z6026 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4860 u8 8) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1604,Z5526,Z1604,Z1604⟩,⟨(R Z2679 u120 120),Z6378,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3596⟩,⟨⟨(R Z957 u20 20),Z5136,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1961 98),Z5658,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2973,(R (R Z6648 u44 44) u108 108),Z2973,Z2973⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z5145,Z969,Z969⟩,⟨(R u98 Z1969 98),(R Z5664 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2982,Z6658,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z182 76),Z4491,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨(R u109 Z2313 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7616 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z383,(R (R Z4792 u8 8) u20 20),Z383,Z383⟩,⟨(R Z1410 u92 92),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2514 113),Z6048,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4868 u8 8) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z6391,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3999 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5189 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2041,(R (R Z5702 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2998,(R (R Z6952 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z244,(R Z4641 u103 103),Z244,Z244⟩,⟨(R u93 Z1286 93),Z5302,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2358 109),(R Z5829 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u94 94),(R (R Z7800 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z476,(R Z4810 u8 8),Z476,Z476⟩,⟨(R u29 Z1483 29),Z5432,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6094,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3424⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨Z2777,Z6444,Z2777,Z2777⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4265 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,(R (R Z5218 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u109 Z2128 109),(R Z5731 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3029,(R Z7169 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z286,(R (R Z4752 u8 8) u20 20),Z286,Z286⟩,⟨Z1330,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2397 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3260⟩,⟨⟨Z504,(R Z4827 u8 8),Z504,Z504⟩,⟨(R u29 Z1505 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2603 113),(R Z6168 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1842 u34 34) u44 44),Z5601,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R Z2835 u120 120),Z6580,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4401,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5246,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2209,Z5751,Z2209,Z2209⟩,⟨Z3048,(R Z7520 u92 92),Z3048,Z3048⟩⟩,⟨⟨Z318,(R Z4770 u8 8),Z318,Z318⟩,⟨Z1369,(R Z5356 u20 20),Z1369,Z1369⟩,⟨(R Z2482 u108 108),Z5996,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u76 Z547 76),(R Z4846 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),Z5498,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2662,Z6278,Z2662,Z2662⟩,Z3555⟩,⟨⟨Z922,Z5100,Z922,Z922⟩,⟨(R u109 Z1906 109),Z5636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2953,(R Z6625 u64 64),Z2953,Z2953⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,(R (R Z5161 u56 56) u120 120),Z979,Z979⟩,⟨Z1984,Z5671,Z1984,Z1984⟩,⟨Z2986,Z6676,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z187 76),(R Z4521 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1198 u88 88),(R (R Z5281 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2317 109),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7631 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4796 u8 8) u20 20),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1417,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1417,Z1417⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6060 u92 92),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3357⟩,⟨⟨Z671,(R Z4875 u8 8),Z671,Z671⟩,⟨(R u98 Z1750 98),Z5540,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2720 113),(R Z6408 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5197 u20 20),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2078 u103 103),(R Z5709 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3006,(R Z7008 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z264,Z4671,Z264,Z264⟩,⟨(R u93 Z1299 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),(R Z7811 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4814 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6106,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4902 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1800,(R (R Z5581 u56 56) u120 120),Z1800,Z1800⟩,⟨(R Z2781 u120 120),(R Z6502 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4311 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1099 24),Z5230,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z5737,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3033,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z292,(R Z4756 u8 8),Z292,Z292⟩,⟨Z1343,(R Z5328 u20 20),Z1343,Z1343⟩,⟨(R u109 Z2420 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3293⟩,⟨⟨Z524,(R Z4831 u8 8),Z524,Z524⟩,⟨(R u29 Z1509 29),Z5464,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2613 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5082 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z5605,Z1850,Z1850⟩,⟨(R Z2839 u103 103),Z6594,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3771⟩⟩,⟨⟨⟨Z141,Z4423,Z141,Z141⟩,⟨(R u24 Z1149 24),Z5253,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2229,Z5759,Z2229,Z2229⟩,⟨Z3052,Z7537,Z3052,Z3052⟩⟩,⟨⟨Z329,(R Z4775 u8 8),Z329,Z329⟩,⟨Z1381,(R Z5362 u20 20),Z1381,Z1381⟩,⟨(R u49 Z2494 49),Z6007,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3319⟩,⟨⟨Z554,(R Z4850 u8 8),Z554,Z554⟩,⟨(R u93 Z1583 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2669,Z6350,Z2669,Z2669⟩,Z3572⟩,⟨⟨Z926,(R (R Z5111 u56 56) u120 120),Z926,Z926⟩,⟨Z1940,Z5646,Z1940,Z1940⟩,⟨Z2964,(R (R Z6634 u44 44) u108 108),Z2964,Z2964⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R Z5171 u103 103),Z984,Z984⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨Z2990,(R Z6700 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4537 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u109 Z2321 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7711 u64 64) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4800 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5411 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u49 Z2527 49),(R (R Z6074 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩,⟨⟨(R u80 Z708 80),(R (R Z4881 u8 8) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u98 Z1756 98),(R (R Z5555 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2751,(R (R Z6422 u44 44) u108 108),Z2751,Z2751⟩,Z3665⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4039 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u29 Z1050 29),(R Z5205 u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨Z3015,(R Z7035 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4693 u56 56) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1311,(R Z5313 u20 20),Z1311,Z1311⟩,⟨Z2382,(R (R Z5848 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3243,(R (R Z7825 u44 44) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4818 u8 8) u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1496 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),Z6134,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z5059,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5587,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2786 u120 120),(R Z6516 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4341,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1109 24),Z5238,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u98 Z2171 98),Z5742,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3038,(R Z7369 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z296,(R (R Z4760 u8 8) u103 103),Z296,Z296⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5336 u20 20) u56 56) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,Z3300⟩,⟨⟨(R Z536 u12 12),(R Z4836 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5480,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),Z6242,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩,⟨⟨Z900,Z5090,Z900,Z900⟩,⟨(R u98 Z1860 98),(R Z5609 u103 103),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2927 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4447,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1155 24),Z5257,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2236 u108 108),(R Z5766 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7548 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z347,(R Z4781 u8 8),Z347,Z347⟩,⟨Z1401,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2501 49),Z6019,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3325⟩,⟨⟨Z564,(R Z4856 u8 8),Z564,Z564⟩,⟨(R u93 Z1593 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2676 u120 120),(R (R Z6374 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3585⟩,⟨⟨Z933,Z5131,Z933,Z933⟩,⟨(R u98 Z1956 98),Z5652,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2969,(R (R Z6643 u44 44) u108 108),Z2969,Z2969⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u8 8) u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z5183 u56 56) u120 120),Z1018,Z1018⟩,⟨Z2030,(R (R Z5694 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2994,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z226 65),Z4549,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5294 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2325 109),(R Z5823 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7793 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z455,(R Z4804 u8 8),Z455,Z455⟩,⟨(R u29 Z1472 29),(R Z5416 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2550 113),Z6082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3390⟩,⟨⟨(R Z746 u16 16),(R Z4887 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5561 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2757 u56 56),Z6432,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4239 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),Z5722,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3021,(R (R (R Z7121 u44 44) u92 92) u108 108),Z3021,Z3021⟩⟩,⟨⟨Z281,(R (R Z4717 u56 56) u120 120),Z281,Z281⟩,⟨Z1323,(R Z5317 u20 20),Z1323,Z1323⟩,⟨(R u45 Z2386 45),Z5856,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3255⟩,⟨⟨(R u76 Z500 76),(R Z4823 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2589 49),Z6146,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5067,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1824,Z5596,Z1824,Z1824⟩,⟨(R Z2810 u56 56),Z6570,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4365,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨(R Z2185 u108 108),(R (R Z5747 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,Z7492,Z3044,Z3044⟩⟩,⟨⟨Z300,(R Z4766 u8 8),Z300,Z300⟩,⟨Z1362,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1362,Z1362⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5986 u92 92),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u76 Z543 76),(R Z4840 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),Z5493,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6266 u44 44) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3545⟩,⟨⟨(R Z906 u20 20),(R Z5094 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1880 45),(R (R Z5621 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2939 113),Z6612,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4469,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1186,Z5262,Z1186,Z1186⟩,⟨(R Z2240 u108 108),Z5776,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3083,(R Z7604 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4787 u8 8) u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1406,(R Z5389 u20 20),Z1406,Z1406⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3335⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4861 u8 8),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R Z2680 u120 120),Z6382,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3613⟩,⟨⟨(R Z959 u20 20),Z5137,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1962 98),(R (R Z5659 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2975,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2975,Z2975⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31991 ok31991)
