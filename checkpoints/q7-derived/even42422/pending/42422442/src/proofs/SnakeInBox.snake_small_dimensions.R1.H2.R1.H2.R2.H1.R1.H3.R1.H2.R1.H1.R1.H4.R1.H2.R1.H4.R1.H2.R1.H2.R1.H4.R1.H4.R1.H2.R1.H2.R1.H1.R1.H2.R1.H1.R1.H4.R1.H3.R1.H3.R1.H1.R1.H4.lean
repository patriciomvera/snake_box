import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s26110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 98966650126366) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 1130537656284774412) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541313192) (lf 114362363281476) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9740205152082650513412) (lf 810742501865848876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886327468) (lf 117659019165736) (lf 12886327468) (lf 12886327468)) (node (lf 7449698375) (lf 1130494776941264932) (lf 7449698375) (lf 7449698375)) (node (lf 1135041812513849524) (lf 9002947965552190685254) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 105564793733166) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761493) (lf 7674521149379438624776) (lf 1761493) (lf 1761493)) (lf 3211529)) (node (node (lf 990895282651873428) (lf 8264925057125391384604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 8265105220901695832128) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581)) (lf 3260741))) (node (node (node (lf 1597579) (lf 900805692213452828) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 112160789856286) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1130511268542185492) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 129757942218856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946263563) (lf 864786796906020910) (lf 1946263563) (lf 1946263563)) (node (lf 64324987412501) (lf 8264952087519248678956) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 1044936279022436408) (lf 123159329734856) (lf 123159329734856)) (lf 7986913385)) (node (node (lf 14295408773) (lf 14228414548) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 8264961099116549947444) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 6789149491433807593480) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9298167931624653324364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 8781587005880947834894) (lf 7315726437) (lf 7315726437)) (lf 3539279))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856010252) (lf 7379481348182792060968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 9002839860469435924516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707908) (lf 1008905279020490804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859460773) (lf 9298059827641410191404) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 1130517868967493702) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719037)) (node (node (lf 12282159239) (lf 16912769148) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 9298113875234985246772) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 8781587002582412951560) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1130481580922486792) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 127553416003606) (lf 15906676901) (lf 15906676901)) (lf 3408225))) (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 9298023796645367906344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 16846028880) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 7674737348549831868472) (lf 7852679221) (lf 7852679221))) (node (node (lf 1006739465) (lf 918839888039215168) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 7527082325669036064814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 140754334580840) (lf 65426781003799) (lf 65426781003799)) (lf 141304157438144)) (node (node (lf 101165137297544) (lf 8264898035527627112476) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094009373) (lf 9298077847537477845046) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 101164465455116) (lf 123160269340830) (lf 123160269340830)) (lf 3178809)) (node (node (lf 8486322024707362447522) (lf 6641611579735509680158) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 1130537656016338952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 108862791794726) (lf 16577847527) (lf 16577847527)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 9297978755151535980574) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 10403037198) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 17181474884) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490266249) (lf 864785697394393132) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 140754334023716) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153049061244076102) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 8265060175009817395246) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 107761266884616) (lf 15101239497) (lf 15101239497)) (lf 3457297)) (node (node (lf 1288046537603203086) (lf 8264952078723155656732) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 516151) (lf 138551351017536) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 129751902421006) (lf 1876131) (lf 1876131)) (lf 3211591))) (node (node (node (lf 872488965) (lf 954870333855924252) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 8265105202209998159902) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 1130533258775068692) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598604) (lf 134156257230956) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167620109) (lf 13087653934) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864341) (lf 7527091331768779194412) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 1130537659237564472) (lf 123159329734856) (lf 123159329734856)) (lf 206716105818216)) (node (node (lf 7822230220957683957892) (lf 1135023667417153620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 7527136372163099492404) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1153012773199069192) (lf 2056415) (lf 2056415)) (lf 3490079)) (node (node (lf 1466531) (lf 8265060165114212745244) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 123159530176596) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 9076897040647423164430) (lf 7852630117) (lf 7852630117)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 878300893987373086) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 7822230227550390878248) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 11141341222) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 7674674288259443916838) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154370575) (lf 1135006070465912884) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 112161729380396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 1130537660177088582) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445872513900345000124)) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 138550545711156) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 9076842994153359736840) (lf 8389369885) (lf 8389369885)) (lf 3359023)) (node (node (lf 30239724216359) (lf 92369580261406) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 16845438984) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 774711505823563816) (lf 11208302727) (lf 11208302727)) (node (lf 12819226791) (lf 8265042157312772997160) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 16846258284) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566517) (lf 9002947957855609290808) (lf 8389566517) (lf 8389566517))) (node (node (lf 149534520999944) (lf 1008911876090257472) (lf 149534520999944) (lf 149534520999944)) (node (lf 101717107859607) (lf 9297969756748374245422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540295949585891350) (lf 1130537662861443182) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3195139)) (node (node (lf 1286299) (lf 6715389547731715719196) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (node (lf 23623114844) (lf 127552744914956) (lf 23623114844) (lf 23623114844)) (lf 3506491)) (node (node (lf 1384489) (lf 7822203200455068467230) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1130484879725854732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 135251071254566) (lf 16577781927) (lf 16577781927)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 711654507528044572) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 8265006123018195828766) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1130531059349127182) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 135253218738246) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 963864889196724268) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 8264925065921484406828) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 1130531060959739942) (lf 663625) (lf 663625)) (node (lf 7986667575) (lf 9076843033735778336848) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 13691543628) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 116559910174766) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344712) (lf 129751499767816) (lf 123159665344712) (lf 123159665344712)) (lf 3162391)) (node (node (lf 855771350710796430) (lf 7896026204447548293148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 17181032462) (lf 1892515) (lf 1892515)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 1008895937198424092) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 138549069316126) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 140754333892628) (lf 14027399305) (lf 14027399305)) (node (lf 9298226494919463764140) (lf 17181818990) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112710479093899) (lf 864790088998453300) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025196665124454420) (lf 100067101294636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933395) (lf 936856485035114564) (lf 5704933395) (lf 5704933395)) (lf 2056435)) (node (node (lf 10256777044238822162438) (lf 14362001475) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834534455200006170) (lf 9298023803242437673012) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 7674728314962298044424) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 9298167937122211463254) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 101165002326036) (lf 7852564517) (lf 7852564517)) (lf 3490135))) (node (node (node (lf 1105927) (lf 900827138461597726) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7084369471799921393704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 13153894427) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 7674737338654227218470) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 1130533262801600592) (lf 14832804037) (lf 14832804037)) (lf 210014640652350)) (node (node (lf 1237141) (lf 7822131141761518780444) (lf 1237141) (lf 1237141)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1153055654153191432) (lf 14832804045) (lf 14832804045)) (lf 3195187)) (node (node (lf 88859811120682653817520134) (lf 7084324430306089467934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1130504670667014152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 91270471270436) (lf 7449927719) (lf 7449927719)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 900812289283219496) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 7896125290236420390952) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 16375832692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 1153030369411907652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 140754334679156) (lf 16577716439) (lf 16577716439)) (lf 3350935)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 135249326424076) (lf 17248821471) (lf 17248821471)) (lf 3408193)) (node (node (lf 31338833174537) (lf 9297942726354516951070) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 1130504670935449612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047028777) (lf 114361557975096) (lf 7047028777) (lf 7047028777)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 878300893853155356) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 9298059819944828796958) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035271) (lf 140754333843470) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 130855843250256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 1135001672419401772) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 140754334040102) (lf 6510223437) (lf 6510223437)) (node (lf 135805928128694) (lf 9076897090125446414440) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537312389) (lf 963886874261880899) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 123156980039726) (lf 12953526455) (lf 12953526455)) (node (lf 1558296054108602394) (lf 6125057697579801018376) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3391773)) (node (node (lf 8191210140077751713934) (lf 7379562406379015110684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 9298113888429124780108) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1153022669206519822) (lf 1990851) (lf 1990851)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7895981175048344272936) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 1130511268676403222) (lf 630859) (lf 630859)) (node (lf 7449960495) (lf 6789149506826970382372) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907278172292) (lf 954870335466537012) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 7896071249239915102252) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1130534361507938372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711436585663037500)) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (node (lf 1548443) (lf 8265060178308352278580) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9002902895471056437256) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 99517145063557) (lf 123155772080156) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 2056219) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 135249863294996) (lf 15638241477) (lf 15638241477)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 954870333990141982) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 8264961092519480180776) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 13288824902) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 1153049059096592422) (lf 16577880243) (lf 16577880243))) (node (node (lf 95667109314694) (lf 13087719478) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 1130533264412213352) (lf 16443416725) (lf 16443416725)) (lf 141304224555201)) (node (node (lf 12416360585) (lf 9297870667660967264284) (lf 12416360585) (lf 12416360585)) (node (lf 8389140541) (lf 7896107283534492270646) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 127005875314855) (lf 7895981169550786134046) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 1044920334828765192) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 134151425392676) (lf 16040927463) (lf 16040927463)) (lf 3244397))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (node (lf 12953444521) (lf 8265096200508301541416) (lf 12953444521) (lf 12953444521)) (node (lf 7449747531) (lf 16846340214) (lf 7449747531) (lf 7449747531)) (node (lf 139104664461493) (lf 1153055658179723332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 78074452492296) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 103914386137229) (lf 7084333436405832597532) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 9298077853035035983936) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 82472901722126) (lf 17248821457) (lf 17248821457)) (lf 3547567)) (node (node (lf 57728185999397) (lf 7527082316872943042590) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 936833944040112140) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 134152767569976) (lf 128108541542600) (lf 128108541542600)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 9297969747952281223198) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 1130538755796418572) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108407095464) (lf 127556503011396) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11342520455) (lf 810742495423397932) (lf 11342520455) (lf 11342520455)) (node (lf 12886327464) (lf 123156577386536) (lf 12886327464) (lf 12886327464)) (node (lf 7449665551) (lf 828752501791981604) (lf 7449665551) (lf 7449665551)) (node (lf 1103514964915290292) (lf 9076734941847163109446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543159) (lf 9298023799943902789678) (lf 4362543159) (lf 4362543159)) (node (lf 15101255881) (lf 90169080578056) (lf 15101255881) (lf 15101255881)) (lf 3293449)) (node (node (lf 990895282651873420) (lf 95667980976156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 108861181181966) (lf 1925349) (lf 1925349)) (lf 3293509))) (node (node (node (lf 1335443) (lf 918820090991370268) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9298077834343338311710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 1130512368053829652) (lf 14027399365) (lf 14027399365)) (node (lf 139104127590605) (lf 134155988795496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 24740957888523) (lf 918829992434565166) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538930286629) (lf 98967589650476) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027423944) (lf 1130531062167699512) (lf 14027423944) (lf 14027423944)) (lf 7986913337)) (node (node (lf 14295670933) (lf 14228676692) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 7305658325498614562824) (lf 1810587) (lf 1810587)) (lf 3408159)) (node (node (lf 1351843) (lf 9298023790048298139676) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 138552156323916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1153035863346249742) (lf 7852597349) (lf 7852597349)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 878297595452440606) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 8264925063722461151272) (lf 11611234469) (lf 11611234469)) (node (lf 59928551710789) (lf 1130538756467507222) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877742) (lf 1153029267752779812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 7822338316140471222316) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 1130531063107223622) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104664527037)) (node (node (lf 14429642887) (lf 16912449603) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 8265105214304626065460) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 9002947931467330224136) (lf 6241820701) (lf 6241820701)) (lf 3326251)) (node (node (lf 8412526037914533249156) (lf 7084306415907579953182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 1130484879457419272) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 134150485868566) (lf 16443547845) (lf 16443547845)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 7527172394363048755240) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 15570526312) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415221) (lf 1153030368606601272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5435940877) (lf 918839882200670272) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730988573316399126) (lf 7822230230848925761582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1130534364192292972) (lf 65426780905495) (lf 65426780905495)) (lf 17248813248)) (node (node (lf 237595) (lf 92369446043676) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 116560447045686) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 3277113)) (node (node (lf 8486285992611741450374) (lf 6715398556030482104350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 1130538755527983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 114360350015526) (lf 16040911047) (lf 16040911047)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 7527136360068471586846) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532530700077023240) (lf 16845488142) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726091) (lf 114362497499206) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 864785690951942188) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717953587) (lf 6715398563727063498796) (lf 7717953587) (lf 7717953587)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (node (lf 974963) (lf 1153052359779008582) (lf 974963) (lf 974963))) (node (node (lf 46732801122309) (lf 1008918477656555596) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825639465) (lf 112161863598126) (lf 3825639465) (lf 3825639465)) (node (lf 1843413) (lf 108860778528776) (lf 1843413) (lf 1843413)) (lf 3522833)) (node (node (lf 1288063580369010710) (lf 98966515908636) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228243487) (lf 112163608428616) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 130851414065166) (lf 1925351) (lf 1925351)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 963859940924637212) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 1130534358286712852) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598572) (lf 135255768875116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5167751181) (lf 1135002771931029550) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 7822239236948668891180) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130538758749208632) (lf 1728595) (lf 1728595)) (lf 206716105818168)) (node (node (lf 1237015) (lf 1008923970718318627) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 7822284277342989189172) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 7674674271766769500168) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 9298167936022699835476) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 1153055654555844622) (lf 7315693637) (lf 7315693637)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 819741998096760862) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 8264952085320225423400) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 16845684774) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 253967) (lf 1135014320561684532) (lf 253967) (lf 253967)) (node (lf 9002839869819446395028) (lf 7896161321232462676012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509764628) (lf 1130538759688732742) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 9445872513899808129212)) (node (node (lf 7896026205551422750854) (lf 6715326497336932417564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 7527136373262611120182) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1153049057083326472) (lf 15101305037) (lf 15101305037)) (lf 3408175)) (node (node (lf 88858040197222780681601030) (lf 6420241643651337650206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 738675560167014408) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 7674674279463350894614) (lf 7449944167) (lf 7449944167)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 810740302842593320) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 109962437656616) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 15973179502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 9076734934150581715000) (lf 7852564533) (lf 7852564533))) (node (node (lf 149538950201356) (lf 1008913531800387648) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 1130538762373087342) (lf 14430134471) (lf 14430134471)) (lf 3219847)) (node (node (lf 1302683) (lf 7084324429206577840156) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 123157516910646) (lf 12953559197) (lf 12953559197)) (node (lf 193520556802128) (lf 129751768203276) (lf 193520556802128) (lf 193520556802128)) (lf 3522875)) (node (node (lf 31338833174565) (lf 7895990176750040891422) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 10403020812) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 17181229094) (lf 15503777959) (lf 15503777959)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 756694358065217564) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 1130533258372415502) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 17181491270) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1008900880973979692) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 794705) (lf 1130533259983028262) (lf 794705) (lf 794705)) (node (lf 7986667575) (lf 1153049061915164752) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 13691805772) (lf 14295408787) (lf 14295408787)) (node (lf 101717107974313) (lf 9298113871936450363438) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 134149546344456) (lf 761939) (lf 761939)) (lf 3211543)) (node (node (lf 999886538786652302) (lf 8264961085922410414108) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 7896161338824648720460) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 7674674275065304383502) (lf 1990891) (lf 1990891)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 6641602578033813061672) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 10403102742) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 135256305746036) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 918833290969448500) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 9297978762848117375020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718232147) (lf 1130517868833275972) (lf 7718232147) (lf 7718232147)) (lf 2056427)) (node (node (lf 10256777044239291965446) (lf 14362894422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 9002893888271801679880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260709)) (node (node (lf 88255274414891845003001860) (lf 9298113862040845713436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 138552827412566) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 107762072190996) (lf 6778560549) (lf 6778560549)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 918823944785068062) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 13154607172) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662547) (lf 8707800042780114944038) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 963877534855512118) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 117659287601196) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 1130537660848177232) (lf 16443482325) (lf 16443482325)) (lf 25636552766)) (node (node (lf 12416376969) (lf 7895918118056491204636) (lf 12416376969) (lf 12416376969)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (lf 3375413)) (node (node (lf 88859811120685952352403462) (lf 7379472335485979164702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1130511267736879112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 101166076067876) (lf 7986798663) (lf 7986798663)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 918826693899681832) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 8265060171711282511912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 16846323828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 8707800059272789360708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422740499) (lf 1135012670153392192) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650887) (lf 140754334695542) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 10478020865789331144716) (lf 94568469331996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 9298059838636526469184) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490641) (lf 17181016076) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 57728185999399) (lf 6715425577628246376478) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 882790748511567884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 127555697705016) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 819744752848519196) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 7822338308443889827870) (lf 15637749897) (lf 15637749897)) (node (lf 114912455614601) (lf 16845537300) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590604) (lf 134154378182736) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1130511270958104632) (lf 6510223433) (lf 6510223433)) (node (lf 1112522164304265398) (lf 1153056760912593012) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147990677) (lf 963886881576763476) (lf 12147990677) (lf 12147990677)) (node (lf 12416639145) (lf 9298167915131978907694) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 6789140484234552836104) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 303139) (lf 7527136358968959959068) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8265105227498765598796) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1153029266276384782) (lf 1990819) (lf 1990819)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 1134992876326379548) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 8264916056523206393896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 1130512368188047382) (lf 15772262603) (lf 15772262603)) (node (lf 909415) (lf 8560036937906308562980) (lf 909415) (lf 909415))) (node (node (lf 918820095354028164) (lf 963869287243235380) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447589) (lf 8265006130714777223212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130537660042870852) (lf 1744981) (lf 1744981)) (lf 1711436585662906428)) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 9076689871766028861448) (lf 8389402717) (lf 8389402717)) (lf 3211559)) (node (node (lf 99517413499013) (lf 9298167905236374257692) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 138005084799003) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 91269531746326) (lf 15638241445) (lf 15638241445)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 963857187447791646) (lf 1543626759) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 100066832859176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 16845946950) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1153056755678101542) (lf 2007157) (lf 2007157))) (node (node (lf 95668115988618) (lf 1135007172595253302) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424767508519) (lf 6715425586424339398702) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1130534363923857512) (lf 134704470204565) (lf 134704470204565)) (lf 17249042656)) (node (node (lf 1220745) (lf 7084306414808068325404) (lf 1220745) (lf 1220745)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 8559955859918876213260) (lf 16980353181) (lf 16980353181)) (lf 3359031)) (node (node (lf 100617059360903) (lf 8264916051025648255006) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 1130531058946473992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 135250937036836) (lf 16577798375) (lf 16577798375)) (lf 3309933))) (node (node (node (lf 2751537157) (lf 13087604776) (lf 2751537157) (lf 2751537157)) (node (lf 12953428137) (lf 116559507521576) (lf 12953428137) (lf 12953428137)) (node (lf 7449747527) (lf 2097179) (lf 7449747527) (lf 7449747527)) (node (lf 139104664330421) (lf 1153056757691367492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 7822284274044454305838) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1152999579059339272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 121506572181645) (lf 7527055294175667142684) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 7674521152677973508110) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178821)) (node (node (lf 57727112224777) (lf 7822230222052832739358) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1130517865075179532) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542568) (lf 135252279214136) (lf 128108541542568) (lf 128108541542568)) (lf 3473789))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 7084369466302363254814) (lf 12416524455) (lf 12416524455)) (node (lf 44535120437257) (lf 140747891376140) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 134153572876356) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 819749701120606252) (lf 13490004103) (lf 13490004103)) (node (lf 12886311080) (lf 9298167911833444024360) (lf 12886311080) (lf 12886311080)) (node (lf 1504246260973486094) (lf 1130504672546062372) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9298262528114529304756) (lf 1153035867104346182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801122323) (lf 954875282128011340) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655849) (lf 109962840309806) (lf 3825655849) (lf 3825655849)) (node (lf 1843415) (lf 91268592222216) (lf 1843415) (lf 1843415)) (lf 3326217)) (node (node (lf 8117414155484147122316) (lf 9297942725255005323292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 123158187999296) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (lf 3342661))) (node (node (node (lf 1597587) (lf 918841536836894748) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 116558836432926) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1130517865612050452) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 135255500439656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005381) (lf 954858784151855150) (lf 3020005381) (lf 3020005381)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097868) (lf 1130533261190987832) (lf 15034097868) (lf 15034097868)) (lf 7986815033)) (node (node (lf 99516339626117) (lf 1135023665269669972) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 9297978767246163886132) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 7674593206973476683784) (lf 1827027) (lf 1827027)) (lf 3440927)) (node (node (lf 1368227) (lf 109961632350236) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8265105231896812109908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 9003074035555431710734) (lf 7047258181) (lf 7047258181)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 810737553727979550) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 7379508369780556333096) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 11007123492) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040935598) (lf 1153030367264423972) (lf 16040935598) (lf 16040935598))) (node (node (lf 2080497675) (lf 12080930868) (lf 2080497675) (lf 2080497675)) (node (lf 6936804533563976614036) (lf 7896125292435443646508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 1130533262130511942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 117659824472116) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 9076734907762302648328) (lf 8389369933) (lf 8389369933)) (lf 3391789)) (node (node (lf 8412526040113556504708) (lf 7379454321087469649950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1130485978969063432) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 135249997512726) (lf 16443547813) (lf 16443547813)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 1134993975838007326) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 7822320299542938452008) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323533) (lf 16846225512) (lf 130306155323533) (lf 130306155323533)) (node (lf 64329148440629) (lf 8707800052675719594040) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5435940873) (lf 954868679756505152) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957927) (lf 8264952088618760306734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585891398) (lf 1130537662727225452) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 141304157438144)) (node (node (lf 253979) (lf 9297915703657241051164) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 9298113876334496874550) (lf 8389107741) (lf 8389107741)) (node (lf 193520556802128) (lf 108861046964236) (lf 193520556802128) (lf 193520556802128)) (lf 3359035)) (node (node (lf 8486322021408760414342) (lf 7084333437505344225310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 140754333794312) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 7822284265248361283614) (lf 12416524453) (lf 12416524453)) (node (lf 12101532530700077006856) (lf 1130511268139532302) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726059) (lf 127556637229126) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 918841537910636588) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7084333445201925619756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 663629) (lf 1130511269750145062) (lf 663629) (lf 663629)) (node (lf 974935) (lf 9076897071433748742214) (lf 974935) (lf 974935))) (node (node (lf 10182981059645083369476) (lf 1008918473160097859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543145) (lf 9298077843139431333934) (lf 4362543145) (lf 4362543145)) (node (lf 1745097) (lf 114358336749576) (lf 1745097) (lf 1745097)) (lf 3522835)) (node (node (lf 1288063580369010702) (lf 7084369465202851627036) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516143) (lf 116561655005256) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 134149948997646) (lf 1990887) (lf 1990887)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 963856087936163868) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1130537656821645332) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 17181802604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217805837) (lf 819754099167117364) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 7896026213243641315372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 140754334187576) (lf 5839167571) (lf 5839167571)) (lf 206715971502136)) (node (node (lf 47832447049751) (lf 1008923977362178134) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 8265006135112823734324) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 8560117987306438590472) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575609) (lf 138552693194836) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1153056754067488782) (lf 7315693605) (lf 7315693605)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 878301993499017246) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 98967321215016) (lf 15906218125) (lf 15906218125)) (node (lf 100344237589254090412032012) (lf 12349300792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 9076626837863919976486) (lf 7986913395) (lf 7986913395))) (node (node (lf 385039) (lf 954863187500105782) (lf 385039) (lf 385039)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 140754334302278) (lf 14295916741) (lf 14295916741)) (lf 9335178535360133824700)) (node (node (lf 10134659209) (lf 7084261378811794538524) (lf 10134659209) (lf 10134659209)) (node (lf 2056347) (lf 7822284278442500816950) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1153051256106614792) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 88859811120685952419553314) (lf 6641602572536254922782) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734143692805) (lf 1130494775062216712) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274567) (lf 7674728322658879438870) (lf 7047274567) (lf 7047274567)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 864783498371137576) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 9298059825442386935848) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 16846274670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852433461) (lf 9002902928456405270596) (lf 7852433461) (lf 7852433461))) (node (node (lf 149538950201352) (lf 12886237248) (lf 149538950201352) (lf 149538950201352)) (node (lf 135801968320663) (lf 7822239238048180518958) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 140754334629998) (lf 14430134423) (lf 14430134423)) (lf 3260675)) (node (node (lf 1269907) (lf 7822194192156302082076) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298167919530025418806) (lf 16980123837) (lf 16980123837)) (node (lf 23623114832) (lf 130851279847436) (lf 23623114832) (lf 23623114832)) (lf 3350935)) (node (node (lf 22542605918217) (lf 8264925058224903012382) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 16845471756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 107764488110136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 9298023791147809767454) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 1130537656418992142) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564993069) (lf 127557308317776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9297942734051098345516) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1130537658029604902) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259798) (lf 9003074071839315427408) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339626131) (lf 1135019264605519939) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 8265105211006091182126) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 135249057988616) (lf 761931) (lf 761931)) (lf 3277079)) (node (node (lf 999903581552459926) (lf 100066027552796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 8265096220299510841420) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 9002839848374808018958) (lf 1925315) (lf 1925315)) (lf 3440973))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 7379472340983537303592) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 16845553686) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 17181868148) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 954862087988478004) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 7527136367765052981292) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 1130531062973005892) (lf 16309199059) (lf 16309199059)) (lf 2072701)) (node (node (lf 10671546515) (lf 1135024764781297750) (lf 10671546515) (lf 10671546515)) (node (lf 1548467) (lf 9298059832039456702516) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1153029265873731592) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 99517413531813) (lf 8265105201110486532124) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 138553498501216) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 918821190502998046) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 7527091329569755938856) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 16845930564) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662515) (lf 9002947947960004640806) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 1008906383028650038) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 123156845821996) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416773) (lf 1130538760359821392) (lf 16443416773) (lf 16443416773)) (lf 25636487230)) (node (node (lf 1237129) (lf 8264852999531353325596) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 9298023804341949300790) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 81373255860236) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 100617059377319) (lf 7527046288075924013086) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 1130512367248523272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 114360215797796) (lf 7986798631) (lf 7986798631)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 918841537642201128) (lf 13355901063) (lf 13355901063)) (node (lf 11745468585) (lf 112161460944936) (lf 11745468585) (lf 11745468585)) (node (lf 8707854109071898083468) (lf 16509747227) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 9002947964452679057476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82814444134824463330082835) (lf 1135012667535679552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076626847213796245654) (lf 9297978763947629002798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430036119) (lf 5460866824533992112136) (lf 14430036119) (lf 14430036119)) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 9297933718055750565916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 8265060184905422045248) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 1153029266142167052) (lf 15101305041) (lf 15101305041)) (lf 3506497)) (node (node (lf 57727112241161) (lf 7084360459103108497438) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1130511268005314572) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 129754720993336) (lf 128108608430249) (lf 128108608430249)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 864780749122306076) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 7896125284738862252062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012103) (lf 1130494775867523092) (lf 15638012103) (lf 15638012103)) (node (lf 13429720636300764741676) (lf 135253889826896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7453250302387237781643) (lf 819750793317302307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7822230229749414133804) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 1130512370469748792) (lf 123709085556937) (lf 123709085556937)) (lf 135805122822326)) (node (node (lf 14295474325) (lf 1008922871206674499) (lf 14295474325) (lf 14295474325)) (node (lf 12953526453) (lf 138550143057966) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 319523) (lf 7822284264148849655836) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 117661435084876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8929278100447367282850) (lf 1153030365788028942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359))) (node (node (node (lf 78582687194285503361908741) (lf 1135014318951071772) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11068532857727317475340) (lf 9297933724652820332584) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 1130517865746268182) (lf 13758980235) (lf 13758980235)) (node (lf 909359) (lf 1153012775078117412) (lf 909359) (lf 909359))) (node (node (lf 918828891447050372) (lf 963869282075697204) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 9298023798844391161900) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1130538759554515012) (lf 46734814781461) (lf 46734814781461)) (lf 1711436585126035516)) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 1564851) (lf 7896161325630509187124) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1153030365385375752) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 6641602578041397330052) (lf 138548935098396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 17181925403) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 108861718052886) (lf 16443613413) (lf 16443613413)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 963877533244899358) (lf 2617368583) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 9297978760649094119464) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 13959299099) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566579) (lf 7674728341350577111096) (lf 8389566579) (lf 8389566579))) (node (node (lf 95668115988614) (lf 1135007169977540662) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424633159703) (lf 7084360467899201519662) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1130537662458789992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249042624)) (node (node (lf 1515669) (lf 7822176177757792567324) (lf 1515669) (lf 1515669)) (node (lf 4094074909) (lf 8265060179407863906358) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 90169349013516) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 1130533257969762312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 17181212708) (lf 15638257863) (lf 15638257863)) (lf 3342701))) (node (node (node (lf 4899020805) (lf 1134999476013858856) (lf 4899020805) (lf 4899020805)) (node (lf 105564794618024) (lf 9298113868637915480104) (lf 105564794618024) (lf 105564794618024)) (node (lf 5436399631) (lf 2097307) (lf 5436399631) (lf 5436399631)) (node (lf 1135041812513980628) (lf 8707800060372300988486) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 1008916280780783688) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255893) (lf 6124994647185017716744) (lf 15101255893) (lf 15101255893)) (lf 3547567)) (node (node (lf 846763051944411276) (lf 7822203199355556839452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 116561118134336) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 90169483231246) (lf 843877) (lf 843877)) (lf 3195205)) (node (node (lf 57728185999369) (lf 7896017198347805163550) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 1130531059214909452) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 17181376568) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506557))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 11342766217) (lf 100066161770526) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 140754333827084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 135253084520516) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342520453) (lf 864785690750451747) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (node (lf 1504262754050588686) (lf 1044925283906158628) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1135041811574325428) (lf 9076843028238220197958) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29139004465157) (lf 954875276826345539) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542185) (lf 7822338317239982850094) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761481) (lf 101164197019656) (lf 1761481) (lf 1761481)) (lf 3408145)) (node (node (lf 1302559) (lf 7379508363183486566428) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298167925027583557696) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 954852741669879836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 9298113863140357341214) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 1130531059751780372) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 17181769832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3020136461) (lf 11678277678) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 7084369473998944649260) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097864) (lf 1130534360702631992) (lf 15034097864) (lf 15034097864)) (lf 7852597305)) (node (node (lf 117110136348821) (lf 1135023662652096579) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 7379562419573154644020) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 8560036922513145774088) (lf 1827019) (lf 1827019)) (lf 3473695)) (node (node (lf 1400995) (lf 7896125283639350624284) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 117661971955796) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 9003083042754686468110) (lf 7047258149) (lf 7047258149)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 810734798842003486) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 7527082322370501181480) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 16845668388) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 1153049058962374692) (lf 16040902830) (lf 16040902830))) (node (node (lf 2080497671) (lf 1135006073083625524) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1130534361642156102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445872513900345131196)) (node (node (lf 100615985488007) (lf 6346391615862070296604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 123157382692916) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1153035862943596552) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 1368103) (lf 7895963155152276619294) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 10402988040) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 17181098006) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 1135014319085289502) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 7896107275837910876200) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 15838961772) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566549) (lf 8781587028970692018232) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435924489) (lf 1008911880586788928) (lf 5435924489) (lf 5435924489)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 1540278906820018198) (lf 140754334613612) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3187075)) (node (node (lf 221203) (lf 6420241642551826022428) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 8265105215404137693238) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802128) (lf 114358605185036) (lf 193520556802128) (lf 193520556802128)) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 7379481342685233922078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1130481581190922252) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 134151559610406) (lf 16577781959) (lf 16577781959)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 734173611149213724) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 7896071241543333707806) (lf 11342749833) (lf 11342749833)) (node (lf 114912455614661) (lf 1130512367651176462) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 134153707094086) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 954857684640227372) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 7822203208151649861676) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1130512369261789222) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 1153055658313941062) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 1008918479804039244) (lf 10537312403) (lf 10537312403)) (node (lf 11511056563710617616424) (lf 8265096203806836424750) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843401) (lf 127552476479496) (lf 1843401) (lf 1843401)) (lf 3277077)) (node (node (lf 10551816850382935736334) (lf 7822239228152575868956) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516127) (lf 9298113886230101524552) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 135249460641806) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 9298167906335885885470) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077641) (lf 1130538756333289492) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930401964) (lf 135255903092846) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95118293049483) (lf 864790095440904244) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718215763) (lf 1130512371275055172) (lf 7718215763) (lf 7718215763)) (lf 2072827)) (node (node (lf 10256777044239291965458) (lf 14362632278) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 417835) (lf 105565196386356) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1153022668803866632) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 29140078338053) (lf 8265096193911231774748) (lf 29140078338053) (lf 29140078338053)) (node (lf 17248559295) (lf 123159664394326) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 90169885884436) (lf 7852564549) (lf 7852564549)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 864780749256523806) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 9297969753449839362088) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 16845832248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13651122103080490516530) (lf 7674728331454972461094) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 3154370575) (lf 954863182198366262) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 9298113870836938735660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416787) (lf 1130531063778312272) (lf 16443416787) (lf 16443416787)) (lf 25636552814)) (node (node (lf 12416376981) (lf 7526983236581629083676) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150015983770) (lf 7896071254737473241142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1153052355618258952) (lf 15101304989) (lf 15101304989)) (lf 3522863)) (node (node (lf 88859811084653856798556166) (lf 6715389548831227346974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 828747552714588168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 7674737329858134196246) (lf 7047274535) (lf 7047274535)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 900812295390167080) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 7822338313941447966760) (lf 16040452239) (lf 16040452239)) (node (lf 8707800064226900869260) (lf 16375513115) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329300533) (lf 9076689904751377694788) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 149538950184968) (lf 12885450816) (lf 149538950184968) (lf 149538950184968)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 1130538762775740532) (lf 14967038151) (lf 14967038151)) (lf 3293443)) (node (node (lf 1269899) (lf 7895981168451274506268) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 134149814779916) (lf 15101321425) (lf 15101321425)) (lf 3375425)) (node (node (lf 57727112241189) (lf 95668115193886) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 1130494775330652172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 108863999754296) (lf 1908841) (lf 1908841)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 109961766567966) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 1130538755930636302) (lf 14027399367) (lf 14027399367)) (node (lf 59930162339885) (lf 129756331606096) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 6715425585324827770924) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1130538757541249062) (lf 5436448841) (lf 5436448841)) (node (lf 135805928259766) (lf 9076870055333542608976) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 963886879429279828) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719529) (lf 117659421818926) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 17180983304) (lf 680011) (lf 680011)) (lf 3375389)) (node (node (lf 999903581552459918) (lf 9297978754052024352796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 116561923440716) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 9076626824669780443150) (lf 1925283) (lf 1925283)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 7822194198753371848744) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 1130504671606538262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909419) (lf 17181884534) (lf 909419) (lf 909419))) (node (node (lf 112711552966797) (lf 954862082686738484) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1130533261996294212) (lf 14295916691) (lf 14295916691)) (lf 1711436585663037532)) (node (node (lf 12282159251) (lf 1135024762163740739) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 7822338320538517733428) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 125905692598437) (lf 117658213859356) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 137997836312584) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 954849988058832926) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 7896026211044618059816) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 13288128539) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 9076734924254977064998) (lf 16577880275) (lf 16577880275))) (node (node (lf 86871016292486) (lf 12215148598) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638441930791) (lf 9298167914032467279916) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295802005) (lf 140754334384208) (lf 14295802005) (lf 14295802005)) (lf 210014640652350)) (node (node (lf 1515671) (lf 86871887822876) (lf 1515671) (lf 1515671)) (node (lf 4362575901) (lf 7527172402059630149686) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 6789068428839538032652) (lf 16980353229) (lf 16980353229)) (lf 3424565)) (node (node (lf 100616656707719) (lf 7822194193255813709854) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 1130517864806744072) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 963862690173468712) (lf 13356032135) (lf 13356032135)) (node (lf 12953444525) (lf 9298077839840896450600) (lf 12953444525) (lf 12953444525)) (node (lf 5436432455) (lf 16510050422) (lf 5436432455) (lf 5436432455)) (node (lf 139104664461525) (lf 9076734940747651481668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 76974940848136) (lf 16577650839) (lf 16577650839)) (lf 3457285)) (node (node (lf 10478164998020038606860) (lf 6715398554930970476572) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 1153035863212032012) (lf 17248821469) (lf 17248821469)) (lf 3522881)) (node (node (lf 31338833158153) (lf 7379508364282998194206) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1130512367516958732) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 130854232637496) (lf 128108474212521) (lf 128108474212521)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 864776894858919964) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8265060166213724373022) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1130504671472320532) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639757) (lf 17181573200) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 1130517868027969592) (lf 123159329734856) (lf 123159329734856)) (lf 1112522164304265398)) (node (node (lf 12147925125) (lf 1008922877850550356) (lf 12147925125) (lf 12147925125)) (node (lf 12416622761) (lf 7896026217641687826484) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (lf 3522845)) (node (node (lf 352291) (lf 8265006121918684200988) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8707800029585975410702) (lf 1876069) (lf 1876069)) (lf 3490127))) (node (node (node (lf 9463472261) (lf 774708756708950046) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 7084333443002902364200) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 1130531059885998102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040935654) (lf 8560118002699601379364) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828892453707914) (lf 963877534721294388) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 140754334285892) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719085)) (node (node (lf 14429708439) (lf 1135030259721961539) (lf 14429708439) (lf 14429708439)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8707800026287440527368) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 8412526040113757855906) (lf 6641584558137745408030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 1130480481410842632) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 114359276273686) (lf 15906676933) (lf 15906676933)) (lf 3375457))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 8265006128515753967656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 13959913552) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679253) (lf 1153029269094957112) (lf 7852679253) (lf 7852679253))) (node (node (lf 783713206178758790) (lf 1135014320695902262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 7379508373079091216430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1130538761970434152) (lf 1761367) (lf 1761367)) (lf 141304157438144)) (node (node (lf 1515657) (lf 7895963154052764991516) (lf 1515657) (lf 1515657)) (node (lf 8389107765) (lf 112162400469046) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 91268860657676) (lf 14967038111) (lf 14967038111)) (lf 3522871)) (node (node (lf 6715398561535624495238) (lf 9297933719155262193694) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 1130534357481406472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831)) (lf 3285391))) (node (node (node (lf 4899282953) (lf 783720904101576748) (lf 4899282953) (lf 4899282953)) (node (lf 11678351528) (lf 8265105207707556298792) (lf 11678351528) (lf 11678351528)) (node (lf 7449747471) (lf 2097403) (lf 7449747471) (lf 7449747471)) (node (lf 1135041812513980596) (lf 8781587036667273412678) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 13422362659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 14430150857) (lf 7305586267904576503816) (lf 14430150857) (lf 14430150857)) (lf 3178761)) (node (node (lf 990878240020267148) (lf 7895990175650529263644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 9298113881832055013440) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 91268994875406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 11342766245) (lf 8264952079822667284510) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 1130533258238197772) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 108864805060676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f527eecfc70c513e067c0877c9fb7194434a4fd5809a3f527ecc19d0bae07427e9c3bb1fa60fa27ebc4f70d313f5621483e09fa7137c34c4fd18016006c2e184d507c13f3e3de873e9f9b149c2354fcb849a11a405e46498bc21a7c2c986489f9318ac7e3c5930cf93cb603b8f2c9f8b170c26a8f769d930f04764400380aa04c400180809f6f0b747db45d38ba6138c1f44fc381021c0e3de870285ef179c03583f085eb0bd419e82f69f8300fc7ce4fbf8b6e17fa3b0c19b0ec13ef633e82930c653ede0ce8fb69f7713d41f84fb9833a07c40e784ed89da02027dbc5cf00be07421f5c3c307d51f7e0ce80f105b20744098873d0e2b1f7c38a42cf80e20fba165c2cf066a0b2a7dac165071e1b4c757818a9e4301dc7904fb389e60faa7d8caa516620d8c54c4aa586b20d4c1aa8aa49f5f3ebc7d88dd703ee37ca7d8c1fb03fa374a7d7cd0f1a0e07e468146878346011c0de468187023d6a319c6870b0a1a02317c6330b0618ba3a3c54501563d7c30c823f0ff61f843a34fad8cd219b45bf4fab8442097a7d4c5c703893e9e04980b89f4b194433f4fa3872e0bba7d0c5810b0619024d4c0ab135106c60cd8033047206c27cfc09301b13e7604980bc8d3b1abc36f46998d32163434e4f9b901a1dae19887790ed53e66403875d8fd61d720c1c16903053e5e04980ba9f2b024c06b4f938bb218fa7c8c2db03a13e3e12986429f1b00642ce4f8b84da17943214f898bc618fa7c3c3bb00c60fa27c2c26f0c893e0e147834e89db191c37f40fd81fa13b425c472f8e5e3e063f887009eff191c3e948019002200c3d14f7d88120ff45ea4f7b8cce30b27bcc4c30ff21e9e3f587a69eef0f04215804307c13dd62ce86b10cae14ca7b9c5d90bf53dc6198876f10061d923fac37f07451bce3fa86f31edf1f042b447e98ff21aac37ac6f50fd13db61dc83d09ab300cc01d8d588f0f1fbc3c34f6b85b6294a7b4c19b03611ae61af86b89ecf17642fc4f658772169420183d08ec30a942d3803703651ce639c87ef0ec13d8e33d86c8818304fc2af8198817f02fc00680c09d970e647654f5b9eb615a27a5c1650716033c0c6467786fe3d2a339c6770ce616727b0c68d0d9d3d7e1b186190d793d762b58f5b874e3d663e287c70ee906560b581949eaf13a47aacf150e491b2e2ab86ca9e8f01341ee4de1803a005c2af80d68dd71c04374c0090dd61ba26ddc09708ae02f2619c56b0daa0bb675687be83cf16e41ed40dd80aa015c02c805300a203746c18dbd1bc209ac0d28f511c1a079c2f48e110d4a37bc10282e903bd079e7a88e0d034a3d540f38def05da1a9470843f38b4e06c206ec05500ae014c02883c31e8e30cc6bc8dbb04d617ac06e83f31e52157c1cc81949e8f039c02b805300a23d1c6c28de304d617ac7a88f291eaa38541768df10d4a38727aac1a5040a0ba40f24f5389e60fc27a8c1a50bbe08240f14f4f852e0d3a7a6c28f05e13d2e1ac83a69e9308c41404f3782d23cda3b1c7df0ec53d1e0288f3d87863cf27a2c3c10346013c0134f4388c2128a7a0c5c7009e0f7a3c1c7bd0f053cfe3f8872e9e7b13d420b83ec9e77106479cc5dd1e611cde279869a8de31bc439b409d82de0272134c26904c60d3a79bc5330676061279ac3c307d93cc61e183ee9e5b0f0c79846fd8e5615ac37e87c88e433cb43904f33830a14841a74ec3890a1be4393479d9d861e72798c5eb07dd3a8e2a78ea29e5f0dd40c047998f323cb640187be830315540c04f2b87860fca788c1691e213ca60d285eb03cd3c3e0b48f0e9e4f200c3cc47e7821a1e04387c7df0e1d1f663f387d88eb31bf43ac4f258d5e1b2a791c7f10ef93c862f581e49e3f1f643f3877e9e3b1efc3d4c8030f513c6e38c87c08df31be43ce47458fee1d1278cceb70f813c5e3d488030fe51ec63e387b09e1305ac7844f158dea1eb2789c1691e113c462ac8f0f86d6060a752c5591d493c262ad8f089e1b1df43f887d49e1705ac0b780d69e130de40c14f078cd20d7c35d4f058bb617e2301c5810d2d180630085810c053c0e18581ad1ba53c062c085830c7d3bfe37d87fc9dfb0bfc7674efb8da63be675687f29def201477aceb71dd70d747754ef3834e06a41a74ef1887a14ca777c6af06ee189c3664eed83de376a775c5490cd21aea774c6f90e1203aa773c7710e331fdc38c4ee59dae0e8a0cbc0d3032d1d563fb87549dc70f141e385329dc312b42634edf895a13a276ec28f1db53ad60658eb49db708941b7834e9db3058c2a481749daf3adc3b84ed586e23b4e08d83aa9da306d41414ecf85120b82766c5490d753b2e0b5813d03293b262e183e09d8f1cb4323c7ef0e711916322858b0c8d036e06d801501b93b1640687cb87461dde37e87768e9f1bf43a746e78dce1f2c2bf4ec38fc22022760c39b05013afe36a8ebd84be3aee404874d8fc21d323a4c8030e9103de07b80269d7305ac0cb4eb78fee1fd275ac16507020e9c0c68eb38ede3ac640187209d5f202c394c7c70e513ab640188009d5714542434ea98afe1f4c3f787ca9d4f2004401876e9d4b05a405b8ea386ea060a38ec35702c60e9c053877502ee1bee37d871c9d43058c053817701d61c1e38c87f70e0d06060b4811d03010eae0b4818087530eac19183a89d3f058c29e835702e93a760b283810315) (q (ReplayFast.packedGroup 6 0x14ca399c7330365423e26b8f46a11b16e421287b689b7013426d47b780921eda845c2130b76422615e81c2a1070a9c8414f3980ea3ce2843c5b31ed94216323863d039d10662ee8418a10716c40d9443b88761842840c28f05e541fe1fa86008e671ccc086507d8ba2073a83dc2f520f30b645295077885e180220cc419059d17fe2ee841d0bfd41d683981e50b02070c0e082b5048609a41a782e703bd41ce12382bb037941c62f581e2a0df090c1a747398e720c3a836cf6d1e1a17ca835c06501261f3a834c039054a06ca833c05f05b20742832c579094d418e3d38750a0c317140e1505f851e0e5c1794f318b023cc282ec5bb0381416e3c286f1036541667f481e303863b740e050578b8e070a213c043084e022a82ac5c70381414e12481c0a0a301040de504f9e7e0bfc0d9504d9e7e06ca7fcc06b1ff1412e22084a28e671c3c3995049808610b40454fef82360dc42ac83aa9f8300ec2d385f30faa3c8c79f8f6d1ed211041188fc088eb173c0fa81ce88df11bc28f84748f9f175c03186471fde073a138c2710f9d3a8675087eaa08f0e6417950458faa3c8c2468f64a08715a4820c6f70f8140fe14782c4a07b17a40f1422d845a167281bc5d9206d40ee2228f64a073094c13f50378b6a17ea81ac3b505091b162a686c48c1b017c30650338fa61fda08bc11701fd1fae01a87eaa06316bc7fa502f89ae0f82816c5270af540ae2ed85fea03301a480c502986d60eaa813c395032140962ed8fdaa0470a5407f501f8ab205fa801c20700d21f427fdc55d03253f3e04786e889b7136c7644fb980d63cd27b3c43d01393d8e6be80e31ab93a8678687f690071fdc2d280390faa3c8c7fa47f78b4a17ca3f8cfcf1fb11fae2238f648fcb3c047b347e38ae214ca3f0c55d1d711f4613687cf8bca078a3e3c70f00111f162f583f08f7b17741f841e5840a07923ddc0571f711ee61b08ea087a30ee41e8474786c61d1a3dbc3c1203d1ed62ec90028ba70eec2e947b380c63fea1f9c19b07e51de63578f6282eb058c0ba418d82ca06320d9c19b036505de0b1817682e7058c0b943cf87720f3a1eac3b907a9063e0b2818e831705940c5418982ca06220e9c19d03a5072e0ce81ca87d30eec1f441cf833a073a0e6c19d0399065e1cd819681eb1de407a475f8ef21d7a395c7790e551c7e3bc871e8e171de4385470d8f8e1c323cfc7c70f891db63e3879e84471db411147058eda1c12377c7bd0ddd1e2e3de878a807b1f8401e47978fc21e5a3c7c7e10f1d1c263f087088ed31fac3b447578fd61d5a37bc7f70ded1bb63fb86ec8f271fdc3c9474390061d0a3adc8030eb50a363f8828c8c9f1f9432747698fc6193a2bfc7d10afd1d9e3e7857e8a331eec28c47518f6e14623a1c7b30a311c363dc85188def1ed428c43318ed20cc2376c76706610a363a8828c84471d0c11140f58e1a03d201ec6f70079002637680088ddf1bbc0044fc98d7e16f47e450218b2618aa3f7c1690fdd3f660318fd8859f0f0c1674fa983463ea20d8c5ad036103f61e380fc9ab300dc6ac40c182d60302365c6af0d951d860fc87609e8f0f047a34f3d80ea3cf20f3c3c103cd3a8e0b48ea281ff05b407f422f834e08ba0f1c1a503c507860d281e0887f0f1421f417d82d205f20bfc16902fd06160b48184838b068c0e241c38346070a0dfc1a3037d07060d181c083bf06940ef43dd87820f721f1c3c107c5184635986108d931abc36446c78d5e1b1a362c6af0d890fc61e183f0853306a414c44b9878e12e20dec1a30379064e0b58192833305ac0cc419182d60642366c6af0d993b361b28ecc87bf0f041ef43db87820f6a27cc5e709f109160d382449ea301bc7a84f2980ee3ca27a0c3c11e813bbe2ab8eeea03f118c1ef501d804e163c0f1501b826a009a80cc2070115405e20f8f3085d7146419882eb0f710fb61e184df07d9405603590138bc63cc217bc41f078613cc17b4fed8b7e3fb276ec3971db90bae3e38768841701a410582ea8e831db43a0460d83e618327bfc43d08e10b96172834e87a300d405583d08efb166c2c88694897f178434a44bd9efe17ca1e9c03907761cec3a087f10eda1df43c683d107a60fa425f84bd0f5b10e428c87ad09d1404600680d883cb06940f281e305ca09a2175c1a505d53ece2f38fb2a01f1f043d2c7f70f493c861028f20a01b3b9c1d0500b84d63e7a804c19d04b2073a7fac3b907a507460ce81d08c1b06742e78ff4848b1834122500786e60d3a790c1a51e411eb63d687eb0f6d3c861748f2085d717a417550058bd21a527c0cf8101013eee03a8fba89f30f0c03a84f907e11f7e02f87dea007086c2fe50018bba0fbe1e1806b07dd3ffe00e80de9fab16e47ea4ffd8a021a527eac4d71fa91d96401876506613f8e2ee8fe29ff70b647ec4ff98786177421083ee9fef069479043e187820f823f7c55502fd1c463f787109feb0b640e84fed878201247f64f91833a3e427f9c6050c393fc607881309f7717741e1841d1f753d461358f509fdf094c06c4fcf9f9e1e2a7f6c46907bd3fae233845b0a653f8e2dc8fe29ea70f0c2ed841d1ea509161328245013208ba3e6c7f10f9a15fa7f4c1a503c93f9e0ce80571f2317547c84fe58c1218b27f1c4130bf10bae17581e49fc30ee401783d29fbf17643214fd58782) (ReplayFast.packedGroup 6 0x5da8ecc55903051b2e31386caa3af02a40bb469d8d3a335a8eac2d304b5460e020820f2385093e023824f03891956256918309cd03e607c865488eb015c23a5001885a40028e9c03b0b663fd27eec5bd1fb947462bc86daa39f0aac0d951a78b7e469a8e6c20d059112f625e81cea39708c41f9505b8b6600ec81882ab20b53e3e2eb80630c8e3e3a8e4c03b0b66421c7fa844109763f728e3c03b0b663da27c6c01b1f193f0e8348fc30e6941a62d99068a3471cb43888130994316947b64c87881e468a641c047238d2f661da86dc979f013c8e14bcb9796321c6414bcb979e2f2c5ec4c83994207ec6414c8783fa321a5e5c1f903fa2f2a643cbd903ee321a8e3c5c1049e07028cfc16d02de467a8e2cc4903de318a8e1c24b2269424e2e290928e6716c41558732a38316ec10885fc8e5f1cbc3b051a58b8646928dfcec71ed146f602280b8a377086c30051b989aa1a0a8dbc03f011546d613780daa35f09ac8d742e985d2077a8d9c50f0a0a0faa8d8c5a103ea17ca8d7c16f02d601bc06f51ad8a920d9435e51ab9d660e92838c07720e11f1e3e3810ca33f161c2c480269fbf467c62946098c123f7a8d4c5df0bf5469621191a4a323012c8c851a7884611848d2c4d507b53e3e7c781cea34716fc23083dea337466c0d85013882e404a8d0c31f0589467e62c83f918c5467622584071ed9466e39a87032165127e2bc849e9fe3137c16880551fe146662ef81e2996313cc1794bf987020e925f9cbf9089211145f94bf997f2112c65847798aa60dcc3bc50598bd601dc82c5197857e06fa056c0ad02ed4656789804522a1464e0b1853d0ded46461619160a31f0f041e2846aa31b19d433c859c9d53434417685688c2f185c30a8ea8a2ff0884066917e82930e642af81490329462e2c685810d05462629e9168a30f0e6409e8190a30b157c09f8192a307121437c87aea303157c09f8194a2ff0e3431e8ebea2fb0e640a38190a2f73c6c2b45179892645de29e9175a2d23c6c2b551738196124c0c687210ad945c62b680eb22df1c2c3e4516d80fe03ba8b5c18d04831c842b4423d84820c9411e516986c2029c0bb5167872a1b8a754cea90be545961bc86c8a247156c89151518ab645427decfbd0589458e08d82ca8eaf1fe43ab82b2a2c317140e251578ab6455a3f7c11d0fdd44de1b891369ebf14e48738f5ea2bf12b43a1515d8d1a3b7a8adceb721bd45662a78ed4a2af046c8a851558cda14fc88751538d1a12b421c853f0e1a1b4a8a8c3790755453e1bc8f1308ca1b2a12fc63d04bd0e8e1d1914d9d4e1b4a866c549219943ee06590fa971f19a43368b8e8ea71d6c3a951318a9a44c275ec63d1d7a1b5a8a5c5e903c1452604f817ca28f08843a35145872609fa8a1c36d0db2348a8a0c36d1e4944be1c78693225d44fe1b3831d076d44f603781dea277445c3fc5139823e009a159c35b035a0c2c1595137823605f289ac5c103811d3e12f874f090d43ae08090eaa2671b643648f25215716f4855862ca2631b647924f9b9f361b4a32bc6570971436e35590db0da544be09686d71d5e063a896c07303bd44ae2e081bea2530dac1db51278a6e1592892c5c50b821b32891c3791e4944862a28f5ea23f0de40c0423f8e8a1d5411f832f055d44761d1911b8ede446675690f28eb31d643f651178f4e131a88ac1db1f45444e346911187061b4a887c4ad0d1a131c40086d2a21b3ab4885c38f21e53bee1c7868d1df6437a884c28f036a0b12883c5bf07c14416344812b05e9440e0eb82eea2030d6477286baa1ff3b5c35e4f999d8a4342170c69305c23e6436950fd8a9e3a8c1d58045015e043c01350f186be43c287dc387025a1a440c782e10eba1c9287cc5e503c143de25b80fea1eb3b943cd50f38d1a1b4a878c2af0eae1fe435d50ef9e26156c1268f24a1db046c16450eb8cb60b225acc68d0d1e2d62874c1230591439e3fe87a18f3e15923cdc5411e0d1cae2ae8eca89c30e3c3698eaf0319033e067863d090e1e6c3d086f90dee1cac404818f09c21b5a872c63d0da91e7636a879d090d438e13b8af2a1c3150433386ba889f10e422750df8cce3b3277ccef90d75437635590db8dea201a386c70d101543663d384c2a1af18f436b44cf899e14ca86ac54f2051434e34986d2a1a30e24867c68f0da543361c4868f1df63c1a865c5df03c11d3e3a787a08f631ec440550c98d121b4a863c5c5037d431626c8632a187012c0de50c182561a2417950bf8b7606fa85ec54f1e1d42ee2a781829b9301d479a4d2387220c641db4cff8e121c9a67ecdc919fe018c0308cfc99ff3724691805f19fd372602a805700b2372285cc5bb0082070207bc06d01ed42de2eb81cea00f1a0c33e828f200d42d607c82989fff01b47ff814aa167037404050b18b9e015c23a81d105120e14376874b04bd42be0389012a063130481843d385a20f4c0e850ad8b8e108c3db427180de09c2855c5930d0542a610c907688cf012423383dea14f011c0e050a5875e0d3a848c5c72121422e025908a8cab195414c50598b8e013c82c50a38af21292850c04b0b8a0b0c0e1509f80920f72817c411205d42762e3804f07c5183e121860f045d426e0178080a133164c2c18682a12f09ac13f509589ea10443e25093841a0afc0e15091809e0f82275c4ef09d6))) (q (q (ReplayFast.packedGroup 6 0x1fd417d83150dc61b2c51749afa422486a3fac09106e61b8c36587f5024604045428383074e29643b88719135e150c4dc4a8586ae26e252cc383074e1dc438c817513711fd604886af0fea2964371920694b302441b987f5051e3b4416247f58fea09d452c9254945f40344dc47f581221b8c1c183730d960b7c578899316ba0d5c8eb92471dce1fd216fc3030355087e16f86d083570ea43b78ead0706433a048c091145e0dc408d910915ae2e8456b83550dbe06ac18a925916d906ae1c18355074e1dbc75690f317621dc43a2811b06e205a49198b6d051e051416281ab0476087c1108b1b072e47c41a78a85061a32b2884c0910706442418f8315150a2db4347914d23d144260488a2f0dbe0dc408d8dfd061a0c0c542910916d948962988610a3ef01e49124bab86de47dc1624a2f812226ec1ab8383145e2b5c1d3876f0ee23ab438c90f323da2ec42808baa945f1b7c0488c7d13760d5c5178b1b24b248c45b652598706411e1818f98945f0d5c1c183a70ede3ac47568b9521e628bc5d8813f0da61a243478b6d051e0c548234ba1813e02ac0c285591741495e91d91d6a4ab1b8c6fe524983720b1211ec7450e320dcc56a89b924aa029c924867b024608f2806c35716d62e7c1be900d23ad495656a91ed175149262ab8553249108f636682cb0c2608f2929c21f04b5491e181923b248d432e90d90cb1afd494608f82c4a4930d5c4d791d723da2b1a50fc35723ad0246048831516d60bec1ac860787063e622d4c157032902462d4809106b20e0c1d3876f0ee23ac475b83590c0e48e48908fef143d49161ac8eb4a4531dbc769ceb124012356115834e8b5302442d48359070623541478ed3074d43268f990c19d5e062a769c3970ede1dc47588ead0e323b4c92b8f37a3e643040c54ed38ede3ab486448d58122235228ec51d0a5611ca46ac38306b20e9c3b887190ede3ab4868924886030c341d441978352489a048c5a90d6a1b8463e809102360dbc13a8197051e3b74162852d0a4214a429782491e6d065e1c18359074e24f40cb83830ede3ac491441979506065c6fe830111a902462d4838304a602444dc419786de0e6c89b8ed3015e02cc28d8521032e494401350c9872e4322918cc7f1db9458e35e8eff232d02461ac80908b530a0458c835907060e9c3b88eb706de16a489b8ed3049214d492291628b5316a41ac8383074e1dbc75687711d6e494c38c89b924623b62929c65b1d9a43444c950c9827a4324179501b8a6a3b52048c091074d16a61bf836f051e0d641d3876f0ee23ac475690eb203649642d4501b851e0e6409e82f30d12435a303c3711fde44dc769851b0a6a1aec32d90ed22c60cf492945a9831a255209dc13b203502462a4836f04621dc492a87191d6e465c8eb8ecd0d7a02442d48606a4b701940455223816e488a918c101246149664aa80c913013ba67748726a4af276c8fc8954a493492455747dd826a43da30ec49107ce1212303c60704461f7430e52558ee21dbc0b190eb050e1d9216fc32f04aa0b7a929ceb9008e3e72928c16d05223b6a917c54906ca492c0ba42e384b60cbc17140d381a648ba927c1bb023e0b2a926cd81227a377a925ceff1d9949268fc8992a48f264c8eb8b5ca48b196c35d52439d72024c9075241a1d61c8a91fc67d059148f678f861c822b0454092802694b30c341818a58a4773b9c1d34a1fa442287a91cd22113b548de759818ca46b13044015233860637f2918ced1059548be0688026a45b0b1c164804b038148ae49c893d0b3948a69008a2ca44f0a44013444f8a8a18642275225818603a2227c0ab22421fec3cb844ea44715640c2521f8756487c0c1422d9de608b41a7505d808e4172910c3812401487e02280bca43b060c1d580451f39486e6be8d8703f607bc67c92091afd4866149834e972b03240c649af935e475c5ca52178b0a160434d5215a3ee0b32909d2111b2108a61a78ef304521672908c0cd019627b2907c1951d7201b406c506f86de0ad4837520d80920f8a905c5591c3e11940c14ec79d8e06ca904c06903bd481e63e8edca40b0ad4128444f891a113a901c7710e32475a900c0cb03191d1e1ac91210e8e1ffc19591ff8eee0e9a8fec399069d414e0239052a3f704b40c5412786de049c05b8184a3f315248b451f7868a09428edc251044a0a0a11ec1ab047941d61b883aa8403080483a51b18b9e46c28cdc0332335473e29b84c69d43100c75050ef8b62473a876c37121d942ce1bb90ee9f9700a4859416780923f2a07ac16701e90a360d0828c8447067c11140ad86c202b2869c38921a5465e1b291daa01701bc80550878076421a85bc063216d42562e29196a06300e4818502f809a40ba839c20d20e53ece03a90948ba70f0c7d9406180c2174a8b2c3950fc1065e0b5819685730dac0c0424f8b82093a07cc2b901f141560279054a2630db489850b98ab6459210ac21521711f1603b87c49f53013c7d44547872a4602056c547015947d60c19195017947ce1c786d2a1d70d942a487191d6e05d48758ecca3e307547d151ef86aa0e828f6c54322d1475e2a391d6a1fb0dd487e51eb8a7a15a27abcf57031547a618083a8a3cf0dc40c047c7811e00c43e351e58ad2478e17686d2a3c310e429f8518a3bf04f41cc82eea3bb0d6487051db8a92) (ReplayFast.packedGroup 6 0x4adc02e85d119ee074c0f887389a43348405c924902de46f2690c047008a0b1251dcec722ae28ec908924124d20e6c368918101222e0434c8b51259e348251dd24124d20e6c90886d123020c7456a8699147635846fd80a7253928ee763924124d20e6c8c0869904f248443688a3b219e35c433d86a31add4846908924124d20e6c8c0809117022d4434886990dc638da908d2411d8e49a41cd86d123020c7413c86992592433c6fd8b678d1e2d9a867cad5219e4842964c67b02464b2496050cf96d60e2486788050e3247b41828a78a59f2aec053899ea5174a2c3b752cd8da20a128dec8d5237947368e682cca5970dcc91686cca31b0dcc009918d0592012c16351bda37a429a934d26914594b2664182caa58f12345cf52c5802a002c05e5269819649a2928c021002602e2924d249017205bc1a741b983724942961c38f031528ee90880a714754b061b9867b257f154c3664a3b955e0c1451d52bd807e406295dc38f031948464b0830513253b1e908831d1d8d14ae2a884730a561372957d18704d6477a908d2af24214ae691483a0a56f053495ad2a500820b12959d26514593b1e92082530da20a6c3708285040a086410b820d03d237ac7138d171bba11d42d3802d1d8d4ac605f89a91ac14abe92092ad86ce0e4c517525d82d60e5c09e91df04d6497413452ab8c322e7a954c22b01623d9a953c37d07411fb62de862a8ebf1d7c3f652a5858a4a4c0e052a38b8218aa950c387240148663589218a53f011402382caa4930d1411580b9008a492294ec68f1325492e92591969a0b343c68281ef1a054a6e00580d8935326a44b880a9158d26a605389a88f631ec4272529986aa0e9a94bc1c705dd490658c917f2481242e485890f004d429e94990a705894a566fd85470d313cde1c78eb11d5a3cda949c2c50b8a0b22385c70b01dd1d3e1c680cd0c7a123421c874e828f0e640a351fd851e47f2198c33117294936926928486631ca4198522d858e1704916529186c64382947c0c909c14a367588cff871e4802074ccff01d14a2e75691f2a513071c17847498e92097a943c37f06ae2e82942c383074d4a0e1c690e4843f0e14756875b043e1d92940ced71d99097e1c680cd04bd49fe2229086a4fb179c34b52418da22b52274c691095a04b427446eb8dd602028ead24b23f1349e39187270dda1d348ea4d218d2635c2383c0a70e0d346692082f293b7348468c81f91a4d25564ed80a712a93cce7998d071bbe07d46f9527b891a49d293cc6e30ef149de37186ca9eaf1a447ab5275819a03aa939c6e31e4949c60a489b4a4df015c0e8526d8ab63c4c12686cc8da31b44908524d9d662e528d7c1ef1bbd452e5ca8729101643924d7c14122291b4613d8277150646bc18886d1075a0ed4926914b227a077c8d48073032249b412589aea4db46bc1d68311229644f40ef807303221b441da924d23520dbc36382bf135d452e8d78311229546be13b91aea4d7163c2ca863ea4d313843478b6aa4a70e541db51afa35e0e54541925316d6491e147924723bd494e8c082d10d321a3c1828dfaa49b0dbc33c86250d8d46be9269269075e2dac516828f0da21abc1b7838f24ca071c58c80c9172a46bc393834f0e9a494a934d24d06de348c5b5524da49a28b2933c33d076d49361688a83163203240e48305249949961c7828f05e2481c864c68902564322769ced30e2d498e29380af0139440e1b291d68da3440c3688b84a4c31a34270525f86ca3b62368c6d1075a1b441c88b6b04f62a0c1d783051bf93d5e2568f56a4bb14a40cc46d18da2484292ccdeb05b637f25b3c68d16cd484e1fc8d368da309dc3685207851e0bba8b1c3650a92458a865c0cd1b1d04961b78125016605f2837c67d058d34a631e8e2e8da31b4490391031a520c541028a5f15fe071c0ef913d00e6064450880c9181646bc83790ca9a53081418883b503be44f4039819124252a165428d28a40f1b44903831306220a0a903d20715061b44141914b876a37ac8a58b18824f15540935247851e04f41798191248317a403781e2a467176c34b523180ca3e7a90dc4b90a651c1e8cb870701d1452e0e48b6aa1830e3c869812d2181435e86b81f703e2374286bcd0503d6340a799cf3303e607c46874f339bca07f46824d97871a43ca368c6d106de28be36d83b68da3481c5da910306de2bfc3688a11071628bc6cb828f1e66267c9208b949e670dbc0b4811b058a09241218f329b2f2bfc0648a5f16a2452c89e83050d1e365a517d1030da22bfc50880c9071628bc5a8828f05e20bbc344812b031e1ca440590d6945f440c9038a5f15fe07243688a110192036c6bf46d1a2062bfc517828f027a477c17981c70d120e343684a2fa206481c5178afe8da318f43684a2fa2062d441c28a5f039228bc75d90e4a423440c5c251afa35e30226bcc06f00e635e2368c6d110121d345175207a20609ec5c25103873e02420a3c147220547a68ff87fea2133ab48688b6aa01b3cfc3ea85f29dcf0e6c76d4a2f8c7a28ba768c35917630e0c5d0c3a716db1dbc75690e495af151422486bc950b347c0f78d4a945f0334130423d86b21aea048c23d0236454404847f58ede0ea211ec7f5047a0c7c142423d81221fd45178383074e08f43b84a598d1247ca517c35706aa25c23fac09106e6)) (q (ReplayFast.packedGroup 6 0xd64772523989322752911c38b22d548464e183051409480e18189cea3f717443ef4b998a7614e429b8b98a3ef0e048b551ef859219448ded293247d46be54683631605063e096818ea23b0e0c88e514b8b32161c34147538ea60aba8a2c14103b60bd289cc687218605f288dc1810d0544262e2867e9f8700bc7e14ec593023b142ce50e58b820712867c0b3023205f2363d061038617043634f8d801a4a6a77ac15303293b66006800b01ad3b167c6802101a93aee00f80d6890f03342434b95a2a2043c77a918682ff156408c817e896b04dc25a4b399d8a434a12ecebb04b92abe1ba9222825f02440978b4693273a9459c412f825e3b6409789930d962aba4c9cb95170a26e44c98bb4972b2e5486790e51371433e0978b950d962e7c1ae91d701521c6c3848277025e1b2c8678b9e972b04bc0489109172a09dc58c5109976a0ae45d4867117012e561c68bb513723bac3f98eb11d5a2e546cb8a2d0a8e2eba872d0b3025d433e93d8b189eeb2a0c0d68ad49637431c89586871f52430c295412f81222d1c58d812f050a2b5458d8091150606b47ba809f01563c445cf50c9a28a0eda097cb1b025d415e0fb80ee825f04bc04889b915aa029c0d68f759ae61a1c6ee4b1b96363dd40488309168d3dd658d83a90ede3ab48688b6b063637f20bfc0b502fd3bd68ca80d29db33a945574ec786a60e9a5d0c3590d792e1e2f38f74970318cc71a4b7b84420d6c37644878c7a121a5bac5610a652db632285ec96a30e5c0ea838f23e243241784b2d87220c5c1db4b218e461c9c376874d050e4a2412d4b1b970a09e4322866b1c612bfe5da92ab15a91b2e1bb86ca95770e0495c4aaf894a4b1c70f4a918a1a129a508c377069d0f5e2a8847307ae11c24ddc5c30d05267e2e086289303007c00c80d48d571a44355429985320d3a4b8c32f050e4a5c12d4749803a005c06c43d787ae129a097c12f150519de14b82f08c0f460434c41738b22165c31f412f825e09d40b9412f950604bc4dc413386a62582097c173025e02440998ae513da0d741c7827b15fe48a44b04133871a452c099421f86ae0e9a099c12f071a02444ff835d0e9228445b68960825f25c40b9812f0cee024410f8133219e0d4c4c08af105fa181a4c0c3531741087e1bb8091133e2bfc5968b5102c60d7414482ff043e1c5c8eb927716e904ce16f8b20825f25c43718980800b04cc002812e930325c40b980910cee0ddc36589bb13022b9457f8b0906ba480c4b049bb92e205cc33b89b9071a0ddc365809113762cb459c835724ad26ee1c683770d960d744dd83a70ede1dc4756871923ae365c0a48b9a93770d741bb86cb16ea475c38b8ead1b2e05245c0467792e2024433b898115ca2bfc58d899386ae3bd233bca91155e26ec4c98676955f4a1c548c091133e2cb45c38eeb14f21fcc5bd8ead1b2e14045c04a7992aa3bfc3cd4a5f93521f2a4b8ca830e9309ec0b9448788721234243466b8c7a2c6210fc68f043d05ce33581730e9225c2130c2610edd25c655d8091154225c41ae923914973ac43b7896187063b623a4cabb01222a843a48aaf1d8e06aa3a4cabb07060244550897106ba0c240a483a522362b42335c1730cd6258452f838306c20e9c3b787711d5a1c6487991ed14fe140453c466b937219ac3a449899be2386c1538dd48e9305cc5c28361250a44243b7466b82e602445a3866b06122e12335c31b24a9198606184e082e72a0c13c8ad5137202445a3817316310a7e330866b0afd097e2ee859c82e708840b9838d04be1c8c5ca8a2c82e702440b9829f12e22a845488abb06ba0dfc3a4905707411d263b78ead06fe439214fc173053e26044cf809113120c241bf822123de1d243b7429f82e645fc57f809115ca0c2414f474b895a131214fc38323de1dbc3b88ead0e3247b458783830a0243cc58a425f814e0a7a0b9cad51372024405381731496290c110838d04bd05ce0b9874b219f0e341c48af08e9744e419090ce84bf0a7c3a5825ea273024489c50cfa19e2bc434782ff2529433e05385470442433a0b9c173071a2c620b9c09102e644e68bf8ae482e7052418b80a706c244e458a90f3100a202438c870902e6040409e918723ee058289cc2210292029c867c29f100a1b4c3468bae853f0d840b187190e8a1bb40b9829f0475264e3b78ead133e0e0c86890f324e2264a82bc30915753bd61c18ef50ee23b6618483a49d8f2abc17e8aba93530d944d444b5852a47c214cc4b7096a0a62690c4a71c350b861c482e09a33461c09e8d1923bd0cae2dd81c284c33ac495d425d84c20cac12e4a3b8c2611ba4d4c7191d6e3b641548ecc92ab0d742a1810902e923ae1c391fa91cf013c82b48d58b6e19fa39cc06501b11b46023906084cf007c00880ba81233b1c8ab809084cb46bc6f9409194761b44048831106260a12048c6d124823b1c357837314760a3c1cb8d2104ca09e48f881b90122050409b88eb11ce4b3c0138beb11a9099636892411d8e1abc1b98a3b051e0e5c69092cd1a464974132855725961afc133816f02da14c45f5847312aa0f0482a9265058a06940ed913884cf3b1c51d828f24820dcc92e83970d5e09a4959426594761b449208ec70d5e0dcc14783971a424b341cf82d104a60a6c4d492b117d60d3c134826704ca481c6af8d6d1aa6) (ReplayFast.packedGroup 6 0x32945f881b719360fb41fa909109aa4c4a1f6c5a1191630dc7db86470fa6173c2f941b7805216848ce400588963db2001c211041e07a435986b10346000c34487371786324461f805705b617547f3873d0e7e1c543818bef196a00bc04083f526220f0c601829b07da1f7c0db80050b391f7e8b0931a87db002c0258c2707da1f7a601cfe70e7a1d8c16d86af061e0e7c36e8ce097df084435886af0b8e1a8c66e8b6d89aa19f2002c21103d2092413a8bfd1f960fd40708c1116da036c03881871e6a137c0024bc38d4a000a2f6c6b30d5e17b23c5c6b31f111cde108820f0d4a2f6a2f6c24b2545000e108834906860bbc10781e90d62000c2f6927d17c517b635885ed24fa325a2f6c0570bda179c66f8c430c1a1cfc381869f197a1e2c1fa909109aa4cc234fc407213517b61e186b30d62068c2ce85c50bda1cdc99845ed8d621cdc66f400384220d241a182ef041e07a435885ed263a000c99b933526221a7c98a84df178610042038cae9787083c5e18bd4800733f435880030d2e2f8a001cc0300062fba601c6b10d2e310a001c2d900061ecc3068cc280071ac439e873f0e2a1c0c001808109be00bc34f8cbc97df1ac499045ed841e33f4108834906860bbc0f485c90bda32445e68c8f192e10045f786ff0f0e3f4a5f7c4011f9602045f7802b049230748c893188bdb083c67e821103d217b42f08cdf17c6310c66584010c1a1cfc381878b9f9602043538c03005633bc1249191185d17b61078cfd04220d241a182ef0bda1e2c16c8bc5187e1a6461d84010b02172435886af09be0fa43c48f230d4e310433e84d5097630e42d28fe08f171724108820f03d2074439e873f0e2a1c0c3c5869909be4cec6618c3b17aa1f7c611800307ea101c99c8caea677083c0f483e907ea2f0c2008c3f26221f7c84884d7184d2f0e1fa820f03d22f6c5e283f90fbe2f4c5e1933989ae4242577c68d15dd4cde5f18ccb07f632f299acbcd191e0fec64648d38d1a234a919c6b124654cce26c867ca65f4cbc65593318d4e33ba997c6a526254cb666a932b8d4a327a994c6a5193540be2e3902ea64f14147dc4cad995a1a946794dc989ea3722992d32507fa100c657532599820fe465953238b8a19f2990c697192d4c7e2c08694a63b1acc35881a30782171c2ce531b8d46337298cc6a719294c5e3538ce4a62b17342e78c8ea6271a846545311998632d41fd8bda8d930db4364420380d20104101808aa61f0dac0be44bd8b9e12f2986cd0503f607d46e850e9870614ec874530b8a6e15a27aec3811eb94c2606591f6a54f0c0c95353078aba0e540ca5305805e16ac7fa46d1857e1b42981c34706820bba980c2d11fb14bfe108905ca5fb092482a505d849241727c3c5d71f0d4bee6e98ddf03da341a8a6c383229a4a1297cc7a122213dd67ba8b46a5a32b3430c8b96a36f4b448db46c98db21b2290ac36f036a4852902c36f068a481297bc5490aca3c647664a3b8f821c6475b9197235a027c51d426184c20ea2874c3590ad247943e087c91d6e1ddc11e86a307491fa6147831521d11ade3f4823c8887199c2a284ad224e1efc3e087a51d6e130c35d86b7064e110c3a152f59eb215b2979c5dd07d54bc62b68f5912c14bbe1a98309223910ee30f843aa5db158c975c6e30d9544ee3cd8671227546660379198a5d30e348f2526d86ee49b20c7c387031d12d618d84b4a5cf0dac92947dd82261f72877c03721dd4b960168dd4a16307d485851338a9a44ca8e4c5bd239108fe1ad823e819f0e3c06752d389ea4b4a971c2c709b60b12970cea9132d4b7e1b186baa5bb0d840bb4a05a1a6281209bc13701fd40760d2901ca5b71a5417a52d99d522a9a959c5b925654b5e26a82c8a447032491152d59dfe4482969c07507e14b4600a800b01714b3e2f5859ca41b2a9c8608ab888d311a490647a18f42202a8f1d1e30ad54b3619e8333058d4b2e1c18f5ca5933d641d452b98896359a95bc55b0d99045e25b8116a3fb05ac8fe52b380920f8227dc3c70b32163c34b84faa5630d5c0bb52ab8a7214dc583529da2f22532942c35925094a6e0a29206a52f37c470a81fd1a193d1e7a083db1e8e170c16551f58ab63c4c04991f49f8f16f47e38630a52b16dc2dd82c6a51316e41f052878a7614dc5bf4eb39d664a6290dc38323d10a4e29c853712110a4690c867c832f0a441a48293243504561b8819705920b1c0d18114a4f7068c0d2821ca4ef0df47ad52718152251a08bc291022d49a670a8e1b0d4e37c2269caf923ae25e2132c2651ba5133e26984ce84530dbc11449b38a7614f429b89b28b7f16fc1ed520d8b7e4832908c33d06660b32725d211061a0c0c4e04e3f86ae0d541ac89749c7736046f880e31ac133e667c8e3b1ace03846864e3b81c6039467b4e3980d601040454cf99b0a354c0738cf89a5b09040c54d1d8156029c4a74d1b954e45e44c649db9a3a34b468d81ef03f6276a696cd1d03fa07cc4ed4d1b9a3607d471c4d1d9a3a34b40f581f713b534b672581ed1a59347671f8e3b03e234723faceb10fe949962c684b8a4bb01b40379206a4af032445052558a7614e451152498a7614e45bc522786e205a47799227069d490627a8510881717c4205523f8b1a160433e506f834606a483751e986b247a411e506f8b3616248374ee5a3ba)))) (q (q (q (ReplayFast.packedGroup 6 0x19f42808bb6997f1cdc6794ca3994617ca532ca6d14ca19c45224cb1987e32d2655c4310405328e5f28c9d83ea326264bc04b2111310e39b8ce6988333843508cf0987707c47f34c3998da120c6054bc58db62f9252ec6b30d5e18a23b1c737199901d662080748e7b1abc36d430f800614bc290846d190611aa03acc6500ea0c3c62d840117910cae7be8bd708023302187c075000601045e2830f06561cf4661806900ce30ec64780650ec6303a39ec003061e239c020832b178a019403380690e7a0fe4632473d8a520d0c1a48cb5191a303461c815f0e7a326a4e0c4711e810c3e03a830f1382310466149c1978a019c03a8c3b00d2323c0328c0f00061d8e294834306921cf40af8c9c8e7b066417d81f305b20bbc06589c0861f2f1414d834300ca14a4033819900d2000c357834918860fe465182fb05de1d8c187833b06921cf461c476386760d24646873d82b6325a187c2d903e6183452e89c10e7a1a941c7876323e60c3c406835923fd328e19d834902be056c64d8c979f8a0b22621cc6518830fd40018600978b01041fa800301151f7e6618cb507ee333a03ac3f5000601d471c8bc480eb01d401483f50fbe32d47a08c4108e3000c2978521179e4bf42384c418fbe00a435791d119c11f7e03a84090d5e18e498e8c410d4a1a843ef82bf19a647446784c418a520f0c0d185210d6614bc1a685c7170e1abc66a91d119e518e63588c3f0c7232f261fc6a50d42326c15f8cba978b068c03a8bd30b8e14a41e185210d6614bc1a68b8717c600a45ed83f5212213543508be080eb30fc20381a300ea30741fa840318822f3435983c30a521484297834d170e2f8c5eb800306860d2479e8bc505f20b742f88a5a9883000c71c4075987e101c1fa80518b8a17042c085a507720b3c798805100ea01dc0358bc5179a2f745f08bc10b9e1e2c5ef860504b2074c326c76917c5074e0ce864d05ba15fc3a081d2987f000c0148c3f17b60fd471c4029834616ec0144c3f880a0ee41fa8003199e310415f876919ba337c2d7864d1e7a30fc02a8c431fee324416e85d50f16325c0388f350a0a129a64bcc111922067466d825903a61cec31b87cc98871da41a183491e5a0be2620c3f51e7a328c00186b106861abc1a48c3f1882324417781f105b21bbc66f86a30d1a337452b85c50a0219f2620cff719621f1261bc0550d3d30c663986a7189d307e6518c9b195248d460f4c23805e40ea60ec6b30d620f0c967400383fe000a5dec4f7176f1ac48024003841a000a3f8c2bf192a1da43508c968ed31ac431c46ef8d6249f2324c2bf17c118e62f384f30d2917262d284071fc112ce3508e2a85871a8467542bf8d621abc15f910884bf1ac434a869709be0b4404640038006084463241b58d1a33ca046c7f11f0d00ae27b869480531acc35883c304bd000e6278003041e00a40158bcd011a2f4a07ac04704923e72046c20f011a2f5427a8c230d6206d2046c5cf041e07a41fc87f70b4a0fe403186a517c60ee42e7819d176e04ac3ea87d30fae3c8c3238787039e07441f4825305a20b4c26f864917be120c240863917821f340368f9f0f9e12cc5df808d006a1bbc7fa8f6d0a7e47843a880f520621da2015c029189e000c0f486b10d5e068c35286a7186e171433e84bb058600ac1e984071fc21dec3c286470e0a2ef427b86990d2a0b442e485e724de323a5decc9700ae1a7a1e9c6b30a5e0d342948521197a32bc1e18b86858716942d085ed196d00ae200805903d2000c0148c4f0d4a1a9c61b86b10d5e442416185c50cfa12ec1e98c1d191a00ac7c08fe087a7100402c86a503d231042e6812b195a32fc6188bbd09ee0f4c34c4c41897607a435786db09fa3104168869918f131067ec873b1e463f8462a4c378d621abc6778cf109ee12fc34a8ce90bce332423d91d119a52fbe35886af0cf900a662780290b8e310498c4029986e2fbc98e85c7189e1ac43578c430bc22db40f4833b069232ac8e68fa904960924014840100b2020438187d70d4e46c46724029805200ac5f44cab89ae42442118cab0d4e334a655c6a7194f11ec6744c43989e1a9499885c718831ac43578b6c986f171c62786b10d5e2db410786a717c12fbe2e383c1041e313c359852f069a14a429081a317de2f545c38c238d4a2f8a5f7cbef184617b46624c2397de313c2e383c10d6614bc1a685290a42068c5c385ed18071a947154bef80062f0c0f48c4f263a17240018c8f00ae1a946658bef0fa6191c0e882d11fad2fbe8d883f50d4e424426a8cc8978701d427a84111e691f7e35786a11952135491f47378d5e47420dbc2790c8906d62f386948007083c0f4821100062f446458ca30b9e06dc6558737036a326c3fb80570e7f1f5c381869e836b083c5e8821119461cdc0f486b30a5e0d34294852103460f042e3931d170e178464e8ca7036a1f5c381847b1f96327c8568bf0836b083c5e8821119461cdc0f486b10d5e1f7c654873f036a44223efc5cf0b4617ca39fcfa906761abc1a4919109aa47ba39bc4070802326c64e85e7263906de107800317a2322c02b8c370422328c0f4833b06923edc39f8703036e1cdc1fa84070802326c64e902f1f524b5c84847378d4232a48c88c1f07db00ac04041b78422000c6518c8b03d230dc7db873b1e46083c5e8824b0492) (ReplayFast.packedGroup 6 0xd2e0cc834b0ed232fa1a5c2bf0bde1cdc62041998002316a033c001091610c4020863500ea000c1a585290686080c92d808b191e303c139806704b2066406589e68917000c1e74051882e01421f2cce50d421da471543d38bda310a1e7c41b1c710d3665b85c104df30fc1e9420b800233040148ccf041600046608029199e0f0c359852f069a14a429081a30b8a2e1c15f932c8417334c350876919a9018691e8004800300046558c6080031acc0308f930002082c222844719560c3c1f48bff01ea11f4609420b80c2082c7c2847d1821082e0308cab061e0f9403a80030d661ac419d86af06922e2c21b8041041609bc0af86410b0214340ad91bd0385082e65583e500ea0c3c5c584370082018400186af0c8a3c0482981c108fa09dc5f386dd0d6601847c580010fd61dec79187870faa01d43588c991f0e137c10584bf1959082e00085a50b9a01d40af8ca2811b0c3c1f44061800211ec655830f07d2338c22280751716124c28792c6800332ac18786b30d5e000465a85bb041632ac6598061000232d42dd8cab19660c3c35986b1034617642ce808d17ea1124489408d8006000482e8cb4800332ac6598001000614a41a1847b08fa32e46068271191a07cc0fa8c9b17a63bd48da40018002000c1e78bf5011a30840258cab061e2fc21e7c00100060234610804b195632cc18791c3196e112453a420b8c5232da046ccab00020c3c35986af011a267c65b408d99560004659830f00ea000c357808d14da298c30c8449146a09245fa408d8002023465a85cd00ea32ac1f28437079e16042e2848b197a082c12f8c8c841732ec65a810104161a9c60f448b8002023465843cf811a000465a83cf187e32f21e7c001195632cc35986b103460f3c2ce85e100c10f3e655800119660c3c00188750892414c5fa408d8002000c35986b1034616ec0468cbd0bb621ec2ce408d800601d400085bb23521a3c346808d1919018623d8cb8800332ac1878003079e177c24585bb079e16ac0008039195601d4001852d17de12ec7fa877b0f0a1e1c382869d17ae10d40aa902b187a018466a469d80b20202296c1010a4214b426e8cd3098229ea245c3cf000200e40808cab061e01d400185210a5a122c2e284dd0d3a1734401923519a5200e81d8f0d14a91a766678cdd088a1304537448b879e32ac18780030916333c2efc44514e9122e1e78001007232ac03a800320a616ac2e685f30faa3c8c81d800517f50f3e655830f0d661abc1e7899f19a10f3e0008cab061e0f3c24585df0d3a0fa45dd8cd88d3b000c2238a6f09823394653903719b9177e655830f079e122c00080030bbe111c53784c10bda33922efc001079e122c2e68075246a3002245c6b10d5e4c8a1e7c001020232ac18780750006148429684dd079e177c27f84fd14c6122c53445df80ea000c2ef869d0d1a299c284848b14fd1a763468a708bbf171435986af0bbe092c31845df99b2409471543cf89761734401400199560c3c03a8003000212ec34e85df006a111c5318875079e13fc3bd8f2314e2191c3ea868d14ba309452385cd1d41309635986b10d5e068c2dd859d0bb618a47154a5d80ea295452e8a4799be2edc34c93011921177e34e8003148e0004655830f00ea177c222850d14c529562e687f68bbf000c2ef8c97057a1704861824917fd177e00190a1180229546128c830bbd309665286a719b130060018ce51906300252ac04b14aa29762dd807500061acc35886af03461114531887509fe14242ce8a710bb61a3436d8cf28d3b000c0008cab061e01d434e8ccf0b7629746688c250896414c5fd4c258d5e298c532c5090db6335a34ec003148e42846558cd300020c3c03a83e919a21a745fd815b14c91a762258a630a121a7466b86a7076a327a52ec5bb14b92996655830f07ca01d400186af20a609242dd843714da298c30c8a3480030004523804b19560c3c0018a6517f62fc612481bd023602fa532c00119560c3c52383e919a2000c8508cd30d5e112c53b866714dd001601a800487d31acc357899e8003291c0008445088e29941f44bbb8b76000c8298bfe94cb012c52ac0030b76414c00191c317fd0fa62238445000642841f485df000642846418ca5262e33622efcbf118021a9c5fe43e98006428465583e500ea1abc64b82bd0b8233941f48a648003291c655830f07ca01d40018a6314de000484583e982b210da000ccab061e000c3578a770cce291c0018cab061e1abc53b854100ea42843598bbb0bbe3374000899f19c900062d285cd0be61f543e98f230f0e40ec000847707d212b48318ee08bbf32a400188750d661ac41a18349034616ec2ce85df0bb60bc464a8cef05b62952523ccab061e000c6128c29184e291c53780030d5e29dc15f8f7a984f32ac6128c29061e01d400185210a5a13742e28c2d1856309a614c003088a111c6148c8317d130b653184ff14e240943468c2e985717346158ea117d130ae0019052948f32ac1878c25148e1ac4357867d195630941f2807500061acc358833b0d5e0d240d18c2d059229940e180130082167421b847b0bb230aa523c0030676148435783490a5a17042e29293185230b426e844514de29dc3388a46890312043a143ed80b20fb2661c63d216d32ae39b8c7e97c707f40f98c4b0b8a1ac43578cab17c6)) (q (ReplayFast.packedGroup 6 0x16641e082a90cfe3812173c26f0a460f9426783fb07f2343c0af8df305ce027c8cb815b0e321c7c6da87c10ffe15b476682a907d10b9e13784cf07f2148c1f283fb1a1e057c6f986b5004a006c00980211ad200d4278815b02aa36d46e080f1061e1f042b683e912160a6c53c82e7123d0c3e18789a90fce3adc1878ecd0b5e0f52278c5950b0e110422586291c41133e13783e5078638342038d0b099e057c6f744cf84de0f0c1f28e0d18b60f047ef86b50b0e0f142cc852d0cfa133c3528e1109e20d32296c26f07860f9470686a71c1d148e137852307860f042968dff07fa380a296c3f708063832291c3e504dd11c61e183c11c120fdc70943e587ea163c2c385f88697101c90942e78d6a161c2cc867f078a0f041e3855109ba11cc08086130696497a056d2d501590b0e18a929a857f067c0d086ec84df09bc15f82c308e2247a15fc2bf05cb0b9c62f8c610966387a161c50d058509be15f85490ad60f94172826f07821f0438c8eb7061e497c8cb8ecd235a040404f865b0c2614ac49143e584de0f943e087191d6e465c22591ac87cb0afc2a4856a85cb0afc2a4856b04de0b0c3e0830f0a1a2422137c2bf05ca09bc35a86da85cb0b941f244498df6040492f43e5878238021a6c58f0b321a5215fc2c3069a143c24983e50912112415f43e589260f0422483e5123e13ce62a8e0918a612ce2bb85711dc50f9624985070a120f94402892d0b1e0f0c2cc83c10d2a1a347b0847b1cdd112635a85870b3212ec33e83c10cce38121a6c2c3069a1224259844909260afa224c4890a12112448442bf923e243c2a882be89670b0c18787c10a1e15242b4847089170e0c1d2447194f20fa2224c54b057d0fa604888c287cb0d9438c8eb715ae465a1a6c447088a458a1a5ceff23590c3e38c8eb724be130476642c386ca05c400983c100420b0c47b80bb0152475c38c871f0f821ffc8f591ad11fa0c3c2bc85770ae22fcc5f68ee2861f0f046ba8c05088a0d346bb42e78af231f41a642c38a920b9c24482c306960d3447e856925ee0c3c3e085510e3223e4260925e869b15e42b7857518fe3b8a1a5c4890a460c3c47e857918f90c3e2a483c1078e15a497b87c10cb61c6492f81010982137447c42c385860b9e2a483c1057e152c47e8a3b0ad10b0e16188fd05cb15e413742c389120f042b692f70f82196c38c8eb724be465c8d68101013e184c295866711f10afe1e283c1231e11b4309809f22c509be1e08e08842b10cc300420b85ce0b920ccc5810b1618b2046c5a70be501d633d87e880c31cac30340518b7a1afc7d240058b560012014c54d0d91000e38187d70be50006655800100061abc4e0847114ca4272001c003000201440148061179e3312030c489000210444e040518052000498e8003179e0144030847b19c5018665285d90bc2300c66c4051805200040018bcf0912270498e804f212633942148cd908f6338c2f084b2805300042448471213a27042848001091200a44e086af08562f12014c48900024c7400186af005210a402885e525fa11c484e85090db6018464e8ce080c329d42248c0680a300040148411091211c484e85090d5e1b6c676847b199900a624489c10003000c0d18051033200a400090710bd601dc60e85c50fa209ac79584f300ea0184674847f18290186030847f058501863508c16800301840004075982211fc66d4001833200a4000805109120c3c07280e7182203d45fe406180c218e40cc406180a201840cc800100ea308c79187d5236202340fe87f1191502360308051088a1224187800314e90186046805100c232dc2238bff0002122418780e501ea304a030c05109120c3c03083e9196d01860cc802900a21224187820b000200bc0288f650ef6191c04680610332000410a8c930b9e015c0e882d10d1e1bbc71542158332068c60e85c507c901860cc800100a2122418781fd07d2329415f83e480030184000802917aa08541188caf0b760144244830f00ea000c0d183e920a633145fb85ab088a00143bf87d90d661ac47f98cc70bb2244c2ce40618002316c0288489061e01841a5826f07d22f72046c05109120232137c00103460d340288489061e01d400183430692107c17b826f091605547fb8447186a2d5c62582dd18f1122e0018c6919062fb21a5c06100a21224187820b87d23362030c06118ca315400183430692082c7fb826f85ee05540af82f2841701442228c4b00a212241878003041607cc53a420b82be313a030c06107861acc35881a317b62f7c2f1859d0b8a2f84350864c80c30144001860500c22f6c5e985a10b9611141058bbf1d421fac3bd877f0fb2186c23f8bc104de2f34135907084df2f4c1dc819d03e61b9c5e8865d0c91082e0288489061e03d423f8bc080c3082c0308041000607041248001034609bc0208003038208c42d08051088a3fcc3ed87830fd640ec01c815b17d1018602080510c0a01d40018cb50b56111410581c120a608c40308bfc841701ac2c0901680a3082c1a58051005231921e9c6af17b101461058051069700043b1405180a2082c3c5873719d9019e0fa805709790146105834b0332019c2e580750006014420b8c4f03fa29aa028c3d30b4201d45e880510faa17cc35386a517c62f82028cbd307a6168403a80031e4600145df805120a5) (ReplayFast.packedGroup 6 0xbbc83c46b383de00b423a83f304a63d22174c26b05d10f4e1e98c7e8cef1ac435785c316d9194699287de8c9b18f458b44f18bb61a52015c6b106860d2417882ef0bb600aa247c0010d620cec35783490b6e1acc46a446986860d2434482f11ed50f1e1c083570a7a48ec0bb42e5868a0cdc162429388d226ec36641b58ca219da012d2831d5e3d2a009c1b50526004c278838305ca24f401288510a02216429b930b23ca1efc34483c71d5a051424792831086158442485ed86a64bc22b0c31520bd0a4e00982e5127a009427881b510ba4bbc874884910ce1f2c288426f893615b20dac4f107060b948b9893c802709bc14982e5127a14dc00986e3004a14342838829036a158443a429385ca24f42868292878f0094347884c84df0b9449e85070ad21efc75684f1222624ca012c02504de142c49e426f89e20f1c13783570a7a15a43df87c91d5a1ddc32685ed10f644444b08399027a0bec34490811195193627883c70a7a00942b487c10e323a7c08083570c9a1434280881911f622fc24792f0903313c41e385998a7a15a42c7c7bf1d5a444a1e3c025078e05ac27890e9107a1abc2a98ee30abe20bc97787cb10310f1e1e380248b0f1ddc1ab92a6827f0e6409e83152101009601282e5127a20a409f85690f7e3ab42788587222620ba2c3c93d1052218c27843d58ad21f243bb821e804b0f548ab82e52296009485c43d585ca04fc009858f0b0e166434a86df0cfa38dc71a88d307aa0a3c18a90ec91f30a3c79b43c7a3ce0f1a38fc4930d1a12021e3c5870b32060438f83c6890312b429b85650f7e3ab43d486d30d9e1394196848091e3199c2a0910e91530e048b94897a5922236249856c90f714f42b48f590915218e1ab879d87063d6a2cac3590d01122e1ab848a89e3004c478434d9c2238bc0f1c47b1c39037e0fb8fc2804b004c37140218722223200dc3111e99004e1a68277004200942c7801b03c6037c2c385fb0d1221ec27888d300260ed42ca401390f6163c2c3801b03c617ec0098f330a0e022a278c31905ea055479940df8d12151c3ce88d2804b09ec1a6402181be0d3413b834d004a006c009802104f6407206fc0df09e2163c2cc85470d2913c61a6827709e2138443140df869a09dc06f88a889e737a471782591b1d037e1a6827b10f6037c3ce84f31bd1037e1a6827701bd1e863d090d0911b0c4484048378cce4b7a3f8ca8503da07ec72c479d863204f417a46a18a7615ac267d28d0f7d0d361a6848905ca24f426782e50b1e161c3ce85fb0b320dac41b87f10db6348c34b86a08f3b1e7441b836b04f20c8417286db24a616562c785950b32161c76284f11b2120de15c836b069a004c0108f130ab6455c05e846522961b323cec34d09120b9449e84cf899e1e72412d0e71e0d0cc60b2838f06611e7641b856b0f821c648c48896899f14f441b43c38ffa0f063cf930a869b133c1e084cf0786004c01080b910ea0b9449e834d0abe218c1e2c38f22e50d36172893d092624cc1a6868d1c390f061e283c108da23e423747638a7618c6249856a899f16542c3862d0c621d8c2678e168ec7004c01080bd0b2a161c316863105ca24f41e08f130ec623f444647638ec645e44124763878223f2318c2e5092624f2239cc3918b50f961c6863d019a1e721e1c63107ca148435783c507820f0c487847324a21484787846518d10f0e1e283c10c6214843098473013e0f0c1f280c309120b948b8893c8c630f942ca86af0b0e18c42678c4287870f9448983c30ec5244e1f289130e6e3062489c48324d631b2487c5950b0e18aa1f2c6af0b2a161c29083c1078a0f94315846a87cb49ac1e186af05ca24f42ca85870c62243c0098021017a00041e084931baa32cc1f28bfa921f3314671847b19a1037e00d802101be49ac1e18e111c5e242e2418d8e9213032c93046b3a6660b121e3c3c1078e047435945df87024a621eac5df07a91a8671b8e270d4238d247cc5950b0e23e4316490386fe0e9a47ece012572385a469c68f11a523e62ab862a91ef14f41ab8f5c905314f429b882891bf41042b348d98f2e1f0a461c3090cd21a2435b48b99eb20e9243ac1690ab23b8a3ffc311076d1fc62c3859909f719fc8f3867c827f0f0c2af813f029213ea3f3c66d1dc11f6e0ba87190ee2122a3e5c1230c991e2e184866906b23c1c87887ff06521f2a3b4ced717f11c7e1bc867e8d930de40c246b38aaa1372303c3670c0d1a761b982c88c9b0f041e3867b0aa61372324c6e3025d190614482ff21f518e63468ef723e518d61af90f48bbf199c2ef4607851e0c4416445eda1a2237a2efc66911711716166815d058d14be1c191e4836b163c2cc891b0d2a06d2296d0d725f5148e24c856a819f10e424680ce89e7072446c44f190c6032445444cf928a244c30c889681830e5406044b3873646021f2c23907c911c628d83aa87d3174483343e5889622321eac9290cda232a172c50f05c90c3e70e82e788f63842172c90307860b92137c3c304de0b9c172c30f07ca0f5462c83f705c90f961e18c5b07f20f9463243d5896611c4172430f878213ca173c26f07860f0429183e505ce37fc70184011a120c3c2b687c11d6e3b340af86a71bd90c3e1f482e707820f0c6ff826f07ca380c2008d090d6a056c6d9830f02be37b2187c29b0b0e))) (q (q (ReplayFast.packedGroup 6 0x199c45a4433813e44dc2c4859b1e261fbc34285970346376411c862b1c510996219826491cf0e441b58ef284cb16440d2859b035209940a4839911cd243e0d281a923bd099613281e911fb0c64142485d862a0c64440885d111123ee1cc81490b2206942cd81a911cf04f434a82f8886706940d482fb23be07a400880190346069486b808b013e007c47381e9002200640d181a521ae022c00f81eb03f237942198de301c6035c6bf48e79ba207cc6eb84331baa035c7b148d5872e09ca132c1e9013e069400880190346007c13292fb011610cc06b8e3a91a721a40538812919707547a640ed81da45bc2b548bf825a0bfc34883871d9d21468d5818a85930a3c18a82c88a2f113428b84c490070e04926473787361f82092c12516a621445b58737140e4c2429d88bf16dd1cde39b880311961f243bb8125250a2d4a465c85116d61cdc318853b1e122dba45fc7371e2521ee29c84991eb91cde0928b530e6e2ac44288b6b09260e0c97a92988e6f1cdc579809f10a22dac0928b531d4a2d7c25284930a7218c413a82490f861f2452d8dd50e121ddc82b83a88e6f21ec5af8851024a1cdc5a9487b84a6049443acea50501219e3e488638eee4a62009c39b002521761a98aba90a304945a991590a0a2c8c9778b688d8f19b4887433d8f363c64893412590a22dac2a7836b075604040928a07071e0ae45b1833d0db22dbc2a09159164619c4887850516d116f629b8241848233fa19ec33d06d60ae418e832116c62c8c52d866d1c6a18cc8c5912322a2465436385bd02b237742fd8d1703f6389a428c4930ada1efc758812519fe281a377d16f01d90cf60928a0706d60edc1c98af310a242cc5b7833d16463d2c3918eb70f3606045b1433d86d60edc42890b316de3a945af833d0dde092408d82c48ddf479c5b190bd16d61264377485190a20dac864485186d60edc1c98af304f645fc55840cf82ca033a092c8d7098e04945b544c786d6153c85d8851075504961b5818116c614dc7b78eb70f4a0dac0c08b630a6e0e5446b84c716de1e6c5918ed51fde44dc28d8b5f1d72065489080931562049409d44c786d606045b1854716d212b48ab91511646040433684c690b33d642b446cfa1e63a9c245447788ee11ec37b88050d9d2146983867722c9210e1ac90ff074d206629b86f30f35200e7898b6e8fb70d5c3ed47cb819609823e3c353149633fa39bc38316d614e424c87078c7a30ca009c55d0fc2004c0ca46ef96d614fc2b587bf0f823ac438c8eb7220644843cd899515622c8c3778a07063a4b9a377cf4b21c51a9601681ed00ae46fc0e846598bb6196423446778126011400946738596415429546658a9a15741bc83ab217646543f081950126004a16ac0711e690a3670e8d8f01ca3452079c0f305aa0a3438981308ca3497c3e391968b5f16bc1dc91c70366199430b45e58bca09b410581e08bdf16942e5844b20d903de3058097087d004e00980f6822b004c08a4229802608a22f0c013244d04ee009813a8b3b004c5ca40d38026034a116c013045912f600990fc88e7004c339446980261672013c013004d0f3e202927e83ef173c02b81f7005a0f3c0e880810b4e413c38043cf80ae07dc01684ec869309347ce43438db604ba08bcf41087a114c22d909111ce0d247a0845308b60d0c8488f41087a114c22d88e71b92045c1e78f4487a7383470786a71bdd0f3e0388cf88693055408b8f4500d601947058d6501c6360a1a1ce0b1aca039c685433b83fe4162195c20f079d097e2eb9045011900ae63f83d3005611cc12f873706563724195834306920bbc377833b0cee11a466a8403197911a62348403265511a633b932886770cac1a1834905de1bbc997432b86920cac2f786511f8a0d0c0aa82ef265e1ac439e86970d32160427e8f7684bf11cc01585ef07a631fc000833b043a1cf440c857918c2312c62786a518f20bdc62d847b04be1784636433b86760f4c0158473103214a41a183491896313c75c8469138a202c1c78729031604ac3e5446987a600ac2398819067614a41a18c4b189e3ae423491f313890cee1e9802b08e620642f780010d5e0cec10e8a6d0e0e29a429d8c4b1792311c62780570b4e11a497484bc8e0f0f4c0158473103217bc000833b043a030c1a18c4b189e11a42708c7900c2271219dc07901860f4c01584731032000419d85210d5e0d240ad82c50e0e311c62783ab18360a9459a8987164e1524353921a8e0f00041a4833b058a14843578c47189e0eac60d82a5166a29144c3827b0e0e2a6a239c47307a60d0c1a4884307a621644288c7f0056200c0b08bbd265d200e000834906760b1479685ef0d621abc39b867f0cee200a42cc85118fe0f4c0158f2d0bde0004358833b0d5e0d240ad8859058e136c39b84d90cfa200e2de8faf0002316c6238bc918aa3184634802d100521661e9802b0d5e4314618485188e631fc1e9802b1e5a214439b832a90a30d0c1a4884380d2081c0aa884288e73cb4136826b08e5213625685412275212602183dc908740f417981de8fbf1f7c623483d805a0154040482f8002311a40cc001105e2064642482f800207e40f98c80905309d4045481983f207bc64547df989e0a9c639448f96922a8c30c8b3a805731941e98601041200ac247923318e631e43518c4e8f97) (ReplayFast.packedGroup 6 0x99c31482508743157400c801f1ff606541cd80d8862f16442c481a5002200640d1808b05c317f4154d30d1a0a37940f68dd6846704ac17040e99bba37f415280e8845b06940d38019003e05cc06b8273072e235a0bcc8952242244208ac0c9114d03a6153922e81ab004400f80b90d96099a067c53f019d00ce0088019003e00cc06a82a90466196c0bc80e9022a02e46b0821b0d4e35a2074c2a9045a0c5c0d481a505e200cc0bc807901d205243be40e9908a032c07492ba862f08b40bc80790466196c154803303460e641cb92cd108a0c5c44d80e91e950aae0b486af06f23bca132c591034a166c96d422d82f2055415481a50352477c11981a31f46260411680cb03460aa411981a503523e8c4c0822d019a2102116cd81054e35f20bcc1a301aa0694154821d046607a4019801905a205e46ae8d5f1ac233dc2d882a7005a06cc39686471fb230ec6b28f531ae105e606a82a90466196c0088019003e02e408a88c50346004400f80b904ca196c0bc82810fbe10ca0bcc66902d216442c4859b0352068c1cb827911e60c246278dd3045a0aac0bc8db084cb05a4357837908660992198c6a31bf908ce3f68233055203540f480330b12069400881a70b3606a40d1801f05a20bc4177833101722fb46ae8d5f17d6358480384bb09b213546aa8d631ab216cc834872d0e6a191c3c18fd91fea35941fa84f88663069415481a905e216242cd83310d5e13ea198c1690b1200440d380190352007c2f0834f06f23e92119c01f00220aa400c80331ade02e408a8c73086637e44878233072e26046c683170612495c4274317908a032444d4233921e007c0088019022a31cc21981a31bb237e463881a5034e06a4177834f025605e46db82a5110222bc119884485530c6c06a426586623bca06ec8590751035601980d501ba0bec47d885d107d03764348011003e037405c8265189e10cc14242658022007c05c80bd0ab221a415488891fde0c1c44040d58066069c0d48265062e2fb45f583a110da0e441a7836d06ce03521d0c03311fa0c5c6b08beb17da09942c885890b3606a41cf827d072e08b431f881307420dcc43e91f90e321dc4942463f834635745f685890022069c00c859b003e3c4c2f0886b054e35bc3f78684862f099447e85910b12069400881a70032166c0d481a3003e02e40b48317189e374c219827d072e08b417885e102f20de44358db105563e946fc443382d2239a18bc26511fa004400f80b9017a1564154886d04fa06a40d2839705e205a418b837107430c2443543178d120e5c77986af229a21f2154c1690b2216240d281a903460e441b5902905de3bcc0a68c47189600ac5e483f503ee17ec632426591fa00cc0d280110352068c00f80dd017202f40b48559050a0e441b5902905de3bcc0a690d7189d03760d281a31aba357c0f58d6081ab21ac43e85890b3619fc3348d6e8067099401980ab01ba035446982a906d609f206ac0dd0742061c4c08033014e02ac06a809f062e360407080c91a0e228c48d8814862f037418b82808743037401980a701560354132809f0032007c21980d90c7e05ac0a4920f0fc2146c2948ef306a20e8440a86c3019a36021d0c09f1e263c3c1d0917f11410e8600c801f01b206940d4838307421dbc75686d30d120bc436f8d91042e21fe0708d168c7f45fc420443386660e6440791d910a503761cb85970b2206940d38019003e037406b863f04e503761cb803301560354132816b029203742198ef306a223b488e892e8d87234c415831706262074210d2ef102d0736053809f1e2620ca06ec27911a60dac154403381aa0994434803306260c5c440888906a6037455d883e81bb0524977889080670354019887f01ba0e6441f89810192360206ec03301aa31346278ef305020ecc6fe4033834603546e98033034a377c6268c4f04ca21a42cb85910b12166c0d482d104a60e5c8f8822d05e2037439d8f3f03623da46fa85b11bf21b0c31540dd9fb207340e58def0b9e037427c8df30842341a06ac2fb034a06a406a87ed05e1035606a82fb0b22166c34a8689034a06a48ef883f028a3e8c947887e90e7311411c8c668867165c2c481a30d5e311c315823918d10aa604f88d323b221ca06ac0a705f606940d491df0866203c06a82a91f460bd440a8689251d0aa605381a50352477c40781a30256051441582a9058a048c0a68827116603840c487251e2a1fb417886891dbd22ce5e48bc71de61fb61c88331872e0a02154c0a706ce2074119c3811d66062a06ac433014e0bec0d281a923be205c06a815506b6203c17d81a50352068c7d18981102a03241108d7d053a0cc206ac43305f616440d280110046166c06a82f502c23ff409440d584ca10cc46980a7102e03540d282fb06b606a48ef859702560aa411c8233053a22cc6898d110fda1afc68b48b3901e03840c48723101e05942cb85891166302c6048d8d1b121bb4315837b0d863bca459c0191d750aa600c81a3003e241206ac1a3034a0bec0d491df0032007c15382a91a0636bc0708d7d01aa05448f84433813e44dc3f78f13086622cc463866d124922ce04f87ef226e0bec0d281a923be02ac00c81a3003e22d4459891b120b340c07080d71af922ce45986711209246e0d281a90ab2407c0c1814d12270ccc17748b5854e)) (q (ReplayFast.packedGroup 6 0xee4333865d0cd21d9c003810c857b42848618e33057a1a9c6fd4207a00638bc6fd820703f2376c02091831c5610ac2188e071c3a11143538e332142418416082b71b724ad401c823120763c7c32c46a59c5e120c708468380163cd2266c379256d117e1ef83e108be114c26685328bc30e1c2f0433b80020cea332c1fd186d19662d08ff288bb06a432c42ab8556199200dc391003501d61b98074842b086c10a4433824a265207bc45d01ed106e20d9014884300046444385870a349a194c32912e10b8e1c282e2874b0db48994197868e065a1cec01123190d461c68ebc8403000410041b9863e06e2199c49b14d502de1bc8eef0c4e02dc55790a123b50be61c09299251a1dba16ed10d0f7d08b629d8a86839b22e42b441738d5e2842011ce3104b2364200cc59b0b221a5471b81a51bd60064011839b072e052c6e382dd0d1a234206ac1731c620ebc36e80bb8176035419941779dda37a206ac17705560de405d84930d6e03520bbc83305f2069c35783a508420e6c0d4816b069e0ddc0198351073a14f411681cd22f605da0e6c53d24ee0732210c83308660e7421083c710bd1086219839d034e068c04f80a9014e038c210885281c70d5c1c088f7074e038c91b443385f223b2210c83f06ee1b0a1d2c2f901760e949758280874b20cc1ce82f90cde23b41d0c53d06ae4b2a1cec0bb066716442cd85890b2e48aa18bc53d0e390be618b82ab07260be206acf130b2e162406a90b3241618b218bc2f90d5e09dc13c8011003e02e41b683931de616442c481a5034631145f588d30bf6471217cc31710be0c5c17c88a7130203241d78d9085f30c5c4c0836d0d5e3bcc08a8c08859b3124604825918d50996384826481ab448c06a429388420ea2132c49324e908fe4199189112908b640e91791111073640d80a71109045608a885e829f0d748eb40bb845a0e7c05d8379055607340a7839b24da0a020a7c22d01760de40e6814f05560e7c1ce926d0065053e05d82ab072e08b405d915908420de40c082ab06f608fc1a9814f1f32233211fc1ab1159053e11680bb22b2166c1bc81cd0a9a1b3430991511e26027c0c0829305560dec336835322b210842cd85910d2e04040d281a31bf238147198dd91bce0e940ac814f0b6617543b88d131b860b7411f86a4845b08b436c88ec845b02ec1bc90b9039b16242cd9159223502ee0e680bb04ca450c00c801f01ae05cc16681a7034600cc419837704a2189c11642cd834a069c46a422d8032007c06b82cd1aa602a411688e0859b05cc0d282f90152357c6b68259114d09962cd85910d2e05cc00c801f039a035c0d281a704ca09cc1bd839311da20cc1ab83a70ede3ac4900885e84cb05cc00c801f039a035c357822d11da1b641b681a518fa364471b8e311bd63bcc12c83ad24b2227a116c38310660d5c1d3876f1d5a0b320e6c0bb0a9a1abc0d381a902d6157418b81cd0af608b4199834f06f60e6c14088ed1dde0994419433387420c5c2c8858906ee0a14287815702aa17e493d41cd839a0c5e0b586af086507364768579091205ac2a686af062e3bcc3f083770186073218bc33306f60e6c79282811066189c132c357074e1dc438c8a1f1221073601986af1de60dcc1a88383074e1dcc38480eb039a10840d58884845b05ac35781a70352068c35f86c104a23b041a740bb81aa15e406a8011003e02ec05c86270d5e153436c83771dde1b242c88589034e166c0d4846b0a620d3c28586830ed214142878695045a0e74141877d0d9e0992116c019003e035c0088275045a20a418b828d0d2621da3bec39d06260a0a3b4c1a91dce0e8414186cf8352068c0a891a086971244700834b1c291b262b88011003e02ec23185890032008c2cd8fc509aa0f8428184b91fd63c2c6048bc701ca317a361c62704a11ade1d786e28d0b0d4c43d466f8932244231acf4b01923ba22fec1a5034e06a46248deb189642922bfc66f0cc615fa162c50505891086184830311590be645180c910a50b8618988ca859b4a0c45342c5884218d41c1859b0b221a540d281a9059a0bec18482f505e204ac1998399058a211445d90f31d5e4b0a162c1a903460b12166c383059a1b3c49a42cd8706166c2c8869506ae16240d281a9034615243428ee50bfa1f6c48b865b0cd2040445d82cb059a0c4c199887705f214240a982e08d0b0d5c88e463588420e0c342848b0ede3ab431a46858606236c468863f8d1a453231ad0f321a22342210c8390842206c18186350c7e20aa33ec5410cce1ada31fc359223918d641c84210a0a20c440d86350cce140441346358a760c0c1be9100884320e4210882b028a18d4407867d102e18fc28288308cfb06940d481a3062a481c19982c5858a048c837463f8a760d6418487691e0d18d621081491055108641c81a50352108440791df0e5604f41cc831510620be440b853b1185108631a8315084118d61c084df107209940958635106214ec6964635870220e431f88170c6a142c4134635861218d231fc4df107216242cd81a30c7e209c33e8541095a477433382cb0ff2040488b463f8b2206942cd81a90346048c16283330d2a0bc211ec53b047917f694083a48bc304b47ab45b18256139a27dc55b0d9113e6201906c89b32314334894088670e541b68ef284cf165c2c481a70346) (ReplayFast.packedGroup 6 0xfd420283e31c3900b6104802c80cf400c717402da0ee3874016919920e2019a016c02d1c3a09b40494067846e3842016cf511b1d000e001802d1c49013e10d8d148007019c001842b1a29000e001804f1faa3892027c04f1bd20364708814d1c3a11f46c7806f022d05362118066809f019c03c814d1bb6108c027414d829a000c2e3820d192d053603383f5000637ec0fb8ddb029a35c412491910579053607384231c39045e06c8e1100ce045c717826d0846387423e8d8f01ce3e7c6b8411781b23844033842303c503662088066811707a43e840678006136c71986a71bf60574001404f9c3a019c1464003805a38940018dfb009e022c0f481fd03f207cc68a8ddb1bd2010c7e285c7212207040e18069048e20a43f492088117000c6fd802d1c4a0af4027808b1c22000c6fd802d1c4a36e47e284d51a2a424420083ed0e5e376a027c08b1c22013c0018dfb005a38946dc83f5085634540fe83ed0e021c0c79f87d70ec21a9c6ed8e331c6e13542f985a11c56092c7e4408b800637ec0168e250822022c6ed909109aa0af2046cdc91b89022e0018dfb005a389404582c11a29022e02780031bf600b4712808d1bd2022c0fb408d88223cb2027c0031bf600b47128db918ee17342e785cb1c2237a4717841106763ecc3e2900304da376c6e284df1a2a3ca43b0805501e20b448d14003805a389400180378b9a0a94708400398ee31e40018de9040a00dc6ed804f0b8e41cc19d82010382384403782431b1e01b62f2806c806f000c6f4820502be34540168e2503f603646b881170fa238bc04680370822108c187408d805a38940af8d1503f636e40e784090e26387479f846321de46947194037800637a4102815f1a2a045c3e88e2f005a38940fd80d91ae23fb471586050b4e36e401b819b10e202343ea8f3f0f9a43bc0d9864b1c660a6c2e191b8822f00b471281fb1b7201bc03b80731b1e38446e2840108fa20f470e870108463cfc7e8814c81b3000c6f4820501b238cc7e28d15022e06c441e80e11b8a363c6bc82e8822f00b47128db9039e10243898e1d1e7e045a06cc0031bd200b47128db921de1cb438880d9056e073e1fa8205080238447908ff70f8a3fc46e240d99b7243bc39a870302be3f2c68a4003805a38946dc80031bb607bc0af8d1500ae0f7c006800b009235c411c8e3321de1cb432381cf01c2094c06c8d8e84730f7c0248d710006376c0168e2503de08e40af8d15036220f40ab8dc4836313540168e251b7200dc3808f3f07e606c41188e2b1f9238da1efc15f1a2a0f7c6b880e71c3a108c1f1d0651c6d0f7e0018ddb005a38940f782390b4e36e41ef8e33201a43ba1efc02d1c4a170c26a83e307c2118c2088e1d1c22019c11b42398006376c15b808b87ea00b471281ef038e015c20084091c223874045800d001601248098d71022e1cb432381cf04a6036427941179b7243bc0d88e33234e38aa045cc7718f2321c715808b046208e46b887b708c6160484f92c51b76134427583f08117321c715802d1c4a07bc6dc8037038e31dc63c83f30e5a1cc432387d9039e094c08b8e2f09e6196404584410b020f7a08bc5e30c860fac2c184ef08bd000e0168e2518ee31e42e3820d20a635c400183f5212213440af8d150802384408b84eb05aa03846c74003805a389400181f5056d000e02785c7041a414c6b890931c6600b47128003056f057c68a40038b46000c7e542a58b9e172c6f48e2f00ee08143e8423788fa363a108cf2d1bd1024e23f8e2e8117103c167406581ca363a016c02d1b1e16e40328d15200210b43da86a480db120c7174065805a363c03c80e11ae24234146402d80ca01bc6f4802d1bb60844214860080cb01b46ed80651a2a4bfc6b8808b01ce3872045c211084a1802036c06d1ea237a2036c06d1c2210640458e1c80db019468a81ed0b7231dc63c808b1c3a42342128d7100da38ac0d8872d0c8e42dc12984a701b215bc006845e80db10947a1402d80ca34540f6802d0b72002c0368dc508523f547e883e11b7238cc25d80f10e65022e0338e2500ca34540f6808b043237ec04983f507fe38443de90af1faa13d426f8e2f1b7247ec6e2409380ce38940328d15011608646fd81ed005a015c04087010dfe3cfc32390831c6608dc6dc84db082638443e790b70126105211bc0671c4a022c10c8dfb00ca3454016805703da02043808f3f054a06cc2be85ad0f7638ac1298fe31c2211ec15b408b80ce38940458413046e384220ac25308f635c4717919b0c1238aa11bc0671c4a16e40b3c47b1ee638ba045c0671c4a019468a81ed011616e463b8c7910de039c6b880490126119c1f083df004e116c25b85331bc21ef470887cf0e5a3f5426a8db9029b43bc719408b8b720ffc2ff8e1080cb019410d904880cf1adc6b8804900ce3454032808b07ea1972045c065009207bc2e785a70be61f543e98f3f0c8e41ac70884150116085c6fd876120ce0532033c6b71ae2024c0b38e2b03de169c0618c75005a10248d880670faa1f4c1298f3f0c8e0fcc0d98237046a42c423d8e1100e23e7a35bc6b701ce345235bc0650856010c32ec08b042e37ec160cfc5057b1a9c719414d9b7205346e242b78c1238ba003c1e9057a36e40038e33212a431c16082b71bf64ad4086c1fd1a29001e01c85cb0b4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82a006c5c10496470c0df800d00160aec15a81e504d2162c117820b03bd00fe0018e07005a389406c869e806b00d468a80031c0e00b471285a5008a3c8c2e484bb00d6384401f808b01be38cc0498e2b000a35c407385f30fae1c0c07a8dfb0cca38dc6e28579248103d60358e11007e022c0018e07005a38942d280351a2a037c71980451e46024c71580051ae2039c2f987d30c8e29ac0178ca10882172425d8f3f01ea376c8e381b30462186414d8205172212a46f483a50d6503d60018e07006a345406f8e33008a3c8c0498e2b000a35c4073820d14d5039e0168e2503d207f40fd8dfb0da2376a049c0df1c6600b471280031c0e00d468a802f008a3c8c65084410b9212ec0498e3681bf00b471280031c0e011479186a7206237ec0ae8db8811700b40458e24807f00fc71b408b8b9e084201fc0351a2a000c703802d1c4a00bc0228f23194238742238d71207638ac04584410b9203946c7803f01ea376a01fcf3f0006381c0168e250b4a06cc3368e330d7e00fa045c02d1c4a07a4045406b805a38940018e07006a34542e6806b1bd207d43fb80590e7d01ae0168e250006381c01a8d15005e01147918ca10882172425d806b1bf61a9c7198e37012638ac611849f1c39024e35f8fdc80d701ac7178205005a38942e680351a2a011479f809301be425c48540df805a38940018e070462092c6ed81fb238d024e0018e07008a3c8c7158605000a35c40168e25006a34540018e07008a3c8c2e485a5077229ac47f81fb0f9a376c32f86d11c6501ae10280451e4609c40358d8e811707ec6418dda80d700b471280031c0e00d468a802f1942110423e8092808b00d468a802d1c4a31dc63c873b008a07a40fe81f503f637ec6f48ddb1e5a384406f8e2f011601ac00a800b21f241cc307820a81bf31dc2418d8f04d601bc808820081b3015c02a8de91e423712022c0451c6d01ae0168e2504a609b423a8de8806f00b401b8e24808b1f540018e07005a38942d285f30b9a172c7088e2f006a34548578d8f01ca419470e403f9e463cfc84391d3238e110425d82311f8d00d60018e07005a389401f8de9200638bc03592bd1ae200d42f78e2b0406376c0ad8db920b60114719406b805a38940358ddb03f20192035c03f040637a201fc02d1c4a00fc0f98064807f00fc6ed806b230638aa035c03f1bb601ac708820f1c7101ae0018e07005a38942e785a50be61f5479180051ae21f4c32390b720d6432a01fc02d1c4a173c0018e0703de00fc3ea87f6808b0114032c15f1bf501160168e250006381c3b08e370e6a1afc3c191c8807f0114708806b0006381c01d802d1c4a07bc63b8c791e463cfc65083f3088208c406c87d30c8e037c715862f03320fc40328e1d0fd635c401f80bd017e025c8a8817b09d501960e3841b059e363c02e806481bf00b471281ef0006381c2d2803b1e7e06cc1f98f2323a632842e7819d00f20ee481d8617089616bc257828b0e16193a06cc02d1c4a173c00187f71c0d013e2c9862c808b00b471281ef0006381c02282171bf6173c02786472065024e2518e1c809f00b4712860d02aa3712022c0031c0e00ec0168e2503de01e463a80451c3a013c7c380930e7642dc129827f01b2472a049c03b0b4a3c8c79f8ca123a60fcc21c853f095a0f443858518809f00ec0f787890f1a3cfc3a083f3216e08c481c40458006381c01d802d1c4a07bc12f402d808a34540498db902b2037c6ed802d1bd237ec0f580451a2a039c027843502aa41ec6e24093805a37a406f8ddb01ce013c0228d150006381c08b8dfb03d6416c71984350b6e024c3da82150699045e02282b681bf011468a80df022e176471780451a2a3fe41734117809e16ec2fd40e7a0fe013e022804e81bf085470e40938006381c01d802d1bd207ac0228d150bba3eec0ad8fbf1b8a36e471980f109821cca022c0451bf6024c6ed82192152387406f8e2f01ce17fc17340e7805a37a42e881ed0006381c2d9802f033a0ee42da85b71c5638cc1e784450c0a1dec3bf87850dce1f64378861b0cc606ca06fc0451bf600b46f480931bb642a470e821903da000c70385d9206e3dcc71586010b060f3c20e877b1f1e3842049c0451bf616ec10985ff1c2201146fd82130b7642a40b38e1c808b00b46f480570006381c01781f1008a13b40494045808a376c0018e0707ea0fec70885dd2381024e0168de903e2015c0018e07005e3e040498e1101be3eec6e240df808a376c0168de903e2015c0018e0705b2419c0e585d104a638bc3048e2b000a4bfc6b84093805a37a40f880570006381c01780930f1a1c140404093805a37a40f890b704a61ecc7c380931c56182469440938006381c0178c750b564c147b684ad0a7e1eb2022c02d1bd207c402b80031c0e00bc63a85b30126037c6dc81170e021bfc7918f3f0c8e1e1c84391d3238e06cc841853f053a0a8c0228e1d01ce106470890b71fb23e1c11082d7095a10e417540e79c6616dc11880031c0e421c22091d30f0e191c0168de90b6606741dc8c751b1e01947f28e2b000a08d430a8d71258a3cec70885d7216e3e1c3738257095a1dac32740659bd238bc279907c808b000c70390870882039c1e78d711c5601141a48064822f00b46f480570006381c04981f12135036639a87832096421a049c0031c0e) (ReplayFast.packedGroup 6 0x219408a80d283c3077c346839500c2000a0efc5051261073e1df83bd0e8504361dc83bf0219072e47781c18a0a0e0c0ce8930837f012476441bd805614ca0b3c16710c9004e1ba8ea3015e0eac059801283630ee41df879b0ce23de20d4c66906121514880403585a200d20d3c6990005059e0658166834b1a0c1ee41a38706067201ac699006906761df83bb0d1a1ec487941998ff61e5c228418d8e32440a0c5c54907720efc86f86671ef105ee3d487a282f31b641b68395260e055c1db417780e220d20b3c3bb077a3b0c0c6415b91ca447c40f415987760ef4065848481eb059407a891882a70ee41df86670a823de48ee4115822a03520a6c16501a70efc1dd83bd0dee034a07ac54101e904ee1df83bb0d1a04542724117877200a432d80e70202435441a41159e2a201c885410d8cce150426140f587720efc1de866721b21d42069c7ab01a503ae1b38f8281cf132428984ca81cb033406589ee81bf0a3c34e40ad815a14541f240d981263c6c0a740d58a26034e34684e4817711842df40ad871a124c38340938a72148a046c6e51c3d022e1bc91f481030d54965407786ea060a006c00d0ced004e006801280e30034263406d801a04ea035c00d0b39019e00680d280cb003425e4059801a11ca02ac00d08d1009e0068026808b10e430e403f8a36065201cc38d1d7d00d6348800280671fc45428e3d03ea391a016cead1d6200b40c5402f8d1e000a00fc4931c3d0066346800280233be4885400d81762504006832506b20d941b188ed1066225413b8ea5114e1d3c488400d817625040178939002223b4162854f001a0eac08080191d4a24442a2878b22b2231200cc0bb005e24e400888ed001a0a0401988d711da0df4162816912821b7463f83031dca3bcc49084fd0031003616285970b12166c0d1837106ea231426c867f0c5600cc44a8c6f1bb238a446b823505260df4006401181761624008859b003e00d41b3836b06d2136433f8833017222540538d6e806b02ec2cb85910b12166c01c816b068200fc13b8ec5022a00d201fc1690b2e162400881a3003e18ac05c889510e62faa01cc1a500723bcc4178c4b008a313c01f81eb11ae21e413d8032808b0ed463f403f85a2069462585910b36313c16d869718f100e62cb85910b1206942cd83ad07220e541c980d511ae3b1442f8115114e05947a58d7f1b0209541c2402f8176165c2c481a5007223b401f802f02d20dac752862b0066225446b85fd008a3bcc1d783ad072a37f492c885f05b23ed2022c389105e2ee463f8c69046a0ed462782db05a63e6a017c03911da02ec4a0853b034a069c0d481a31066011402a827b04ee21e44538059013e0944309838d0bfa1af40e487f311ae3ac475683911e961b4c42f8689005e0bc202cd19704ca1c6a02ac8330022007c05c8895014e2fac5f68ef3075e35ca022c83302c600e447680bb0b2e16240d280110346007c1d8836706d2231431580b90066225411f88d7014e1c5c1448d6b1aba35846af823505ae1d9201fc66f0b1202ec2cb8629128214ec0d381a3007e0dac2fe856b0f821f0c75b870902f209dc12888a7013e03ac1c68259186500fe4888941106602b444a836904cd00e605d89410a761e7201bc0fd0a6500be1da802e806b30246058ef2805f06940b58ef30a523264210819503da054c5f2402da20a47ca006c2891ee1001e6c8887f1ae500162ab86cc8007000c703802d1c4a00141fa83f90806101c7088e1d1a2a001c796832b02ed001e0168e250006381c00284071a2a100c70e83f91c22001c1958dda800f001c6fd800507ea000c703802d1c4a0fe4708808b080e34547968de902b636e43b0872d0c8e419c0464007805a38940018e07000a101c15b40058006381c0168e25000e345401780391c3a00dc6fd80050e023c8c6508c230fd611047158d711c6e093431786bf057900160168003000e00d401c84371c3a34540728d8f00e2001402b8de90bd60032002c003000e3454703802f000a020201bc02d006a000c0038039086e345400280370fae1c0c01f4037805a000c01b8e07000a1fdc71240398006381c0038d15005e001401c8e1100b202040168e250006001c7038d15005e1c047918ca10882428c71b4039882e00d200ac4710329003602a8f2b09ea3712003c0050006381c0168e250b4a003471580071c3a111400a84f90072056c6dc4015805a38942e785cb00ce37a2006c035001a10c470e400d801a38bc01a841f1c2211f47c28d8e801b000c70391831bb600140168e250b96001c70e8ea11ae23f0423f8d8e800f10c401a4005800a38ac00680071a2900360228de903d200b47128c7718f207f40fd8dfb001a376a003c0051c5600d400a8006808b00b40228e24802b00b471280151bd201160fa81ef1a2a460c6ed401583d200b47128c7718f2011400690031bb607ec68a4005805a38940028de903ea07cc0328d14800b00d40168e25000a376c0fd8d152006001e20f84310699001601a804503d2000c703802d1c4a169463b80150fa238bc3028201008e35c4002844b0efe1e043c187d90e1e3fcc30d8231000d01160168e251bf6081c086401583d200b47128c7718f20054005806f00d201dc6c78d151c2207f46fd9073008a090c0364045a0e606f40e082b50b02160c13481e1045e)) (q (ReplayFast.packedGroup 6 0x7b6569917f162d073e0e78ddc815b124c05641eb89261a820f1c3590f39038e07183c6839f0ed46e941cb9d5a47cc3448eb1258604ac17a81db1e6e0a5405a41c195a645e44db4159862205620d8ca2b004a2c5a0d1c38f02ca3d2c064822109c21a24590419d84d60bd20ccc28f255d062e8a8810f1e2646540c2c15b016201b20bec3c321c105661b3828f21d605620bdc28f06262d42083d2c3020e4aea05bc275016d00be34c802e82ef0cfc79b410781a619a402d8eeb245e1ff407881070df604c48cb8fcf0e250566391880523e64b0c344812b0041053692792051db5050e2c387c8823b170c1ed40d38316034c29e83bf077a464c7b741178d1e3bf2006c3950abe00340604087810e12d40418026805b4a64016876e821b03542fd40f5828603d2042c08501eb3c4c05ac0b1016a009a06ac5b70b6a133201cc2210071034e06988350316035408b853b0d6a03d41df83bd02f604342a38176821b14ec2b487c10a021e9408641178a76045c0ef88bc822f045c8f3891881ab034c41a818b023a05640be8537029a0354080915110ca151c47a417d906a034c0c5811d02b2140449388e502fa04ec42b417d878a062a08ec18b073e20d406980f5077e0ef40ac811d22a21404493853702ef410c36f8c7a823b040408d811d029a22dc0b3c35307060e9c3ba879f111905361dc83bf029905661dc83bf126e454488f81011232053629b814c82a71be440492828277157c06083951e264544006c00d03290436086885681ab0efc1de81652085034e41a818b01a6035409d915107720efc080811d02a6241c0a6c4c50f4a3dba09dc0d301aa0ee41de84990a72067478940d582b2035409d814d02ee0ee41de816711c612642b28f5f0f82222c3c98375229211320b3c3bf07761d8c0e787bf0f821ea475b84e50d4608f20a6c13b01aa05640bb80f5121a03d4474814d123a15540b3817d0c323cbc449417d87720ef40cc8ba082cf03d404f80ab030a0dd4449413b81aa05640bb80f507720ef4987809f027624340b3848d0899059e07a82b902ce247209dc0d5261e0ae40ac8177027605dc0d18493077e0ef40d8817d10a906c6814851b07760ef401f83951d7204ac06186548347068c987413b813e0ee41df83bb077a241c24c844d0f221ea43a184e702ca04ac0e540d582b2046c08e80f50276047408c817707720efc1dd83bd2086314406a8c56827704ec48e417d82ca237a0acc0f507720efc48a893f093214e40be8101023a249c0ac84c482fb03d449f853909320ee41de81b10ace1f043c9844d015622641ba817c836303d449f8539034712641dc83bd033b027c0e041918f82159a0bbc0f50a761514486415381ea054c48e853f121904ee09d88c082cf1e543d3810c82a714dc29c890681ab10441ee40d381aa05dc069817b01a6061c0a982b902ee23d41c0849302cd034e0a9817701a621940c0817f0fde0cd405887dd00da056c24980ad1155034e0bb853b01a5054e0bb819102a615640ce88571fde3a940bf88b7111e0d7c0d188e520523c3c08780b100da056c8bf88a4834714ec1df83bd20860cb47ad419d82ee06440a9853b0ab20ee41df83bb077a3a947f7817f034604ec458819d108d068e29d83bf077a1d8c0d890430f92220c196886282a721944938fef0a6e3a94464889906b6054c46e81a324ee23d20d1c17f0a6e15641dc83bf07760ef40ced0291e1e040405884c500da124c3d190271e4e030c24241538a6e0eec1de91870186124c0a9419182ee05ec49381650a6e0efc1de904282f705941de83bf0a76410a0bbc0f5127e03d47f788c10276247415c817682b70e6c0338190827715040d840d582b60ae42ac8ed522a2040406a80d3033a04ec29b8389071a078a06ac0f507720eec48e88c10cda034c06a817b01cd056e07a815b02ed00b601681d50509056e0d1815b0a6e034a0f1c8cf10ae01ac45241cf877e0ef42b481cf0f7e0c9c3a141e18a76077e3798f06839f0efc1de81cd065a410a0e5c03f10ad07062b488d90899062e07a893a82ef068c474403f872a00fc8144159a01e15920a9c5670f32121208bc1172615053607a815311d1045e3e087a5021903d60e081df022e03d40a6850f1042072c1de8811039e45943d780c30df2187207ac1590a96045c0ef80f502ee072a0acc11703be03d40e581591046153c0bbc07103c1056608b81df039605dc1dc83bf031605940ac87910f2a1ea43d381cf0a9e40a408084c4839f072c1df83bb102216c4983415983d6072c1dc83bd02b1062e08b81eb03960ee41de81cf0f220566226809f217a20d208bc1eb03960eec1de81170f463c9c24280c322ca0564430411782ee15040e58117128503d60e581770a0a1b6407a818b01ea072c36c817703c607b441d41e382ee150c06940f5839601c40f781e302ee12ec28280f510b507be0bb81e303db150406941e383961b6428281e3126d07ae28784911201034e069832d033907860e5817707720efc1dd902906d6040469184c50f461ea40e784e502ca1a4c425418b905a062c49b41778a0a24c40e581e102ee0ae409d885683c704ec43241e182ee0704282882d027620420bbc1c102ee072a0e0c1c111de077c0f081ed03d6078a0f6c1630a92034a0f5c1df03cb1a342829143034d078e0ef81630776) (ReplayFast.packedGroup 6 0x44fc69180a10ad503de00e80b70db22ebc07b8085038103de05b8277003a02dc36c8085175e1b644db81a90a7a15ac3df8ead0c9a1b541c68b1681431efc3e08ead0e32053c0cb4085803a021405b836d1a460282065c141222a451414b86950972462c07b84cc810b007405b80850572156c76a8f0f0db2032c05083910632082c13c919503da4544087809f041a062c05a810d168629fc7818ad08317050488a914503b60d1414b8689097e1984139410d83de062c2b587c30e1203bc03c8a810a5a3ebc0ee810c841b271c4ec8f0313f9082e05b80a106320e4400e855b1e1e465476a80cb03da1b648a8810f013e021413f820d016a082a106c0830282075c17782f5043a03e614b84f0809f0d3c07c90b5099a1614027420b83de28ac31a8b1681ef03dc5ba41f9848e036c6d141ef83de2eba0f8cf370f7d07b68b0824f0999021600e855b016e0e5481491951e1e01c41b680cb035200540f68257016202d4109806d094e1194813827f010a13340379191085e453c1da821c83db02dc00e855b2052032c0458151204d06a62498bae819702dc7528277162e054c5ce40b7970607b4515838104163ac43b780b7043e26da05bc0b7170607b451580cb035209820f6cb83016e0b7c3958b68837b19b435641b187360aaa0d4c30922b22d12050c6990142000a0cbd0d1163d062e29b8539172502de05b8bae829b02cc01340b7816e2e0c4db80d389260e8205bcb83070602dc56992990eea1e7c0498b9d01a61dbc758801d0316082a05bc0d302d20074357802f016e28ac5ce80930f7e3ab48f9814d1dba02820a6c14d170500260988715001106161c1831683030e0491441718a7a14e44d3414d94562e743428b44822f1894310805481a702b458b40a18d1e2da2033c68f14ad00be1cd822506ea097c00a815b00ce01b49318eb8802b04d40878014803b2ecc0178117029a02840cb81810a16007406991d515a502e62c29020803b09e41c98367063a44fc0c2809f003a196c925401d8a9605c494f80b9003a05bc115843d243212e40d881bd08d64bf4165810124be3bfc0d441bd8a9615cc24e81bc8363184c64191ad059611243fe4185830a196c7e48ecd0ffa1bec92f81010af211bc82a85c31f7906160c281a90ffa1bec92f8101059641542bc846e8353437c5d341858a96184c91691ad0ffa1bec0c2925f02020b2c82a92a30c1611b20c2c54b0ae606120cbc1f9030300bc13b8117836207b4050802f0302143c015930702561cac8b28395029a0da40cb81a901a63b343f9875b162e2da45a2838d022d06a6395855d02d6152c907809b01320a6429941978aba152c8b2850b06d20e540b5920f013602640cb834e831b08e46b94181829a060401780a1072a45943958061162e2e745b491470d1e2b4c13d913d15020c140e48e5b076a39320c0cb17031a28aa0a6c0a1005e05340c089b70572456486a8ea501a609e40808b45174e2b4c540835f0eae43820c0c9b7014200bc0a681810a9e45641b581a904ee48720d4c279057218cc06982770446032c3178dab1b4a0ed42478a81061636520a6c0a1005e06040a689b6830301c44db414d8572456431991590572034c06d82470c8a19346d3402f814200bc5c18359030205341c1820e829b15241ac816b0aba0e6c3958eb9032a01841c180d100da000c8f4871d10860e9c32d86130ee21c64958809f0a16034c124814d0dba31fa0c0cb83014200bc0c081a9070607c4132895283e33a9410641a986b215741cd872b1d7206541c180d100da05fc133418183020e0c0f89159042e3cbc0d480d323d1099e823899084cb032c91b92848447287422789d883f32b4c2278b9c83e349144a94181973a1cac227818106fa26440098aac830326dc8ac801303022a7a017c0a1005e4a143b78eb11d5a07c412392bb250627aa0f8c72b0d32000c9418242835315042a28b92805f2bf405081f90e5600bc5a7418588aa065a0c0c1a91589034e3348667167902860f882650142491451440a184ca07c4133838312560d641298091250a2d0c3b787711d5a1c6475b86d50f3618ec31b8ba5030226d40b185490e3a465c92f8ecd01420a8406982230ec9060679781810fde2b4419a87470fba2e6c0bf818484e3056c292810f2045099e13281f11da22c52132d0e903e1097e1ba90ce84ab0c8413f41f3816a3c420f8c1f317062ebc13b825f092614ec12a8631136e45e43e083650e323adc35d86bd02fa3c1c8cb925f0cb6184c0f88a9f013e040418e82790ce5097e13b82b915a608fc5d342578ab23c440bf90290162043c036815a84ab18bc2528e17173a1864569424b8e424a82124c68f1559091e06580cd13d5090e3478aee847f0d8c0be4239847202ac054896e84732b1405389a6846f1bf47a541f38db607ca109c645042508c608c80b3261d084e3268e18841b0e0c109820d2531084e942876f1d62084a117c3c90819085e942876f1d62084c3a38cff1439084e67f89d884231ac47a7420f874e08363b78eb10417480451540138a9e004a069c0d30afd081e069865083a7034c0e9420581a61baa101c0d3053d002606980088403034c374418d9e961c8c0c68b9c83f73ba495d41f9804a283a0fbc5791c1107d603392a883e719143268e3082a7054c24341f1a2f22b2a0f7c4991739))) (q (q (ReplayFast.packedGroup 6 0x289a09cc53d0a6e26c2075c0eb15cd040e758922081d7026407589ef0a76040c050812785ba15a2081c0eb0206049c15c8138824f2a4c1b1817d1621040e075853b03c6026407581030d6a14ec2b487bf0f823ac438c8eb7024e25e476690df0cb62bec0dc836f0fd207c2093d1e702361ad40938afb155e02841218af8840f016c103817483e30284475897701c62baa081c53b03c62792075c099045208c4081838f01d6261429e9179074a07c2075c31d02d23b5429085350ad23aa43df80eb15e907c60508a948207040c8ab831d030a0e44147807503e1040e8ab8501020615a43e087190f7e3ac426f808d071e3aa48f292bb25861a2402d812b004225dc576889d01462a2a118c9f1046227ac8ab89490a7a0c742b487bf0f823ab43d48719074a0a4c1bd832300ea05d44f4810122ba181c0958675004240149034231a2ae252404691791395040e29e853712f9028e1b092dd014605d40188102845302644f78b1d22ae2c04071898283e308a429e81f10ad108a64be81f12615047e29d8537162503ae08f80ea838b0d5434041b9951a2c0c8fc8978830714ec2ca412795f62c0c8d7817c8167126470f4099824e02b4573809903062be424c85390372023405b87a10aca2bac3df87c1062a3ab438c80b321e60a944bc41b983062be424c8a8d22ee07144bc4183845202661ca913f0ac61b6c1ca8547063a0264923818481331abc2a3818506ce0a3c8fe9187030606e43a4809884533fbc4bc822916060d9429e9179151a02842b4817d0f821f0c57d87191d6e1e3c09191971d9a46b404f865b0c26143490a849315ee28fc03fc07f07ce102a114cfef12f214f40b586af22f23aa45468aeb1dde0e641478315027e477c33c86750bd208a203bc23100ee01b481343b9871a23c21d8d17f15310ebe91890268133026401343ad8a7a058c256848108ee13921d0c79f0eda3aac2b241c5823641d428d8ecb22ae3fbc89b924909260e848c280b70aca1efc3e08ead1d6e434c0e28b4a8623040447842438932110a0c1c395062249748be400d8ab240a4006818284273adc38c8365232e497c35e809f0202184c339419386060eb20c2c6990486000a093c0ad024e0e0c0c2929903262a220c2c0ad024e0e7c3b787751d5a1e7c889930b016e2b8c27f826f15bd049e0568127030a064e05084930b1e15b20c2d157030a034c4b34185830a124c16f808112ee14dc03a897c824f02b40c980a10b32049c1d84193875e06141d88fef0772064a093c3830d1a43a48f282130a6e049c58943b98426078a1d7ca950a760eba1d8d0e913090ebe0f18a94875b1a4433e43178aae189c18b43a58ad244643df43a19f1a3e721c4c4e31c250e1634991e283272a541c192990ee21dd438c879f2312024c4c28fef161902ce08d913720ea02cc057851b00da064c39c816086a314f41ea434d917e1d7c3554349872e3cda0a5c33501fd003e007800b02950cfe19f834506360bba0dec759037908861108350866f0c0c3478336867708843468350852b0cd44894113852a044c87b4337a516122a197c311051e4a542fd91a90bb6006a196c38f22a90cae34c8b6700050c5e1b9927286271a240b8430f83ba3f6a081c1030011011e1bc855b224a011a0c7c4e91eaa063a175c68d21ba365a174d18b1fb50b9e27b816085c310e48af42db87323462079c1651d5a1d948f9868b01e50b661c18b3882ef1afc916411f868a05da088c111023e009a16bc55b1daa447c89190ab217106860cf81a10ec90b4e095868d1dbe3c5c87042c1887218f416042c5871e23c2160c53f0d1a12b438686d6857b153436c857a808b030c02241bb8376009a15dc16522a50ade87988010e950ad619b822b243d053e1128397029d081e0788206855b14ec5d042ab814e2aa2152c32323ad0a8e115826685430cbc156429f83c22c0a149d0d305250a768698d9712ed0a6634c80188527365c4f141079dd61fcc7588106851b12647af428b8d7e386a139c1d50439099e1cb8f8284cb0d544a3421f9d522aca055c0ab24e1074e1b2821e8273260c8bc8a9280bf017c0e940f5827203d2075c39101d500d626f803481430234050425f872e0b8212ec38110a1074e2ea81d2841b14ec10642578a7a0d5c0e6424f8a7a14e44bd41c596aa4484553404b871a1c1a023c1c50096011c27d4023804637aa124c3910ffd035606a85f8848f0e4410841179d52296a046c08d04ee141c08b42398a363f32113c5850c05088e8688a52822f023408b854701b5045e2b1808d094e124c06080e51b0901662a981170d9a184402c421f86be262a10bc0ad13dd084e29d8539161901de1138076841f126458541db83b6389a106c35903990816102895484170e0c0e642058e321f04985408d8a0e02320f7c53d048102362498563011a1b8c0f741f98a7614f44d141ef8d96128470f41ed8a7a14dc4ce41db87f2384a046c563094e02320e0c3811d8d06a67a085b913b5014e6ea819b00a64b9410241978c424264266418b9f5a2cc43338b2a82e71bbc2b640ef8ada45bc0774171828a15820a6c0af0299053e14a8172813b14dc29c8a1a80ef02bc04e851f00ed043631e825d2505028605b82770142158c07b801d0d9607bc25281f8814302dc1ca856301ee007436581ef010a05c41b689b7173a) (ReplayFast.packedGroup 6 0x34402040ab851e0e5c1648561061e0bba051c0a302460e0405592990ede3ab488990d123e626b4189898e8247038c051c0a3136214dc0518117071e47947548d2d0d12263409585608147028c5be811784f2006a051c53d071e3aa41d280a282230a3c18a8348814714f42b487c10e320d840b2916b1a5a016c15f80a2815714dc0e24041870608a2000c2790001009e00d8027008202ac8bc89b30ad21efc75687c10726442c00e80dd25c20e64868817681bb075416140ab936601042b487c11d6e006c0bd8ea9022e087a013c9b3004e15a43e087c91d6e1ddc05585df02220f3a055c9b30ad21f0475b80ab1c7e038c4ba817d12d902ae06e83ce804f03444d985690f821c6475b8027015645e44ac90e9129902ae4a390df13bd009e513895123f2275a00dc01b00021abc1b98027015614041e38778815700048ab812300020dcc05587bf1d5a006c357802721a245e42194123824600041b980ab0f7e3ac400d86af004e06ac9508968835700041b9801b0d5e009c29e83c88247006c00086af06e6009c06881f1024604de8bc8956824703440ee40ab827215a2013c28f062a04da000c00123ce00040918027003603440558367063a4ad414781ed0356081c8bc81f9132d081e55981f9870e45ca0d5c12306ce0c7495a828f0a7615a43df8eb1035645e4280801d11d610ca0d5c53b0ad21f043df8eb102460d9c18e92b5051e06ac4758501003906ae75b871912d2465c76681ab055507b6068824300360004091802701560d9c18e92b5051e07b48bc8ea9129507b6068824300360004091802701560d9c18e92b5051e077675489ce8357196c10940ab824601e40fc826d079e15a43e087c31d6e1e3c0558363051a45e496f86bd1336256c32d86130a1a46dc4cc852b0be2126c11740ab8ad21f0475b871909760a6c443896b040e440c7668387156a196c68d831504250006013801b015600040d581ed03ba2d54530830504c507b608d8079261e027c1e141dd815614ec2b487c11d6e1efc758801b000206ac013822c8357046c1b8828f062a4ad2000c02700020f3c1c9831d06ce158c517413780ea4ad2000c0ab136615a43e08eb7004e044400089b3049615a2000c393063a0d9c4d985690f823adc3df813722f24b7c32d8177051e181c163800100e905de333898e826f23e408bcaab21be25a2088c0dd22f24b7c333899c81bb2adc86f896a8157009c00d807901a20104055811b142a3fbc9878a23013e126407740ab823603441188fef261e027c132923901dd010606881b90ad21f0438c8eb70082289c4ac91ed13bd01060688a2521be255a013c041004e406c0c180dd0d020c340bb4041804e046c1b8839f0036034444b82fb1c960a3c95a402791520e7c00d80d1048615a43e087c91d6e1ddc1d482fb1c960a4c156823d0c26196c249828f135e01e406880ef01da027c06180ab06ca0444165804120aa009c28e8136815702ac68e89d48037006c18e8117041a14048ab81ab03da0c547548d1a8357077408b820d0a02455c00d831505f6038c12b85370356263a12bd30903bb045c106850122ae0772106c1170a02083400d8315063a0bec131420d822e006c18e82fb01a214040ee8fef112e28544e8828d1415077600d831d01a20bec0ee41178036034408b9157063a02dc18a82fb041a40d43bc420d83ba08340f6825c841b0e0413483a904ae1dd41e0898e83bb07c42b487c90eee0ea4136411780360c7418a82fb01a202dc08b81dd23ce0a8c10681f904bb15a43df8eb111d6346a106ce3f070209741068257025a265a151c2430ad21f243bb830104db4a744e842698fea23aa131c2630ad21efc3e08eb11d6e0374116d17325420c8c5a690e116a9077600e81dd045a098e4549286845b07742b487bf0f821f247588eb70eee23ac1808b4d16aa20dc55341dd837215a43e087c91d6e1ddc1808a15141a4a444e8417786aa28f208bc22d003a15a43df87c91d621ddc1d48a5111d6270a03ac28f135e0664088401b81a2006c03a837322ae05dc08b856303ba0e4c1db83c70a0e18042538493252d07762b186e307aa141c00f411784c614dc08b41778a02048c960867b02c20b2c007913481bf28e48bc895e80eb158c95682848037158c1cb828f135e0a8c357837300ea066408880df207e4a94853905509f6058409581450a220a1419783b702ee03dc0ee801b0d123f6c2f38437091215b43df87a91dbe3ccc131c95d22f228da0eec3730d5e0a3c0ee826d04d2098c912839c85470e5c2b1828506ce28ba0ccc16f054503fe3518e3481a30e6c0cc828f027a04fc18a89af1f4607748c08ecb230e1494068811102c203fc0ad80411fb60b2a0ccc199073646041eac299016d066618e81990a8e0e6c1e3913e855702a415543d1800636fc2718e0a879f2af48bc89a2846308c44e843c99d522ac21e3c3bd01ed0f0e24980ee803f158c253801e877f01cc7f443bd89be0a621ddc5f50bee01521ccceb725c24b7c16e436584563d9a010d23f1fb60082124c367049109961b1826486a31a34947423186c608c216ecea912d10a4e14989de854b02b40754293a2f22562132c17d1449081e1b2916b1a5a15a478d8206846f126c11b42438a7614f44ac423182fa2832114cf5b06a209920f8c53d0a6e25420dcc53b0a6e)) (q (ReplayFast.packedGroup 6 0x12e019803d22a204040008047093614dc00d8a010aca1f0402587a50fce0212025c53722a20404789809f009601545109151021e3c4c24d80b501ea1e844e48321010604940eb821d05ea176c06a403d807a00045998205134900f629b849b22ea00cc00d80010102059411b85650f7e1f043e18eb10f4a023c1ad809509be0e3c95d92c3057e0314063898300b61e84098871304f208044b181af021601ec1e680a50079025624d85370aca1efc7569175221626da047c49b22ea262a040c537093645d44ab405197662eb4543866d00a20c2c0d6812506323902004c0c5018e002202dc66d096204148e740558cda0c2c2f881bd0565014633682ff0699013e150823a809714e424a83cb03221e4c3d28516808b12e45ba4033911a133c019403f863609ca019c01b1426006c022803f0066013c1c080010a0202dc028804b074d01461a98aa2809f00044e692ef016e13fc13789d2807f0114019801b009e06040e08001007d013e98589d68067011400d87bf02061f243bb8032808b0be4022404ba21a1dba022c4930bda006c0008a00807f4c2c54e4033800204cc4e640318a7a14e44a7401f860229aa00dc01b007e00c400f82b90a8e02fc07b818c8063000400f8395007e151c07b801d06da00c413c801b0aa245048959253057214340ab815f01be1804813826b006500fe00d8563007e011488f82b90dc21294059800116764bbc5bb4045807e02fc2b184a5092601148bb8d6701522b22022c03f0926006c4d585390f42159421987bf0a1a461c7938045134900fe00d803f05720344140403f803e0e5426f801b02d600042b183bd027a3b2c8c383190a4e14a401f827f01323e347d383d721ca012c122836d0c46187c691834f0422015435f81d905ea117410e8089094e124c4c4404b86321b6c05c8031066a0bcc80282ee807f0c6413c92af007e0cd4864403f9d96149409e8113230e15440ad80ab02420f6401f805109b9007e00d85630dc6007a01fc3d9152208e2018c255076d006e025805b0102012c018805b00362a3c583844f1625006e02d801b02d600043579151232a3c4c0458379017a461c04a803f072a013a01fc01b009600c402d808b230e46140428099007e02060a9917f158500fe01f8afa80b7034c00d817f00620264025849300b63c44058806d204e030c0518b13023e209202dc05b0926023c056811f0101034e00d817f006202640258f13016201b406980850a8e124c2f6805a81a70264977849300b6409c0618b1101474a0c31e83a11015016e57d917f156d00fe1a9805b015a2bb2018c04b0036000406880a31732034c0ef804b0036034400080a3173212cc04284930d1a1e842b28b650f7e04f40188ead0232444401f8b7e81a72a7459b844f1681028e068839b02d61abc8a8855b00d60de490f822b009d012e00d80dd0132012c38f80850a8e158c36f80010c66028a025c01b0096022c8c2808522a2040406980dd803612cc076404b8036034404c80dd01e2151c8c0837b0ac61b7c00086330a6e012c0008aa50a5e03fc0e640f1803603b638f80848097124c29b833d00962c0a06ec01b01a203740428547050103768a8810101a2034e04c8493004f14dc01340d182fe034409a81f500d903461cd815b032a043c00a85250295009e0138564814719b471a40319d9604f41384027a01e1f9a00dc0310a8e009c00d80d3014500c601880270036028c29e800122f2124c3188acb153a1efc3e0835d1d5a1c6486981751556040409e8319230e0584061807901d9028e8bc8ab680630e7c01880b6811f02b454740318b32009e4d8801b804e00c410280990146034400d813d230e02ac34480dd011e007206ed30b1e3a0eb2051c0010a8e028a00dc001003645e454f401b800245e400d8a9681a30004051d1791531023e07b836d1a4500c60698027814600c40008563011e151c068813d0632009c8c340d1806214dc2b487bf1d5a4a0c14e897e814700c41c180a2806314dc259871f016e007407b8493006102ae18c819c814702641a9853706120732018c36d0061023e4b5917f12f1016e17e82d880830e3436340319a461e844c840279f1a1d2413f812900b5006e34790d3100e3c541d6400185360a9400d85630db6000400fc50d003d006e00087790036158c13c86e28003034400080410372023c013811b06e2006c18f803101560df405188670ad102ae0dc81e31411028e4ef89d724063b92047c0410002034400d82790462285202dc51101120582018c28f23de097a000c0270156016c02080a3000215a4018808f02221efa02dc02700b602ae02080010156406c0e240aba50e15a43df8eb11d5a0e3c8f292c30d1204ac2b090d10249016e020800100b6028c2978313011d028e29d8537159d023e0c1821e80b74a1c1c792d906264792020d157004f0344020802713b900c60938ab8804f009c020896d0a6e0e3c8f283a505ba1a240b8896e804f0104013837301460d5c29e85690f921ddc5fc82fb0f821c6474f92b1006247dc04787bf1d623a7407881010256016c1c0829b0286037426f80ab0791037609887130402067c07940a38a7a15a43df80410146044408b920c8147009c020853d0146045c96c40a386e61abc1478315072e01d406e8171256a0b9a020c0d1014607c48bc8117129a) (ReplayFast.packedGroup 6 0x2bea008c031005e004403382b921aa04041dc8a2480cf284c008c03100ce0ae4064802f002201e419d8acc80230ae41af8ea500f22e5c3348545002101e602890d480cf00c401782810716153c1ba8f2f075604044788b7c80ab153c1ba83ab00a304044264031800200bc35a8342805f4bbc018805103ca2c74018805103ca28c40648165071a00c4017805103ca3a948858805100e2024405875d0e9a1ca445f81890256049456c839106320ca45bd405180022c640008351145900be01882b9005e4354080805100aa2c4c4f8832d16190156018802f00a2435408082b9071a01545119155144d0156018802f00a20ae41b580c900aa348c5d6863d225e033c5b04055819200c4017805121aa043c85e854f05720dac0b48055243e487404b8bad053618cc26f868d0cda36a460a86570fc5015686a810105722eb41c6866d221e0bac29f830b04f629da028c6d921660b5a017c00100622ed400082b922a204040178b0913da0cb4587402fa2a204040008041005e2e7a020c001175100c643a8031142a2c0c0208f2f050101065bc80cf16fd00c688f91510202009c5058a0d13ca00be29f8040804f0e3c5bb915516f9006e064818e80330004097400985720c6417a82e924d900060048001003608940468027073600641b791fd027a0c5409f8bb7240d009e013853b03c600bc00480010132006a017c1eb004f00bc0048001003609dc2b18031004e0c5c51840278012000400d8277004e14f4040805100f602e434992f880a300240408001003609dc049403183de00ba013c01b00120004112827706de158c01386e118fa31fc133402f80120204000801b04ee00bc2b1805112b225340138317070600c40624051810243042198009000200bc00d89bd004f1abc02a80b28013009c033808f00a2002429d802703c62cba004c0670012009c047400980a2019c01391eb0f822d2438c8009004e4bb45978a1f1675019e013802f1315009e050808125de078403c8067004e02048f587c30f1e002400d850d16e609d424d807f14c1006634c8019010101e604092ef005e2682033c02f004e26cc2b487c10e3201e44aa835d00360024050809d0706082c033830704ea29f204ec02f004e26cc2b487c10e3201e44aa8eb71dd62dfa03cc027005e26cc00d800900f20d4c105830704ea028a03cc009005e006c03c8277133901e6004802f0036206413b89a2804f006c04e8079004d028e017895d1032259204ec08125de0274050c07900350276063802f878a02a40508383003600240178081013a49541d2409d814602841c1839f003600240178563017e14e404e927913f1028e0b380a08127282c50282ed0125028600d8009005e026613b8a1280f309dc004405184ee006e04080a30036137c03c805100120da405685630db6348c0c24051817a00241b4827b0c8a137c05680990536158c0c28ecb1a460c648c382db0a4e030c7c68345052e01442c081c30926028431383d7013e45c2050c4a51f2e37c46ea8251054e0a2a03cc01b014601e200dc0bd01460284056809900124bb400d83830926260c29e80b11639006e00d80a3815602a405692ab092615ac3df8563094a317458882e11615006e05080bd015a006c976829f01310286056824f015a02f404c820f0ad61f0438c80a5014501e600480a1017a151c04c829b053204f418c918701861d247c6812902c201e42498172818f268406c8b76818b253c4a58499070902fe00483a5014102f61e28216817310cc50380e316a502ce1b7831503320164147903f135e06ea058c0670ad502ae797800881533a9400440a59306287c58540a392f20d742694095852e0eea047d17915450206050800880f712645104075965e0cdc591406786ba1f0452f87c880b71a340334059862a01d2006c36b001901560b6814e80a703ac572405186ee0162025c42308bd009e9768009801214f400d802704822772019d0cd020d0026013803300120ae44b94027878a00cc00482b9003604da004c009159a16f400d89dd001300240008563004e18cc59f8bad0cd2012a013c49300a6014401380331e26027c0008047001218d4588827914f606b418581ce80a700240008b3e80a3002400d8a24804f006c00480270272090201ecb41035a29f2013d17912a1002611f80090a0e014c01380010c6600cc01e836b0a6e488c5a48b1d04f244e40284053806600f40138009003600040298a0100aa141c00e4055909a0cf40808499205215645104053804e006c51840278012006c000803d22a204040298537004e141c04284ad0fce1a343d18ead0f523d8423d84e4804f009c283808480a714dc1208a00807b14dc00d8001007a09041028956807b45e44c540098002002401e86330ac62ccc5c7804b8db638d201ec01b001200cc01e8001008e3c4c8a881010a6e285c911930b0f7e1f043aa87a5166619b402d82b30096014c199404ba446012c029c2791609012e7568eb1013e158c520822307264aec18c81cb01de031425480528013000400486330936158c025866d1a41012e24d85370aca1f0475b929100022d22004c033007a0004025849b0a6e15943e187090f821e943df8eb1046e05948a881011e26027c02a835b0cda3b8402d80e7079a0e3c3d092bb258606840044055893645b407582791499)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1428190f30c990036040800d027601c4008807b0c5e129403a8e1680230044038827700a9004612980810182030c006814900e218f4008810d0072054c0e4806f04f6019a035c3b50031019e033815300d50206004808480eb12340294047885a010c1f0402d80ea00b450080451692011c0bc8b2e808f00b450080750e560b7c5914045805a280403a804703a601145978081168a12cc5d88ae6810301d40168a01008a0204597404580ea00b4500804703a6011459f8547260e0b4c5a24081808a2cfc39581931645011e0388012805b011c0164001800219aa03fc0011ee901ee0008afe80f30004516407780022e1203ac001168d01be0008ac680db000456a406b8002290a033c00114e501960008a8280ab000458c405380022e7a028c0011371013e0008b6a808f00045a3850b167e011c0298ae6808f01444c5804f168a011c7a580c90e461c9c39287190e9a1d748f68aa306d209ec6918a4d16460724096869305c5014e59f80511316150c1c7827715463b4c8b44051809e00245a2404f800214145a3404780022d1c36c8efb16910116000850b168d00b65978381008e011417d830d149a004c4c5835710062b9c13a802d1545011e03a8013131501160008b2f168e0ea43b78ead22162d1427e8b3f165e0e3c009898b06ae150c401871d15ce2a8c13a8a4d061a1f2a01fc50921390046000801115e100f6231909e805f00bc53e8669149100be333866d149d009e000834280370024282808480270024042850500290026004915900610026004801b004e004c0388a01007a435408082b916920e3c02940138026013c01780271d4a3ec400480d11d6a2802017c04f0036004c752800901a2009c88f8f13008e00bc4e68355223a0c0c18689f3007e26fa017c0131d4a013c023801b1e26447c01384df0d1a442c001880d0d321ddc01f85df060228ca009c027005e004c0278045004e006c00481b1223e45440808050809f009c5974013805e009c00d854f0012004c1ba8f2f07560404027805180a20e0459f82bb167501464fc89fb13ee0e0c1e5853f056d013e59489f5164e2cac1e5853f071e0ada022c62f091e1b74716402f8a1e006a013c0270572002400d803d21aa0404038802f008a0d7c334884d024a289414482ff0ea622fa022ca312216201c3ae88bf024900be15c803d21aa0404038802f14622134512403da1aa0e4c36c815d225100be0b290d5021e040485e82790572450c13b8319005e0d7c334884d22160e3c40287551d6e1ae496881f3135e0a1c15886ed055e08d41858a36805f027c88588050e8a1d540178acf14fa0d6c01e830b009d00be88588070dea20143d2838f0d1a19b488780e70d52436c08a830b07f2143c53640278d1a137c0d392ef0036142c01386b50c661b740c58e34804f4bbc013911f1711009e013801b005e2dfc0228f12805f009c336802f1e26006c022c047050a00fe00484df096a0c6c02280b5010626bc8a280f9007d011600484b506f21abc1cb854f09be05a415a921f05ae084404b84b90fc500be36e8b80804f006c395854f06ea3a941d58101004e284a00dc0010036137c195401b802a006c35a836b0db6348a00dc0010012006c017806b145900be00a9151021e3c4c18c855b06d6348c004873d0572137c0b48187005e032c0f9402f802a0ae4004836b04ee348c0c38f1322a2043c2ad873d09be05a415a921f048e025c022401b80022ed2004c009005e456400d805100e20ae486a89e115c604041c7805511e22ba202ac02f22b2002400d805105722b8c03889e12286178456d4051801200bc8ac801b15ba014431f8ae880a3006c017915900122b741c1911f15c601443958adb06060b6414083271d4a454c5704051801200bc8ac801b1212278200dc02f0012014400d90d502020ae48ac838d00a723c459f401b801200bc0288053057201c48ac805514062c9400d8b4080ab01440f2802e80a745648a18b4880a3137c01780510e560a62028c3bd005e4564004805100aa0d64029880300c901562a7915913ea0e2c1d883751e5e0eac1888b2a80a300bc004805100aa00bc8ac800906a201968bf89cc80ab00bc004805380ca0504752915900a6054c4fc405386fe03244018f4b04c20c94393872905f61d34405825b038e296417a4051a2b227d459880c90d1a01441108a9880a3456488f8b2b13ea0e2c0b28ea505822ca2017c009005e00c4029402f80020024028806709be0e34017805522ae0d0a02ac001019a0152033c001230e3b2c061851b1daa1a341c680558c7a1b5c404874d0df23eac243899315410146004803100020d444ff403180020242008c00100610026977801100121cac038868d09be1a6414d805510ea014202ac6dd0a1618cc0c58e9a80a30044038828122a2043c789911f0a9e1abc26f855d053605a40cb80af087e14cc25c865324d900c60a98b5c802b000432440098002004414d84df025e0d0c37186450012011c1958f13223e04f48c3831904fe402c7cf83af0116051c10e833f087602542884009800204bc8b3834306f200548ca8f130dc602bc0a6807700da01bc004832a80234bbc008402f80022d9a008c02f0062004402a89e50572435402889e880ab0044018802f00aa0ae486a8101058a2c4202ac011006200bc1408f2f00aa) (ReplayFast.packedGroup 6 0x2014c029000102d68d98000816744c400040b18e560002057c571000102b62b780008157142c00040a98a0a0002053c50f000102962ae8000814715ec00040a18af2000204bc5770001023e2ba8000811b1534000407d8a960002038c05500ca3512036cbc308dd018e69190190529017e7ea8160806718040198f0480af152c7bf40538c0200cc2fc402780da009a019c209006500ee0518e00806716ec05080711baa08642dc85b50b6e17dc2c081e900a639947398e951ca600ec841872d0c8e015c1f782cf1b3e3c040194057814201c42da80530b7217dc10d80a480a73c042dd80a100e2375410c85b90b6e17dc2c0859f03d2014c1f782cf1e72025c02b805f0066364c6d083e91af5017e7248e550ba602a2019c0331a82399c61d85d31d2d015e39d8f3f0366015c7348e491cce364c6e5860504b2017c2e98e6a80af0a9c70d40538b76028410c85b90b6e17dc0f480530e763cfc10d808c80a7086405085b90bee07a410d805700a601f202bc0a71a49014e0298d371cfe015c61d85d103a2023c83382d10156373a029c0630f663f647c882d1011e485c27b8d0100a63732055c4f7242d02a63518e56811b375404b808d210601f672e8e6100a634aa038c07100fa08246f5407d8bee4192038c5f720ca16042fb807d059e1f942db82190b7616e40f48071015208546978d4f1a6a347c69e803b21061cb43238cc28153086c6a8407180e202a473c80531d1d02a602b80a91cbe390c73890830e5a191c7c88fd91cf60b4411340a980ae014c7458e631c8a174484190850e5901f62fb87e50b6a16dc10c85bb0b72167c0f48215015601f46a78d511a9a34d40548d1e80fb01c471a8e311c5a01f46ee40ab99f636646cd8dab00a61a8c6ce85d31b5902a601d807c814b029473940a79c9e014c72840a59cfa014c69f40a39a1a014c70540a18bee006204fcd0900ba37fa033cd0900ce343a04ec06b1c0502360468e811a86014c73a409b9a2e38240298e128133013c04840979baa4b9401d8d30811b0234736805d1a650236035808c812b1a6400182a900b500fe2ae80111e8e00fc2d4409380ca3432042c0851a1900fe01f83db211e170c90840918122024c70180471c19024e03380551bfd02467058e0100a23852009c0131c25023e73b8e8300a6351203fc09700fd021670a80091c01020e0418084811b34e40238d428117360c0328d86810b342468780511a1501ee17b807a8107020c70180531c19020e03280091bfd02066b280651ad101fe22b843e80fb066c2e880330c0a1cec3a08203209901ee3e282f480f3002c1f04077a3b60a1203aceef05090026203800880e301f4004406d892e0022035c4050011019e201800880cb1004004405d87fe002202ac3fd0011014e1fd800880a30fe4004404787ee0022022c4090011009621480248067017402940318b72011a012c50b03cd00662488008802b00240ed8e0880270f9c0044011886e0d2c004c01300021414000801500122694012835d00320e4418c8d230e56450c1b48dfd061600c45368a191582068c0084031853619a40748e35218e44240ff81b4804b005459982490031005600a801f8db2000200acb91002a2d6c00c86db0012269486884fd100a456c5c6401580021b643958b91142e00244d2815911fe00cc02240098026000400a80092286141400e4015804a0002009cb71002a0d5c4d2839f0025005600a8a1710062c1417c9221157e3ac413a876f003d005600a872b004900561cf8014805b424497140258a0a006634c8b5900050036033802c800300c4016800100f200343e38076801b000403c802500310006000825300320052000c031005a0034028835d00aa00045d8807680030154018802d00d61914000917f1bee01b413d830b00c90036006801280d701ac00a406f8b0a4c7a033c6690cda2eb2029c5d12011013e20f8fb880831a6402d8002807f00fc7a04005a20e0f747648004806b147c8164027804e014c027802d22b226ac01a8b5f0e56450c5108159174500d602980350a0a2e72013c041173a2ddc029804f005a45644d58357070643cc346880d004e1ddc1869299120629d45648275161501060298b770082014c027802d22b226ac1ab833716be200c0a2828f062a2c2c82f91f10d1229d41868026809f0a6c02780530a0a014c5bb806f16be450c5d1872b14422e7403389ab21aa0ae408082c5172d019e0298b7700de2d7c8a18ba30e56019c510406f973a0a243208a2105fe014c1199306806718e401940678c722e72027c02d00a60e7c3e3804194421cac5af82df16ed009e1c183a28033009c02a803900ca013c037804100d600641d986af0616019c016406f80d6010413b806e809f01ac0208277009e0c14037c03100fe374a033c059207d01060358277006244ac34390bf218641448638019076644e4033806500da014401680a700de04240208b1b257e01ea037cd5b1aae07f467a406784ee00c482890bf225601946888df503fa388201cc27900aa004613d8279036e004458e86d906da2cb4282818480232a4c008816b0aba459400683952486483c06189830136058c053854923f21ee46b68bed0e2e11e42468743161612ac2a58532802327bc06d80e5071e33fc39187290e32202c8fc8983217a027c6c581fb0922)) (q (ReplayFast.packedGroup 5 0x7c01480b306da44fc8c583b702be02d400b91a70105000600080a101560e4c89f8633001a38d200cce231c1e019468b4001814e00641298039003a017405380ab0152000401580210c6500ae00e80a7005602ac02d836700b2181a02ec253014e00e4300405b801a386a00ec0a90d32007405382790c0200041e8804f007d015606d80e51b15014619a9266808f0e4417883351a4500de34c80030d1a193200bc037002d00ee023803a809302a4022c0b7002300440014041814e006201fc0a70152039c979802e806f027c02e80451c1900be042809d00cd005e70580931c29002e00b800b07c20f742c2845301d1009e6318c5300a2002462c804f178d00461c48dc6800b36f46e080551b7d00060178097015e00140a080b1005602ac0088155004e000467c804908b60f848cf8585006d000676c8f9501ae441c0004027805e03dc05580111b9205541ed806f0d1a009a017cdc902aa01aa013c0711d22352402e8e86800b02a4002801102aa02ac848803f0082149c2988035004e136c08e8ec90b8611640078157005e0b945d5805b04fa02f4135809480b703041ca8367052100be31980c30d8201da013c00500220554055909102ae0544165802707ba441c1f0806d0b020354017402781560044848815102ae0b2c0aa800b001e009c073802f13b644b413580bc805f016c34c802e80b700a403a4027a12206941ed8581242e3fa44ed805b00e2009c748403f80220554055808d00fa06941ee83db023a002c00785850b02055c01f869b1fd206a40174041802200ac0ab804102aa02ac8488bcb13b601cc7f4858d0b0203f41f08533014a003a002c01102aa02ac84880491fda427c0df83e10b0a160407e92d3005602a40028feb015e485c063815702a20b2c01780d5877e276a017c02f00b60362002c0ab07c2055484883470672467c00285c500e6055c4ed802f18e100460aa8dc90021027604280450139027e68780551a1501ae035804d81aa013402e8d4a80d73a4c74280651a8d013602a80d4808f027c023806b1a15012e655808f015a423c02684d708a6012c067858501f602a425c40e98972033a073c0a9015601e605a8f350b0201e2071c0ab0152069206fcf3507d6005c93240dd88562122038c0711a76011474140d99d1a01c474c40d59d12011469e40d38bba014a068ce271a2e002470440cf995614ca066c3310005032e10d8090819346ec048405780fa05bc778400180ae0002063c6c5000100fe01f8000818b4c9c000401b80360002012c0250001030e0bc8000806b00d400040c1857a000205fc1f7000102f639b800080c3018400040b9a60e) (ReplayFast.packedGroup 4 0x840538007042a00540068021000e055400080a701521f1420d82d500f6008c0c24007815a023c0078021014e02ac054801901060b5401380b501be162c067807f000d00660078021014e014c2ee809a801f003400080a70156003c655808f015a007400c80530c021f9401292891faa08242c6803908a605847c680fd059a14ca00cc0ab014e003c05d80b3001a0084028802b0c66007401480b9072a372403080cd003100a605580a7001e0034010801d007a00040168339009605846e480db005100b605580a7001e0034010801d007a000405483b71a460d0402581611ffe3724014402b86ce00b2014cd1701020384045401d8156029c010800d000202a40aa8f770086018c7d080371c61003e055800d001e00c47e2804124d1003e00780a701ce0034015400f804202ac053801d00fa028c05280e7001a02a40aa8017006618049448209008e003a010c001014e02ac05480a1005201e40108155002e4a249598f8d19f1008605480ab014e0284014807901ee00ec7bb806f004100ee05480ab014e0034050802900f200ae02f80168053028405380a9003e013c05380a1003e055405480f7012200cc010c04107a1007e01d80d3005d007601280dd01c6005a006c0010632055c05c80a90c8a00dc02a400180ba0e4c05380ab0002))) (q (q (ReplayFast.packedGroup 3 0x3ee400380a102be02ac0188f771f8a00147dc8031000202dc005806f0005002e27183d2800f029c0038cab001a02a4008807d001e02ac0af80ad002a3ddc90b8019084e01a4981800a802b02a401980148033021c25a865700ad003e0548fb9001d00567dc80148023128c003c0a90156029c00880dd000d00460558001015202dc02780191eee01bc0084019809e029c065807d006a11b423580a7003609348db400d80020a0c0548089018a022400682150156003c0378f770029003e0008044801b022402780cb015600047bb806f0091000605480a7001e000400f8007800e086c04c4007803e180404c4001801e) (ReplayFast.packedGroup 2 0x2c050800901a2029c07340098016028400280a70012345a005c0a7000a02ac054801700f200ba002c1550009002671380651c25001e05380a9000e028400f803f1faa005a003c0a718fa345c003804b017e026c00492f31c4d001e053801f1c3e00fc7ea804c800b029c0548fb9000e028406480a9014e)) (q (ReplayFast.packedGroup 1 0x40508dc9002d000600080a9016e1a340538033000500260538001015202dc0098007014e3722003c0a7000a00243008219000e0582004c005014e) (ReplayFast.packedGroup 0 0x240538005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26110 : (runProg 6 (evenMask 217) (s26110,get4 s26110 0) p26110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h76 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,(R (R Z5243 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7445 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z165 u12 12),Z4318,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5404 u56 56) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u39 Z1989 39),Z6352,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2995 u124 124),Z7773,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z459,(R (R Z4575 u56 56) u120 120),Z459,Z459⟩,⟨Z1418,(R (R Z5538 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6771,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3352⟩,⟨⟨(R Z720 u80 80),Z5110,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5738,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4151,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6196,Z1854,Z1854⟩,⟨Z2769,(R (R Z7474 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z249 8),Z4378,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1317,Z5438,Z1317,Z1317⟩,⟨(R (R Z2078 u72 72) u103 103),Z6510,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u76 Z500 76),(R (R Z4658 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1456 76),Z5593,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2316 109),Z6807,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5144 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5809,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),Z7148,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u24 24),Z5330,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R (R Z2835 u120 120) u127 127),Z7519,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z299 u72 72),Z4451,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1351,Z5471,Z1351,Z1351⟩,⟨Z2156,Z6572,Z2156,Z2156⟩,Z3197⟩,⟨⟨(R u76 Z546 76),(R (R Z4714 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),Z5636,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6859,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3506⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4239 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),Z5371,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,(R (R Z6320 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u60 Z2950 60),Z7697,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4518,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,Z5512,Z1383,Z1383⟩,⟨Z2205,(R Z6672 u64 64),Z2205,Z2205⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5083,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1508 29),Z5678,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6935 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3581⟩,⟨⟨Z984,Z5222,Z984,Z984⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1022 88),Z5256,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1837,(R (R Z6110 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4326,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),Z5418,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R Z6400 u64 64),Z2030,Z2030⟩,⟨Z2999,(R Z7786 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4596,Z478,Z478⟩,⟨(R u60 Z1426 60),Z5554,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2279 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3395⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5122,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5748 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4164,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5298,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1858 108),Z6216,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2781 u120 120),(R (R Z7480 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4408 u56 56) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1323,Z5445,Z1323,Z1323⟩,⟨(R (R Z2082 u72 72) u120 120),Z6524,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z510,Z4668,Z510,Z510⟩,⟨(R u29 Z1473 29),Z5599,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z6817 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5160,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5843 u56 56) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z7170,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4204,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z5345,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,(R (R Z6298 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),Z7580,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z308 8),Z4463,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1356,(R (R Z5477 u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2160 u44 44),Z6592,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3207⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R u93 Z1495 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6872,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3536⟩,⟨⟨Z941,(R (R Z5204 u56 56) u120 120),Z941,Z941⟩,⟨Z1712,(R (R Z5972 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2575,Z7323,Z2575,Z2575⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4254,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1179 88),Z5377,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1969,(R (R Z6332 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u60 Z2959 60),Z7709,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4535,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1394,Z5519,Z1394,Z1394⟩,⟨(R (R Z2212 u44 44) u47 47),Z6692,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5090,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z6940 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3595⟩,⟨⟨Z989,Z5228,Z989,Z989⟩,⟨Z1789,Z6036,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1028 88),Z5263,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u108 Z1846 108),Z6148,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2731,(R (R Z7459 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4346,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6428,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z3009 60),Z7806,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4606 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1440,(R (R Z5568 u56 56) u120 120),Z1440,Z1440⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z6788 u16 16) u80 80),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3422⟩,⟨⟨(R Z771 u80 80),Z5132,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5308 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u108 Z1862 108),(R Z6232 u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2785,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z282,Z4427,Z282,Z282⟩,⟨Z1332,(R (R Z5450 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u45 Z2090 45),Z6538,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z536 u12 12),(R (R Z4679 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5606,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),Z6840,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩,⟨⟨Z906,(R (R Z5174 u56 56) u120 120),Z906,Z906⟩,⟨(R u88 Z1643 88),Z5855,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2531 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨Z1146,Z5352,Z1146,Z1146⟩,⟨Z1949,(R (R Z6309 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z7597,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨Z1360,Z5494,Z1360,Z1360⟩,⟨(R u108 Z2173 108),Z6612,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5066,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z6882 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3555⟩,⟨⟨Z960,Z5211,Z960,Z960⟩,⟨Z1735,Z5988,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4275,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5384,Z1193,Z1193⟩,⟨Z1974,(R (R Z6338 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2965,(R Z7740 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4540 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨(R u108 Z2221 108),(R Z6708 u64 64),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3328⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2467 108),(R (R Z6944 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3615⟩,⟨⟨Z997,Z5233,Z997,Z997⟩,⟨Z1815,Z6060,Z1815,Z1815⟩,⟨(R u60 Z2648 60),(R (R Z7436 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1033 88),Z5275,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1850,(R Z6168 u64 64),Z1850,Z1850⟩,⟨Z2754,(R (R Z7464 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4363,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨(R u8 Z2045 8),(R Z6448 u64 64),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7840,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4651,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1445 76),(R (R Z5577 u56 56) u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6793,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3452⟩,⟨⟨Z776,Z5138,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5800,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z7127 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6256,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2803 39),Z7490,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z294 u72 72),Z4444,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,Z5458,Z1343,Z1343⟩,⟨Z2133,Z6556,Z2133,Z2133⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u76 Z542 76),(R (R Z4694 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1487 93),Z5620,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6853,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨Z923,(R (R Z5183 u56 56) u120 120),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5894 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4228,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5358,Z1167,Z1167⟩,⟨Z1956,(R (R Z6314 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R Z7622 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4500 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,(R (R Z5504 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z6656,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3306⟩,⟨⟨(R u76 Z605 76),Z5071,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1504 29),Z5666,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z6907,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3570⟩,⟨⟨Z971,Z5216,Z971,Z971⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4298 u56 56) u120 120),Z141,Z141⟩,⟨(R u88 Z1232 88),Z5398,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 Z1980 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2990,(R Z7767 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4564,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨Z2235,(R (R Z6733 u16 16) u80 80),Z2235,Z2235⟩,Z3335⟩,⟨⟨Z714,Z5104,Z714,Z714⟩,⟨(R u93 Z1536 93),Z5723,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2478 108),(R (R Z7053 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3620⟩,⟨⟨Z1004,Z5238,Z1004,Z1004⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7441 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z5245,Z1018,Z1018⟩,⟨Z1830,Z6096,Z1830,Z1830⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z175 76),Z4319,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z5408 u56 56) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u39 Z1996 39),Z6358,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2996 u124 124),Z7774,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z466,(R (R Z4576 u56 56) u120 120),Z466,Z466⟩,⟨(R u60 Z1420 60),Z5540,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2273 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3357⟩,⟨⟨(R Z721 u80 80),(R (R Z5111 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5739 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,Z5283,Z1065,Z1065⟩,⟨(R u108 Z1855 108),Z6200,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2777,(R (R Z7476 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z255,Z4386,Z255,Z255⟩,⟨Z1318,(R (R Z5439 u56 56) u120 120),Z1318,Z1318⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6512,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u76 Z501 76),(R (R Z4660 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1468 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6809,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5146,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5812 u56 56) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7151 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1122 88),Z5335,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1930,Z6288,Z1930,Z1930⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7530 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨Z1353,Z5474,Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z6580,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3202⟩,⟨⟨(R u76 Z547 76),(R (R Z4715 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),Z5638,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6860,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3525⟩,⟨⟨Z933,Z5197,Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4240 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1175 88),Z5373,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,(R (R Z6326 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2953,(R Z7704 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u8 Z357 8),Z4519,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1386,Z5514,Z1386,Z1386⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5084 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R (R Z6936 u16 16) u80 80),Z2435,Z2435⟩,Z3585⟩,⟨⟨Z985,Z5223,Z985,Z985⟩,⟨Z1763,Z6024,Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5259,Z1023,Z1023⟩,⟨(R Z1843 u44 44),(R (R Z6112 u16 16) u80 80),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2713 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4327,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1261 29),Z5419,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2032 39),Z6408,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7793 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z479,Z4602,Z479,Z479⟩,⟨(R u60 Z1428 60),(R (R Z5555 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z6784 u16 16) u80 80),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3399⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5123 u56 56) u120 120),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1859 108),Z6220,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2782 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4415,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1327,Z5447,Z1327,Z1327⟩,⟨Z2083,Z6528,Z2083,Z2083⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z512,Z4673,Z512,Z512⟩,⟨(R u29 Z1474 29),Z5601,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6831,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z883,(R (R Z5161 u56 56) u120 120),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5845,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7171 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4207,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z5347,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R (R Z6300 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2893,Z7582,Z2893,Z2893⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4464,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1357,Z5488,Z1357,Z1357⟩,⟨(R Z2162 u44 44),Z6596,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3208⟩,⟨⟨Z564,Z5061,Z564,Z564⟩,⟨(R u93 Z1497 93),Z5654,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6873 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩,⟨⟨Z957,Z5208,Z957,Z957⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z7345,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4262,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),(R (R Z5378 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1971,(R (R Z6334 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u60 Z2961 60),Z7710,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4536,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1395,Z5521,Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z6696,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5091,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6941 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3596⟩,⟨⟨Z991,Z5229,Z991,Z991⟩,⟨(R Z1812 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R (R Z5264 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1847,Z6152,Z1847,Z1847⟩,⟨Z2734,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4351,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6432,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u63 Z3018 63),(R Z7807 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4608 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1441,Z5570,Z1441,Z1441⟩,⟨(R u45 Z2298 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3424⟩,⟨⟨(R Z772 u80 80),Z5133,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5796,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z7120,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4174 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5314,Z1101,Z1101⟩,⟨Z1863,(R (R Z6234 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R (R Z7486 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z290,Z4434,Z290,Z290⟩,⟨Z1333,Z5452,Z1333,Z1333⟩,⟨(R u45 Z2095 45),Z6540,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z537 u12 12),(R (R Z4680 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6845,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3493⟩,⟨⟨Z907,Z5176,Z907,Z907⟩,⟨(R u88 Z1647 88),(R (R Z5858 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2532 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4218,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5353,Z1148,Z1148⟩,⟨Z1951,(R (R Z6310 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2927 113),Z7607,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨Z1362,(R (R Z5495 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u108 Z2174 108),Z6620,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z599 76),Z5067,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1501 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3563⟩,⟨⟨Z962,Z5212,Z962,Z962⟩,⟨Z1736,Z5992,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4278,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,Z5385,Z1200,Z1200⟩,⟨Z1975,(R (R Z6340 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2978,Z7743,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),Z4546,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,(R (R Z5528 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u108 Z2223 108),(R Z6712 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3331⟩,⟨⟨(R Z692 u16 16),(R (R Z5098 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),Z5715,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2469,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3617⟩,⟨⟨Z998,Z5235,Z998,Z998⟩,⟨(R Z1817 u103 103),Z6062,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u56 56),(R (R Z7438 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),Z5278,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1851,(R (R Z6176 u16 16) u80 80),Z1851,Z1851⟩,⟨(R Z2755 u56 56),(R (R Z7465 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨(R u8 Z2048 8),Z6496,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3049 u124 124),(R Z7852 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4652,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1447 76),Z5579,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2313 109),Z6795,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5802,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z7136 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4183,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u24 24),Z5322,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z6260,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7495,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z295 u72 72),Z4446,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1344,Z5459,Z1344,Z1344⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u76 Z543 76),(R (R Z4695 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1488 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6854,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3500⟩,⟨⟨Z926,Z5185,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5942,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4231,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),(R (R Z5359 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,(R (R Z6316 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2946,(R Z7632 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4506,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,Z5509,Z1369,Z1369⟩,⟨Z2182,Z6660,Z2182,Z2182⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5077,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1505 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6911,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3572⟩,⟨⟨Z979,Z5217,Z979,Z979⟩,⟨Z1759,Z6008,Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z153 8),(R (R Z4300 u56 56) u120 120),(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u88 Z1238 88),(R (R Z5399 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z1983 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2991,(R Z7768 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z5535,Z1413,Z1413⟩,⟨Z2241,(R Z6747 u64 64),Z2241,Z2241⟩,Z3337⟩,⟨⟨Z715,Z5106,Z715,Z715⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z7060,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3632⟩,⟨⟨Z1005,Z5240,Z1005,Z1005⟩,⟨Z1822,Z6072,Z1822,Z1822⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7442 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1020 88),Z5247,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1831,(R Z6098 u64 64),Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4322,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5410,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6360,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2997,(R Z7775 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z469,Z4594,Z469,Z469⟩,⟨(R u60 Z1422 60),(R (R Z5547 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6780 u16 16) u80 80),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3359⟩,⟨⟨Z722,Z5113,Z722,Z722⟩,⟨(R u29 Z1564 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z6204,Z1856,Z1856⟩,⟨Z2778,(R (R Z7477 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z259 8),Z4395,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6516,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨Z502,Z4666,Z502,Z502⟩,⟨(R u29 Z1470 29),Z5596,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6810,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5153 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5838,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7164,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1125 88),Z5342,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1936,(R (R Z6294 u16 16) u80 80),Z1936,Z1936⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7538 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4454 u56 56) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1354,Z5475,Z1354,Z1354⟩,⟨(R Z2158 u44 44),Z6584,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3205⟩,⟨⟨(R u76 Z548 76),(R (R Z4716 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6861,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3528⟩,⟨⟨Z934,Z5198,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4247,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1177 88),Z5375,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1966,(R (R Z6328 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2956,Z7707,Z2956,Z2956⟩⟩,⟨⟨(R u8 Z360 8),Z4527,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R (R Z2210 u44 44) u47 47),Z6680,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5086,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),Z5691,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6937 u16 16) u80 80),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z986,Z5224,Z986,Z986⟩,⟨Z1765,(R Z6028 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1026 88),Z5261,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1844 u44 44),Z6132,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2714 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4336,Z194,Z194⟩,⟨Z1278,Z5420,Z1278,Z1278⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6412,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7794,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4603,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1431 60),Z5557,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z6785 u16 16) u80 80),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3410⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5127,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5770 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4167,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6224,Z1860,Z1860⟩,⟨(R Z2783 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z267,Z4422,Z267,Z267⟩,⟨Z1328,Z5448,Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R Z6532 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨(R u29 Z1475 29),Z5603,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z894,Z5172,Z894,Z894⟩,⟨(R u88 Z1637 88),(R (R Z5848 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2529 49),(R Z7172 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),(R (R Z5348 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1946,(R (R Z6306 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u49 Z2895 49),Z7586,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4486,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1358,(R (R Z5490 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2164 108),(R Z6600 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3209⟩,⟨⟨(R u76 Z593 76),Z5062,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1498 93),Z5656,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R Z6877 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3540⟩,⟨⟨Z958,Z5209,Z958,Z958⟩,⟨Z1727,Z5980,Z1727,Z1727⟩,⟨(R u49 Z2578 49),Z7354,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4270,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z5380,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1972,(R (R Z6336 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u60 Z2962 60),Z7738,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4538 u56 56) u120 120),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1406,Z5525,Z1406,Z1406⟩,⟨(R u108 Z2219 108),(R Z6700 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5095,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5700,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z6942 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,Z3613⟩,⟨⟨Z992,Z5230,Z992,Z992⟩,⟨(R Z1813 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R (R Z7434 u16 16) u80 80),Z2626,Z2626⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5266,Z1031,Z1031⟩,⟨Z1848,Z6160,Z1848,Z1848⟩,⟨Z2744,(R (R Z7462 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4354 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5429,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,⟨(R (R Z3046 u124 124) u127 127),Z7809,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4615,Z491,Z491⟩,⟨(R u76 Z1442 76),Z5572,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2299 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3427⟩,⟨⟨(R Z773 u80 80),(R (R Z5134 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5797,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z7125,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4175 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5317,Z1102,Z1102⟩,⟨(R u108 Z1864 108),(R (R Z6236 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2787,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z291,Z4442,Z291,Z291⟩,⟨Z1335,Z5455,Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6548,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3158⟩,⟨⟨(R u76 Z539 76),Z4686,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1485 93),Z5615,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6847 u64 64),Z2329,Z2329⟩,Z3495⟩,⟨⟨Z920,Z5178,Z920,Z920⟩,⟨(R u88 Z1650 88),(R (R Z5864 u56 56) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2549 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4219,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,Z5354,Z1161,Z1161⟩,⟨Z1953,(R (R Z6312 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u113 Z2928 113),Z7609,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4494,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1363,(R (R Z5499 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u108 Z2176 108),Z6624,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5068,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1502 29),Z5661,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3564⟩,⟨⟨Z967,Z5213,Z967,Z967⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4280,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5386 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1976,(R (R Z6341 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2979,Z7745,Z2979,Z2979⟩⟩,⟨⟨Z429,Z4547,Z429,Z429⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨(R u108 Z2224 108),Z6714,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333⟩,⟨⟨(R Z694 u16 16),Z5100,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5720,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2472 108),(R Z7000 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3618⟩,⟨⟨Z999,Z5236,Z999,Z999⟩,⟨Z1818,Z6064,Z1818,Z1818⟩,⟨Z2664,(R (R Z7439 u16 16) u80 80),Z2664,Z2664⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,Z5279,Z1039,Z1039⟩,⟨(R u108 Z1852 108),Z6184,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2757 u56 56),(R (R Z7466 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z244,Z4373,Z244,Z244⟩,⟨Z1309,Z5436,Z1309,Z1309⟩,⟨Z2067,Z6500,Z2067,Z2067⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u76 Z498 76),Z4655,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1451 76),(R (R Z5582 u56 56) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2314 109),Z6800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5141,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),(R (R Z5803 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2521 113),(R Z7144 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩⟩,⟨⟨⟨Z61,Z4184,Z61,Z61⟩,⟨(R Z1118 u24 24),Z5325,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z6264,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7500 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z296 u72 72),Z4447,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,Z5462,Z1347,Z1347⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u76 Z544 76),(R (R Z4696 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1489 93),Z5632,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R Z6855 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3503⟩,⟨⟨Z930,(R (R Z5188 u56 56) u120 120),Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5950 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4232,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),Z5361,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,(R (R Z6317 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u60 Z2947 60),Z7689,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4507,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1380,Z5510,Z1380,Z1380⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5081,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u29 Z1506 29),Z5675,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨Z980,(R (R Z5218 u56 56) u120 120),Z980,Z980⟩,⟨Z1760,Z6012,Z1760,Z1760⟩,⟨(R u113 Z2604 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4306,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5401,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1984 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2993 u124 124),Z7771,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4572,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨(R u108 Z2269 108),Z6766,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3339⟩,⟨⟨(R Z718 u80 80),Z5108,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩,⟨⟨Z1009,Z5241,Z1009,Z1009⟩,⟨Z1824,Z6080,Z1824,Z1824⟩,⟨(R Z2677 u120 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1021 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1834,(R Z6100 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2688 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4325,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1254,(R (R Z5413 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R u39 Z2001 39) u47 47),Z6378,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2998 u124 124),Z7785,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z476,Z4595,Z476,Z476⟩,⟨Z1424,Z5552,Z1424,Z1424⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6782 u16 16) u80 80),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3393⟩,⟨⟨Z724,Z5117,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5745,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4162,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z5296,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6212,Z1857,Z1857⟩,⟨Z2780,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4406 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1322,Z5443,Z1322,Z1322⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6520,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z504,Z4667,Z504,Z504⟩,⟨(R u29 Z1471 29),Z5598,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6812,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5159,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5839 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z7167,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),Z5343,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1937,(R (R Z6296 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7556 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u8 Z305 8),Z4462,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R Z2159 u44 44),Z6588,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3206⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨(R u93 Z1494 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z6862 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531⟩,⟨⟨Z936,Z5202,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4248,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1178 88),Z5376,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1968,(R (R Z6330 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u60 Z2958 60),Z7708,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z366 8),Z4534,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1391,(R (R Z5517 u56 56) u120 120),Z1391,Z1391⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6688 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5088,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5693,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R Z6938 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,Z3591⟩,⟨⟨Z988,Z5225,Z988,Z988⟩,⟨(R u39 Z1770 39),Z6032,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1027 88),Z5262,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1845,Z6136,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4343,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5424,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z6416,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7795 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4604,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1434 u12 12),Z5567,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z6787 u16 16) u80 80),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3417⟩,⟨⟨(R Z750 u47 47),Z5131,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5772,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,Z5305,Z1091,Z1091⟩,⟨(R u108 Z1861 108),Z6228,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2784 u120 120),(R (R Z7484 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z281,Z4426,Z281,Z281⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R u45 Z2089 45),Z6536,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z535 u12 12),(R (R Z4678 u56 56) u120 120),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z6838 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨Z900,Z5173,Z900,Z900⟩,⟨(R u88 Z1641 88),(R (R Z5853 u56 56) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2530 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z5350,Z1140,Z1140⟩,⟨Z1948,(R (R Z6308 u16 16) u80 80),Z1948,Z1948⟩,⟨(R Z2916 u61 61),Z7589,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u39 Z320 39),Z4487,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1359,Z5492,Z1359,Z1359⟩,⟨(R u108 Z2165 108),Z6608,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z594 76),Z5064,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1499 93),Z5657,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z6880 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3543⟩,⟨⟨Z959,Z5210,Z959,Z959⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z7362,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1184 88),Z5383,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1973,(R (R Z6337 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2964,Z7739,Z2964,Z2964⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4539 u56 56) u120 120),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨(R u108 Z2220 108),Z6704,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5096,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2466 108),(R (R Z6943 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3614⟩,⟨⟨Z993,(R (R Z5231 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1814 u103 103),Z6052,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z7435 u16 16) u80 80),Z2628,Z2628⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1032 88),(R (R Z5273 u56 56) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u108 Z1849 108),Z6164,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2753,(R (R Z7463 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4356 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5431,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),Z6444,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7813,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,Z4650,Z495,Z495⟩,⟨Z1444,(R (R Z5573 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2306 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451⟩,⟨⟨(R Z774 u80 80),Z5136,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z7126,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4176 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z5320,Z1113,Z1113⟩,⟨Z1867,Z6252,Z1867,Z1867⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6552,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u76 Z541 76),Z4687,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1486 93),Z5618,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨Z922,(R (R Z5179 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1655 u80 80),Z5874,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4227,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,Z5357,Z1165,Z1165⟩,⟨Z1954,(R (R Z6313 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2933 113),Z7610,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4498 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1365,Z5501,Z1365,Z1365⟩,⟨(R u108 Z2177 108),(R Z6628 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5069 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1503 29),Z5663,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6906,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩,⟨⟨Z970,Z5215,Z970,Z970⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4290,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1229 88),Z5388,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1978 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2989,Z7746,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨(R u108 Z2225 108),(R (R Z6716 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3334⟩,⟨⟨(R Z695 u16 16),Z5103,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2473 108),(R Z7015 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3619⟩,⟨⟨Z1003,Z5237,Z1003,Z1003⟩,⟨Z1819,Z6068,Z1819,Z1819⟩,⟨Z2670,(R (R Z7440 u16 16) u80 80),Z2670,Z2670⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5280,Z1042,Z1042⟩,⟨(R u108 Z1853 108),Z6192,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2768,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨Z1315,Z5437,Z1315,Z1315⟩,⟨(R (R Z2077 u103 103) u120 120),Z6504,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u76 Z499 76),Z4656,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1453 76),Z5592,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5143,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z5807 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2522,Z7147,Z2522,Z2522⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),Z5329,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),Z6272,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7516,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4448,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1348,(R (R Z5469 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2154,(R Z6568 u64 64),Z2154,Z2154⟩,Z3195⟩,⟨⟨(R u76 Z545 76),Z4703,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1490 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3505⟩,⟨⟨Z931,Z5195,Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5956,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4238 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z5368,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,(R (R Z6318 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u60 Z2949 60),(R Z7696 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4508,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1382,Z5511,Z1382,Z1382⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5082,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1507 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3579⟩,⟨⟨Z983,Z5220,Z983,Z983⟩,⟨Z1761,Z6016,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4314,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5403,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u39 Z1987 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2994 u124 124),Z7772,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4573 u56 56) u120 120),Z455,Z455⟩,⟨(R u60 Z1417 60),Z5537,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2270 108),Z6770,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3351⟩,⟨⟨(R Z719 u80 80),Z5109,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5736,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨(R u88 Z1016 88),Z5242,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1825,Z6084,Z1825,Z1825⟩,⟨(R Z2678 u124 124),(R (R Z7444 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26110 ok26110)
