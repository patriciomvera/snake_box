import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31413 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139648580960286) (lf 90119) (lf 90119)) (node (lf 132503030849709) (lf 1130531058946473992) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 101164197216264) (lf 122609976533143) (lf 122609976533143)) (lf 1135043461982748852)) (node (node (lf 13624270987) (lf 139651399532616) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184567) (lf 1130493676355878932) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348688) (lf 972874286065123342) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2056427)) (node (node (lf 47832447049751) (lf 136351522422836) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223011888) (lf 1130512369261789222) (lf 175926223011888) (lf 175926223011888)) (node (lf 66528037642313) (lf 101166076264484) (lf 66528037642313) (lf 66528037642313)) (lf 3326223)) (node (node (lf 11745468587) (lf 7379517383576880857140) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156249423882) (lf 1130537660042870852) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1957999) (lf 127557845844072) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177462849682) (lf 1130494775330652172) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136354476007624) (lf 9076861008551869251592) (lf 136354476007624) (lf 136354476007624)) (lf 140204444672215)) (node (node (lf 1215988393071165446) (lf 139654889193596) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564843) (lf 1071941933398343700) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 972874286467776532) (lf 1925351) (lf 1925351)) (lf 9408965512754617893054)) (node (node (lf 18790662152) (lf 136352864600136) (lf 18790662152) (lf 18790662152)) (node (lf 125907840311429) (lf 138001058758704) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080992019110461640) (lf 118758262308900) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260711)) (node (node (lf 97318390243469) (lf 9150485886046581620800) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 14496784464) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017710) (lf 1044953873959944260) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3228009))) (node (node (node (lf 1543577607) (lf 131953073193006) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 1130533258238197772) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403)) (lf 9372063017957162926262)) (node (node (lf 1171597) (lf 7084360459103108497438) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 1062934734277804054) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 738672807629848598) (lf 15638241477) (lf 15638241477)) (lf 16712081633)) (node (node (lf 1843393) (lf 9297969755648862617644) (lf 1843393) (lf 1843393)) (node (lf 15503909063) (lf 1130537658700693552) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478797) (lf 792724799251415078) (lf 68726792478797) (lf 68726792478797)) (lf 3359035)) (node (node (lf 25841409253391) (lf 9372081006510169096264) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783495310) (lf 138004682965102) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194345) (lf 1062977069904658536) (lf 16175194345) (lf 16175194345)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 1130511268139532302) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 6051207674188580175886) (lf 8523620447) (lf 8523620447)) (lf 16712114409)) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 8523341855) (lf 1044925283906158628) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 9076861016248450646038) (lf 7449927719) (lf 7449927719)) (lf 3326211)) (node (node (lf 1368103) (lf 7527091332868290822190) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 138004682702958) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900154029) (lf 972886382974910512) (lf 130307900154029) (lf 130307900154029)) (lf 3211591)) (node (node (lf 7010555477762724118670) (lf 1130493675550572552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133055269986450) (lf 1108015261108060268) (lf 133055269986450) (lf 133055269986450)) (lf 8389566579) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1490998) (lf 1138823) (lf 1138823)) (node (lf 12953460909) (lf 1130534357481406472) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 882780299124572168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69827109511271)) (node (node (lf 1207006482449645572) (lf 138552156323916) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136352328261814) (lf 101165472841748) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 1071934784022380558) (lf 1843423) (lf 1843423)) (lf 14020088513050675216444)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559225) (lf 138003206160422) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757368004680) (lf 7305793448880598712356) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359007)) (node (node (lf 15772016811) (lf 8855337974269622157364) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 138001997496390) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 135254427238518) (lf 69826438291503) (lf 69826438291503)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 117659287601196) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950764785700) (lf 138001058463756) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778323) (lf 6051207673089068548108) (lf 778323) (lf 778323)) (lf 136905775308983)) (node (node (lf 1171595) (lf 109961766567966) (lf 1171595) (lf 1171595)) (node (lf 1466523) (lf 738675561106538518) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 1098979474081218580) (lf 1876069) (lf 1876069)) (lf 17114833089)) (node (node (lf 1302683) (lf 131955086458956) (lf 1302683) (lf 1302683)) (node (lf 125357748953220) (lf 1130512369932877872) (lf 125357748953220) (lf 125357748953220)) (node (lf 1925227) (lf 1098968476817162276) (lf 1925227) (lf 1925227)) (lf 3359023)) (node (node (lf 130304812884133) (lf 9371864829330008408128) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 129752774836304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946225) (lf 9076861041537218084932) (lf 62129856946225) (lf 62129856946225)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 100067638165556) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 1130537656284774412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 1062950676525318156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 206716307161204)) (node (node (lf 1450127) (lf 8855337962174994251806) (lf 1450127) (lf 1450127)) (node (lf 16980091061) (lf 1130494776941264932) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 972868789043773462) (lf 15906676901) (lf 15906676901)) (lf 1144052860462170336)) (node (node (lf 1315106069726666756) (lf 9298059827641410191404) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1646665) (lf 138001864130628) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 972886382303821862) (lf 62129722466349) (lf 62129722466349)) (lf 3350935)) (node (node (lf 91277957943850287122169870) (lf 9372081008709192351820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 1130533264412213352) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 1108015265201700972) (lf 132507057856689) (lf 132507057856689)) (lf 3424633))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 137998239399950) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523603999) (lf 828752500919402510) (lf 8523603999) (lf 8523603999)) (lf 136905641238713)) (node (node (lf 434197) (lf 100067235512366) (lf 434197) (lf 434197)) (node (lf 12819292319) (lf 1071946881670430756) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 747687703466000420) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 1324114369164140550) (lf 7527136368864564609070) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119310502125705) (lf 1130512371275055172) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 1071953475720052784) (lf 139104396091565) (lf 139104396091565)) (lf 3457353)) (node (node (lf 8781505959783715618958) (lf 1130500272620437512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287651154952212) (lf 1108016360619688046) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 8389566517) (lf 1294366)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1130538755527983112) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 972886380290555912) (lf 123709622509769) (lf 123709622509769)) (lf 69826975260727)) (node (node (lf 11610988677) (lf 138552827412566) (lf 11610988677) (lf 11610988677)) (node (lf 516147) (lf 891797948303196180) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1108004265119367182) (lf 843877) (lf 843877)) (lf 16980484285)) (node (node (lf 819742003734659206) (lf 112163071557696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 1130533259983028262) (lf 1581241) (lf 1581241)) (node (lf 132506789404873) (lf 8781532974780047196196) (lf 132506789404873) (lf 132506789404873)) (lf 3522847)) (node (node (lf 59926672416805) (lf 9372080995515052818484) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1062958374113345606) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 1108013064030961768) (lf 17114734831) (lf 17114734831)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 138550008840236) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025331) (lf 1130512367516958732) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810635) (lf 828752500785184780) (lf 1810635) (lf 1810635)) (lf 140204310323415)) (node (node (lf 1302671) (lf 139648580960286) (lf 1302671) (lf 1302671)) (node (lf 2056347) (lf 1130500273559961622) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 1044953870738718740) (lf 7047258149) (lf 7047258149)) (lf 17114734817)) (node (node (lf 10551960965571011592206) (lf 123159664394326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1468229558448218118) (lf 138003206242352) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15906726059) (lf 1071975469576732708) (lf 15906726059) (lf 15906726059)) (lf 3244337)) (node (node (lf 8707655931444491223180) (lf 9372026958916594040896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 134150821412944) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695761) (lf 1062968272603676742) (lf 62129722695761) (lf 62129722695761)) (lf 3211631))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 738675560569667598) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 118756651696140) (lf 8389402717) (lf 8389402717)) (lf 136905775554793)) (node (node (lf 1450121) (lf 9371864810638310735902) (lf 1450121) (lf 1450121)) (node (lf 4362592303) (lf 882795697320525860) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 972885281718435862) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1144050660901912768)) (node (node (lf 125906229502117) (lf 9298077842039919706156) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 16845832272) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824881924623630630956) (lf 1071975469710950438) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506497)) (node (node (lf 97318524477583) (lf 138004682096667) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756684) (lf 1130537662458789992) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 7986913395) (lf 3219847))) (node (node (node (lf 13490004101) (lf 131954281152576) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 1130531059349127182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587351) (lf 972867688995258382) (lf 17114587351) (lf 17114587351)) (lf 16711884985)) (node (node (lf 98966046916740) (lf 117659421818926) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325151) (lf 1107975678689460260) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 7231916400593078714404) (lf 16577847527) (lf 16577847527)) (lf 3227913)) (node (node (lf 100067236438150) (lf 7527172397661583638574) (lf 100067236438150) (lf 100067236438150)) (node (lf 128106595131529) (lf 138003206406212) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 1098997068146311216) (lf 130307497500845) (lf 130307497500845)) (lf 3244369)) (node (node (lf 62125695688749) (lf 1130511267736879112) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672278) (lf 828743704423596040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028021) (lf 100066161770526)))) (node (node (node (node (lf 4630585349) (lf 2064508) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 698140415009931276) (lf 16308936883) (lf 16308936883)) (node (lf 123159866687688) (lf 1044953869933412360) (lf 123159866687688) (lf 123159866687688)) (lf 140204444672243)) (node (node (lf 918828891447050372) (lf 138554572243056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 138003206012948) (lf 1548459) (lf 1548459)) (node (lf 1594336947366314084) (lf 738671708118220820) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 115457101795695841518534718)) (node (node (lf 963870386419851398) (lf 139650862661696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11953940561512800755716) (lf 1130537658029604902) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835899593) (lf 8560181053094384680996) (lf 136904835899593) (lf 136904835899593)) (lf 3309861)) (node (node (lf 130304007577771) (lf 8855337975369133785142) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1098987171132375110) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 972886384317087812) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 13221798021) (lf 105564793733166) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 138003205947404) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827019) (lf 972867688861040652) (lf 1827019) (lf 1827019)) (lf 9372063017957968363734)) (node (node (lf 10671480967) (lf 7379481342685233922078) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 1130512368188047382) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 6125057705276382412822) (lf 7852564517) (lf 7852564517)) (lf 16980582593)) (node (node (lf 12819095703) (lf 138555109113976) (lf 12819095703) (lf 12819095703)) (node (lf 15503794375) (lf 1130533260654116912) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 8781695104366632828964) (lf 1941613) (lf 1941613)) (lf 3522869)) (node (node (lf 1433647) (lf 9298239987019668127816) (lf 1433647) (lf 1433647)) (node (lf 130856783528134) (lf 138004280311912) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510992432) (lf 129756868477008) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3342703))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578646) (lf 792718756098211854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 1071975467966119948) (lf 15101305037) (lf 15101305037)) (lf 16712130745)) (node (node (lf 3422740499) (lf 95669054717996) (lf 3422740499) (lf 3422740499)) (node (lf 4228309023) (lf 90170356006948) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 118757322784790) (lf 7047274567) (lf 7047274567)) (lf 3195139)) (node (node (lf 125356406571173) (lf 9372026947921477763116) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120437257) (lf 138004280049768) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873101) (lf 1044936280431722544) (lf 132507057873101) (lf 132507057873101)) (lf 3195205)) (node (node (lf 131403384971431) (lf 1130481580922486792) (lf 131403384971431) (lf 131403384971431)) (node (lf 712787) (lf 1130534364192292972) (lf 712787) (lf 712787)) (lf 16577880243) (lf 3441021))) (node (node (node (lf 5033287691) (lf 112163608428616) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 1130534357884059662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587295) (lf 9002749776382260445198) (lf 17114587295) (lf 17114587295)) (lf 1040507)) (node (node (lf 3691241495) (lf 138550143057966) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702576) (lf 138001058676774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 8560081973902582349860) (lf 16577781927) (lf 16577781927)) (lf 3244301)) (node (node (lf 1035927981531652230) (lf 9298077843139431333934) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044945627757707400) (lf 1130533261996294212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 14497022032) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539285)) (node (node (lf 1369155863667154990) (lf 137997836746760) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311441649815) (lf 738665111048454152) (lf 119311441649815) (lf 119311441649815)) (lf 9298276040563618513076) (lf 117658348077086))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1409068) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12953460911) (lf 1062934733338279944) (lf 12953460911) (lf 12953460911)) (node (lf 135804116066455) (lf 118759604944904) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 117661435084876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136902151184565) (lf 747682760227078164) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818512) (lf 118759604994062) (lf 193520556818512) (lf 193520556818512)) (lf 2072701)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575609) (lf 91269867634726) (lf 12953575609) (lf 12953575609)) (node (lf 108807751488355205487820872) (lf 118759605174308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408153)) (node (node (lf 11611234443) (lf 7896071253637961613364) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 1107993270875504708) (lf 1679563) (lf 1679563)) (node (lf 69826572574823) (lf 129756869099628) (lf 69826572574823) (lf 69826572574823)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 792718755963994124) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 6051171644292049518604) (lf 778333) (lf 778333)) (lf 140204444672183)) (node (node (lf 1215997189164187654) (lf 98966650126366) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564827) (lf 1098963531162615828) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 101165002522644) (lf 1990887) (lf 1990887)) (lf 17114833145)) (node (node (lf 18790645768) (lf 138551887888456) (lf 18790645768) (lf 18790645768)) (node (lf 125358017413317) (lf 882802294390292528) (lf 125358017413317) (lf 125358017413317)) (node (lf 1117020816129425608) (lf 1044925280483409956) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309863)) (node (node (lf 130304007577765) (lf 9371846814931498893376) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464516) (lf 16846094416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 1062968272469459012) (lf 1974385) (lf 1974385)) (lf 3260777))) (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 1071941932861472780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 792710505600253964) (lf 1728667) (lf 1728667)) (lf 9372058511608756486326)) (node (node (lf 11879440525) (lf 9150395795362336374814) (lf 11879440525) (lf 11879440525)) (node (lf 12953559221) (lf 1071941933532561430) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 972867689532129302) (lf 15638241445) (lf 15638241445)) (lf 16712081601)) (node (node (lf 15033958558) (lf 8855301941074556616748) (lf 15033958558) (lf 15033958558)) (node (lf 14430036103) (lf 1107982275759226928) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662957) (lf 972874287675736102) (lf 62129722662957) (lf 62129722662957)) (lf 3391803)) (node (node (lf 34637770711055) (lf 9150666036628746534988) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 138005085618292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074417) (lf 1071984269159415912) (lf 132507192074417) (lf 132507192074417)) (lf 3277175))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 891797947900542990) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 972859992413749262) (lf 6510338079) (lf 6510338079)) (lf 16712114393)) (node (node (lf 14161207443) (lf 138550008840236) (lf 14161207443) (lf 14161207443)) (node (lf 12953575607) (lf 1130531060825522212) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 6494001601647080685604) (lf 7986798663) (lf 7986798663)) (lf 3416479)) (node (node (lf 1324087980348203014) (lf 8855256906177794457646) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128106595147973) (lf 138005085356148) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 8707755012281399296048) (lf 132507057823949) (lf 132507057823949)) (lf 3227975)) (node (node (lf 8781505959783715651750) (lf 747682759421771784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852302357) (lf 1108015258960576620) (lf 7852302357) (lf 7852302357)) (lf 8389599349) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (node (lf 16174686381) (lf 1098963530357309448) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 972885280778911752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69827109511255)) (node (node (lf 9887797121270128132100) (lf 139651667968076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136352328261812) (lf 138001058529300) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305049) (lf 1044953870336065550) (lf 15101305049) (lf 15101305049)) (lf 14020088513050138345532)) (node (node (lf 118208171532423) (lf 138550679928886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 1044926383417786406) (lf 1581245) (lf 1581245)) (node (lf 13282196226605860044872) (lf 882795692287361060) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408159)) (node (node (lf 1053937981860438154) (lf 9298059832039456702516) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663115) (lf 118760544624710) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 1062977067757174888) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 123156845821996) (lf 11074084997) (lf 11074084997)) (node (lf 11363716799950764785684) (lf 882790748511567884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 104576584825608356753915930) (lf 972859992279531532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421719)) (node (node (lf 11745222791) (lf 112160789856286) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 747682760361295894) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 972885281584218132) (lf 7315726437) (lf 7315726437)) (lf 17114800369)) (node (node (lf 1269907) (lf 136353133035596) (lf 1269907) (lf 1269907)) (node (lf 125358017388676) (lf 96767425773616) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449976939) (lf 1107975676206120996) (lf 7449976939) (lf 7449976939)) (lf 3457327)) (node (node (lf 130303739076749) (lf 9298122889031309770816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 138004547862608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 118760544010310) (lf 62129856913489) (lf 62129856913489)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 105565196386356) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 1107970729880502284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 972885281047347212) (lf 1810525) (lf 1810525)) (lf 206716307161192)) (node (node (lf 1155209) (lf 9371846796239801221150) (lf 1155209) (lf 1155209)) (node (lf 16980091053) (lf 792723704772952100) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 972874286601994262) (lf 16443547845) (lf 16443547845)) (lf 1144052860462170304)) (node (node (lf 1315106070263537668) (lf 9371846803936382615596) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 44535120453701) (lf 108864000450630) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429645) (lf 118758396526630) (lf 68726792429645) (lf 68726792429645)) (lf 3375425)) (node (node (lf 97318524510375) (lf 9372081028500401651824) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1071984265065775208) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177905) (lf 9076861061328427384936) (lf 16175177905) (lf 16175177905)) (lf 3449251))) (node (node (node (lf 4899020807) (lf 109964048269376) (lf 4899020807) (lf 4899020807)) (node (lf 135802505322663) (lf 118757658837006) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321431) (lf 7231862345302922264590) (lf 15101321431) (lf 15101321431)) (lf 136905641107641)) (node (node (lf 98966046916740) (lf 105564793733166) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 1130534359360454692) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 972868789983297572) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 10847144912193109417990) (lf 9150449847353957941294) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147913) (lf 107762542051396) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 1044953872617766960) (lf 132507057627309) (lf 132507057627309)) (lf 3293515)) (node (node (lf 8781505959233624260750) (lf 101165472743432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1130538762373087342) (lf 1761367) (lf 1761367)) (lf 139104933028083) (lf 94568603549726)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (node (lf 11289920813158069854226) (lf 698136016963354636) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 136904298930391) (lf 8560181037701221892104) (lf 136904298930391) (lf 136904298930391)) (lf 65428660084791)) (node (node (lf 13758472325) (lf 139652339056726) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558540946620442) (lf 1130512368053829652) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876645) (lf 9076861011850404134926) (lf 876645) (lf 876645)) (lf 9335178535360133824700)) (node (node (lf 963857191810515078) (lf 131954281152576) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581233) (lf 1071947981182058534) (lf 1581233) (lf 1581233)) (node (lf 136904835915977) (lf 9076680879959936892964) (lf 136904835915977) (lf 136904835915977)) (lf 3178789)) (node (node (lf 59926672416781) (lf 7379562420672666271798) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625501773) (lf 1130533262130511942) (lf 59929625501773) (lf 59929625501773)) (node (lf 140203907735727) (lf 1071986466035187820) (lf 140203907735727) (lf 140203907735727)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 85221547048972) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 7231862344203410636812) (lf 2056413) (lf 2056413)) (lf 140204310323383)) (node (node (lf 1433743) (lf 7527046288075924013086) (lf 1433743) (lf 1433743)) (node (lf 9224227824150015983770) (lf 882790749182656534) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 8781695095570539806740) (lf 7315693637) (lf 7315693637)) (lf 17114734785)) (node (node (lf 10551960982613777399830) (lf 138552827412566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504451858438) (lf 1044931880975925296) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943819) (lf 1098997067341004836) (lf 16040943819) (lf 16040943819)) (lf 3309873)) (node (node (lf 8707709976289488486540) (lf 9298276011418640646208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845511) (lf 138005084799056) (lf 16040845511) (lf 16040845511)) (node (lf 62129722695729) (lf 1071975471858434118) (lf 62129722695729) (lf 62129722695729)) (lf 3244399))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (node (lf 65425170161703) (lf 1130493675953225742) (lf 65425170161703) (lf 65425170161703)) (node (lf 761933) (lf 1062926485121794060) (lf 761933) (lf 761933)) (lf 136905775554745)) (node (node (lf 96766553849992) (lf 8855401012569777553438) (lf 96766553849992) (lf 96766553849992)) (node (lf 4362592287) (lf 1130511269615927332) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8707745990788493377558) (lf 1892455) (lf 1892455)) (lf 1135043461647171776)) (node (node (lf 125905692565637) (lf 9371864818334892130348) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 14497022107) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 9076861025044543668262) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3522881)) (node (node (lf 131403519221927) (lf 698134917183275016) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756680) (lf 1108013062084804712) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16577896691) (lf 3375485))) (node (node (node (lf 109960357789828) (lf 136352327729216) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 1062934733740933134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 8560027918612425900046) (lf 14967038111) (lf 14967038111)) (lf 136904835801273)) (node (node (lf 12080816260) (lf 123156980039726) (lf 12080816260) (lf 12080816260)) (node (lf 9371810785588483047582) (lf 1130538757407031332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911047) (lf 7305703376888051138596) (lf 16040911047) (lf 16040911047)) (lf 3293449)) (node (node (lf 126456052433063) (lf 8855337970971087274030) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906121) (lf 1044942876092203076) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 9076861030542101807152) (lf 139104127393965) (lf 139104127393965)) (lf 3391829)) (node (node (lf 62126769446959) (lf 891797947497889800) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248573974) (lf 972858892499451912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905641205941) (lf 105563719991326)))) (node (node (node (node (lf 1409392645) (lf 2080894) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 738675560435449868) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007638) (lf 1062968268442927112) (lf 136354476007638) (lf 136354476007638)) (lf 136905775538391)) (node (node (lf 1171471) (lf 139654083887216) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 1044920335634071572) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 972867689397911572) (lf 1892581) (lf 1892581)) (lf 17114783983)) (node (node (lf 7896026205551422750854) (lf 112163608428616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 1107976778201088038) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 8707755005684329529380) (lf 136905372803273) (lf 136905372803273)) (lf 3162407)) (node (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130537660177088582) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 8560181070686570725444) (lf 17114718439) (lf 17114718439)) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 109962840309806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 1044920335097200652) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 8560027917512914272268) (lf 2056415) (lf 2056415)) (lf 9372063017957968363702)) (node (node (lf 11745222791) (lf 8855220868584682405918) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 85222218137622) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 6493992586751244533782) (lf 6778560549) (lf 6778560549)) (lf 16980517089)) (node (node (lf 8191210140077751713934) (lf 139654620758136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 1071953478740197424) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930667) (lf 9003056033251550101540) (lf 68727060930667) (lf 68727060930667)) (lf 3359031)) (node (node (lf 26941189316623) (lf 9372026963314640552008) (lf 26941189316623) (lf 26941189316623)) (node (lf 122059348295822) (lf 129756868862060) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192107241) (lf 130856380121168) (lf 132507192107241) (lf 132507192107241)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 1130500273023090702) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 9076861010750892507148) (lf 16980386013) (lf 16980386013)) (lf 136905775456473)) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 137999715794980) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 1062931982679932950) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 125355869642884) (lf 9372080991117006307372) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 129754721378412) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 1062950678941237296) (lf 132507057873069) (lf 132507057873069)) (lf 3227973)) (node (node (lf 131403384971407) (lf 698139315229851656) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1099008061853302892) (lf 16309215443) (lf 16309215443)) (lf 16309182643) (lf 3506557))) (node (node (node (lf 9597722763) (lf 131954818023496) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1107970730014720014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 9076536752677232869390) (lf 1843297) (lf 1843297)) (lf 2072827)) (node (node (lf 5838725143) (lf 139649654702126) (lf 5838725143) (lf 5838725143)) (node (lf 175926223028284) (lf 882796796832153638) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 8781442902787499622436) (lf 15503777959) (lf 15503777959)) (lf 3162383)) (node (node (lf 1400875) (lf 9371864819434403758126) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 1071964473856475204) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368015970476) (lf 127555697705040) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359063)) (node (node (lf 1369155863667154988) (lf 118757658787848) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 135804250415255) (lf 972867688592605192) (lf 135804250415255) (lf 135804250415255)) (lf 1135043461982863540) (lf 131951999451166))))) (node (node (node (node (node (lf 1106053) (lf 1425454) (lf 1106053) (lf 1106053)) (node (lf 132504104607919) (lf 1130533257969762312) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571270) (lf 1062950676256882696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827109511283)) (node (node (lf 1155085) (lf 131955086458956) (lf 1155085) (lf 1155085)) (node (lf 1116998273120780468) (lf 1130494775867523092) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193520556802128) (lf 972885281181564942) (lf 193520556802128) (lf 193520556802128)) (lf 14020088513050675347548)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581247) (lf 137999850012710) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 1044936279626416164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424537)) (node (node (lf 15772000427) (lf 9150449850652492824628) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 1130538759554515012) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 130856380727406) (lf 69826572574767) (lf 69826572574767)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 1130500272888872972) (lf 29140480991253) (lf 29140480991253)) (node (lf 761939) (lf 972855594232954892) (lf 761939) (lf 761939)) (lf 136905775440087)) (node (node (lf 1215997190170861574) (lf 100066161770526) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056383) (lf 1130537656821645332) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 118759605043220) (lf 1990891) (lf 1990891)) (lf 17114833137)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (node (lf 112163609419908) (lf 1130511270421233712) (lf 112163609419908) (lf 112163609419908)) (node (lf 1117024664621465800) (lf 1062939679261327396) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326247)) (node (node (lf 130304812916909) (lf 8855355995265201438784) (lf 130304812916909) (lf 130304812916909)) (node (lf 990904631520952460) (lf 127553751547984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946281) (lf 1071975471724216388) (lf 62129856946281) (lf 62129856946281)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 1130534357749841932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 972874285930905612) (lf 2056395) (lf 2056395)) (lf 2039929)) (node (node (lf 1171593) (lf 9297969747952281223198) (lf 1171593) (lf 1171593)) (node (lf 12953559213) (lf 1130537656955863062) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 8560027923010472411158) (lf 16443613413) (lf 16443613413)) (lf 16711950529)) (node (node (lf 1351717) (lf 7527172396562072010796) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1130538758212337712) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930637) (lf 118759605190694) (lf 68727060930637) (lf 68727060930637)) (lf 3473723)) (node (node (lf 61026049777679) (lf 9372026965513663807564) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 138005219836022) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 1099005866923688040) (lf 16175194289) (lf 16175194289)) (lf 3342711))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 1130512367651176462) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 6125057700878335901710) (lf 8523604055) (lf 8523604055)) (lf 16712114361)) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 1062939682415673380) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 7231871364596804927524) (lf 7986798631) (lf 7986798631)) (lf 3449251)) (node (node (lf 1324114369164197927) (lf 9297978763947629002798) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 110514274869385) (lf 138005219573878) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 118759067615280) (lf 132507057823917) (lf 132507057823917)) (lf 3293511)) (node (node (lf 8781442908838841073806) (lf 1130494775062216712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1531287651155066900) (lf 1130538762238869612) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 68727597867061) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1638472) (lf 1204363) (lf 1204363)) (node (lf 16174817457) (lf 1130537656016338952) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061472918) (lf 8560172030501967134728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69827109511223)) (node (node (lf 11610988683) (lf 131955757547606) (lf 11610988683) (lf 11610988683)) (node (lf 516157) (lf 882790749048438804) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 1062968268845580302) (lf 1843421) (lf 1843421)) (lf 114852565098911132447113276)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526449) (lf 1130531060959739942) (lf 12953526449) (lf 12953526449)) (node (lf 13282196226605860028488) (lf 972885282657959972) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3440927)) (node (node (lf 1417261) (lf 9371846808334429126708) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1044943975603830854) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 1071984267011932264) (lf 16175194347) (lf 16175194347)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 131952938975276) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 1130511268005314572) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037)) (lf 140204310421687)) (node (node (lf 1171591) (lf 136350046027806) (lf 1171591) (lf 1171591)) (node (lf 1400987) (lf 1130494776001740822) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 118757188567060) (lf 7852597349) (lf 7852597349)) (lf 17114800353)) (node (node (lf 1269899) (lf 138552156323916) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 138000521101360) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1044953871812460580) (lf 16040960235) (lf 16040960235)) (lf 3178801)) (node (node (lf 6936768500368374268044) (lf 9371909865326282195008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097415308) (lf 130852286480464) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913457) (lf 1044943972181082182) (lf 62129856913457) (lf 62129856913457)) (lf 3309933))) (node (node (node (lf 2617434119) (lf 109963242962996) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 698139315632504846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 972886380558991372) (lf 794717) (lf 794717)) (lf 206716307144808)) (node (node (lf 11879424137) (lf 8855355976573503766558) (lf 11879424137) (lf 11879424137)) (node (lf 1564735) (lf 1130500274499485732) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 101165136740374) (lf 16443547813) (lf 16443547813)) (lf 1144052860462039232)) (node (node (lf 10773348927599370608644) (lf 8855355984270085161004) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729259987013) (lf 138001998348358) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 1071947978161913894) (lf 68726792429613) (lf 68726792429613)) (lf 3408193)) (node (node (lf 97318524510351) (lf 9372081032898448162936) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513262256791060552) (lf 1130534363923857512) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175145137) (lf 9076870070726705397868) (lf 16175145137) (lf 16175145137)) (lf 3539321))) (node (node (node (lf 1188989884648439812) (lf 112163071557696) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802505322647) (lf 138003205963790) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843423) (lf 7305649321597894688782) (lf 1843423) (lf 1843423)) (lf 16712016089)) (node (node (lf 10000416900) (lf 109962840309806) (lf 10000416900) (lf 10000416900)) (node (lf 12819226783) (lf 1098968479434702884) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 8560036937906308562980) (lf 15638257863) (lf 15638257863)) (lf 3178761)) (node (node (lf 100617059360903) (lf 9298023799943902789678) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 138001863278660) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590605) (lf 1062968271127281712) (lf 139104127590605) (lf 139104127590605)) (lf 3178833)) (node (node (lf 1450033) (lf 138001058430984) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 972854494452875272) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320629) (lf 95668115193886)))) (node (node (node (node (lf 1409359877) (lf 1966192) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 698139315498287116) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043081) (lf 118756383260680) (lf 136903762043081) (lf 136903762043081)) (lf 69826975031351)) (node (node (lf 13758734477) (lf 131956428636256) (lf 13758734477) (lf 13758734477)) (node (lf 1564861) (lf 85222083919892) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 7231862348601457147924) (lf 942181) (lf 942181)) (lf 14093884496544902398014)) (node (node (lf 963870386419851410) (lf 136352327729216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 891802891542118436) (lf 136905372803301) (lf 136905372803301)) (lf 3195173)) (node (node (lf 59926403915789) (lf 7896071254737473241142) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1071965573368102982) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 1108015263054217324) (lf 16175194287) (lf 16175194287)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 98967723868206) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 137998105182220) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 7305649320498383061004) (lf 1810587) (lf 1810587)) (lf 140204310192311)) (node (node (lf 10671480971) (lf 9150359766565317345310) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 1130511268676403222) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 8781713109969049321492) (lf 7315693605) (lf 7315693605)) (lf 16980582641)) (node (node (lf 10551960982613777399822) (lf 139652339056726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1468229559387742214) (lf 1130531061630828592) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040943787) (lf 1108004266595762212) (lf 16040943787) (lf 16040943787)) (lf 3277107)) (node (node (lf 8707709974640019669132) (lf 8855355999663247949896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 138005219033168) (lf 14966907023) (lf 14966907023)) (node (lf 62129722499121) (lf 9076861042636729712710) (lf 62129722499121) (lf 62129722499121)) (lf 3260783))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (node (lf 65424633159703) (lf 747682759824424974) (lf 65424633159703) (lf 65424633159703)) (node (lf 1024093) (lf 1044953870201847820) (lf 1024093) (lf 1024093)) (lf 16712130793)) (node (node (lf 1204243) (lf 9371909846634584522782) (lf 1204243) (lf 1204243)) (node (lf 8523358271) (lf 891802896575283236) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 972886381230080022) (lf 7449944167) (lf 7449944167)) (lf 3162371)) (node (node (lf 125906229436549) (lf 9150666019036560490540) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 16846094520) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630434348) (lf 101166881570864) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3547567)) (node (node (lf 131404458762415) (lf 1130480481410842632) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078755400) (lf 1130538761970434152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662547) (lf 3391869))) (node (node (node (lf 1138699) (lf 138551351017536) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 1130533258372415502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 8707601871202370748430) (lf 2089183) (lf 2089183)) (lf 2056315)) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 792724804284579878) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 792723699739787300) (lf 16040911015) (lf 16040911015)) (lf 3326217)) (node (node (lf 126455515504774) (lf 9298059828740921819182) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044953874296258756) (lf 1130531062973005892) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9298240007368016167116) (lf 118760410644548) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424597)) (node (node (lf 62126769446957) (lf 1130512367248523272) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 972859992011096072) (lf 119311441748167) (lf 119311441748167)) (lf 139104664461493) (lf 109961766567966)))) (node (node (node (node (lf 2483134469) (lf 95669054717996) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1130493675819008012) (lf 16308953267) (lf 16308953267)) (node (lf 136354006221000) (lf 1071975467697684488) (lf 136354006221000) (lf 136354006221000)) (lf 136905775538359)) (node (node (lf 25840603750411) (lf 138555109113976) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056381) (lf 1062934734143586324) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 8560027921910960783380) (lf 1925349) (lf 1925349)) (lf 17114783935)) (node (node (lf 1543675913) (lf 117661166649416) (lf 1543675913) (lf 1543675913)) (node (lf 112713432342661) (lf 1130538757541249062) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063176) (lf 8781541981979301953572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211559)) (node (node (lf 130303739125925) (lf 9372080996614564446262) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1107994370387132486) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 118760409792580) (lf 16040911023) (lf 16040911023)) (lf 3178857))) (node (node (node (lf 1105927) (lf 112161863598126) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 1130531059214909452) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 9076536751577721241612) (lf 1826971) (lf 1826971)) (lf 9372063017957968232630)) (node (node (lf 11745353871) (lf 9150368773764572102686) (lf 11745353871) (lf 11745353871)) (node (lf 4094074925) (lf 137998776270870) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 7231862349700968775702) (lf 15906709733) (lf 15906709733)) (lf 16980517057)) (node (node (lf 1581215) (lf 139654889193596) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 1130534360165761072) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712141) (lf 9076843009546522525732) (lf 62129722712141) (lf 62129722712141)) (lf 3408183)) (node (node (lf 61026184060967) (lf 9298276015816687157320) (lf 61026184060967) (lf 61026184060967)) (node (lf 130855441318030) (lf 138004548747372) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194349) (lf 134154915053648) (lf 16175194349) (lf 16175194349)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 109963377180726) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 138001058480142) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353229) (lf 6051198666989325418510) (lf 16980353229) (lf 16980353229)) (lf 136905775456441)) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 118758262923300) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1044953870872936470) (lf 7986864231) (lf 7986864231)) (lf 3227907)) (node (node (lf 125356406513796) (lf 7084369475098456277038) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729796874249) (lf 138004548485228) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 1071957878195994672) (lf 139104127639757) (lf 139104127639757)) (lf 3293509)) (node (node (lf 131404458746023) (lf 698140414741495816) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 1130537662727225452) (lf 14430134419) (lf 14430134419)) (lf 9224480056519836713138) (lf 3539325))) (node (node (node (lf 11476770955) (lf 136352864600136) (lf 11476770955) (lf 11476770955)) (node (lf 106115288719541) (lf 698140415546802196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348688) (lf 747675608838094862) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089211)) (node (node (lf 5838921751) (lf 100067638165556) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 1130511269750145062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 882806693040783396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211535)) (node (node (lf 3154485291) (lf 9372080992216517935150) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 1130534361507938372) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298226494919463764140) (lf 129754720993360) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599)) (node (node (lf 106114751783085) (lf 138003205914632) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 972868788104249352) (lf 118211661586583) (lf 118211661586583)) (lf 1117027414004498612) (lf 136350046027806))))) (node (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (node (lf 16174686383) (lf 1071941932593037320) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 7305793433487435923464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440377399)) (node (node (lf 1206988890263601156) (lf 136353133035596) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 136351858475188) (lf 792718756500865044) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101321433) (lf 118756785913870) (lf 15101321433) (lf 15101321433)) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559225) (lf 118758397141030) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960349040712) (lf 1062950678135930916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522841)) (node (node (lf 11745452171) (lf 9298023803242437673012) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 108862053679174) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 134154915610740) (lf 69826438324271) (lf 69826438324271)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 112161729380396) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 101165472776204) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 8559955859918876213260) (lf 1007709) (lf 1007709)) (lf 136905775440055)) (node (node (lf 10671480971) (lf 105563719991326) (lf 10671480971) (lf 10671480971)) (node (lf 1466539) (lf 1107970730417373204) (lf 1466539) (lf 1466539)) (node (lf 133056612319460) (lf 1062950677062189076) (lf 133056612319460) (lf 133056612319460)) (lf 17114833121)) (node (node (lf 253979) (lf 117661435084876) (lf 253979) (lf 253979)) (node (lf 1026932878649892996) (lf 891809493645049904) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117024664621449416) (lf 1071946878650286116) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375405)) (node (node (lf 103915460010125) (lf 9298077853035035983936) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 138004279394384) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946257) (lf 1098997069488488516) (lf 62129856946257) (lf 62129856946257)) (lf 3342697))) (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 1098963530625744908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 118759604977676) (lf 1663131) (lf 1663131)) (lf 66528440393833)) (node (node (lf 11879440521) (lf 7896071241543333707806) (lf 11879440521) (lf 11879440521)) (node (lf 12685058221) (lf 747687708499165220) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 8781388851895389683734) (lf 15906676933) (lf 15906676933)) (lf 16175079617)) (node (node (lf 1315106070263595045) (lf 8855337969871575646252) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1035945575462789254) (lf 107764488822852) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930605) (lf 972885282792177702) (lf 68727060930605) (lf 68727060930605)) (lf 3506491)) (node (node (lf 91277957943850287122169894) (lf 9298276018015710412876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1062977065811017832) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177961) (lf 1071986468182671468) (lf 16175177961) (lf 16175177961)) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 85221681266702) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054815) (lf 6493992582353198022670) (lf 6376054815) (lf 6376054815)) (lf 136905641238745)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 1130533259848810532) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 1324114368627269638) (lf 9371765740242601426990) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107668906183) (lf 891820488761327684) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091597) (lf 1062946276331094064) (lf 139104396091597) (lf 139104396091597)) (lf 3342663)) (node (node (lf 8781505959783715651726) (lf 792718755695558664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1531287650483863572) (lf 1099009161364930670) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 8121131061) (lf 3539327)))) (node (node (node (node (lf 80273610948740) (lf 1671244) (lf 80273610948740) (lf 80273610948740)) (node (lf 1080969475564880044) (lf 1107970729612066824) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798001593970114710) (lf 891787498379329544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440148023)) (node (node (lf 13758472331) (lf 136353804124246) (lf 13758472331) (lf 13758472331)) (node (lf 499763) (lf 1130511268542185492) (lf 499763) (lf 499763)) (node (lf 1843417) (lf 1071975468100337678) (lf 1843417) (lf 1843417)) (lf 16980549869)) (node (node (lf 118209782145159) (lf 109964048269376) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526449) (lf 1062940781927301158) (lf 12953526449) (lf 12953526449)) (node (lf 136905372803303) (lf 8560172045895129923620) (lf 136905372803303) (lf 136905372803303)) (lf 3490079)) (node (node (lf 26941055082509) (lf 9372062981116543303732) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1130531063107223622) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 1099005864776204392) (lf 16175194343) (lf 16175194343)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 891797947766325260) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810643) (lf 6493992581253686394892) (lf 1810643) (lf 1810643)) (lf 135805995245751)) (node (node (lf 11745353871) (lf 138549069316126) (lf 11745353871) (lf 11745353871)) (node (lf 2056363) (lf 792718756635082774) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1062930883168305172) (lf 7047258181) (lf 7047258181)) (lf 17114800321)) (node (node (lf 1302559) (lf 139651667968076) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 118759068229680) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726091) (lf 1062968270321975332) (lf 15906726091) (lf 15906726091)) (lf 3211569)) (node (node (lf 8707709976289488486564) (lf 9150666030031676768320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 138004682096720) (lf 16040681671) (lf 16040681671)) (node (lf 62129856716849) (lf 1044953874094161990) (lf 62129856716849) (lf 62129856716849)) (lf 3162479))) (node (node (node (lf 4764917767) (lf 112162266251316) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 698140415144149006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 8707754992490189996044) (lf 6510321741) (lf 6510321741)) (lf 16712130805)) (node (node (lf 1450125) (lf 9150503881753393463326) (lf 1450125) (lf 1450125)) (node (lf 4362592311) (lf 101166076878884) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 118759605059606) (lf 15369543845) (lf 15369543845)) (lf 1144052859925168320)) (node (node (lf 99517413499013) (lf 9150503889449974857772) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 12349300816) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1044953871946678310) (lf 68726792233005) (lf 68726792233005)) (lf 3440961)) (node (node (lf 105015240155303) (lf 96767426125872) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513271052884082760) (lf 1099005862830047336) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1085498367919587504) (lf 9076897092324469669996) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3187075))) (node (node (node (lf 13490004103) (lf 117660629778496) (lf 13490004103) (lf 13490004103)) (node (lf 135801968320663) (lf 1044920335231418382) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 738668409583337486) (lf 1827031) (lf 1827031)) (lf 16712016057)) (node (node (lf 12080816274) (lf 112161863598126) (lf 12080816274) (lf 12080816274)) (node (lf 17114325167) (lf 1130537657895387172) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 828759099465662500) (lf 15638257831) (lf 15638257831)) (lf 3211529)) (node (node (lf 127005875364007) (lf 9371810776238875213870) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 118760410406980) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 1071975470382039088) (lf 139104127590573) (lf 139104127590573)) (lf 3211601)) (node (node (lf 35737416622125) (lf 882790748243132424) (lf 35737416622125) (lf 35737416622125)) (node (lf 12617996332616565440534) (lf 972855593964519432) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664576181) (lf 98966650126366)))) (node (node (node (node (lf 2483101701) (lf 2031736) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 1130484879725854732) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930377) (lf 1044909887320621064) (lf 136904298930377) (lf 136904298930377)) (lf 113038991888536552793096246)) (node (node (lf 112711552835717) (lf 136355548954736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 137998642053140) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 7305649324896429572116) (lf 876647) (lf 876647)) (lf 14093884496544365527102)) (node (node (lf 963870385950048390) (lf 138551351017536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5167980613) (lf 1098969578946330662) (lf 5167980613) (lf 5167980613)) (node (lf 132506789388489) (lf 972886382169604132) (lf 132506789388489) (lf 132506789388489)) (lf 3227941)) (node (node (lf 90673421238059478307651596) (lf 8855301946572114755638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1130534361642156102) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 891820483728162884) (lf 17114718443) (lf 17114718443)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 100067235512366) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 118757658820620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 738667310071709708) (lf 1827027) (lf 1827027)) (lf 135805189939383)) (node (node (lf 11745222795) (lf 9371720695450234617886) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 891797948437413910) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 9076861015148939018260) (lf 7852564549) (lf 7852564549)) (lf 16980582625)) (node (node (lf 10671546511) (lf 136355548954736) (lf 10671546511) (lf 10671546511)) (node (lf 14430052551) (lf 1062946279485440048) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 8707908128071660404772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391797)) (node (node (lf 8707709976289488437388) (lf 9150503904843137646664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 127557845606504) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 127557845188688) (lf 62129454063665) (lf 62129454063665)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (node (lf 11437260579116744491030) (lf 1130494775464869902) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369933) (lf 1062968268711362572) (lf 8389369933) (lf 8389369933)) (lf 16712130777)) (node (node (lf 1543675923) (lf 9298275992726942973982) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 1130512369127571492) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 8560181045397803286550) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 98967590576260) (lf 9298239971626505338924) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729796874309) (lf 127555698122856) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623227781164) (lf 118759605272624) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3178821)) (node (node (lf 96218744414351) (lf 698136016694919176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1071986464089030764) (lf 1728595) (lf 1728595)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 1006739467) (lf 139650862661696) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 1071941932995690510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826975) (lf 8781388847497343172622) (lf 1826975) (lf 1826975)) (lf 1024123)) (node (node (lf 2080563219) (lf 136351119769646) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047702576) (lf 1130500274633703462) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 972874287541518372) (lf 16577781959) (lf 16577781959)) (lf 3195149)) (node (node (lf 126456052375686) (lf 9371846805035894243374) (lf 126456052375686) (lf 126456052375686)) (node (lf 972888033719779464) (lf 1062957274601717828) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007368016167084) (lf 1062957276547874884) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490133)) (node (node (lf 1369155862660497452) (lf 85221278613512) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804250415303) (lf 8707538817509052563464) (lf 135804250415303) (lf 135804250415303)) (lf 1135043461982863588) (lf 112160789856286)))) (node (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 747682759690207244) (lf 16308920467) (lf 16308920467)) (node (lf 1117015867454570696) (lf 1098997065461956616) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204444672231)) (node (node (lf 9961448981879698046982) (lf 139654620758136) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564851) (lf 1130533258775068692) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 8560036929110215540756) (lf 1990885) (lf 1990885)) (lf 17114718399)) (node (node (lf 18790662164) (lf 131954818023496) (lf 18790662164) (lf 18790662164)) (node (lf 125907571875973) (lf 101166882185264) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621465828) (lf 9076689887159191650340) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227943)) (node (node (lf 130303739125901) (lf 8855337980866691924032) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 1130538759688732742) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1044942872669454404) (lf 17114718383) (lf 17114718383)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 117659421818926) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025301) (lf 1062934733606715404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 828759097855049740) (lf 1728715) (lf 1728715)) (lf 9150697582724241866934)) (node (node (lf 9597722761) (lf 9371729702649489375262) (lf 9597722761) (lf 9597722761)) (node (lf 8389107765) (lf 1044920335768289302) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 7305649325995941199894) (lf 16443580645) (lf 16443580645)) (lf 16980385985)) (node (node (lf 1843359) (lf 7527055302971760164908) (lf 1843359) (lf 1843359)) (node (lf 118210990497927) (lf 1098975076504469552) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722712109) (lf 9076861023945032040484) (lf 62129722712109) (lf 62129722712109)) (lf 3424567)) (node (node (lf 61026184060943) (lf 9372062992111659581512) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 130856380489838) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107185) (lf 1108015258624950352) (lf 132507192107185) (lf 132507192107185)) (lf 3162487))) (node (node (node (lf 13355835527) (lf 112162400469046) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 882790748645785614) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 8559955861018387841038) (lf 6510338135) (lf 6510338135)) (lf 136905775325369)) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 138003206144036) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 1062968269382451222) (lf 7449927751) (lf 7449927751)) (lf 3293443)) (node (node (lf 1026919682631049348) (lf 7379517380278345973806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101532530700077023300) (lf 130854233006190) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104127639725) (lf 972885283463266352) (lf 139104127639725) (lf 139104127639725)) (lf 3162439)) (node (node (lf 131403384938639) (lf 738675560167014408) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1108015258624950299) (lf 16309182611) (lf 16309182611)) (lf 2007157) (lf 3359103))) (node (node (node (lf 11476787339) (lf 138551887888456) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 738675560972320788) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818524) (lf 972868788506902542) (lf 193520556818524) (lf 193520556818524)) (lf 2056435)) (node (node (lf 30238650327059) (lf 109963242962996) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223028272) (lf 891803996086911014) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 891813892295540772) (lf 1908841) (lf 1908841)) (lf 3244303)) (node (node (lf 7181033515) (lf 7084369478396991160372) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 1098986071620747332) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 130854232637520) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490135)) (node (node (lf 11879702701) (lf 1044920334828765192) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164759) (lf 972874285662470152) (lf 135804116164759) (lf 135804116164759)) (lf 1135041812513980596) (lf 138549069316126))))))
set_option maxRecDepth 524288 in
private def p31413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7360e681991e9701fc0c5426b8c32129a133c26704d60aca7a4c4911ce13d1e3a4876706660fac20e4f4586c614823dfc7cf0f7d3c9627683631e493d0e2e68cf48f6314ac26e858b0f623d063e8879709313cc62e685249e2708fc2fe4f0b89823c4a490cd2312423c2c7988d209e7f0d8c28e4f3d84c205da798c4ed06ce3cc43398d009e6312f47984f3b9e2a348279cc13d05113cde1f58251022d3cd63378d009e6712f47964f318b8e1472797c4e71ce13cb62e3851e9e570fec7114f298ba61a3c2fb49219a46349478589211a413c9e6858f258982148a791c4c1065139f673e8758924313b41b3834707f20fdc6608d2b00823c5c37a86f30e921e143dc8723124233a4790c4e504aa05a2490c4ed06ce0d1c1fb8d2b1e42340433989209e4319140ba85250372168c2ca8d270a5613742c54f0b9a2a34847858d229e2700dc7894f1f89ce05a278ec4ef1c693c6e34d8d269e173c547858d2b1e33138c7384f0b9e1633a478c82611a013c6627781769e17011478a8f0b00d93c5e0368f158022006468584c11e270db41944f11802a39c2787c1bb02cd3c363b28ef102cd3c2e37a87490ece1a7a784c02f1cad3c1e0e98e309e0b074c0ba4ed39da61c92781c11d19313c06247841a9dff348477ec48f08413bee32283fb1df3123c20f4ef7800a002c77ac23f01e13bce002800b01d93bc63c287229d373a6c3ab4eef82d23b540b382511a5606e4776c4f10d363a54775c4a50b413ba625585089dcf0cc4772ce610f393b8e0de81669dc31a3c76fc5771dbb12942fb4edb8dea399e3a48767066110361b28e668817102c21b840c9db3108419b841a9daf132c7344ed584aa3aba769c7490f4e1412768c34906c214242578d0a9d9f005c0098c369d9b138c1f683329d971e143794ec980aa01ca13cc4f700b20d1a13bc277053e09e2763c4bf0cce148a762c4bf0cd2148a761c04700ee000a760c5f7043215fa75fc02b1d7b01640394ebb8162045275cc71f1d6f1f0437f4eb587f20d1a759c007000a0442758c00502253abe26d804d02d1093e2e986530c7d092e1278297049538062378337080925060328e0082330aec15b82b91281045608c800b02293ab601881568c030b4c2318e4e8bf70e0c1dd457f8c02127c2fd457b8afe12742bd4eab89b21422754c17d03913a9e2e984cb0bf13a9606d81129d47126c24e85a09d4335ec6bf85a51af93a7e3a487a69d3b131c6fb4e9b8f9e1d7c1984e99803a06540a44e9781b603c2725c67d0cf61b32320c5d30bf918f631e84a30c811f2e1728e4a8e7f1f2c39f4e9589e21a6c31d4e93899e0caa748c183001d3a3e34d85a09ce30114738469f89ce0cc20eac1d50d3e1682746c05106653a2e126828a9d1300dc0764e8789ea129a742c7950dd939be1a98e6e9d0711b41dd4e8189ea39fe02b81748e2b01b438a8e7d8fa21bba73dc7a10e631f043984e798a0e39de0b38e758f2a1e72396c7cf0e5939be3078e6f00d939ce730876c9ce30cc4036875f1cdf1f3c3764e6d86ba0d444fa4e6b8fb21dd63e587749cd30dbc733c02d06513996253867f0bae1122307c71b0ebe05a430783329cc70db428e47d589d2147a3e4c2d105f11b8e3ea86e30dcb1e2423f46498fb2192437287c88d0f0aec343468588a21a12730c7cf0ebd397e21a844707491a1e33b86868d0b19dc3424e598cfe396272ec4af06ae0c6272dc6f90e2d39662ea84489caf036c0764e4f9c9e11fa72ac12705b203e40994e2985a238a2729c2c10a9e1a2a728c4811c9f0bf4726c78f0f221d42725c18103fa079a077c0ef000e03ca724c02b099a391e11e815c9c8b00dc19246db80061b6c36c4e4389021a5c720c7df0f0d1c163e587049c7f0bbc3504e3d89820c8a71dc4c30a4138e62d684d50a1538de25881489c6b097c0bb4e3387ee0d1a718c4ef02e9125630b84950a1138be25f851e9c5b08741594e2b842a09ca714c2bb05f9389e01b80f09c4b1f3c3ce4e2381b6045a350c67d0d41388601c800e94f3131c1ce83228f5f1f3c3d74a7794f229dc2244e1f9c361e7a70ec4cf00720c9a3aec7850eb9386e3e887149c33088c14241cf81ba0aca041c12d0105072e0e781cb0565385e22c8e0f87060e92384ce0f0e1138562c081e68dd71c2437587870901384e27c817681c303840884e11817a079a707c7e10f0d38360c081e69c1737fc2404e0989f605e2703c75b0df31f0437c47ab8f821eaa702c5d30bed1ce622c83a48dd31ba439c4e038fa21d62700c4fb02ed1dee3f0877a9bff377c3c4477f8f221dfa3bec6e50ef937f63ae87850e310b161628df29bf71d643e8879e9bf3179415f86889bef14b42bb47bb8302078a293c49b0c751496292849b0a4d1b9e37387ba9beb1f7c3e94df3830206ca6f8c67b059615cc3494def9bca0bea6f6cde505f1252615d82b912911cde3eb87369bd708546f34de9857621fa6f3c181058e0aca6f2cddf0e99378e1f0844892bf0b44167895e9bc3132c19447958f9e1c6a180c30105fd1d4e37487528daf1b5c3ca84988e571ef439547298fc21ca26efc7d70fa937763a58ddb8fc21c226ecc7e50e1f1e4438747df8fc21f7a6ebc2c7035d121617e83018fbe1f843a542ff86020a3417f4483890a108c2414dd5859e0bfa6e9c537055a11226e8c3890771) (ReplayFast.packedGroup 6 0x5c427a82f50372349c2d681f89df70fd468a84d917f20d540228f0107d60ccc3b287850f4a340427f811d19323bf41bc80371de603cc11f8d29095a3aac3238d2b1def13e479e4ecf9d9e01b275ac01500d93a7e77d8d2a9c7f123c76c4d239bf63aaa490c4c50a5a1ee634785748f631bd474f85068e3b3a7c37a47018b3e38fa37fc5b30a0d0fd66918d010cde24841a483f517f21bfc02c8d231f2632642768f2687eb348c37f83f51982018c75a8d2087eb0fd43d882551ebe34aa1facd2312420d24292870107ea33d2380c5cd1a450fd637f83f500be31bc4908d231a420d242768523095214946808ec51a521ec40218f33037634ac0b184e50ba21c743e887971f410fd64908d23069214941fa8f428917018c75a43f59242348c3808d21097a349425f8d2909521ec402186ff09da0d2456d8ad9068e38cc23783f51a5613942e881690e3a1f443cb8499091614ac22483af1a4d1c063808d20876b0ed422447018f62010c7af8d2b09ca05a438e87d10f2e24841a48d230dfe13b428e8d010e02018c660811d19323bdc7858d291a16174425b8fa08e031ec40218f5f1a5613940b487250e921ee449083491a461bfc276851d0b462b6c56c834708de0fd4245844907620ebc6378d2703761c027afcf331a413cd60318403068d3cce37f892106920fdc20e47b199d23404691866f0dfe019469184ed1a0224841a48ec51a5205dc1308d2b0ba205d40dc85250a463ccc2d18595097a349c3d88d249c8700dc19447b58f861edc3da47b388c2390a380cf890b151bfe6918f350dfe00f468a8d231f3e2fe402a805700a633046748c6f09ce1c0427484eb1a4e34ac0e283ed04aa3e72380c9210692348c68085250e0233d47d2820d1ebd1c067cf8bf91a46248468a83490a4612f469285250dfe014c637805719d20154660803d1ed606ec2738fa30f661ee43e087490ec61c7c380833502d604040524fa59a2a1bfc7cf8bf900ae33a4273805318de00f449083491a4614942d185c30b92349c69281c50a563e440b54fa38a5616a42c54fa189323e262e085c71f113e7e37f80051a2a24841a48d23069e3c8c68547a98fa21ea237fcd231e6a1bfa7cecf9502d50f061c18448877b0ef421c83c09f3704bc08946ff9a2a340437f8d209e8f00b403946ff9e8e1bfa7c1c0a30df71f3c37d4f479a4624841a48f309e731f043d946ff92420d246918cf50dfe3e4c0398c990022009c61b8f2709a613bc27484eb19d2349c69581bd1e8e3ce46604f7f832612cc1cb8f629e733ce41288f7e9e8f013c06b825502d61c743e886d91d863dba793c9210692348c7c185228dff2fe46918921069e342c7858c991e4e13bc6748cf5023a3304269804509d2349c0de81670e3e1f0437f84c106920ca40198c371e8e04bc09b8c6f00ee027a7a3c921069233d45fc834f1a16348c2608f2709de33a42748d271e16326408e8cc10652001c2698045037a059c39287490ece3d1a793cbf91a4624841a4834f1e4d3e6639681f69f2f326408e8cc09f2b1c943a4876706693e4e01480729f23162c39287490f713e3e09b81129f1b06ec0b3871f0f821bfc05180771f193d1e08983eb06693c5e05981748e831f843a082929e2b0d2403949219a46248478a8d010cde017c637805917f20194674803d1a420d9c78b8f3119e93c5e1b384ed03763c5c37987850e463c3c0b184e509c209446958d2707ee18f431f8591093e147279fc4ed1e7d3c564908d231a2a340478a866f01a23d1c6904f8d819630da7a3c05719d2014c6378cf5037600f427383731e8e05ac7c5c2511f030c441444f3b9cd2342a78acd231a0219bc6918bf9124234047c08ce91a2a139c78a8f3b19ea016c637803d000a0c341458289042a094472b84e719323e2c0b587250e921d9c7a78d2709d2170c7c1851e9f1706e40e28d2709d2170c28f820f097e0b1c1264f3b80b631bc01e8f0f0e361f3c3768f3b00d93e26693852b1a493c565fc8cc11a423c547c08d1519d200f403684e70dea1bcc3a487850ece1c8c7c3c33301fa3c7a7c2c5d30c713e0e26084bf1ea33d446854f8197f201846608005001604740768c989ef312f429685bb0af13d362488330924324845fc8d231e9a3cd47bc4f7f8196031461b8c6f00ee06ec0248f7d82d63ae40514f7b8c5209da7bcc4ed06d634047628f251a52342c039802907c632627a6cd231e6a3d327bbc0d119e93d3668a892117f2348c6808f791eee330478e8ce900e6139c0288f3901a203141288cf518de06ec7a64f779eee3de61b98d209eef01cc008802d0052009c6858c99186e035c06880c519ea31bc7bb8ce909de3b147a84f399e723aca7bbc4e700a201dc0dd8ec30dc21b7c36c87490f0a1f443b387230dfa0ccc0b58101013d3d1e27380511e8e1c927bac0a31ee73adc3b14f71887e10e42024f6f818a31ba396c72d0e353db625f85229ed717046934f3389da3c9468584b31e6634927b4c3a106553d4e0198f529ecf098c1444f6587060efa7b1c52b0aa53d8611f80ee9ebf09441444eb589da3ad2245c48b08413ad61b38eb49ebb07447184f5b808a1a7a7acc2551d9a3c7c778cef10ec93d5e24783769eab12f401983631ea70e841934f3f89823cfa7a8c3e31a5138ce27583671c653d3e26f83309e9b05ac733ce670e49)) (q (ReplayFast.packedGroup 6 0x97c144828702e205dc1818309046213d40eb42639cee3404392875f0c8a0fd468a84d90a7a3bbc1fd826319d218f475a8f1a8e4b1d7c32283f51a2a136429e8cc10eca326406b8d011a421c941a68d0b1dae34a43238d2b1dde33a406280cb18de30dc00d8ec301a21b7c67a87850e4639a2392c53d1eee33043b28c991a4239dc68080d70ebe0fd429e872519d2378c77787611a561f4432386d91a523b5c6858023018a032c6378ec3186d1d9677d875f0c8a1d941a48efe8ecb33047818ce90e4a39dc69047259a2a0fd43af864509b23e2c3a487251e3e03f419987650f0a1e947094f038ebe3404322853d1dde3d7c6954e2589b23c0c7128eaa8ebf348468086710a7a03443af4ee7898e3d4a3afc3f519ea14f468a8ee7069a342c01683491cee136420e83eb0652131c69285b30a0a1e743e7875f06693b9e73b83f51a2a1364773471b89b23aac3ce87cf0e361d7c7c34deb85ce37aa774c0571d0213d40ec81dd1dd13abe11180f09bc714f47778d2b00ae0fd468a84d906663b341f58cc104be05dc0b884f51bc6349a734c3f51d5e09447344eef80ae3bda709c3f509b23ad42838d270b46384c7774f058e921c9277ac53d00520fd402a80db1dea34a43238d2b04c63caa781c71b0ebe05a479b83329df733d4068853c9dd305dc12d82b29cef14f41fa84a9095e3cea71cce39037a39da734c53d02ce06f46938e95093e39a2772c38307513b8623785fa9da3031429e4ecf89e23e7a75ac1bd0b5a39e2733c02d06de3b22711c52d1ba1384e1fa84d91ccd075e15981d70779378e0dc8115025e02bc6378f4f0ec63adc0524bf99cea14223dcc26f1c251e9e331841a8f473b942834797887e103a3b9c1b901451d660dc8115025e0292399c2610cbe0a22390c0f70141194e1c183b8847305dc0ba825b039503ce11c80f28a7b2fe41fa81cd06b6342c69083551a2a0d243998cf515b62b6432980371c8a0ca4254849f0936131c2658d251a521d641f583f707f234ac66084d70a7a191c2e886170f861edc39087a31d5e141467485a500ca3c1469347599bc61062329cd0117f20fd40e68d2106aa34541a4865307f21bd63388ef88ca73e5c5fc45298f1212563eb8772849f194c77d41cd839a3482117c4f904c2093a0e6c73319ea2fe41fa81cd045e0fac1fb83f91a56330402085290a7a12543a486f5019e3b3a29ec25104aa2504674452987ea2fe411781cd07ee34ac1fc8cc11a02191c694811d1ec2326224ac4d7092908be0e68bf91a023d0c68081cd17f20fd47708cc10a523e847d18d2b09ae14f411746f3838a059a29ec06307ea388c128825f19d205a439287490f4e3ba2294c1cd1dc233040318d0117f20fd437786f50de63ad43e887490f0a33a43cb87590f4e1c8c26d816904a2388c08b8c99000e00547818d2b0a52142476884a9095e0ca4685452987ea181c3238d290a52342c1b08de08a530fd425783190932141c1c685290b4614f469284c50f713c0e0318e23193213dc79a824f06c23d42770cd01039a0fd47708ce909b63e8c6958ed50e4a1d243d38fa11dd3142476884ad1a5219ac20e4ee197f234040e6873319ea2b6c56c806509f625040ba811d04b6072c64c823901dd3ad637a87490f4e34040e6873319ea0fd456d8ad900ca13ec1a3894102ea0d84130825b03a6072c6858d2b1a4e12bc26b85071da2168c2d286450c8e349469484c5034a3b820e6cbf907ea345426c80451eb60fac19987650ebe1e143e787a50dda073475584af1a163ba476741cd97f234540228d0107ea13647ad83eb06661d7c3e786ed0eca1e143d287230e6633d432281cd07f634ac7938d29061e3ea4674816904a20a1411f822f9d6a32620e6c64517f234540228d0107ea13647ad83eb06661d943c287a50e6633d466081cd1a563c9c694830f051608fc78141cd998219145fc8d15008a34041fa84d91eb60fac19987650f0a1e94391873319ea2b6c56c8f9d19d205a4128811d19320c34142823f045e08e469484ad0a0e168c2478eef0da2349c34e8fa50b4a0acc6378d250a6207327cec73319ea098427c817702e601740e983bc9eb734547d08fa719d23e745fc80451eb61d943c287a51f5a3b3a7adcf5b17f13eb61fa8eab095e342c774c0331dd13eae1288e671e3d3e767ce8d149f4f34047d38cc10e6633d412f80611c6a05c427a81d107793ea612f82889f4f3e8c6958d151a022fe402283f51d9a1d943c287a51e4e34a43358f009dcf3b9c7554fa59e9e07147864fa39a02197c7804fa18c8a3c0276dc4d91db53e7e34d86389dd30fd426c8eab1dd212a47b48d249e5313147944f9d97f2011437a87491f171d9c1fa87c589b20cc224ac7a70f8a12527c4c4930a0d1cce69087330ce234027b5c4fb09e633a47718d269bc711641a3800b070611b46f14f5f87ea191c694823f1c7f0c4414547339a4238fc3994f43808601046748cc11e7b097c4a04f3389b63c3a789c4af09aa16b428347339a422fe41fa8d1506aa1ccc680865f0cd634ac6948f131e4d1cce5fc8d15008a0fd41aa84d90e6633a46808f0107d60ccc3b287850e463e2c78f4f27895a191c7554f13808a0fd41aa84d91dcd3bee2e984cb1e251cce68a8bf9008a0fd41aa84d91a023c041f583330eca1e143998efb1982018412f81770512) (ReplayFast.packedGroup 6 0x32f268fc1d71a4e347c6384d279a4e00b469ac05700e5347e0eb8d2700aa340c7af8dd31986130402380d1019633dc61c80771ed6347c6758d3509ce06ec1f680a31ee60cd268fc4c11ed6011c67381bb1ec2347c12ac2551ef93dae275865d0a453d8626984e50a46197468f4f5f9a4e3af60168ebc9ebb12a41934e099972012465f8e0919753d6e2e0851c8ca313ac3288f849eb3124418c40039d6e000a65eccc506ae32f274dc01f1cde136474d4f539852331465f8cbd09b2012c00f8e9b1cdd3d463a3875a9a4f349c02c87d71a1a0d5c696450d8f3a142e28684910a153d3e69083ce9e9b131c7724f3b80b21f5a794c47902753b0e1c38082987b2b5456b84488dc333141a88cbe80ab075c02a8ec9000e004401680270dc23b0c0898117025e094479480d1187a3cec56c8c689e773ad46324c3d80963c9c79d87b909de05d40dc80a50dfa3adc7018763066212442718d13187a3d0e1c883189e77012c6168ce51e3a01dc0508f378dfa3adc70187631e6b3d3418c4f299d92001c02a81130dc21f5c09f8f289e6712f4795c5bb0a413ca620c8d169d87015437087d71d9200b40eb8e991a4d37c6636834b18d51b866f881d71d92001c01680271d86004402a86e118e631b46118c6b072239bc3ab875b1cc21d1c34f83cf18ca384e2db85ab18ce34ac63b46e180aa3b24003811704a2044c0978df103ae00b40138ec300520ef423b80d10bf6384c3dc825f09ea05d40dc8cff00961b8405284d91d6e1d8c1984f2780961a7c3b18eb70142029403b81bb185d384e709891b1d6a3c726f8c1d71d92001c01680271d8601541a387e11de2134c089812f08ee03441df83831be2308c6358f1f8722246a6f8cdf112363ae478e4ec380aa3b4c7818e6900ee0d1c3f084d31da201240898117025e094406880a11d863adc0dd871f02d53c76616839119c93c6e6fd8ef49e2f39d477a4f0d99fa0e446184e699cd234641ab8d089e0730ec1ab8c329be3319c6718cfb185e01246f84eff87160efa77dc0491e653be626d81669deb12bc2834ef189e60d1a76fcc7306a231b276bccf306a233e2769cc7306ae31aa768cced06ae3392761ccf906ae33c275cc0490376059c75c80a49d7716dc2d78d389d6b1a7c74fcef119813a66247866d083d3a4e25e851c9cef06ec03b84e71bc5384e6368c3500ee339c67981bb0092384c05180db1d6e045c38f825102c539be1c88e5c9cd30d441a58d0e9cc7012c7044c9d9e1a1a7a370cc731a7a30ec64e804b09c601dc00d83310ec61d9c75b80a1025e044c06a86e09ca7131c1934e398b6e16d469b4e35886e10fc1dd4e1399e631b46738c97186a06ec024801b00ee028c37e8eb70e3e058c128811701aa1b6a704c69f09ce06ec7864df984a2190a6f8c077038a378e0518eb902cd374e68b83511a5934ae0e98d2989ea05d2693cd17069634323e8c42d0fa13496322841e9a4333cc2db8d189a2b11b42fd4d0b84a204523f0c4fb068d1f5e27683468fa310c41dd47cf89ca39ba3e1c4db1d691f0626d8e388f7b00e474947b78d02374a3cdc03f1e651e662d48f7e8f23010c787478f80a23d623c2c6471b0107562e281d48f0719dc72947818982398a09ac12702691a3633b868c8267049c0994131824e04c234cc6790d311a5633c86948eef19dc6fc46898cee1a22345c6770d151a5e33c86968eab193c79447118eaa1c42383c7550e0d1dc63c8878e8e931e443bb46e18e921b821c0c78507011b7e3c286de8ed31ef43b446dd8fae1b723a1c7e10e851cee3f0873a84271edc109476b8f6e1f0a3a3c7c10ee11bde3e886f68dab1f3c36a44998f3612623a2c799093110ae3c1842a8e871e0421543818ed60e02149c74705251cd63a282928dbb1d0c14942138e6a084a001c6dd00051b5636a80028dbf1b7c00146e18dc2000a680c68f098a3b7a67ac4a50aed33a60258f4e9983014478f4c99896a3a6234fc0510d3d31be0308e34986f13bc71d40e5825603922eec67f0bb914de3408536827704a409d46938cf61a4a3dcc0610f711c0623a870095b713dc79a4ad980c23c723b2c05d1eb914f60328e0887eb11746f84309854e0a8413941d78a7a0c2468a81d700963dba184c53d06120fd43228d2106d224821fac30907ea3cf4680475f8df61d5a1fac53d07ea0da469043f599d20fd426d853d061201546908e7707f20d1c3af8ebb09e6031c1288d270eca33d2490c3f91df1029e053800e8ecb06f42d68ed302c91d7e29e830900aa0d1c2798d2707ea136c63780d1009233d42d68ed31ed506de26d8bf902d106c60d88299036d1c9621883be8db316542e743098a7a0c2402b8cc11a421c940eb84fb06d205d47c98073037202cc64c8011004e31bc06b8c3700ee028c37e87d10db23b0a392c53d0612015c660804f008e345463786ff89f63c5a184ccc10a7a33a40688cf51da20c24637460f8b4a140a184c3f50a7a013426d8f8c860701dc051426389ae2fe476a41d78a7a0fd468a875f0e4a075c1a4834d1a42342c76b8d290c8e3a7a0ebcd210a7a3ddc392875f1a023bd464c8e7707ea345426c853d04c634ac3238d291dae342c01181d719d23ad43078d270f9e1d5c3ce83190dfe141c1c68d250b462482118c52d0ae9075e392875f1a0214f41fa86471a5201543228adb15b2))) (q (q (ReplayFast.packedGroup 6 0x32c06887728f4f012c1a484d906621d8c75b80cb01a233dc61c8077198a028c69881b91d011dce2db8cbf185e3a0403b87728a6314c4616475f83ae31e402a83490f46330c1b78ce31a1e012c3af876f019630ea3b7c01f07220f3c3b7876d1c06398479a475f83ae31e402a8349014a015c3d18cc306de338c67c8d0f00963aec27a848f019605d461d81b900ee007c1c880a30ebe0c6425b87a71a75338e02584d906621d8c3a38ce319ca0f3a673c49318d933960658f0c99c716dc6774cc7898e3da2661ccc31a5933160258ce9037e3dd2661c7a300aa012c05280570692136419887631d6e330c27a80cb02ea06e405180771861330e19683bc997f16dc2d58cfa98f31e8c19680a500ae34ac1de4c3389f205d23d1c0a500aa0d240eb8c3306d21e8c3b380cb186a0fb41c8875b0e8e3d3c02b8d2b019a347461a85ab083d30ce68b805503ae02946198057019613ec79e817503721e8c3b38c39198601dc1f680471f061d5a619ccff014a250402b84fb02ea0b9c0dc805506ca03441a481d700e2032c6198ae315c2343c67c8c3b003e0e4437e8d3718f20ebc0ec85990b3e1654041800f04360acc18586910d9e11ec70b83cd0aea1dbc2548e03063131e669c8ebb079e1dbc3b68e030f5e0c6424984910b1530ce02a834903ae31e42db8cfd1e1a30cc6184c7999e230bc03b83ed003e0e4465f41898312129a21bc437087e0efa3acc25f0eb205c263bce73066131d621e8447077531b60df858a98d312842ba4c6788ee04ea632c535185b01f40c547678ece34641b98d168ecf0da41b58d2c883f0fb41c88c9a814b029463281d700aa03443b38c6d18ce0d246168c6918e60dc4635869f0ec61d1c1e78391083d31a61a48c2d0d3e3ad473082510f3a142c63486451f0130b62db85b50b5e31cc63a8c77192a19bc634476798ce0d241b5836518e631ac26d85b71dea1e7c70183ed083f032c61140a581a201541a481d7083e012c0528ce319d60dcc1b78ced19ca13642db84af06621d8c73087470f3a0f4c281847b02d7191420d40a580aa0d2420f869f0ece3c143b18eb709ce012c19680d118f206ec052816b185a03e47044c7981a233bc63c8cf699770e341954c2d9976029220fc0d100aa0d240eb841f19c6339c1b5836519da032c67285b71e3a30b4619c3cf1ea20fb237ec4b300ee007c0c9808b1c0e0c6220fc1d700aa03446198cc506e234246798349083e06ec02486fc998b33cc1a48d191a42344c77d87950f3a3bd43d14c3386920dac1b280cb0092331466384db0b6e3bec693879500ee1e7477a8c32998f06ec0248d0f18761bf603b801f0722028c37e8e03063212446934cc599e230bc1c88077003e33e41f68cbf8eb61be40444cbd88f6050a65dc12f1a1605aa64ac4e9097a16ec28f401b9c06012c64a8c3301ae01dc00d86da99730e3c72e4c9b9ea20f3a3d1cc9b06d21e8a64dcd1706ca343264bc383074531ee17582b298f319c4780401b87da006c64a4c618cca0a2a62ec4ab0b62140a06ac4c70655028603b83ed003e1d5c37d86d5014203547cd4263895e098a3d1c36f1a111bd677d85b71e2d0cd619885ab0f4509562e9864f1d9d03de3ce8e610d3d01560eb805504aa03dc02b87e1066a31846368073005a009c0148c6b1846317463d8c7309de1bd476383e318f131ee0278e9a923b11ec1c683d4866b03dc02b833500e600b40148e990deb13bc6868d031d8a326c1f18d328a1b3cdc051433581ee015c3f0825500aa075c19a804700e6004401680270052143448e86f51a1a34b426c83310ec2380c1f68c38923b34146188e9b19f91b8667c8cf11d3630ba286c0471a32342461a8c9707da01dc06b86d50ead0fb600f8e6e866b015c3f08073005a009c7a940f781ee0154630825507d903de12a805501ee0fb465c40f78a1a012c0eb805504aa0cd40688f3b09ce1a7c3b087630ece1d1c782891d01963c9c07c80f7077a05ac27481bb013a30bc36d801f19e213043708521071a30a62d183ce923b1a7c3b18eb7009632ec0dd80a300ee032c614450d866a3cec67380d119e606ec02a8cbf008e075c12a8cff019630d403b8cbd01461bec3b683cf0b46121e3378524883f032c61a433584aa01540eb833518c23194639804d09b6034463385b7123a121c07e813f02d231c420f87950c8a143219ac25500aa0cd406883ed1c1124161e78507071a3d7219ac25500aa075c02c8ef1068e134c19a83ed87da0f44243c91d01f622a21f6c91d01fa24121e8c47705d204ea19accc51972331c02481c50b56059c38f87951e721e747c4858a84ab075c12a833518ca015c3f08f471be10cd602a825518c2347c0eb804d090e3cec6368df109ce1304370838d1cd219cc7b5841f0a4a31ec23d85a307da0cd473983d09cd3095463444879dbe3af476942559a3e3a6412a80570fc2347c0eb8e69005a1064243832484ab347c74c82548007000c0514cbd871a0e4468486e1805a130419342798cda3cc212ac25503ae32f468981d700aa1b8402380cb01a209e476b8dd380ee349a689c4db09ce346265ecce706a233b2243c4870bf509e661d83511869095602a81d700b209e43eb8ef1068e134c65e804700e600b40138ed11e0601dc6e981c504aa34f41ab8d129ba734e41ab8d109a4f06ec6f14cbd9e8e) (ReplayFast.packedGroup 6 0x354c6da8dbf0b5605ac6d48dc91d770fe41b087e09d6b34cc1b78c2104f2316c740c01300d9391e699836f184209e462d8013008201b46ca8e811a7e01d46e586ef1c0609e462d8dbf07da36a401c836f1842373469980411a7212b46e784a91c8d3abe01a8243197d3a662678e989d3736547238dce9d3300e41944e8186de30840208d3304f2316c6e680751b9612c469c8dbe9cf71e9473bcecb00d934e600984d50b561ec63d8806c9a6701d46e58d1d86de1ebc610427980ea372c1b78c2104f21ebe1ae8dbe864f0e3418c427980ea372c13c8d3f0962373426a87af064e3b2c3d28ce98a0e339e2d58dbe8f5f0dbc610803f0182324a193c32706de01b46104279864e0dbc61080c1192600fc03680c11926373403a8dcb09aa1bb476582790f5e1e946b985ad19ce141a09bc36f1842047409b427986de308401f803100ea372c6e686ed0f2a09e46a98cbb838a3be219ac19b05650c9e6df80751b9600441b78c21002e34fc00c8da9002a32dc19a8dcf095a0c9c6da8dcd09aa16ac28387a10e8e0f3c1c68e1d06c23722616c0db0deb08ec0754335899e090c195809502bd0c9e6e680751b9613541b78c21008a0cc473887630022005c00c87471a7e36a42678dbf0b5632ec1e7427997ca2f840e5c1cb1b29028e26a833480eb0dbc61080a31b6a08e46e680a31b6a09e46b980750eb2354a03ac3271b5237340518db509be0dbc610807517ca2f8402e86f5120b34fc00b8e708deb00e448243b5806e3782193cdcd014636d426f836f1842006473840a386de30840518041008630b467040a39a6636fc1b78c21064e028c0088017003234fc6d484c306c60ca2193c36f18420d6437a8dc8814709e46b98dcd1b7e16bc1b78c2100da1bbc3788e030e8e0c9c0518c5a864f0c9c01a80371a7e381c6d44327879e0e341c88da909820c9a1d8c3b107691e462708ee28147030403ac2791ae637341b78c21192600fc0df8d951ce634743ca8e610df61e446a984ef014601d403b8c5b19d236d4032894102ea09740f381811cee00bc04c838d1b7e16bc69c806d079e1d1c3784e77992636541b78c211b9a09e46b98d1d0f2a1e446a98ad91a2534766ca8e7306de308401f86ed1a3a01b2681c36f1a063082739c36f1842004400b80151a7e32dc737c4c31c2708ec0ae4ce999f233a23c8c4e10f21382625f86610a3934ee1c68d2789760c623b2c4e10026349a13ccdc904f234ec69f8dbf06920dbc61080cf18b6004c3b28dcd00da1bbc7018e071cde36a2703c4bb1e8534ee1b78c21019e316c68e8e071b7e38246d48d1d1a76130c1b78c21019e316c0098765072201b4377820b1c06147c18c84b70cc2373a704cd1d1a76130c0678c5b1b9a0dbc6108e091c2639be1b18db51cd3137c6f84e1384161482704cd1d019e316c1b78c211c0f134c2768db51be3004c73840e1842a03826e9c3850a6d34f610a82749a77130c0ad8035196e00e46d481591b2a08f4685476586de3084021803f1aa61d946494137826e338269cc36f18420d241ac8da900663c8a69bc4c11b5134ce6878cb69a5313840218d27838a348e0368d219d0a059a68fc4df1ce134766828d949a3337243398d949a2733c46704d1189da19cc1b385229a1f0dbc610811d19c2122c6e44d0b87c6373a682c36f184237243398d051a1308e46da4d0586de30847928da91a070d646df4cff86de308408e8d95047632da193c363064d33f627d817499f7033c6b94cf986de308411cc3531b7d072e0d381a102b63ab424d849d045a08e40e5800902e6062c12e82b299e3047465b41a7846e069a1b7c0cb06dd33ae2db83510a0d0dbe6df8c5b1b9203446b98cf119d601cc1a4836906de0dcc6da8da91b9616dc26c816a99d7316c0688d73005a00ac6d48d3f0362063c6754cf181a235cc01e805900ae014c6da8d531cee324a676c747079d33ae1c883a711bd339618c8dfb0a0d338e0248dd2998700740c78148997f13340ae4c7983ee39ec2854c73805601ca638c2c71be531b604a83a698d700ac78a4c3b8986056a617ce1b0f3e141a616cd5315b236520d3c1a702ad308e2748f5a920b13bc261817702ea05746f5815a8f4f133c0ae47a3854206ca3b9c4cf02b51d9e0d0815a8ec3052c69f475f831a068471b8d3e8e7b11bc7b246f59e1636a236ec46f08090eb60128eaf0295096626d86f4844b1bbc3768e1b0f2a052c0a4816702d20af4112817d05ae1b7439e8258874f0e9c21883ac8eb3139c02881bd19391b862b585ce8bb312bc69183ec8a1b383c1c1842d0771138e26c835106621d8c73087470f3a24121e9c0db014e3a921b8c1df1a5105ae78d83ec81e70ba413a40a587be17640724055844603ba00dc01b18e2006c02a836f18d60dcc63981d7014a0d2402b80cb18460e441f6875b0e8e384c1e7401b814a006c02b80cb09de05d40dc805506e20dcc1a481d701e6012c6868c3900ee0e4400f850c81e7006c02a84ff0ecd006e052805506921e8c196804b0ebe3bbc065801b1a7a30ec271807706621d8c75b80a303723a041de401b83ae1e8c0258055069213641988e610f3a1d8c79c87471d6e1d843af80a500ae032c19687590f4e0dbc7a9877307a611ec63c86e1003605ac281401b89b2032c24984af18da2b4c568801b1a223ba401480f28ee7)) (q (ReplayFast.packedGroup 6 0x1cd615381ae8e4f11542f186888e37153c44c46f78c2a1a522e1c2db090f183434a43ad8efe1f921b8c0371ca50dbe01a8156861b03d4301827485af130c0ac42878976330a11cc4c3044b00ac0ad41dd86d63cea0e5c4c11e89070e273816683831c5466140dd802e1c54110408989b6010c77c81c102d101d60448075076e03720e0c21105ae07243958734826f136c25885b70a0d03766da8075011202846a984e7026e0dbc61080dd120904de0448075076e33e46da40dd811201d41b78c2101ba0edc68440dd80ea022406e83b71b6903761b78c2101ba32dc00a8075011202847978d5281bb03746e580351cde365206ecd9500ea02240508d5309ce0dbc61080dd04763c4465b40dd8112070467080dd196e04dc6708075011202846a984e706de308402181cb02ba3eac75940dd81ba0dbc6108075011202846a98043006a036c630815d02ae12a4712800f1d22191403d81b3061e0a2a0e0c36f184201d404480a11aa6010c08e8cb7006a070206ec36f184201d404480a11aa6010c002805f00b636d467080dd1b960d546ca8cff03830574254871b0c8a38fa06ec08900b6338400284c319fe0572050c05d06e102266ca81c106de3084649803f011236a400c806d1d961e94376879501ba354c0e18f0f02d235cc12881dd1b9612bc284864501420c3414240a19b2a07041b78c21192600fc0448da9003201b43778e1b0142088c11d876083bb03746a9836f1842324c01f81c1011236a400c806d0dda1e540e1816904a236543778e1b01420c1c3378d3f050e12ec111814a838736540e0836f1842324c01f80891b52006403686ef1c36028406e8d530922136c6e583071a7e052c11181c30cde0a1a0e1c49106de30840448da900320704649803f00da1bbc70d8d95014203746a984db1b960c1c69f8149031a134c376879500ea09440b181b9037635cc2e1820f1a660a0428f41c18112340c6d44089814203746a9836f1842324c01f8bdf17c602246e48f0b1b96077469f80170472065e258801709b600fc37786ed1c361e5471b814b0f363be40b48211057a07040e187410e4e065a0eec0dd1aa6028401b8dc90112316c64984cf1a6e0ca46da83491cc633ea044c1dd1b96028401b822506de30846498077002600fc192838d01121bbc11c408986de308400986f70111089606e8d5306de308464983491d361bb47308dc906c20eb20eec1dd0143365465b80a11b91069e70c814a81430dbc610811d1926069c6e584871ae60dbc6108015007e03746a98d1d00da1bb43ca84db02d23c446da8dbf00ea09443778e1b17be2f8c670806307f2045c778800706c236a405084af18b608941f1875f1a7e373c266815a890f03746a9836f18420054649803f1df61c8c76582398f5e01b20d3c36f1842005406e8d53192600fc6878db509ce069c6b98f0f0e463b2c11c806c834f0dbc6108d0f1b6a0054649803f19f201b468280750b861bb473080dd1aa6069c1d6c69f1b69069e6e4867306ce149206ec36f184203746e58d9515b2338467880dd1b96365418381a71a7d0c1e01a8e6e83bb3c2c6e441a781ba372c6ca8e73034e0dbc6108c93007e077438c8ecb00da0d2424341dd80ea069c06e8dcb1b2a07746e784b91ce6015602a814a83bb12fc33487d48397133c2668d0b1b51037603a84f501ba31bc6ca40dd86de30846898d1d06de30840e58d73192601d427a803f17ca2f8406e806101b605d40bb81dd03b209941598c611a7e005c258830700da1bbc70d83ad029636a41118e2698c300d41208e9681bb34741b78c21192600fc67080dd01de373c25682231d6a1bbc70d8e4702963182723c36f1c8e308275ac36f184201b4723c01718c333fc69f40dd81ba08fc6ca40dd9926072c6b98eaf1a7e0c1c06e80f0860f0dbc610802f006e316c6d4822106b61c647658e9a81bb01d427a8be517c2002c06e817502ee07740ec8275056608fc1838c609b9b00cc1924d3786c20ca212dc4cb065508862588cc2834f324c03a81a70b82372a0d3c36f1842168c03a84f5007e2f945f08d9504b605cc4a0817703ba07646da800b000a097469f81a7056608b4110849f02b9096e6ca85a300ea165412d43358e6207da0d3c36f184200fc12e8d3f034e34dc62d425d89b20d546e6425b84b6097403a84f506de308401f8175001200140328db506aa136419a8d3f1b9b005c68cc4b10f610cd65f28be11a3234dc62d81a7066934de26c836f18420d546f84d1982ae056c11b849d19d3062c15942798a6a062a0e5c07503a613d464982791b963c1c2e180651b6a33a40e586ef1c3634cc68c87d49a6701d42e1836f184212a42618d3f002e05240c68d95061e083a674c36f18420d241a78d370a4109e6649836f184209e43d781cb86de308401f8e9b18b6072c69f8ce7802e01b20e5cbe517c200c40e5427986de3084649803f06de30843768e6100ea074c27a817500ca36d41aa87c480eb373403a8dcb1a66339c69f82790962135467442799c8e3384699827918b6373403a8dcb09aa0dbc61087a51d963ad275ec4b109aa16b46178cc29d37004c01f806c99cf01d46e58dcd19ce3af476587a51a66373403a8dcb09aa3bd42838da9095212b401c8e9a9d7b391c6708d3304f2316c6e680751b9613541b78c211d6b3ad401e8043008a) (q (ReplayFast.packedGroup 6 0x39cc5ad4ac1850e1c643ae8ac11c0e2ea2560c35917511e0651f8011007200b401b8ed115ca280c54e878117322eec08e8ac11dbe2f1c71b87130f2a04ac0948eb302262d6c12883f904be2e446608b0e9dbf004408e8ac109162e44022806d06a62ea25ccc6ef1c3605242548447086a0ea41914781805a280c01c8ae500221e043778e1b04422f1c1b68bba8f030d24036804517760d845c8409d9da60a6c15681b3013a1e045cc8f0d086a00b422383ab1dbe064c782802d16dd3c36769809d0f023c3476f4f1180ee022a786c19305360ab40d98447086a0ea44fb8e1f872a209a5ccc29b055a06cc769809d0f023b7c0c98011088e10d478883a913ee16d41ca894d01a62e6478689ef1c3e25141db89f306a217044ff4e1f896a0db41b089ff13e613646758e1f19312e660c983950b6a12cc793834917313c9e4a283b7069627ca788cedf088e10d401683ab005a064c7934edf8022274c016802b005228ac7688a1b1dbe28ec2748f11146e0dcc7634f11942a3c445154f31897e199c28e4edf9c6e1c643ae8cb914652e6664d83188f031e045cc8a2f00d22ec404e4b998f023b4c5cc835314652e66008804500da1bbc7018e1b1dbe286c25a8b989dbf0044095812d1c4228ac2598edf06312e66768814914351ec602285b309560d5426c87b08f0301a404e878117320e5475acb8717630edc0694b99888e10d41d4829b055a06cc75a495186ba0edc5c64781888e10d41d4878103263b4c14d82ad0366209c02283951dbe2e9401c85b304ba075a3c0c193013a3b4c008829b055a06cc1548f31028a12d479b8781008a07041a7835316d62ec401b824d152a089c40f47819e6e13a403480d3076e170421a829b0d26064c15681b317322e2c3368447086a1e041d58b67072e253c2f189509e6f12d466187170df2064c0088f37011600040e08349097e01a406983b71e72199c6114f3997160d4c5d04f37896a00441ca8edf1e6e0d241b181c1008a2e1a79bc38d1c793cd673e806c9e63064c04e829b055a06cc79885c111c216d40eb4f3183260a6c15681b3088e04ac21a812d1c420eac793cedf11bd1bf61cb86fc9e3b01a406947ad8f5a1d7418c409d855a0a8c04e8f1b8166079a788c3e3148d3c367868039005a277a786c9ef00562b4269ccab3168e22ce12f8eb2822304ac094811d159e2aa412f8110813b3b4c14d82ad036634e4768809d0b5222cc78689df1e221cb45634f119a720a6c15681b31da602742d48ed11e213c5e2318dac9e233c444704f0d9e1a0a6c15681b31da634e404e852b1da216a425a8c990e2e1eac2a983950e6207dc0de8b03088e10f467e83b89e1b0a6c15681b31da634e404e85a91da23c3278aca15023a2862786c29b055a06cc78688e11e22287a459c29b055a06cc7698d39013a3b444598a1b096a00b42d4852b00223c540a448b3886a111c769802d07560a6c15681b31a7202742d4852b1da222cc25a8c991e2b1c5c3d58edf0aa524fe0df81f6916700b47828ad0813b3b44223843514862ba404e8a07005a22ca04eca430022111c21a8c990e2e1be404e8aa1006e22ce1d58f0516f502765218447086a0ea45d68395088e04ac21e8435088604a449f88b30116027453b811d177e2b0c1dc83f91f1d34e614d82ad0366111c0958435025a38841d58d3916f6290c1cb8eb58326209a69cc435088e04b40958e2107563b4c015801105360ab40d98eb50b52064c69c839709661e6449f894d0f5a06f43ae83191e22278c1ac8b029e2305d427785ce9a73064c4f78f0d15f605d427d84ef16ce2dcc0228355095634e45b54f0d837a2362396c1bd09c2010c0fb872d02cd3c1e1fb82749e0b0e5c4134ed19e0a3b4451f4f05831e064c5724f039e0606fc0dd8b129e07111c21e843508862954780c1bd14ed3bae57d81bb14bd3ba6742806c9dc70b4c17d4edf9dbe0e541c78a2a9dbf28cc1cb8b6a9daf13647384c2f985e38da769c12b025a003a768c19114353ad6096812b1c4228ac01a8a1507c6291c2668e73144d3a5e07d81309ce708f40ac4e6f8ab2158c2534e6b88a237bc34545338d0214cc2244e63820a042c0074e47830e079a71fc5ef0bea129a713c461090e390423f49ad88be11844d6448785b6121a712c43f087210226d6c1351b3f1c2423f43c38fbe376c1708da9026a160404d83c28f2f11bc3cb83c2982f367c60b834f1b593856056834307791a3622a85e90d1a39ac0f4c3d907c907960f482a103c937b60598595040e079a3c1c44f1c161e0a6e7c60304e5372e22887769b930f740724dbf868617ea6dac05d02e11f664a083bc8eeb1dd43ec4da985c211a434b4d958716020a6b9c4c902b5354e2518eea9a7f115c3454d3781363852699cadb0779121e23084869a3b115c3c14d13852208aa687c59501660efa3bac77507c9342e1c580a9010534262b2855b094d2f8e2328be29a0b0b5434a43f1857e17a434443ad875a0fc267dc09119f5340e0c081ff0166167c17781e699ff161434b4cfb811a003a67cc215049133c621c83a899c3131c1944cb79bda1a22649c60301ea09da630c4690b85316e17c8c219bca1a2a0b9c4f502e52f963ef869697c7182c34a4be18682129a5efc05d001d24162b5809503651ebe11f857e8eff0b8434a87619bb204d23afcddf0eed) (ReplayFast.packedGroup 6 0x2c0c5898ac70b5e063c2e38946904b004c03686ed0f2a04b40958e210f222ba40c78824978f037402a8a3b13fe2e945858bc717622f2a5e3c043002604ac09685af037a1e4438f87230e623b2c0fb806d031e0d645708e2116e52ea64598abe961f287c5898aff161e29525c8c013003228aa5c5ce5b01152b965c5834f16dd2b0600b8013143507ee1a481fb069e2e345c5815989d205620fdc34916e613a428e866d16dd037600081fb01ba0d2402a812b025a29cc2638e211582274c4ef89f7031e007411083510e2e27cc37c83b713ae3c441c68322958303740fd835d06aa3ad20fdc0dd025604b40fd8e2114e729cc1ad835d16d529ce4fb835713dd07ee06e8055025229cc4e98a0713be16b40c782210e2e27ec39881fb05ea123c0a14a73825604b41ad835d06aa2dac5d08a33175a075c5c385ad031e088438b873103ee06f45818ebb001e2aec01b811d15290cce5df8f1316dd037602a8ac101ba28dc51985b715ca2f1c50d84b1002e2ea476587a50a0e13545d88a4281bb015456084ff025604b400980dd1c4229cc76883790b6e2e845c38b6b09b20114257848f00da1bb47658e610f4a0ccc75583eb1a4929ce5d88447086a04b409580dd1c420e9402a8ac114e613fc5c885b717ae2dbc1be839113692f5e02a8ac101ba2e442db8cc4972304b40958e2117422eb45b585ad17b5037602a8ac11722037473d8bd71d8d39ee02a8ac1172203745398add03ae16dc73d8ae909aa05ac5688361123d39ee02a8ac117222ec406e4a7380aa2b0400085a314e6004c73d8ed11dae0376223843d086a110c61e80dd1d7a010c01f8b9515fe02845314f0596ce09745684ed1802613fc223812b086a04b471083a506f23b4476fced716cd3b460098f1f170e13640228b989cf72b04000805514e613fc223812b086a04b473d8ba11d8e2b747108b6f074a0df478f4ec781ba3af401f8bbf076e29aa73dc00100aa2b04539812917ae39ec247814306222b3a73dc00100aa2b0453985bd0b463316095812d1c42003c01a8bdb151a2ace0aa811d15652f6e662879f1c062f6c1f6811d02aa2aea662cf13083e2eb25edc12b025a38840078035152a0fb45464bd781ba3af401f804102aa2b0c1db8a4e94e7168c51b8ae5178e286c258801717523b2c3d28bd70a0e28ac26a84d706c2290c53983f71de12f5e78985bd14852ea6036804117512f1e572812b025a003c01a8a15023a2ea60aa8a1895cb04ac0968a2f15ca13640228e21145600645ccce7b1de92e460098ed695cb286c517825d808a0972560cae5140e01542d68ac113de274c20f89f696ef111c21e83b8966f01443e14b0f80ee3312572c0010b7a2b044f789d309fe0154223843513ee0e942db8391136a2ec41bc4ac193a6015400082ad02560a6c0968e21035a277c0c78ebd140e14b42de8ac0845f0fdc1174ac1898e04ac096857913ee16dc4a38a7b863a003a539ca4b15e2037475e8045007e2fa45ce83b714f50cce0228332813b14b47434055813a2ccc769805514e6279c1ae8b2a94e700b4591835716550556095812907f2044a02aced31446111c21a8055005a2c8c59583a50755015604e8b331da62abc0aa8011165e00044f38a7300da015458f4aaf895e12c45918039159501563778e1b155e2d0c32f8ac11646015401a8a8707c62cfc2e9823d0bf901560088acb00aa00ea560c011007200dc5658a870296088c1138641167d2abe76587a509ae141c28485a30c8a191c59f868f055a0a6c680857f153b053c0d64a73825604a4022804300822c9c57a8aaf07f2046c12f8b1e82ab3b4c008809d1446000425484c7099213145918a7300762ccc4f3835b1596055438c805482ab1d740aa4a73967e2c8c01483e3150d28fe247831102850dce1f6875b0e8e0e441ab83ce813b04ac096809d001d05567038b2a813b2cbc1b989e702aa2c8c5118001088e10f45958359013a0d9c5938045147e13a41dc4a3f897a1dbc2d1866d0a3d027600084bd013a111c21e84e909da0ee21b9c00102aa2cbc1b98b23097a288c5958e5f072228fc593834b10f128fe6888b1e940712842be4781808201b21d5c391101d055600084bd005a00dc597836d02aa171c0acc66d0a39055654389e70252134c27784ed15ea2c9c021811d155e05541f58eb304a23e546604155825604a4089409d8b8e1482000ced3013a2cdc511815516462cbc01c8acb032a00b44f3801119321c5c38c86f91d9605645998b2b072a0d74045800100d905661b68447086a0ea471e4155813a288c59b8ed305360ab40d98447086a0c541cb83ab0f0206545658b2f006a2a1c0aa8159099a0f8c59f41558056279c01a829b0552055451f835b069e2ccc59384ed1a22280c1244a3f90f200d4543802b13ce04ac094811d155e2c7c759811304fa10440a14a0386923b1c5974781886a111c18a83ab013a288c59b839705360ab40d98826813b027414d82ad03663b4c3c08b7714e6280c0158ed1086a111c1d58a3f17520e444134a73813a0a6c15681b31da61e045bb8a3f00222b045728035153a2f1c1ad8a73161e2e441db8bd70b5a13540b58ba8961f0d6c76b4a73813a0a6c15681b31da61e045bb8011147e2b045728035153a2f1c1ad8a731d361bbc70183ed17512a765bb8ac115ca130c54e83e317b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e445814aa99bba0bea515c06519f9286e223843d077d284e2348c611bb239524f9c0ad01a5274e1a98e68883f000420f80ad13ad20960de8f990f211d7625e86f589d23caa20fc09b01a50a1e095801515821bd450a40dd804a12ec20f828680ab136c671400181ba04ac09689d30002015406e8e8116d6111c21a83a5055a0a6c0d689f31da6237c03885eb862e237220fcdfd0631000602a80010b6e1d7406e8e81142613d40ba8a1b055a04ac14d812d001e00ac0d685eb083e00ac412807111b917ae2db83570b2a2094470400180021d74223843501ba3a041d28a130bd6015450d82ad02560a6c0968b730722003c01581ad15c2063c41345eb8142111c21e85ea94371d745098001088e10f40508a1b147617ae2f583ba943701543ae8a1309ea05d40dc80dd025604b44e98e8114560d5c2db812b025a003c50d8e81145600942578029142a289c77b8a4b09ae3bd43cf87a107c6386c3988a47146e052c0fc866b04460bd41454a7b84420cd619a871694271d7415682a31c662dda4f9ca33031e075a412caa914551a36074868c8ebb27cc14d82ad14f606b441280dd00aa00045098abf1e0630a47428eb504421c643ae8e8107da3baa75aca6f03762c2a742cac703762942614c447087a12f47bc8e5f081a0eea55fc82500aa284c15182ad03c20a6c53d81ad01ba000422384351d020e9455f8c2911b2063c568835715c130a6223843d18513a06095812d005a003a55fc2a3055a078406e812b025a2afc0074c299ef20efa55fc07111d9284e156829b14f606b441280dd00aa0004223812b087a10d40968a1f14260efc007802d074a28ac55f8f7904b228ea55fc447086a0e945158f7906ae28ea554c18f15a129ee06e812b025a274a4f9c0c501b9209606e812b025a20944e9c02b001d20965818a3301ba0154156829b054606b40eb818f018a078453384b7837623620fdc32d16ed03760fd89f7104a2e1c4f98447087a0ee41dd80dd1e5e028458140dd904a07ec4fb805501ba2afc000834902b23ce20fdc00100aa03744128abf097a111c156812b053610f409684b7071a274c4f983b9077616ec7bc81ad1c4207ec0508a7b07222d9c7978afa94f728bc7978a1e93e704ac0968ac11c422e424e9c4b7071a015406e8825157e000422382ad02560a6c21e812d13a60e444f78e21035a3a0225bc00100aa03744128abf097a111c095843d086a04b453d89d313e62aa44ef8e21074a27bc00f834b16ee14b42dd857507761a3c50584b706321d5c730869f0142278a5edc0b301a52aa653d8825088e10f41dc829b055a05140d68055000203744128abf097a16ec2748f791cbe14841b689fa82b312f40ac4a7b8002015406e8825157e12f453d834906a63ce45548b9502b316ec0ac4aa9888e10f42c083b894f7015406e8825157e29ec5178045025604b45548a1b1c422e445158ad980da1bbc7018f4906312aa60228001097a0154156829b028a005c0d6806d0dde1bb43788e031cc21d1c6938a2b159e290c29685bb1ef215dc614869f143d29ee5548ad905360ab40a281ad025604b446f88dd14f6397a56cc05501ba209455f8001088e0ab414d843d086a110c56c81ad187a011400984bd1cd201b457486ed0a5a16ec7bc8e611d752b662238435025a04ac71083a5101d2aa602a800101ba209455f818f17b61bb47308e8515512b3e2d783ce9553111c21e8435088630f456780451d6a2b6477b8aa91d9a2bc275dc5771cbe30a475ac69f158d30a6274812b0552110c0968e87001e0c74614851c9d0b0634223812b087a10d40968e21074a3a067bc83b897b7015406e8825157e3a04022804300822bfc55b8ad916952f1e5748b5f060e2a8255fca3b13fe2e945c68bc706a6111c0958435025a2afc5708e21074a0de443c4abf808a0d4c0098abe978f01141a98013025604b41c88b731c422b8455fcf490381209606e8825178e27fc5ed812d0256003c01b8a9b023a2afc75d8bb697b7015406e8bc7174a27fc51d812d02562094007801116e62f6c570803515363a1408e8abe9d0b3cf45ab4bdb86b22f6a5e3c82500022f1c2f5c4bd0a5a3a1c2dd84fb088e10d415484431282072c64a861d074a17742f585749c6733f437f81e69c0f2dbc1ac8ba097af06b42bd477f88d21dfa245c4fb091602cc0bc4bc7904a10f422386ff077d122e15182a91c66122c13a4825904a2f1c00084bd13d634444fd465d897a0aa4221852d192a129c334865d0bb9209602a8bc709da209450f80431c0e3a145c8806d0dda1e543c88a4317ae0d9c51b4e859c0e209450f804300aa04ac0968e2117622b045218e7b80da3a143c84e07904a28cc5e38359145628dc785848b1e2920964128bc709da00042e383491a4b12f42904bd79e660002412c055178e13b400084bd088e10d41548443104a0e945eb852d0b7615d42538c95185317ac32a85dc97af004c276812b025a2f5c00780351a4a010c03686ed0de21e543a38791175a2dec550839107c62f9c5df836718523cc2692cbd7025a04ac0078035198b2a0c08e8aab09162c1a5ebc01317ae2c0c57d8ac717b70a1c6fe8e0697af004c021806d0dde1bb470d87950f222ba41438b7a904b01545e38001055a04ac14d812d1c420d8c0d68bb1104a010c5eb4825825a04ac710882517af) (ReplayFast.packedGroup 6 0x3a0aac0ab022203545858043024a2dcc00c806d0dde386c25d8137029600bc0748a9a82230354055812902aa2eec0888b5700822ea2088c0d5015604945b98155177600c457084bb005e2a6c032801900da1bbc70d811082ab04945b9801916b604b45c6804502aa2b840d5803101320e3456c4155808a04945b98137005e2a6c25d804500322d6c094806d0dde1bb45ab8e1b1cc20f8c0a58bcf176e088c262866b0bfa174c5e98ecd175104de0928b7309760064096806d0e2a1bbc0c68e03064e0262092cb5b098e00cc7b440d5815601a45ad812d024a03540088019002e286404c81ab0399035609280d5015604dc0aa8641177600cc5b541558156035409b8155177600cc017819682ab03540928137045e04ac09681551c42075c5d68b2b160612c40af415582aa2c8a117c03d00ca017c5958333160504de09b812501aa08bc320cb0300862cac1db833394ce3ba43cd422f826e0c5409281551655057e02187c282ab01a45d684d50b5a2c0c0218b98826f02ac06a8bbb005e049454a80d50156049409b86ef1c3601945dd8031095e044209bcbbb005e00c4257864100da04dc1db8bad1e262caa09bc03f14cd049606a80ab02be1e3c019802f0062049409b85b702aa0edc0cb84af0c823c4c77a8aa109ae2fa45af8f1307c62f9c11783328c830014094879f0f4a386c765806d0082044453e88b31511044651f8110832f04a4546811d1a7105562db8033006200bc5ad815515a22a3452f84b1007e01b43778ecb1c361e940a58507044e135c26a8b7f1706065c5bd4155800a00c401785b70c821bbc036803f0082293c0aa8a6a8c8312bc70d86410f4a3b2c036803f14a228fc52646419c3612bc5ad8ef50a16135c32289cf14fe2a9c0a582230bce2a8c2628640939f3bd426b8f131c3612bc5ad83e3147e2ba45788aed032f14b42e984c51d0d04de055815f0f1e00c40178acb155e2a1c0608a59007e01b43778e1b147d04963c7800502be0354092806d008601045558155160d0496055878f006200bc019815f01aa021476587a5143e04dc0218124826f3b2c3d28b5b15ea2bec7968a830b6e14b427983e31dea2c5c26b84c51636174c253412589621bbc70d814b1c6e0af476587a50dda1e5409281371d023be44e785ab02fa065c0444a1f95a22b2c56384af0b6e136c283478f82be03540558b5b025604b45dd8a1f071a0e845238a4b00da1bbc3768e030f2a28ec72e8afb0f36003c02f878e949704ac096803d001d291e055815f143e03545dd8a4716b60e841c686ef1d96380c3d28a3b1cba04dc57d4a1f81aa2eec0af80ab025a02640c68a1f1c6e1c647658a4780da010c01f80c114a9287e5ad812d013206ac0c68bbb15962b1c2db804309b620940368ae90dda3b2c3ca87a50f363bd450f415f81562d6c0088019002e331c0af4a1f876e1e3a0afcebb15a103560558b5b16ee287c52380110032005c00a8a4b0b6e03541d08f05151a13240d5815f04762d1a06ac12d01a9292e5ad812d1432035604c81ab01aa2b42523ca471dae2e1a523ca4714961bbc0368045007e03045314a4b96b6111c21e8435088604b47018e1b14963b7c72e838d013206340d58e371dae30f2525ccc716b5291e5ad852d0122024c018802f006604a452386ef00da0114021804115fe2adc4598b4a948f2d6c70d8a47151a3c1456885a30962052c2bc8227098a2dfa523ce1b095e3b5c5488ad5147f03a40a54a1f96b604b4593804509b2254403686ef1d96380c70d87a5143e28ec04c8033005e2abc5918a870a0e3aac1f185a30c8a340459f4a3b871a0e845958e5d1645287e5ad818d035638dc5654951825a254250cc3a116d51e3e0968a5f0f1e29424a8c0110032005c5918acb0f1f0e840d58098849f004473840ab80022aec79b805d01563ce41278a1f15fe39a4589424f80023cdc02e80ab15763ce44a8805b14322e440098015144628bc3c78a43142a2cdc2568a27049e291a50cc4db000200f403686ed0f2a3be450c81bd1ce22c9a50ccbbf147e2d7a4a8c001007a2ccc51d8b0b1796004c73d40ab80023cdc02e8abb12a202ac5c68a3b16160a1e0098f2e81572aec79b8951000200f400280ab0e463b2c143806c81572aec79b895101562d6c000805b00ba292c26c8e71002628643c74a4b95763cdc0558b5b0002016c02e8aff156e3b545ce8a1989e23cea055c0ab000125464a88ba506aa2e1a3c7ca3b1432287c52583550f1d0a1e0098287144d3d1679d8f438552110c34785dc9e7714b434d85bd0b413ce679c835506a62e9279ccb8d06ba2e1a79bcabb18e93cc6270879102ce071452c4f2d96162c4c7898afa957701a40008a3380be034a04fca67157628cc5818f2d002601dc0dd809e9e5b01b474d82869e57382c3454b0f961e2bd2793c27f02293c562f685dc9d7700c475d4f0d89de3c2e25e866f1e593bae3478ed1861e1b2a763c0391ae53aee26481ab02b53ad60298c749d0b032c0004d73834635ca6f1c02901d9027e04f86ec977704ac0968065001d2d6e5ad8bbb147f04a451f47158976009436ac715029105ae27085ab02c70d5c0b540ff838a13846f1409f8df61e540b1809f01fe1b52740c35d09b6346267ec469026925461a9895098c33d4418c4c298956141a5ccca7317322daa55fcb2b175a)) (q (ReplayFast.packedGroup 6 0x2f409d43d188c211fa1cecf4d074901ee10b807a873311d417880b10d4234cc0cb4367947228dc2244333821a0f42183c46701f604ca181c38308ba15cc1d442a388fe390434a426b9c9a120203dc1e303ce01ec5ef422f858e1cd412341fb85761c9a0efc03719c1070e37581348383187c135419785e23ca20b3c399073a11220acc0431df1055601b832a826f12ac3074125825604b40cb411b89ae191c28440bb80a2028a026cbf902cd00f601e804d017627ea055c4bb0155013602680bb8176016474240d5812a15d2026cb5b007a03541a480bb06c227bc1b389ff095e01345dd8011083e00bc4ed803113be0f8c50589e70236281c789879f1c36052c4f582230cd61a3c2bf411b807a107c05d80d5009a2eec049812b00ca33ec5ad836113de00bc4ed83e31416131429685bd0af101361b089ef06ce27fc25789e713ee16dc1a489e309b6096477a89d70f3a1e541db805f13c6136c1a489e7025604a450387c3037a01340b2833713ba094408d40d5807a107c060803d16b603544ff8447087a05641df40d5807a107c5ad8ee714e600f420f8b5b01aa27fc0608447087a1d741df40d5807a2d6c20f89f71dce27bc4f380bb0b6e03545dd89e3018209644eb40d5895e001406a879f1e26141c50384d71de20fdc50740bb817600f4199841e81ab386c2578011005e00c44ed8a3f13bd02ee75a8e84815700942fe409f804a12ec0a4403d96b602ac01e8349097a1bd45bb80d501562d6c22382ad087a0a8c5dd809f0002017c0f08137077d027e060803d06922d6c77380ab09da12f450d85bb0a3a19b4703403d807a0ccc04f403d81aa04b4095800f013e02ac5ad8f5501aa2eec09282ad054600f402f81e1026e3aec05d413789da12f429685bb0b42129c19d81370a3902ee0aa80bb16d62afc00c8ee882ab04b45748b7b002e1c54036818d0dde02647018d3a817704b42d780bb031a02641c681550f2233b438f4155958e2bec00b8f351a4d02ee4128ac70e2a2bea04fcabb01aa04940aa8001013e070401e8b5b015612f4517801300da1bb43ca8c7500ba2bfc3c88b950a5a16ec27485750176129a04fc03d170e2eec031805f013e2d3a0e0c38d000201a40e18a33000200f40aa812501562d6c517822f002601b437887470381070e72f838d000200f40aa812501562d6c1b18a2f002601b437686f10f2a1d1c0e084e918ea017402d8aff156e077c7908b9c83832b3c5ca415581560554009801503822b0450a8307144d05560aa81c1865a0cca0aac32d16b602ac25e800102aa14b42dd84e9094e070405dc0bb0d363d0a0e0c00116b602ac19681fb02aa31d402e84bd0a5a16ec2ba8f2f1cbe0db45834155808a01b437687950dde000409280ab088e10f421a844302aa070c0308e710922137c5218a771586070403b86db01ae2f1a0fdc001065a02ac5ad822f03f5070e1968b0f1e06070a0aac00100ba3cbc0aa422f897a14b42dd84e9094e147405d81378552110c30c8e090bb902ee223843d01761682092c0ab16b6049459381370c82196c59d848b000208bc181465b96b619040928b27026e347a320c01312a2288a2fec3191bfa0522245c1250667111c21e832781820eea181cf19168508be27481df888e10f479d80bb81760eea09bc353165504960ef8349024a017c52c80d517762bd402180ab16b61d7459d8f31038a1c7c75b81370606288a09bcf55026e2c8a0efc12500be296406a8bbb15ea010c0558b5b165e0d9c3ae8b3b0eca3cc4511872312a239da092ced301ab0014000803301aa2c8c092813786b22caa092c0d501562d6c0928f0d163d049606a8125164e0014000801101562d6c57a8137167634a40608a58826f13b40028001055a0a8c09b83b703c10496002800101aa2d6c0558045163e3c3457a81fb09d204dc0dc822e81ab001405582ad0546049427780d503be079c0ba41df800a0736060800081ab2d6c055812509de10f42238005000204dc0ef80d50775049609280d5000a00045ad80ab055a0a8c0e684e9026e093e05981e0839b0014000803315f62bfc1a7801102ab347c5894125800a000401980d5024a2b945ad80ab097a01a40aa83770de9049602180d5000a00040088b5b015604940aa84e9026e06e40e6822f173a1394691422f89ce32720e6cb5b01aa02ac09281550cb632520aac011008601b437687951cc21e4434f8b94824b00140008033024a0d3c1ac8b86824b2d9c1a98b6a81ab001400080ab16b6111c21e84ed024a03541b38f3302210356276802f0066001406a80331c0e010c018801116b601b437786ed1c061e543c8815506322b745df838d0e2a06347bc415580622d6c24884bb02ce2ba40dc8137897a14b42dd84a71e8a15d404b8576824b2d6c0558125026e2d4c00284ed16b60ab4151865d1c6504de2768005097a111c21e83671e66344424583be824b02ac0028001005e3312088c0c1077d03565468ab316dd02ae0348b5b015603541a48ee714e603540558b5b06923b9c5b983591749035606a8111161604945c6813709ce093a09bc0d502222c2c02180ab16b604dc75d8ae0824b03540888b0b008602ac599812516e600645ad812d02aa001402f813714de01b457086ef0dda06ac701879501323c3c1c68f5882ab0354055812b025a055457081978062) (ReplayFast.packedGroup 6 0x126c2fb4d8588620ee265bc2bb196d33de15c82fa83f707ec15d8dee988b31140ca8cf6988f35146c28c471af236046ba84e102c5381e16e8f169bfb118c1698dac949f09242e98a4e9bef332c5ff811d19412d0e3b88482949f2d0c527448585aa12145f145b98b721f8a6fac0fb169e0c1a6ecc7231bea275a2fcc4cd0bf1374e26685fe9b2b0edc1ba4d89890a10d26c3cde50f9108a6173822884570adc1154d3f821a107a69dc2bb0d1534e630d83db080934de27b8e6483d303a40f44b0f85c22c3a699cddf13ad349e6fb852d19d1347e26485749a2311d425386330b361a82680c21d04e51c962168724971b0b545c64cff87be177267ec67f043e0aca1afc501062e0d7a533cddb0fbe299a678c2b7198d33be19b837a99d70afc4eb4ce98936168261ecc3d0e95331e16a82fa998b1d2c3ef8be283a70e0c0e983be951b0bac54648b389da129a0a2c5df0289076e22e85671dc9072645981c880ff076c03f41c782c2071a65dc2d305ed32760d684c9187532560b681e0987f086c1594a238b3e288a61ecddb179530ee015815c8453376c3ef830d054e299a0a2c145045130a626181b094cf0b845334c0f80721e9a5fcc1b3035e00c465f4be9806200bc1224be79b2a003a5f0c2c916461a4a5efce5717052f4e1248035048d2f3e23482e102652f2e1708cfc978f00b41d34bbf88f202f45d6c3830b3e0efa5d4c33d06f52e9626184bf04952e7619b8aa188de2a825cac0bd17292e662c0809b03c92e562ca81e48fb31f640f24b91898a15da5c6c7e70d2d1b9e0c38d948b731b9c2dc4b879ab633bc0ca8c3e8ec336a417084690ec12e0e1228b4302b52dfe264857696f708542f985ed12092dde34d82b303b209ca5b9c5990b3a129a5b7c0db04912dae0848103001d2d9e1248b5f848e00d472b4a1f8cfe287a13cc02f0062092a0bbc1e703c213d40bb407f80fe09e25adc19708060ef25abc3830b220efa5a9c3dd08910bf615c82fc969f1c345a5c705023d2d1e1df83bd07122f82555c2e915550c3623482e11bb61f7c1864b43848a13341244b3f8c06103a59dc21505d209ca59bc389077d2cce031811695e30e0c1df858d15e1277610a89dc9657376c38f4b278f3e1412591c247099228fa58fc2c10e4d2c6e06f80ec962f11742b38692962700340764b0f97c61f94387830696170b5417e4b0788e604ea581c62304e92bfe51583bc95f711dc7b24af589ee18ea040c44501020e246744af1877e163c2538e6f09960e8a576c59715d908d61538235035d2afe163814f157d2bb62cd8e3e94e711a4170821504e62b5430180f514e52ba62c08da895cb0ce41de4ae187b6186c2f68a4295bb342451dca3b094d29be170846914de36a256cc34d181d2b5610a827095a317041de4acb866e2b1e23783b895870a9c0d64a8388de2a0a080c46705c210d40808a6e95830b7c5f1423384660aca55fc02703592aee64a83748d33180c34c4ab782a208ba559c2010aaf06042ab4aaf85da379a2abc2ed0aad2aae314810d04e92a9e23782eb0c6a29f2551c4691ca92a8671a840695370b3c17d4a95842e036c1224a9185761a22546c6350d4129f62c886a08aaf165470845558b0229f2249c55709261552313c2c70c4e0912544c56b03612a1e19c8376950728dc20345378712165c29b4a7f866e0dda459c8b305f929f604d8f648fcf277c3f34a77866e0ef203dc29f054e01ea539c48b14df3764099430d89160c340994a6b88ee165405e8f6494cf36a469b8cfc94c710b467847b98b3e1ee252fc681030a0aca52cc2c702a217cc12340b98b02026c39e40a78172029a4f3c9e70da5295609582171bcd276e21c89da836b06d42e581ac94a301840ba4a4f8bee0922503c2d3140e0c1a526c2d315520c1a525c2c7054e08cc0d6479b882a1e6a4a8c57112a1291e1538299048d290e10c85dc947f091c124803502b51ee617789f7030202f420f87b903d528ee1c4853693df085c00746338c6627ba51bc43f07710e1e1c28387031528ce019837c831306241594a2f806230ea513c32b06f9288e1778e0c943f08641594a1b893e126c31f4a198c4e093250ac2b3030a129a507c1510361282e5548e54940f377417b49ff829e06c2116c22d056527de23c82f10d4127be31684a693d706146e949e78c461c024f1c2cf1bdd277e3a982fa93bb0ba415949db830a14da3b3c0310ecd275e2a28d3e939f183c0ad802b06f9254618d84d0920b129c30e816f04e5189e15381b48c3b187431384a691671ca43a547e18b1a163c25340f3842a03ca3d9c46f077d1e6e19b840a8edf0d2c3b7478f8cf21eca05dc351017503fe02480fe8ee7172c775476589b630a23aec2bb1cd50f9622683e481470d4405145d986a2176239ac4d919d509661ab82588e470b7c67f439d87060e7209bc4d5026d046e256811a8d1b0afc346471f88ce3a5a38ac20b12091bfe03286fe8def016c7c746f5808632ea375c0491e1d122e234848a886b0b6c21a46db88da3d9232ec4591dc9196e0128d268c83133473943f188aa0fc20e5c4ed0395187e261815c809f013c76646199b12191c6c3441f88ee107a0aac4cb02a9183e01c87728bfb01943f044df85c2376c3ef8469091604cc30180f50811124622783c90901122e1708694886b119437b441f85da))) (q (q (ReplayFast.packedGroup 6 0x1b0c35e82c30c5a030418280810ab214347a58a1f1cca39bc01b80391bde092a040c539007a026c2268517042e11bc1dc8dad042a020210bc09b042e2b546d645178eaa05d2070c5cf01c213b41d0813d0d861af4161862d149e145c19b86ff1eb628fc2ef8651060a09cc2268f7f0b85293e2e780e1074202cc04d813d0d861af431684ed0586148c78c86f7842a381a2b1c0c11dc903861d080c1074202b4059813d058610b400083050ac611bc54183b901c202022b1c6bd060a0e8405685cf016604f4361862d01360b0c7188531042f1bdc06d8007042e2e0a298cad51c0d0e86161842d077a276c0698305149e14e42e3803d1c420e0c04780930ab2158c1d087b31f060df42fe81e50a61388652785c701a61b0c35e82c3085a3884766cf0f06f938860048755077a0d1c3d98e211f2d293e1de80d30e4a1b0c35e82c3149d38ce7048c7f191e06f46404e099c6638246a145c388fe1e246ef87870fbe170c589889d10ce389c4504b1385821a222e1c5c31065293e2e78f25192e388404c8b13149d10b62168ecd1f2910b621685c71f2a02cc058809b0c5a11ec16186bd0d863e0451583051c0e08547158b2307ee13dc7c24e07940636b67c68e07114a0b846d64f818842106c1bc8acb07063c3a216c62d08f6173c3368f810d9a3b64216842108363d84288851708de17bc6e884a69f033e5406082c30b9e19b47ca80ad016611ec00083050842106c28885171f022b2a7cac0d308f63e54361866304f23e660a184771eca0efc7cbc38b01313e561de8f8f88f63b62117c58d0b1e08ba7c6c46108c622c27c5c8a508fe39046d4422f9c7e08ba539c81b14e61fa27c4cddf10da34744114f87812a1b842b583a70362146c74c4f839cca287c1a284a69777276c1de8bbb0fb10026004800501313cce2f982789477173c33086550a2a143c21b8f3314860a6451d49cf8672273c1be8f5b02aa0912723c4310ad2173a5ddc21503ca0b9c5dd8de71c8e02627c0cf5b010128de23784ed09d628da7bfc46108c6117c46a4ee19db23b8420d4f4d8b1a163c50f8ed91e9a10827bec43b07753bae76c842106f21ef4775824484ab085413a825504913dbe1698306820323c447d810111d1170e41085c3105d10c6568843709da3dbc21886cc9edf145432a86611edd276e21d8445077d10c62e0872509da171c21889db1b09101e23784069eef018c1a347098e1212027bac4fb094d3c3e26387bd06563b747874f338caa19845218f329ee71ecc1a34f5b854e086451d422f858e08bc12481511eb53dae2f98f6a9edf290c56e4a1994320c927b5c15109a12b76253818515b9268e47880fd11d126864d089a2886315a427683bf08620e246c249a39816268c60c4f6996d6319a7b3c49b068d3d8616486929ebf2b946c24be597ca1e1a760c4611d813d761c583ba853f0a7c14a82469eb708643f04f5988ba36127aac46105aa39427a9c1e51ade2ffc6af8d6b1902350c1ad81c511d93d462418f4f9c9a0bfa7a6c3790636129a7a4c2d50f1d229645688a51c4e22c27a3c43b088a0ee275ec35d1d793d161ad8d9c93bb04a44ee4f3b81da092a79cc09714320e9a4d0c9a11b420d3c6d74cad982a336408e8cac93470d3460849a186aa0d6c6cc49939342264c71389a296170aec5854f37899215f279ace99074d3cce28785150cc2171c51f82a714753cc668e88449e5f13ec7374f2d9b6a30cc69e4a37946e103a629c191031e314a527cba5149d3ca670e83231c8a132c1254f219dae173a76ec4c51dba15f278cc4bf0986091a135c46104d53c3e01b824a9e1b0ae44174f059bfe1a22774c2ff0ea21dc423f8ec188be224a75bc2c9162e1ef412347498e921d4250cc03914313ad630688608547118415182df05b620da703c8fb1c0e22c26cfc4631b5a0b6416e8966846b0b1c11a4d85859238fc349442d885a36125f3c4610545293e0ad8a4e965711741d14a4f97063b04125499b88c63c5c23f82e105b21e1c595899a94670b7411b4a1b853e093250ac093001d280e2288818844b132411247558936280a098c4631b3e04c234ec2c7142918fe1ed862b081118b62c884750c5a3adc7b2462d8c5a16441cc8eb48c5b164475b847b0d661aac31685cd040e082c31f8475077e0e241c5818b077a0cec76c833701a20df40a18197019e1a7450d8117000e0caa34ec19702062f9c18f86328c5b11ec2c88eb70d6618b431fc9f7028518b62c883bd0d561acc3528475077e111c1c4838b15ca0cec19b8ed90c5a0dac2e780710cfa1a743aa8ee90286065c7b38e57049518b6069814305e227dc0cb8f671e1218b431f85d30336092a316c2150c5a293c25382c70a2e28cc04c4f038162050a77ccdab1b6e0d5460a4eeb82aa091a774c4c91dbe15f20cdc0310132003c163819b19f93b7e163819d029e399276bc4c706453b360588cbc9a030bac3168d009d6f02c475ac47b0d66050a74bc2b9057620c2384c709026508de2318d9f026508b611b822c98f719f410a8c7a9d0b132c2fb4a19858e00cc01b8a189d0313542834e7b854e0a641264e778bc61a12739c05b00ba2b523c1c3c50f0539ae2288a90934f114422789a69cd3376c72a4e6593de0aca72fcde505fd38ce0df81bb1aa138865f482791d82131425f85ce9c1307146b74def8946) (ReplayFast.packedGroup 6 0x163476c85c280770404006862d00fa17142e58099019211ec13f86cd0e4a3d8411e823f0e4a3d842fa803b028611dc59b8f5e80771c9406781431dca11dc1748323077e319c01d838b16d5026603e80c900fa1714103800d02020a2433886b50b9a172c0f6862d019e1c94772844d077a0cb40aa8cef01310556226842d1d2e156417f8e4f0ea211843b88881125e0f142414099813211fc2308ee9135902663c9875305fe145c43780fd10b501f6080800d0c5a11ec0cd8155016201f435a827f0ce219bc0ba85390b7a0e847cc87d900660df440d842d01321d7440c4175801a01f433786b5020218b436c83f90b9d05ce16d895c80fb0554058847708f604040cd800d0c5a1b3472582c902e60ba44ee8c6700fa097c5ca818b18ca2cda0b9c101051200320aac47b02860406188800c81c304ac67e400d820216f4006820b08f6038435e819b0122055400580ed045d0556006820b020217042ca858f01c211ec35e819b012a113404680910d6a0b1c2de858d0b0218b410b892f1c7e27bc75b8eeb1af235d41c78d8281c3038422681010c5a16542c083b281c3003410581010b7a16342c785950b0218b423d86c3027a055404a8091089a05d4056830502e629cc0704173801617042c78595058e28ac528817304862a840768254848708541638eea82eb04f42c08175089a023404882c7060a33ec4f780e11c562b5415181070c71055609e82c701a606c40d9809b015a0284182814f02a20a9c1638e07094e0a8c7484101801a082c080847b0c5a1af472380c103350406006847b041604040cd862d02aa03042184155801a11ec105810103360234048862d0d9a3e1c16385cf0a72156c2b281ab033e00f40aa80ad077a276c1a28f831a1217b414f4155807a11ec0cd86cd018211ec0cd83bd086e276c5dd8a2b1f06050c09c89ef05d20a7c0978477048a198c327815508120df41a384d31ea6320c0dace091d72268c664419b9e06034a080c10101821b0c006820b0336171c16381b3054e0c140d88101015a02cc718809b027a18b40da819b0a221134006814f04160b1c2e386f7020202a405680b3013604f4361862d001e2b7412182a39c562b542e98b6e84870f7c1218a430c060a8c6cf88a484870f7c12180e501ea04c445241b5889a38c437b852309d609cc37b8523114a04c44cd80f5146d066e080844d0182003410585cf0a7200f42b280a9015a02cc04d8305033606d4006820b060a173c29c803d0aca1b8409e86c30c5a0c247c78a27059a36b2184c00f027a0b1c7a38edf152a14c20dac2c71456003c7968f471dbe2a520cdc00d027a1b0c163862d029e06d45238e051bde05d41848e0682030ef4006820b13b6034c1828091011a19442e784ed058e1bdc56e8095089a1f2c09e86c30c5a11ec5158ed90a460cec19b8cfb1da6066c54a8ad51c0e229470481008def12fc55b4651858e14e42ad8565033e00f47c14081889a01fa006c00d0d7a11ec781800d0d7a1ad404085c50b1a163c2ca85bd0b0218b423d85c31db211346ab8217123223940f788fa8b871f446c2441b8c521012006c0810c5a00342ca83f98b02280c1d9c81b042f01fc04cc2d505be23aa03fc46117ca11fa033c3f91eed003609e86c3058602042e285950b8218b423d830500ce003404d80ad076e01fc060800106f63d3437b8eea801b019c18286c3058602042e285950b8211ec0698c65042e0ecc1d7833b1f1e0df4019860f001a02644f7831b073e091c3f08ed31cb10036006812d143e1f842658f3a842f0dec1bc8033042e3b8404c421787160eec237841a80cf0c1409e86c3010216542c0862d042e019c04d80a1140629cc6d6421794560b3450180e19f1a22947c5847f121a39a43c34067810216542e280d318ca0c1409e82c301c2023c04985fb087610f423782b31cca08540b9811500cd0386040813d0d8617042c0862d08f611347c6847f0f0e1f7c2108f29134222a46d489248103020410385cd0b9608340f6862d0b46032406782170d6a038220ccf4f08fd03863928ee5077a11ec76c82c91ec217d44e78f2901c10b367158adb15a9085e23d86cd077a28ac19687251dca276c0a18477077e0e241c5818b08320cdc19d82cd06fa085c1748c671c562dac18f861c842f0ef423b83bf07160cec19b838903160cb44ed8216859b11ec36686571676085e2268651059a085c74b85c28ca304a42268c6701ea045c0038e65056a145c2ac85c39d82393a2acc2d505a20b3c4b34517889a26b423f87870ef621bc1ec83ee883311ec0a183bd14563ca4623844d08f610641fc8c67059a10b474b8e4f08c2206a216c919122e236c487891104f311843c14217889a26b423f87870f121f7c7c4887710b610d44d540e19456311a040c0e1010211ec13c821688070b5467b4279828611dc05880d3077e3e641c482791c7e1a3c27685ce842f020423d821702860e8623b80b11ec9085e23d80810c5a1b3410b814308ee02c41df80d307123e64799857c842f050c0588a3a81c30ef40588cbd010302040708539007a171c1d080ad0166026c09e86c30d7a0b0c216862d060a145c2ac8f4b143e3cbc501809b0586085c2018e068a2f1d542268a2b1d9a0d1c6d684039c56100c56a450d98160d5c60c40819e8e038429c803d074202a405680b3027a)) (q (ReplayFast.packedGroup 6 0x24a42d3853b17d6181436b45d98ab6130c2fc8a990cfe19ec2fb866916a1156e1d585f90046014c2ad84cd0bb22a2c54cc3e317652a2e65c8dfb153117661f18bd08ab70eac25985f900462cdc02986810cfe19ec33e8a8b0ab62e9c1c7892d125e0c64494853b094e1d5c2d384d30f2a2f3436b8e8709e22c345ea86111981156e54583ab166e156c1c785b11251156e26c83ab096617e40118b3700a61a0433f867b0cfa17643b38c2d146a16941cb88a5175e24b449787571c0614ec253879f0dae13c42ad86051769176654583ab0bf20cb4029867f0cf62cb42d9891f06ea0f8c2ec4a8b875612cc2fc802300a619fc33d85a3188e1364283879f07c6380c65c8a8a988f168c1d584b30bf2008c59b832d00a619fc5d3838f12360c641bc875b00561eac0ad818d1ec61f845e64c2d89661364283879f1c0632e44528a34875717e433f867b07562eac26483e315172e8c2eccc2d17650eae59b8a8b075613345b786450bb21a0433f867b177a2ee42ba850f094d1766222843b086611042ec8c3d977a3aec1b343ab8bf22cdc1d54a8b8bf22cdc61e83ab87560f8c5454c3d8cfe19ec2668c2d8cc617da552ce871e8d2a6626c85b11de92a2e5ee8ebb149117e654585f915322d42452c01f11492a2e2fc8aa5151530863ac8bd8954b0e441c78a9914523aec5ae4a99847603ba545cb37101d285e1968f468bf32cdc54b8a1715162a6433d892d0bf22a942f186711255285e1c78391153e3aec50b4b6f899a2dba5f2ce610d0219fc25384f90d3e2bf24d0c67113412eee33f867d09f2098431d48ff924617a447f4b95806a384a5bfc3130d9d2dbe33f867b0bed2cee0de88ec8f9f144c25340538692014c59d8e1d0f9e2dbc1a9834f16d92dbe4fc834b13e11f3e0298349167638743e789f516d20d645c44b3b86923a6459bc44508660e9475d83a295eb39b44fc83551711014e635805308761f3c22283ba92cf2e3c5ba834b174d1f3e1a489671d7e1f3a0aec2af053a055c0ae84c903652ad67648f9301c9259e4b38aad06922ad474c8b74921f2ab42678781161a243c30743f9888a10cc76383f907512ad64b3834906ba2ad2513c6450cfe19f45b889a3144e2e124d1c6450c8e2d244d18b80956f3a645be4ab59d322db23e7c96706921f3a4b3c96706ae0d6c1a48ebf13f1259e556896714020d2475f4aad898622ca321c67f0cfa13dc3214a9592823c1c2fe4a738b62141c3cf8e03147e2a3c08e8ab4949f2d245b183e3151528fe00c8cb88f031a0433f8f748cbf16dc2d58b3c81b70d6c58485f9163203c458e811b0f4a3b2c06d40f18cfe19f432f8a2681b700641f18a85006a08ec07880db0f022ab239ac6ff09e62c542d6843b099e10cc3408445056234dc58e835d161217e41b08b191c3a046c1c680a399da1e82027cb050bf22c642568355008a1bfc01c80a30e6a2c543ce87a509e239847658b1d009e01b45568015185a2a1251dc67f0cfa2bd24d1c67f0cf6268a51bc5b713f1289e27b83f70c71280e37f84cf0ee612b45e149df9736191c5cf477393be0d7428385b70ee5277e3408445056210ec2198b2d17122ecc69b84f3176a2ebc32385ad0a091e461ad8b6c8cd72cb477d8791175e2e241db8a688bf319fc33d823d0cd617e24e7c67f0cf608f46e945ff847a17fa38ec5070e3a0f4a4d5c6ed1d9639843d283c30a160fac322863c934708f42fc49a18622392a4cdc4f3171d259e1ac8ba6922316a4412490f8dfe13cc5e6818d00862cd441285af174d239633f867d0c7218ec1f582511d3e0f0a459c6810cfe22ca471c681088a0ac421d8433170a34dc5b448a98026005450b47e796ba172c3f348a5872e0c623f3c6810cf6068c5bf464387ee190a3e7ce9913e11eb625585a50a091e665b8835717451e3e1ab8b5081ff01dc07f47838f060d441ab8b688f072e241a68b6c8eeb2cf42d58b2c8ee716ac59484f316791bfe340867f099e129a373caf91692136c3738ef48def136426d8b008dcf16dc5a84651895e12b45c043d5871e12cc63083d48c9306440a445f5809206ec29845c3832230e201dc3c90a8a00ea2adc4af069a3aaa2abc4db0a1114c626d8e788a2f0f447268a9a89cf0b5422882a2886316143c7414d8582151c01d4021804212e40a6442d84a21e5466043f98342183a1e9c04300d90f0e2738e8c87670e5c00f87ad0f310d163f38d048613118c2408e4109150c162a488e285fb03e416c8236859b30f417f42ad83ea0bf2151c2bb07a20a7e4ef879284331924548407b84322dcc03d429b857607d42a38c2105f9098e2f88f6084ab0bec121cb430ea108fe15b82fa845f117c23f421f87e217a43ba421780ba38c20dacf730779066e16f8be682eb19943b94155816e1b9a09cc21f19fd0406156803d0a720a6c0d9409988d20f0a03ec05b07a5014602887ce80771144795400d88f6040401d820b03360244046800d0182050c1748f68801b00ec23d81010416066c060862d020200ec105847b0286155c0068581089a0eca006c47b0c5a0034080803b0416050c23b807d0aae04bc0cd808d0122391c21883bd086e276c1df86cd0b9e19441c486450cca19642b28139148610241de853d094e134c5728ee71ea606d45f78c8b190e321463f8c6319220d74131407d8ce21b3472385690b1e) (q (ReplayFast.packedGroup 6 0xd45b480a3026e007c0348379166e014c1c7891a8147007c01a8b69003204dc02984c302ba2e4c259838f06321d6c3d58259031a0ac40518b968563169c7b14259806a2da409b815d17260e3c00f801900a612cc18c875709861a0433f82d7094e184c5cd823d1699007e00f84c3155a156a051c6810cfe028a0aecb370b8e1362051c4e9094d007e01a80a313ea034409b803516d22e3c00f8b9300a62ca40ae8a3105622c0412c80bf14c90ac62ec8f4682bb16c425783b30dfa05745cb80a114c9007e01a8b69095e04dc59b80531d7613643b78a310b46063400f839107da1d6c70186f90f3e3c44532815d01422e5c26a8503169a273c77789de82bb1bdc0b140a3826e2cdc051815d056228144f88ebb09b21efc4ea85a309aa058a158c2b10f520da45de87bf826e2cdc340867f1d76132426c84a70b46134c279816314891ea6340867f16f22df4264865189e6129a158c137166e00d402985ab05622de426480bb0ede1e044718b25031a2bf44d181bd18f10ac626a81370b56014c25783690562140c3cf8e0307da111421d8433088230f2158c64516de1a0422282b1087610cc5de8bc30992191c69b8bc486d3016401587be82bb028c09b8b3700a61a04157867f054a2f245ba8a011d76132405d8a3d0f02129c59a8391161a13cc5e681e3037a19444b840a380a605743d480a316ea031453880d101962cd437e8a3c8147016401580a30f7e2dc2051c0590056028c51587c506d21f3e69586d783a2276a1b4c0a31782014c222843b086611040508b3114da1bf40658366814704dc1c785b10a722cdc02986810cfe034436b84f3094e13340518b09163201641b48f9307c62a12051c4db071e16c425580a30a0d1f1602c87bf86d201ca3d4c15d026e2cdc02986810cfe280450489f10b6213cc1c784a7099a283433487a9014631723d4ca0109ae284448d892b0cae0df2334c647142227f407889ec82bb04dc0298669140227c43d489e90f7e27541f6875b0e8e169c0ae47bf8b02030c4ed47a9826e19a44f8838f0b4e160429c8b3703da1b5e2e789288cd304dc2d385810a722cdc02986690dae07b42e787a9071e24a23d4c1ed0956169c2c082af054a1ea405f81e714c228ac2fa8afc8f5307b429c82af053a06cc51683950326253236bc053026e2cdc06885a70b0214e459285cf071e26d41b48b308cd314e409b85a716ea0e3c3348b3500b200ac15782ab08822ee41b48ab5001e033468546698b022cdc02981ed0b9e26d4328c3691771184e26984e909d62e5c5cf852b0ba21b5a1b7c0430a6108ee11d836e8bff06e40de8a2b13c9154673e83d282cb010c691415b87c62a7c11d8b5c826f00d40298681055e111433f82b108760a94219867b0cfa2cdc5c48b6d155a2e9c0ad8137175613242ba80bb1a121e0469b8b2d09a613cc58281e3176a2ebc0de8f1311f623b43ce833d0f2a23c430a8164826f2d4401a8b89155a2e9c2ff8bb30c822db425780530aa22c144a080651e7a09441308abd176a174426b8137175e34ac0508b2d14d216cc02385030f3a1e943df8ecb0c2e0fac7788ba306d227e400c806c826f135c2e884af0a5604dc2d2cf410f3d154601a8b89155a2e9c2ff8bb30c82056c0c68b6d095e014c26d8613093619445d7852b0b4a04dc3cf87a91e8217842a84651955a2e9c25780530ca21e7c70188a5146a068459685b30bea0304534465189b61a0433e85030b4616cc2d081ff1659184e5ca86508bff19fc33d84cd0bfe2d420adc03517122ab45d38b3700a6056c51a876f175619a43098bb28cd319a45a8476f8d0219ec79b46698c822db433d83970cd21dbc4e3466996da12bc4528e030f3e04dc5d783970cd21dbe3388ba28cd3253c0c98547165a17144e1415b96da00c4756815b099a2ecc5a8823b0ca30f8c54b46418c8e2ed45a880f11745184e3208b508bf319c4365404b80961dba2ecc4450876184a26cc6810cf6347a1d5c4451ef905761ca83ce81771a0433d84c9034615f201ac05307562db405d8a8f1d5e17645ba84d90ca200d45168ebb16f216c4283879d1cc202140608a60810b012c3e24035875617645ba80bb151e00d45b68b37065a02145928d7316f20e542d889290b8a3d1a042c085075602ec547803503da057411d8b4881770eac59b86810cf602ec5bc84c90aea16f450b40bb87562db459b80530d0219fc33d867d0a7217645ba84d9095616c4283879d0176248c48d891f0a9e0e5446e8a2d0342173c3348be51d0e2e142fc8afc8cd3014c33d84cd02a223fc5c040bb875617645ba84ab09b2014c5b685b10a0e1e743ca832d0cfe19f41ba83790176126c2668669170a1f3c57e88e5198210546fc47cf81ce3bbc5274669875617645ba84ab09b2014c5b685b10a0e1e7459b832d088a10ec33d867d0bf2285c57e861381420eea05dc5d907562dd425584d900a62db42d885070f3a2cdc340867f0cf619f405d8b85142e17e47438afc8bf339843ca8cc10786184c30a86d7127a150449740bb875617645ba84ab16da1a0433f84a709f213c457e80bb16f91766261832d0ab71a0433f84a70a7713a47a345118a221f3c49b45118a22129a1d5cb3700a61a0433f867b0cfa17e401183ab0966156c26185d9071e246c496892f0632129c3ab84d30a2613a427585111256) (ReplayFast.packedGroup 6 0x9f4171827088fb0b7c03f442d85aa2f9a1fcc7891bbe0fc21e9ce4108f90b160fe82c48767358c679819518810dbe25a864886db063c62b436996861f6a1b0c47108910cc623182d90e110c661ad8ad8850f07cc714425981a2032c11ecc5103ae063c6b2423b86ba12bc00c83191cfa05720fcc49b094215e20d0c5b50dd6125c2a9415f80ae3e4a0aec03f06ba01b20adc045002e1b520abc4b10a0d04de160854708a21a2a07bc18f003a0e5464c8e5b1e2103761c880dc8147173c0d8894680a712cc452404f8326244201ac4b9031e0cd4661401f8a5a33a42ba4015803e00545d1401f81b62d4400ac015003e03141d5401f803e0d9475f4015806a007c267804f01ee2e5409b80a3002a2ab44878ec71791005600f86ff09a6014c5c98b8f15263b1c27484ef002a2ca45cb82591601028e09b801f099e03dc5ca8c0f047a013c01a86ff09a6183c0c680530d0219fc0518b9317362a4c76384ad002a2ca42db82b10ee62c043d08e870e622e5c0fb893f023a06e45328ab904be36d2051c01f0146007c2678781026e03dc0ab873515ed055e00f86ff09e6197c607813701ee08f4027803509a6183c0c6831500a6010c0ab806d1d961e94501850706c212b455b8825168104de00f8c0f01ee08f402780350c1e063437f8053140a27d45068ec7155a13cc4f48a010cbe282433485ff18f103de4f6804f003e1bfc07b84fb169903de09b804f006a2d7475d8b4d003e1bfc269805309e603dc5908b6104b22be209bc0350fcd013e00f80a3065a1a0400f867f099e2a9402740db891e2682027c01f0dfe013c06d89e9146e16bc50084e91411036e027803500a6036c2db85af02b62f6458a8ebb050e04da0adc01f0dfe014c2748bc9161a3aec1438a3c81b700d400f86ff09a6014c59c8ebb1be22892028c47b0d91013e00f8053009e014459a8af70d3e1d8c3a383cf16620e340ad405180a6007c37f804f01b600d4269805109d22f2475d80f71ce10146022801f0dfe134c0298051161a2c5419887630e8e2b3c1c68b0902b70db470e4051806a007c37f84cf0c1e014c340867f0eb22f645e68ebb09d604dc5f5801300a2144470e856b123d036e196853b1401013e029804f01b627a44f287591411036e27f832d003e1bfc27e803500a619f402280db02b601b400981371d76308459c415b8dda10b44d54137944a1d6452240db806a2c4458a8ebb13a62882027c01f01b604dc57b8b09009e2be209bc03502ae0114029813707a5055e00f84cf002a03dc75d8a9f172a2d7209bc0531db503de00f84cf002622a45ca8a2881b7007c37f84f1181e014c4f28a1113da08f450680f7023502ee021891081470fe43de4035803e183c3de8445086614e404a83a8803f028c05d8a2b00ca1f3c05180bb0f0212a401a8aad003e04dc02980db16ea2cd400c838f063216d464d40db814602ec3c084cd145606e401a8aad003e01a409b8b3700a619ec33e80db071e28fc701879f02ae2d0448d811b06fa2d140788b2082af28fc3ad8731071e00642d881f9125e24b427383d481b72d2409b801f164a00d42d880a301761e042548a2b037225040298f3d04c22e144d184d718f229cc0c6823a817700d40518aad003e04dc02980bb02ae16c425580db164a2bf42fa804314c21f0c1db8b7c81b704dc01a8053003e028c55680bb02ae16c451f8e030f3e1d9457b80db0dcd055e5ba8b0d003212cc1c78551063102ee01a80a3155a007c09b805301762dd400c84b3071e0c643ad874716b219ec33e83cd079e11ec2d1830f0d9d02ee01a801f026e014c340867d0b6212ac05d8afd09b6010c3b2836f0f3a06e43ca816902ae0e5451687670186126c53086f516fa17142d0415784a2028c556801f00d22cdc029867d123624bc1be8643144e2e144958615082a249a05dc137006a16c4051801f00a628fc701879f0eca2be44e78b1902ae317432380ba82af135c05dcb1d01e22c2201ac0a3155a007c09b80530d0219fc0ae803516f22f2400c8391095e290401880bb17b213cc25384cd17ba057c58882b1167206840ad81568563136c2db871c82bf00d433f8681014602ec5ec84f3094e13345ee801f16f200645568bc9026e014c51580651a5602840dc8b3914ea16dc01f806d0de23b2c39887a503f2046c5de82f500ea1ccc5ae40bb806a028c15782a50b0202ec5888a2b1e3600d405180bb162228ac2c086d6817700d409b815d16f20e4452080a3155a2f24257801f0032014c0218d290f8629d40618b38806b05740518aad003e04dc59b80530cfe3aec26480bb09b21dbc684878109e600d41c88a3d148a289451084af02bd00d605184c90f022cdc05d8aad003e00d40298b750f52238c5928afd1346010c3e0415d81462cdc15782a502ba2de43d484c9017616043c08b2503c62bf40de88ee82bb028c556801f166e014c33f801902ba2f2426480bb09b21dbc6848781166a134c2798b0d179a09660de816482bb007c00c806901462ab409b815d06fa2cdc029867d095e39743ab8e030f2a1e7c497825909b21efc2d18e8084b312bc051801f00a6096458884db0086155c0b482510c1a190c03a42598146014c3c084cd17ba046c03a80f116b9057659b80531235028e00f8069026e2cdc01a805316d2028c1bc815d17263aec78f8a3082bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c32051c04103da008c2228433075202ec0518ba7179228f42da8395129a2ec42e740a3808202ec2198445075207b401180150156028c5028e1f13a9028e2db81ed06ba028a05dc015017623c457340bb8322063c52040a39762028a055c32d03da00540eb8bab13f228d42d9822111521c4c0dc879500da28ac582406d808619aa020c1ed00460054340867f0cf6131c77385770afa168c2de8f2f008201b40eb8a35175e2394582406d83da0abc15281e300da00544f28ac9162a3af4510406d802a136c03680ab13c22bac50e835d037a004c0b240ab8962063c0d789d480db237446c835d037a2822020c01515c6280451e8bcd161a063c3964023802a0abc14e81ad1dce1b5a00fc397004607b400a86810cf601040eb8b6d004a12ec00f8baf09aa16b403680ab1e261bac3cf838d1c3615f40a584c51766179c4778111174502ae0f6801503ae007c5d785ad09aa2db43c1879906b619c44fc80ab04420d9c51a40ab802a075c25d867f0cf6386c3cf85050c8223b45d9406d8b5a00540eb8b6d004a07b4157829d031a06b471b87171c361cc43cf8f1306b627e405d8b05037a07da00fcb6d002a075c340867b0cfa16f403689f906b6007c0c6857b1a4e2e441c681b91766196c3ab8e030f2a1e7c0ac80be803f0d6c2de801503ae0094340867b0cfa02ac71b838d0e26386c00f85750f2a1e7c0dc84c502b22ecc05fc11b00eb2e8c338891080db01d400a82af088a0a74219867b017d010601181ed002a0abc222829d086619ec072804100da16f403a80bf874a2f5a03ac2af08760a94220802700ea02fc1d581e10bfa3bbc79e87c5081101d633d867d00ea349a036c35700da032c268406d80da036c384406d89aa0d5c2db86810cf603743758157071a1e7c70d809f031a15f4262806d06cf02fc4ed406d895e009470d814b088a10ec219867b0882292447785e702220d9a020c02301ca0d5c25785b703da00541578445053a10cc33d806d074a06b42bd85bd0966006415884d109aa058c50e80411441134600a8aeb01ba2912259ca09002a278401284af0d0219ec26a8f130dd61e7c1c68e1b013e052c0c6857d098a283447785e713fa044633889bc80db008c07283570b6e21ec2de844508760442020c25d088a10ec33d892300822e5c6878a2a8083006425786810cf6135478986eb0f3e1e941c68e1b11de3b2c04f806d031a01043aa857d18de131456241af86ba005c15840e581b62dc205dc027055611040af80571d92039467d40758cf619f404a801e804700d40118b7500ea036c3cc4075802a2b4c5bc8191055e07b414e81af11b9008e2198445074607b401a801500ea12cc01184d109a61ebc2d9892703ae2ecc37e8025017638dc3c18e1b0c822c9a493c7af0b6607b400a86810cfe0e3c1ab89b50176173c57784a709e22b7c57986710c8e26da3d7c015055e07b414e81af0d0219fc5718ba703220e3c2da8945129a0d2c2e7899b094d134e340867f09a5008e01a8075086611141d18015055e07b414e81af0cca0e5c01184d709b61ebc488838f128a06445798bbb159124465da8bbb16091ebe1ab87830f3203c45da4397806a036c5dc4023886611141d18015055e07b414e81af00460d5c3c1835b13f201643d78397146a009c03947af83da1bf446f40238b6612cc00a80bb03ae0e3c00a867b19ca008c3d78a80817716cc2598025032230ba03ac0150cf62eac5738bc90b6e009425d83570176199403a8ef50f3e386c0a582230afd01d626b84db00ea2eec58840bb97920054340867f09a22f7405d84d389a6129a05dc01515ce12ec012867b1dea1e7c5de8e1b11de19c40a585e7137900d633780350a4a02ec10b84450876343a478c193143902ee33785250b82276a01ac66f11e200d42e08524806b13b433780db0a4a3c2c76285cd166213b429285a3088a3c9405d8059036a02fc00a8bc115be2c245e18a39037a00d205dc2af054a078c00a829d035e02ec5e0891117460d644fe491191ba1c240c88b3b1621243e6908ce68177005457e8b7913e22b4c5be8191017523fe733827a91e319bc33d867d1e8e170418886ca91df009470d85e9029523b626285f691cb06f4454412d85ce060410a8deb14aa04b40808be9001e39cc64a48e386821e5a14cc2a7053209123d3c0390c1e31c43d348a9831e29ea452c6550a4920962bd84c7074917e633d867d0bf1023e0478a148fcf03a440347cf899202723e1c0071d611f063e087c318a20e3c62547c3872a0e5c6ce47c19b72315c1c88da28f7f182c68247bb83021d8a3d4c21506191dce6ed8f6e8edf06040ff81e68ecf0aec17d476385da38423afcdfd0c0206fc03f473385c61cca3adc27d1c551d66230872288630b7c218473585ca07f43dd43d387a6121a399c27d1a790c1e17083068e3b06540c78d668e13005456f46ff8dc61a2a37ec01503ae064459646d7855e1b5a37bc35106ba301a37ac45507b203a410f46f183da0bfa375c4af004a33920e6c0c903991b9e16982ac8daf00540d746d585c201fa34fc2bb13ad192615b8a9a8c87117c727461388a20bf22ffcd330e990d561aa8c088ab703ec11b45518ebe1e2229dc6031a7914466f28ee2899f0b5426745038be213f6164824889b308541758b02899f0adc6628cc6892f0aec54d4271842a) (ReplayFast.packedGroup 6 0xd425884ab02222b340ba8ae6806b028c00880bf006a01340208397008602ac12880150112036c3cf879d1c36398418880dd15e6005c0a58223050a19c45e240dd802a19f432c80e50c7a0fac1e18ad7002e069a06dc4db0cf619f428385570b461914365830f0ee902261cb8011017e00d402680410146010c055867d01121e7c2ab860d1249022606d8397002202fc01a804d0082028c02180ab09b6386c0448f4081b70104021867d0c222492044c011017e00d40268041072e028c02180ab0cfa249426d80150cea1834284879d0f4a1e5476581590b0e05fc5d78aeb13a2005c0a58e3702ba0af404440ab84a2005433d867d15922c1458a8af70962005c2d580f109aa0c3c0ab80450f3e1e845808e1b0e8e039471b8b1d031a02ac7a0852b1622172c2bd891d0d9d02ae33e85d10c0e184458c8665137d010e0518397008200d400880bf009a005433d867d01562cf45758b15061e12c426d8043036e05a432287950d961e742d181568157028c1cb80410022005433d867d09aa036c02180dd02d202ac3ca8acd03ae2bcc3ce830f0b5619643b286cb0b962b9a06dc39709aa028c02080bf002200543408445086619ec5648b0515ee005c2d581570f3e1e9470d8ecb1c6e05740c6811b1442326406d8b10823702fc52b801101862bda078c0151592005c26a85ab1a31037626a80150cfa010c0b487950f3a046c0558acd03ae2bbc2d581750eca2b9a055c4d502d21e543ce867b0cfa12c40ab81b70b4616ac3228ed11659028e0558397008200d400880bf009a00544f489f913ca28244f084db0b5612c40ab879f1c36028c4ec80c301b9039632c8a3a81bb00544f08681088a10cc33d89d5003a326471b8a05031a036e2e588250aed02ae1cb8041006a004405f804d018a034400a8af7165a2b3459e8a5b0cbe12c4051c1c5009214c2020c0350022010459a80db01c9010605f8011006a028c02080dd16610106322804d01e202ac02081af02b60d741ab89f082b71e444fc404195ea056c1ae804082b719a450640f18c8a2cb400f835701e22c945a281af0c8e2d02055c4450876031c1df40a3817e004401a815b061e028c582806d16120d741ab80f10ce2279457e81af0155028e01a8011017e056c18780150cf619f426d80a303ae12c40b286cb0b46172c2828bab0f3e1e7470d8795193228d406689f90086005c0b4814b04a23862051c035002202fc0ad80a302cb19c406e40a386a200d400880bf02b6013415782a501ba059407880a3172e031c0f58a65038a23da0b2c035002202fc0ad830f01ba0d5c1ae835103422e145088b9f035e05920d0c035002202fc0ad867d061e19ec36585cb06ae0d7422284330342177c0d783a316f2245449d893912560b541c98cb6835f19fc33d8e84834300d400880bf02b619f4187867b0d96172c02681110156068450640ab854a0aac0b2828911fe02aa0d0c5d109b62824502852b0b4a1eb20b2c015053a0aac02c8f931d15056e026801515ee2cb4566801f09b6197c258850516621e7433880f10f2a2d1476a89211561013602680db1661013633d867d061e171436585f90c8a199432c80d101920132088c015096212b4577404d888a10ec1dd80150d0219f427985a103720394088815b142227844ec89e509ae12c4024804c82b7056c258801703421e740b2879502b22c120d0c5570a12135c58e41658f3a1e943ca8ecb02b2057452b415b802a2b245778af302b239d408d4111802a2b8c5868bd514e21394024890f140103965dc80dd81a227f41ae8ba2817f03740508445087602fc1dd40dd9e8e02fe03285fd0876110479e8ef7017d02ae3c1896681472bd45d38a0106a62e3a00fcb35165a0d445944011803e00440168ce1003e004401684450866032c1d4832480eb29a41a88a6480db2c345808351160901063208bb28047111421d8433088206ec780401183da007c0118035002a010403680750146075c71c8ae315ce278456b80450f62004427140a381462bd446e40a3974e2f245008b8f096a0d4c0ad407583da008c340867b098e15dc2de8f4680db07b401180150d0219ec03684c71dce15dc2d185bd00ea075c4f08ad7143a274c5754075831e28f44ea825d146101b60f6801500ea02ac0368ae717922e4c2db825c80db02ac05d8033002a06442da8ae315ae01142714041803e00d400a804100da02ac0518ae303222f22055c01513c2064450240a383da00d400f804100da01d42db801506ba028c57384b1002e0ac458880ab06ba247a055c4fb0bfa019421d84410156173a05fc0db0811028e0f6807506ba16dc00a84ab0322028c564891f0bea173c1db8a52814701d400a867b0f02132c57780a30c8a191c5dd8af28147142c3d08747079e153c49140758dfa2eaa036c041065a07b400a80a3017e075c5d589f90962005c2d98e370e26386c3ca879f00da2c143c084cb1766190428284d700e902fe05181ed004601042db80bf076e173c47040bf814607b40118041017e03744ec81ed055e0a940f084b713c903764ed86810cfe3a1c2658a0d0cd228ac2db81ed0db2255433889fc817f0d7446e40ab8b2a05e406d826104be1022051c0a3008200545718ba7179228042da84b5002e052438987170f2a1eac39881f7037237341c68f63179a0edc53881a11456)) (q (ReplayFast.packedGroup 6 0xc7c053449387160dd41bd802d1cc5031e0ff80c682af055c04d81350efe1c3c30187e515d20cdc22bcf7115950566169815887d318847004157866e055a1f3c3e7084a0fa2223c47514f911162ef8ddf1cd5110627683bc86330c643f7443d84be0984712443b842a13f21f8c55d094d036e1f880db0fb610a421cc771008510ce02f87d687ef116c34942b198a60ac206ac7510ee21d2c3ef82d508c2114406a836e87db02bc0f243a38a8a0e8a1e7c46d0ca50f0e2ee842f087e0ea43de43b58c4227da0f5c07703d50eae167829a8747115c06642698fbe376c234826902650e5e1638c7a872703d459f436f88a20332134cc930915099613482650565000e02380770005086e10d8dc886d709cc11c84c303ba13b41b585210a462b840e9433586de064419a4367840237ca08bc007000a045a1adc02b1a690c9e16081f51cbe1a2a18cc3f10ffd0c3e5b5841e818f0b9c0c081e102da19ec16580c719f604ac61f40c7859619ec1738181020238b40634301813603d455042ef994a047460142b18e3a310a0f3c43903cd0abe15b8a4c855711843df42a582522aba14ec35706310866105821880bb0bbc02e427585c61d6a113c27f09b102161a880848043089c0104273898630ea12ec56113d5094e2378b4684a33b5c50c41d38fc22b720e8c1d103a508ee1758d10845b0054116421d843a1772112c2290e95087e14f847e8433025454441eb803a2e2c0a441e383e6078a0f3c43f075e1012036c33700d9078e23483010e4507262dc8da8836f04fc08941af85763b8a0d5cdff045d069e1e582428343118c72a417f97962e646d4417581620cca0b8c46308a211fa0b4c1c5037e35020b2c4610d2d057629c875c824b118c076c2c10075035634b85a7090102de6838d5b031e312203dcdcf1a0901961f887dd0ea608fa02ec5930d41010602d80630fa100c617282c30302035401882a9087a111c0808245024a0194193403180820b940c08de700ba01ec018409d999a328c08e8c0080f70b9416180d500ba06ac1258181143e131406081e7013a0782018cdd702a200c403d405d808237ac1728de703020b0c0d6814f00ba27bc05b817680bb0b0c0c081ad05ca31c42648a1f16e61f2c02e873481ab060402082c305ca035452581010565019602f806503c103561728041005e2954076404185ca0b0c0a0813d02ba0aac00a82470d020abc33f867b0bee1b0c32780410dae03540d640418556005412282470d020abc33d8b9102ca01045f48f09018203b469e800b02ed059634087eb10562dec0b1c44d05fa20820aec2ab002a091c222843b0cf619f42f98d0f0d91056e23783370bf50566554813282af2a841de80f50b0229ba0a5c1ef0f91046e22f804281e318c431584a681cb167c5ad8700819b0aec62d40c783021dbc0ff81e11be61f3c0d640c3969e04ca051c5e50431022e2cd8597094d01d6275852080db38d47004067894209fc10a84a309362412029c60f044a0e9a025c52d0ca1010e226847e806b11a41708ddb0fbe2f2c34b809b0b021b6a011c3d908be0fba00fc4750712165c1df4017840e082c2d180171b8e17240118dc31b7600d4029835d1d361bbc3768ecb1c0639843d283ed010a36946d9860f145634c46a884db02ad005e6dd820b006a007c6e180d1183a012c6988017019e31641ca80770085014e0678c588097183c5178da518b20d640298e7d1d35007e29c820d040e082c2d184ff003d010e0ca8b8b193100d60648c8e803f371c6e18dbb003e34c43078da506ae0e3c01a8c8f018e030c1be83a7123500d611d8c1d019a31640b1804b09b636cc5158d508047034460e401f896207b400f8c59018603346478c1d04ba0d7400b815d1b663b2c51587a50eca354200fc01d072a065464c88db11b21c5c16887ab0df2124c2a9808b057605fc03b81c88023007c4068011006a03144f6835d16a1007e021811b01ca046c4068067008600d427f8011055e19fc15281e101e2028c00f8af714ae06fc58a8ecf07ee01b200fc4ff0cfe008c52d81c5167a3b3c1fb801e804719fc0dd80231d9e0fdc03a40a38c0600440218015053a19ec33e82ab11f623e447b814b0146091c47385e502b1052e0088035029620320acc159091e23ca0acc45108c22f9c23f828d1e09052e3c78b4881e30abc15281e10cf619f4155827301e206bc57c8b21091e052c47988fb11f223dc47484511c4d052e0dd8a6106ae29a2078c2a5055e078407888f716422be40dd8a5c8237004401a806700860054157829d054a19ec33e82ab0cae198c1398247023607840a58af914ba2c8424781bb11f623e447988e711d223ac22882bf0a2d052e15782a503c20aac13986c50d86052c57c867b0cfa2d9452e8b2104a606ec47d88f911e623d422885ad00fd052e00a82ab053a091c33d867d11fa242c4868909120e2c8415f85b30221046e222843b0cf619f406e85c5077d044622884610dfd03c65b1864716c9039624783131c9503762478b7e81b7115410f40678086004403385d90022010c7a38067854a0aac27d8067152902fe0168324817730cc13a817081570aec4f18a9081470ed41228ea68113114465b404d89360ca2021c01116a9010600a80bb159a28940ca8b38806b00d40088b550cda3bf201acb590023005433e8011072e) (ReplayFast.packedGroup 6 0x34ec54884970bc2152c2fa431f8f2e09fc5158f7a8377180c2a0416981360ef429e816903750a7e15d829e84d70b441b7422781ea089a121ccbd101602c4199824307a61b6418f878f04d6211a18fc0b1108a0fec199883d05761e3c2ff88408487202c18f8243088e02c419982bb08a21e2c41984b51115111e121831f101602c419983d3089a3a5c3c588a087f70bc40588446863f202c168831f0576095218fc24307a6202c18f8399089a0b44058833303a60fec3c582b710ad0fee2598990873311ec366431f84860f4c226880b01620ccc44c81f30862138c4ce41d381622b840e983bd14ee0d041fd41d395c2163c18f81d3064a02d620a80b4837732246b483bd037614f46a6424387a6202c058833307321aac1218790873302c41cc44478b222d6c22343fb84a2074a1ccc47b05e2065c25b83fb0da6164405a839887a72014405864907a602c419986b50ad2113435a8431102915a6434889b03e6138e1218dd487a702c4199880b05a2192427183d3113e20bc4438461057207bc31543d39ea207bc41988271042113c1e944e381620ccc2398649101619042b48783113e221c227878b1e920adc2c088550e4a0ef421b84e3068236123c1c4830f0e1f7c3c1848710351e0e19988088c831e0c44f88970c82221a3c1cf510f0607cc227889b1c4e218a3c5cf491eaa16040de81bf077a14f463e46498f321a94405878101620ccc0cb80f509061e2c3c987050ea6047c32480e70c4d1e6640586a50f321e7c121814a8f3f20b43cec1f31ea11e6605881970f32039c31387e68f3303d42418b4b0f151e5626385788eeb065c07a8f1d0241189e3ba82f10162020c0a783330d460a24313868f04950dbe0f7854f06dd1e463c88899092e218a3c8c1f3050e3754433478f908a125c41b47839ea207cc4424781908220743bfc1f51ea1192641b864910691dd61788091011a030426b414b8572052a25ac2bb09691dbe19b8708816b0cdc05880b515a21a521e9c46107a51dae4ac854512b51d9657085f3094d1d6e2cb8f791b0919c629e81790b1e0ef2025cea30095196632c8671081109a651582688eaf160453b4299805600a414c8abe8e9303d428347478b0a11f2375c33718ea1baa334c4a70abe19a2375c33708de29dc38b8e350dd51cd6205851e8a5b14b427485bb0b4108b611681ac86c319f41b0408398ce041426b838b010513ae25e8c2888170cf4275840a8e6311c4546471d86f60ddc26087d484f70cdc63a827b0e391c9e1ed81668a4f127c29347239b96206231bc843108a1ddc41a451588de2a3431a8515011508761ed821c84f711bc38b83bd077638d4207827b0c6e1baa38ec46f077a38d4776840e8e2f0cdc3e8421b820e086a384c46f077a0eec7b883890e110876317821c8e1313c474746ff88160f6c74a46fd8a5a094a37cc49b18d11bbe070800e839f04ac0e746ed8a5e1eca375c5330b411ba607a84fe8db3114422789788daf0afc43a431f8b1e1f840e9831f04a11b161de87d1003e166c5768d8509ca157a281c5f116be140a34ac375005a0dea27bc2150c520b9c13f8b671a79132e27b84eb06f5094619184cb04a11a2e19b8a828ceb166c0458571141d14660a885f30a3225422aacca107c6357a250c2bb114102d619b846f0942398c05a8f5c8643376c3ef8bcb0aaa36a212ec02d1ca5025e2b88097076e0e9c12e8321094d19b60958b528cd70dec1bb84c1065519a60c281b28a0b0cdc5658a7f0a0a0dea0e1c4630385134671a840e84f711c426840a1814209ea332c665130a17a44d946658bce178c4c344ab84fe12aa327c58100fd09ee10a827a8ae315c42b084a6849311344ae8e2712d508ce32786590491005600a823286ab305c14e83551b2d05ce16f81728107042c7318e910105144e2898519094d036e07480da8c4b0f6c2ee4541877a3b6426a451587b638021b3c56906cd137657081d30c4a163c47141d39a12074c28a8f6a89a7137469d8e6b092e15042f084d28cc7060410081ac8cbf105422b465b8bd2178c4614657861a1e1a329c5e70c99194607483e68c8f0e0c72c8af08baf038c59943e58bce03a41f243e18bae038c1f0455f8ade157c2534641889e10c2318c5e701d208aa315c44f1ca1162e24f8cf489a7134c2c54617911a04dc41444999bbe16ca1c0c381093118464478eb51125183616085568c0f115469d45f985aa0b4c46a45f58c2e1dac3a245098a123bc22f2c18316d5176632e8ce11c2d174672a88608b9336e476b8d9c8a6307f429845b38b66223a2dcc2bf007516ce3bb88508aa311442a881708b4b1b8c3bb45578e4e154e6ff80428a630a0c018450b83e60bfa284c00b07c1035606a8b0a8a0f18d439945058982022a27fc6290e6513f6312861b094d061e0c38b6a89cb0f6c52144e38712157c3db44d9866e0e0c56344b788ea12da053c3dd014d135e2398e630275135671287b288af0cdc34b86950b02180c22b43278a8e0c9a269c7b50c2d0f9e15b85e707ce0bea268c635151a0ebc20744b78d42164436944b59a3a07bc6c344b3848608fa0d5c45103561dda206c0591ece103221dc27f087512be07484ae87cf1d241f344af8bce0f9a256c325064600147b342f78ea61ba468982f68957085455544a1866e101c5418aa107b60f742e08d950fc2))) (q (q (ReplayFast.packedGroup 6 0x906142824100ca0944357844f041a113c218812f06dd103609e8800850b019436182508483019412886c3050a04f43578240850b094403286290502113c51980f51ef60b740e1809b05090fee6ef817287d3159450743938ffe34743f5438f827a1ffa134c44f09061e246ef813d04d109de227830882d31acc0b4844f041b0bf44344169889e0b740e1820d00fe16040b440bb84fa0b8c227819b05be01fc301858104ea34f452884a309360034062825280af0b8c13e821515aa02ec02b800c848309044004269902e1c8c45182fd11f9089e15f87ee82e7113c31b40b580ca1af4113824900ca05cc05a8269108e04f424187871bb6113c400846305ba0bf40e18133013603d44348629050209dc142ca2b092509a6142844f08620b7c09e84830f0e09041b7826901310dbe227824105fa218a142c13d09061e1c227824106de0b841428269850209a21b7c44f04820c2617e883682e7089c2278065027a0dbc0b983c5079225cc0dd88c882e7089c23d8421089e0dbc230847f0f0e1f7c6ed8065027a11bc0b982410b020c241428bcb09be180c1fe809b09a90dbe05a822706de0f141e489ba86df089c128c47b084201941888d78844f089c35c8064844f019435e822681331f7c6ed846f01322f3c128848a850b118424087871bb611bc04c8309179e094621f8392844f0194113825108c204f422784810f0e04d412042518792118409e844f08fe1e1c09a87fa848704f4120c44f0ff610c43f64227816a211c05a8065027a113c40081d385ba09ea0b9c07f1b520b7c3f640b58d5201960328173016a074c44484e71115074e0e9847b07f6050a0e9ccbd00ca090c113824300ca05cc05a80b106660944120844d14ee16040e9424188f6089c19b8e3506de1b4a05ac2850d6a02d2032c38d00c9012e6a9804a802b090400a436f882a0fa21b3c2b70dad0c7e165836686030d94206403183fa00c2033c2e700cd04b6163812c8103161404040b5816a32f2086c09b086e137a05ac065110e05cc03280b5050a1a9429e847b0842113441e888b00fe066c71385810c06217c058810d09a90a161218065016a089a128c2d1059e2582113c8790796221205accbd00ca05cc05a86a5089a178444540b580ca05cc0588a770b0202d429e844d03a701fc44540b58162065c07a833300ca05cc41e888510be07cc6ea874f0e0a047c07380e90bfe213a032c24302e60a1405a81d300ca0c041138461078a1aac2ac8645089e0f241f58251117225d425980431bbe01fc21687930ea6134a128c3c5089e0f443c987530f12377c03f85870b1210b41f582511bd21d7a128c64506dd089e3558559089e0f144e0897704d6252c35588cb044e37f411b825109a10c060b981d3050a090c05a86b500c9089e465898d08c61372032c44f07920f141c788c912e60c044dc82bb00ca1d7c4dd4065878a0f2422784630576282c4cc8065046e089c4c4430192e61a8c4dd8dfd05fa08dc3af807f085a026c4cc80f5056e1604301831f1311074e05a8285048605cc18086ab0d6a163416a86ab0b1a0f1423081d31292113c10f41d381620ccc23081d30bea10e621c87508beb08fc4c58497130116361e28880860302d4121824987920f1443d40b5850a113c0b98337082a02d412485590b1a37f418082368b1b1564458846109c6197a278ca770dd613c4036455985a20b5416988be850b0a1465e438f85a20b4c45d428584860f140b985f5050a0fec058838f0666257c1e28de9089e087c2308880871f113c2f0889f01620ccc2ac844f0bc207ec45042858bea090c1e282850d4a02c4199887d089e2204713885c850b17d412181730d4a113c2f0889f016229dc2c7858d0e2e0ccc22785e10d4a15642de8d85050a03bc42c865101d20e3c65345f588f61b4c12183c9078a21ec2278243079205cc2fa80b1066629dc2ac858100fe226a2fac44f04860f240b980b1066618842fa88968c430b3c43145f5866e02c453b85f5032e03d410f82fb08521d343a784950e0a047c07385ff07ca214a2ffc0b1032e11bc19b83bb0716398c0388a770b36007c38b86270eb636143ca83788beb0ae415b869b105a1b1442945e185aa02c43278a768b2311442a0456985a6087a2a5c2bb1111150615d821e8a7b0b4416a897a89bb0adc10f44d1813603d426e44b388c61b920b9c86d048605cc1e2886a895f04d43c3417388f605cc0a1424988de0cdc20a8d390c420fa43cd8f7100da0f74565805b0b2e144c34a80a9001d05ce0b980b5882a02d4259417390da11ec0b98142826b0b8409a4173848612bc1fd80b102e6269c1998a770b0221dc23e8248895f0f2443841bb85be11ec0dd449388de13420ddc07f1e2e08dc0cd8581013603d40dd417382e632f209ac33708de376c3ef81350266026c07a8a771c6a160434c840e83cf3c5c03f809b0ead05ce43681e704860f140b980b110d611cc19b84150a360eec2498b9c82e7090c25783c5089e02c4199899301620ccc257844f14ee160443b817300fd079e2578243197a079c4b489a9134a11843ac84e388721f920f3c473078a0f24227899f136202c419b83330dd629dc1dd899709e2079c20a8e27135d12ce058876e84f708dc78b80f5013609ea257c6a5048621c41e4886c888f151469d43d3862e12ba1b7c8ab115e) (ReplayFast.packedGroup 6 0x11fc3c387df051e2b0409e895c851f04f44ca427b84f620e213cc44f001a09e4147830b827a21da147c461050a11fc3c387df027a21bc5608838850b04f44394279889e003413c82819126211c0e7880084f309e43fc87ed0ffa09ee305819a84f30b842ad889110de20fc0b8819b14661e2430180f51bbe1ccc2d941cf85ba156a096c3cb090503ae33d82e7030207fc165812d039e03aa13bcddf026d05de140822901cb1e1c021405182e237fc09b400d901e05dc028800d015e0392120c3d70e8505de028800d015e0ccc120827b02ee09dc1e4889b089e20b415c851710c509de0068051048209ec0bb80af066609e417680af160e03d4199844f08c20b547a484810b021e1c3c9873b0ea609dc43182ad104109de13b8dd502c207b41f6427b80a204f4405417785da02bc1998b07021606040ff817684f320cc15c8869059e095213bc2d504ae0a3c663424180a200340578333048109a616a821e84a30b54156424986220c4c11442418b2a081c05987d880a3014465e41d390423474433412d84fe04b204cc59f013104961e48482813302cc53b40518132014400681250406074c35c87fe83a71abc12482e504820a9c35c8463113212443c38ddb03a6395443342498d72228204cc7e900a2026440c86a9103505fe17e88668133118c092800d04060b9412082490f0e1e243c68ddb0fbe1da472a8bcb02fe026c0ec825110ca218c1e4809914ee0cb41af885c84a31f7c24586030406376c0bf81d9179e03d45e5809b0e66205c403849514ee0f4c40640c78166031a124c4630487113c23f412580a20494113c6bd0ffd04963598051024a053635e88a0824b118c028844f08fe118c3c38ddb1caa049435e8866824b00341018787062208a2076c0c701820c7a028c12500a20034357820301da20043fd8461079200ec0a682270a621faa076c6af08c6090c1248ddb1caa09441408229113603b4419425190c603b441042498f0e1f4c2488d1d1059090e23186af05ca06042988241113616e442c424188c6113c53381e78f0e11fa0e9c28106190496361805080af036c3f74051801a01440e98203024a340c0f387fb0fd60f2402b41e78cfa0b94227817105fa1e246ef8d1d1b9620b4410881f0a8a1cc410a827d058600f45bb41259a06225c3fe8125105d074e23d86830d920146359800d0406014409a80b30b2a29dc0e188010fd609e43fa41c3889e05c417e87870f12377c68e8dcb1066208440f827d045106ee0c082e514ce083442c816984fa00c2028c00d026a227c028882e826b0b940c08dec816b152438d40658a9e272a02bc369026d0036006883d089a015c0068065027a1fda02bc065016a1abc02b800d111502d617e80b500ca003402b888b0d52222205ac46308fe1e24519800d016a217c6ef8dcb01ea015c0068065111618d4399884e816b00344434057889a0b7c032813d016a003402b81351199015e05a800d110a1d643f2877100ad04d62c2807e816b003441e80650d66003444580650d860194006844d027a06ec3fb405788c611fa028c2c10a9e0442006c05107920034420800d00ca090c0328051001a0a141e2844f05c2079c41d400d80a20f24032800d016a1abc02b889a816b00340288065027a0f243fd82dd0492113c13d4057801a0144032813d05be0f241e2844f0ff6079c43d400d80ca02d4028800d0d860192006c3c5089e003402b86b31141015e09e87ff05be079c43f400d80ae04f405d86b310021acc1e2844f08c60b745198f1708fe03d404d87891bbe372c440820d10b229dc138800d0b1e39fa05dc6b3113d015e1e2813d089e118423f87891bbe1e1c3ef8057090e372c09a87f101761fba09ac46108fe1e1c6ed82df00fe16040cd860314662f2c07a809b14ee2174399884c80af21f409a87fc80a3015c028828500c9015e03280570d5e0144120813d082a113c0b4848108c220020b4c7870fbe200423082df08ad015e0288057016a019409e84830f12377c3ff87fb0a8a39dc3fe410f8ffe089c4eb87fa80a3014403286af02d2113c23184810f0e376c02b80b5021e0a04171844f08c612043c3836f02630854186884680a301941898169089e118c24087871bb60144087c4631caa20da028c169089e118c24087891bbe015c12080b500ca01442388731066e070c07a810f020e04c404d8c7507760e2c007807101a60c2c67d8c6518f605ca0e1c6350e6605ca0b4c44f08c612043c38ddb04820b740e18133013603d40b48415173905a61208057089e074a02bc241016a01940b48057050905a603286c300ca02d4120805702d204f4359880082d3120c3c387df00ca02d4120846105be1a5c2c0816904d229dc062800c82d304f402b80bb09061e246ef831880af1b0c02b816904871acc423416980ae09dc227846309021e1c3ef848b0c06376c5e780f500ae1e2439983fa80af1b0c3598243089e05a423184810f0e376c16e813301ea1e2402b8ddf113e22843bb88588487118c22784af09010906121806504820a12121c06504a2090435788470482103422784630902090c3c3440d889e118c24087870fbe122c3018ddb179e03d403280b504a20904361873306df118c42088450b7220d2142c13d0fd9090e6ed8aa3106d090603282510482090c357840c8487019412082850485)) (q (ReplayFast.packedGroup 6 0x4a4174827f042a33e45e9824714be296400a861d0501008e02e803b01d6008c227800d100602f422f847f0f0e1e4c6ed877b0ea63dbc0a580ed0d4a028c42083c90f0103b635282ff03ea1fea05ec6a5111a0f243bf40a3883e1c042cf80bd01ea053a02ec03b01d6008c227800d1d2e0174051845f08fe1e1c3c487931bb6377c3a98f6f07262a6c0e986230d5627dc2cf80ed05a2052c72780f383e620b2051ce9705ea11ec0dd883f1052224468e87dd0ea62a6c35589e710c1017601d80eb1d2e0bd4011844f001a11ec07982f10146117c23f87890f26377c3a98a9b03a6049407689e7040e0172092c2d1043d028e17a847b096e180c227888f1122028c369862d10a103ce74b844f01e6117c23f87870f12376c6ef8f6f072503ce3fc84630ad103b6798881c80bb11e402e8593015e0fb41378196807703ac011803b01da0f2407987b90f3a2012076c6a5102900ee0758023089e0034092803b1122117c23f87871bb63dbc07688450f721ffa076c44f08be11fc3c987530a16226201dc00d004603ac092844f057605a422f803b08fe1e1c3c487931bb6377c3a98f6f1cd6125c2ef8173030e03b43fd87b90142258a0c3c2f508f61b4a0b9c44f08be11fc3c987530f0e376c7b782bb00761fec3dc884105a208fc4294169801a008c07581251a0620fc22781690e9a377c223888c82d30b443b3412582d22244316844f08be11fc3c38ddb1ede1e4c3a987ff0f722114092885682d305a4355862d1a06113c22f847f0f12377c31b82d10b2105a668186ab0c5a0aec227883f05a20bec24c874c814304a41cb827f0142291a092c2d1047d03ce17a8cbc81db11fc168829e81d7202c09e802301d603b43548023024a113c22f847f0f12377c3c3877b1bb60e4c07d871f013605a407940ed81d6008c3548023001a1acc07641698e02167c0a74151865a0fba0a7c3bd0c060cb41f9410f81d22142076c7f9111a118c24887891bbe185c44840eb81d6202c09e80231a0603b4092810f0fe203f40068115062233341e487fa824b1acc01140ed827a008c00686b301da1fe2087c44f039e0c22075c0230cfa11ec0758215021e05a41528142821f043c40540a18cfa0b1c4ee818305d608540948a5f02a2053c3198b6b13ee02840cb410f8386008c35486b3027a1fa4079c44f08be156c0e7828d108a00ec42040eb81d6340c01140eb8046003407580f3089e117c23f87891bbe03ac09e810f0d461aac425887119d621d2087c0eb027a212c227845f08fe1e2424a88730bce07a2079c13d10dd03ae22780eb021e1abc079410f8fe6073c41c40f381e6113c22f847f0f12377c35986a9021d03ce227845f08fe073c3c48ddf0d5205ca075c0eb0486118c46386b3024a234a075c7891bbe21bc35786a91122113c2d940239036008c0e180eb041a113c1e887930ea610b430a80f308062082079c44f07a21e4c3a982d5050a03cc156881481e70854227842d0c0609ec151828f0cf60b2413585f104fe2f4c3f5881d01e6061c4ee42a3889e0f443c387df0eb220b2142c44f07a21e4c3a98403050a0a3e22783d10f261d4c74b8cc6850b1ad4135c44f085a182c41741c3801a20420ddc82904d62242075c023001a06ec07581c3089e10b430a83d10f0e1f7c16a807f0b020a3c41b818103fe1d8c142428f889e10b4305861507a20a3c3c387df0eb2218a147c6b510c9070e22781c308c2113c44683c909223d2421887870b0220fc6ed81ff0f7617443fc41c38d6a184421640eb83760834011800d1022070c22783d10f0e1f7c10a82c705ea20543ac82490be209fc0d58bd301d62012124c47b0da1070e35a844f085a182c40b41bb8046092400681c303750a062f280f28387113c1e887930ea6070c378844f07a21e4c3a982d500fe160413d828104f30f443c387df0eb222620ddc44f037624ca124c20d004600341248279089e10b430a82d508c215044334279889e0924216860b04f6082c22783d10f261d4c16a807f0b0209e4140c2d505f60aec42287bb0ffd09e622782d500fe16042168603037206ec44e827f115e0ba40588aff1c550926230843905aa0bec15d8890841b008c403846105aa113c26e41c3889e06ee16a82a2835717c421d419b872a2fb209dc6150759018639982750f8601847528b828047206c011800d101604f409d844f04f61fa20a6c6b90ff904ee09e8461089e22343fc83c9092210c43c3883f1bb63954124886081db113c43080f906620f244464023889e003401180ed0d8626b4140847f0f12377c55988231a3a04d635a887481db008c006880b027a081c22781351126200444f80ed03860532076c22f0f0e083410380ed037606ac45041359efe081c2278135027609ec23f87eb0f12377c68e822682771fe444781c30d7a2242011c44f001a09e4147813d135a21dc437883905be066c23f807f0c2a1e1c2c0885b0ef60ba423b80b102760ef407a832d00450a3e22786c305010a1613d84350fe10a0643b886f0fe609ee170855a84f3113c0068279050a0a0409e887704f621ba140c28505023dfc23f87870fbe0a3c5878ac10fd90a3e35e886e850b0a141864279889e003413c8313050a0a3c18543139efe0c3423f87870fbe0c4c10688008627389c41b8ac110c10c36421888f039e1ff2147c4611c4e) (q (ReplayFast.packedGroup 6 0x28402e8f7704de045c28c842f1cae27bc1198f1501150176570876500b9029e351862d027a029c4388875104621bc09b8dff0235029e01186a308f202c417882ab07060eec031862d027a0414047820f0eea1c0c48988db04ee245a020c015027a00ec23d804110ea00ec228887705be0cc2020c45d059204a40588477014e098a00ac015008220d2044c5810741010601180f10112010400a80cd10a621440f9845f01a903360aa80cc81e3022402082f50c8a0922044c089017b02f40114089802a00ec168812901e2216423080b108ee3d940538581056a2e32020c0230082022400a86a310a902260208015011202f4168885710a6214422682bb03e6190a05ec47901622d5a044c041002a0224058815b10ae214c42681a7050d022600a86ab10a9010601d80150206215442c808910a202f442486b50081040e16880f1816211dc7b2885710b21604189408988ba19ec23980b1070617ec33683430486023c0ed4083812a15ac79a8218802b0054402404185d202c423b828f0bf60a141558f6509e601040818f770b42023c29a83a71a160c745b5405d88e602c42fd83410ae2020a00ac0150046022402e82f50216052c078810a82971174164847905e219f409480b11eca09bc5768c7b07ea05d2078c0f100b9042e04480cd85ea11ec32286d2815711e417880b10bf60aac0ad8ada811318b402ec03b011208ec02e80890592052a044c64505ea0e6200ac01500460224176802301121a8c78686a505a202ac079888f08be0c22055c0f10113008c085862d05ea11ec369815d0156114405082d10112218c167888c8157114405082f105a20a0422888630eba07bc055408983e6022406685df0a72025423c82f10cfa02c41c182ab030e09bc0d585fb077e31b479c842f00823bc418d89ef011607042ee428183e6022406681ef8bbe14e4041c09501623ce4041415d81420bc433e889910ce07cc6ea87510ee20574448822f089609ba0aec48301620a02085c62d02160b4444e8451105e0a6c44b410b8046042c16880f302ba1144185845f10520a6c446415d9122117c185410b85a20ed42c0810b02b903ce0f780f282bb0b440ae883111320ab43a587510e521dc4754848301360a061e5818382b621fa0aec1ef03e6255a085c2f101620aac0ad81050216023c17a820f01a601cc016815d074d00560c1801484770bd423d82808307060c17a847b0502008a0c1c2c90046052e22e8b17025202c423b8646814f11743238b16802b052c168831f0046228444f8451014e224c11782cf0f12005443440a79142114404a82f508f611cc25588690eba02ac29c85df014e02c47b2823b074e3ce47518328814f2b8404a82c704161c541f482a7030a060c27e84a7063213cc05342a183063b0a053c473058e06cc18082a109ae398c053840e866302c423b864f1ec90c7e168802308c2059605884771eca16042718164863302542b583a70432082c37086cd0a1e195433083c3094d052e01180b105a22bec2c0814b106220cc189c45100fd052e2c082d102961d2c3ef816510350c3e2288856861b182c5f3430b9d2e0c262268e4e802b111400a42cf88be0b3c2c843078a1a3052181ceb3064901be038806f001d0c0604889fe810f396c04342ed812a0c0a175c46f05b719b404742ab8162319a152c38316550a7e059846f053d0a0622e8262815f0bb4057812908ee107c1c1828104dd071e07a87e304e21cac0e342a381f629ba14fc3830e7a11241ed8b7284c7098c147c0b108ee3d9402585fa82ab02c41344109815e0ccc23b841f07060efc08481030bf6023c77881551c1e0c74187428585d202c423b8c6707060efc08481030bf6023c0258ee482eb19ec22e8129070e11240588175077e38d46328e0f0602083c069426384c61b42135c38304d50a0622483fd0bf509be23b8129070602c463384490bae38d2135c66d048711bc39e85fb00960d0c12141978bde1392078c2c908e2117433d838304d219b405480ad011e003c77283a5073a00dc2ae8039032e03c4350868f143509a6238845d0cf60e0c7b285fb0cda007c1a1808f07520e7404580f107b63d0c1b0424788ea02cc5d64243811e3b92120c56d1eb108ee20a84f0846b11a45c64225844a0bea106c0ad001d074e16a8d8883871a3c59141bb8e6a14920d5c1850a6d065e2cb8aed011603c427241878306342a0b9c469024e19e412084de82d307fc6f9414f842a093209dc41114fd049611a8bf881db0b2c2b784bf0d2503ae3ee8753035d008e011880e81ab113420c40c381d2213a050c27f042a04a40508397030a29642f6823a807700ec011888a807700ec011800d1106008c42f80bd88c20b6c30a80bd084a2f9a01dc1c301d600ec06a802301860ba407682c9042a09fc436844d0a0614ec21640ed8046113411787930ea621b4678884e8187118407681ab01ce1fdc07d82e1018503b63fb886d055e213a075c03b0046113411787870fbe221c155886c81ab1134006802300ba220c1178789007622246ef888501aa21b201dc13d0075035616a80d51a7616a403f40bd886a03f409d40a38ea633c202ec44d00ba008c00680a31106222c216860b0d6a221a051c54b1106222c22f826880bb008c01d813d10d900ee0e18023089a08bc3c38ddb0fee0c1c4454015858e) (ReplayFast.packedGroup 6 0x5404480230236033615b87890f261cdc3a9823f05fe0a4416881ed0142211404a8573036205141fa40bd812a15cc165816881130334355816d011202f422f813508a211fc3c48ddf019a1a94018816f0ab60a3434486b30cc905be35988c082db022405e845f026a114423f87871bb600c47b787ee826b033435280890062215a066c089017a00c43f780d910b102f601180890199028e0b7845f08fe1e4c3a9827b19e21fca044c6f501121a9405187ff055e1acc43a40a3817a02260518089026a1af4450813d0ffe036617080bb889a156a044c0a308be008c15b82af0d6a22843ff80891719028e06c80a302da02ec0b7c877055e20020b6ca6b0045058e22f8043089a179c29481e88147028c06cc6bd113a2284587838e817702ec58782af10e502ee3f984cf0ff9028e22f80a310ee0adc05d844d043d028e1f580d905be113422f847f061a1e4c051887281b3036441c4143811a0832092c2a70249041e0138bc681cb0b4c08340b9812202e2056c0ad01c90036111800c811b02340c34137826e31140c985c2826f34bc1b68d6c822f151c4e4410b87f2046a083c2e105ba25ba06cc0d9008103ce21b804b1c69036641f84cf10850336535801481770b4416a8846814303cc05040af83f23a4a041c76b12a5019e7b884f5158d0176228889c8063008c23d8223001a02bc02e8143058e0604172803103fa0254080822c80bb05b4041806700ba088c006846308a211fc3c48ddf0f0e081436180bb0d6609f4114889f163e20ca05dc6bd08c6114423f87891bbe0bf408585e310c9020e033805d0d8602bc35987fd015e200423080d880cf0174359806700ba1af4111800d040a020c13e8463089a11fc3c382291141020e033805d0d7a045a033c05d0d7a02bc3ff405d80ba008a030c3850a250176057847b0286017405780610d5e05bc03387fb1132226c228827b1119019e02e80610d5e226c057806102de01743fd82e11132114417e82370dd2218a02ec0610d5e05d4033805d089a20a413d883280bb05d4231816f00ba02ec450405d82ea0184141816f08c6088c006844d0406017411481e680bb017408b406782ea019c41984630446003417280610506058c10a80cc80cf05d40308ae10446003404180670c5205fc2538681020d020e0b7844d022e020c09b417f858617cc27b4175815e05d43f580af02de01743ff4175815e20020b7c0610d7205b60578cbc8263377437340618046088c006824700c1042e226811705fa2c4c4104061821602bc111800d08f61b4436482c305ca080c188845d00c202cc0ba845d02621f644a081d916e631d450f4061842a0b0c5f085ef00c218e40b782710f862f7a030c21505860182085c223001a091c23d810b0446003436886c9040611740ba829f016604ac072817c820f085410182e5058609d4399816f02da041c0c4817d811e00020bac49b093a0902098c1e503c216742cc82a7026102be0118223001a29ac057417186a636ba0aec4510dc61a120a5c667049502be111800d177e088c006813d08f602bc367413183863612057c67b015d042e33e867b0d9102e60ff8181058e2a72057c45d00ff0424057400d802a010403f800c814f19f423a83c080ff1fa422681ce801b003400a80a7017201fc35986bd0ff2008c04a856b1122224c5318171020b0c843c3407f8082029c00680b9002a1af43fc86b3020a20a4448889300fe1b0c44740b980820054053800d0172223408587f9004604140988747112504c608282dd070611d478b823705fa026c07a8861077e1a6c399410b85da008a05cc0150082029c00687f908c602e44468829112202ee2a9813681730b7435c888f111a20a40be81f10d52224c50985850eb221840e38a6e8107377c259400d8216029c05c804105ba1acc00686bd089a11bc2318f1708fe026c3c3815b0642020c3618463114202ec3068832817301040988451001a02e416e8129046e026c07a873d0b0211f4228868308f60bf436484ff10d104c605c800d0252026c078873d089a160423e88a082530b742268f1681730b74098800d08de1134357847b1e2e08dc04d80f50e7a056c28384210252118c17e882110c602e442e41318d52113416e823701ea141c08b41298412025431f8674822f11340bf407f858201fa081c1030ff5042e00a87e881b318343f5405d8582017203fc17d0cee0b74231812708fe08dc7138be700fe04443c386090c0a161c2a687410e8a0364109410588a22242081c7eb026e1ffa04bc095030e0e0c39e8e15158e003c1a08096815302a41dd40f188de19ec22e826904d503962378dbe8173114409b83cb1c15010641a80150082029c35c86af0fda0a0c072845108c611fc05c878705060b8c09840e588c625f40728ddb0342259417187a881731fb44228613106d010600a8041014d02ae36a80b91e2d010642187ed008202ac171821504fa118c42380cd8cae010a055c8371426211a020c7ed0d52118c22682fd108a20dc020828d0ab608dc3a4883e814f005465e40a1903a07d442040418aae210a00ac13d0082005441c4041827a010400a884a80bb151c08840418082005409e847b004618b402e80a102961b4a050c2f102aa018e05584b680bb008c23c80b11eca166c17882ab07060eec031801f0cfa029c16380950542))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c01140b5816a058c182892c82c7151c2a288de82bb05040584159822e083a0abce3d1e4105562938075064601020a7c4e10de50536074884a828b15b41f8412d9aea35e41ab8d80822f045c096413d8fee3dbc4414135866e1c7453b412f9016201409787e8825b082c40a4117822e203c0ff8805016204fc10481ed101604b43f486a7025f078c40d412d85a20e8c40c41299d4204a46c985b11b1904a675081290b56362a094c5a71d4104461a88c18807f00fc63b811082370d740b841178162116406480cf041607fc1048d150db60bb470b8057073a06640d181a50ac2012c0458539145611b40f6811702563a2435682a902360a2c12685df10160bfc3a68ddf0d0e206208dc2a908863404122857f1dda177208bc4f300fe059c2ed81d5056504461a980bc821f0a2c163814e8217093410a8288820b04141aa829d0ded04262348dd8820f03ec437410586aa04141ac834b1825041660683531b3503e64388897111a02ae32280b10156225c3fd82d31ede376c387874b0fca2f8c44d86a701f1040e074885281f306bc44c40ab827e02aa078c60b05aa0d1206dc4110145020e1c1846d1a2a012c1df405188b2325a018c0510061019604180650a92045a032c065138902d641680b5110903662e08aca81ab147c3ea8ae4819b0a5c561400d86b200341ea40bd801a0f3205bc00d126102c600688128157003444a40758a4e01d2051c46902ad022672280370bb1020625e823080ff19fc34084a680c70a543d1405d83da02dc0c881931861015e04a865c80a3179c2f188c48087010c30c8d8e8087177c3c286191b21010618380411b6e0d646d0404186ba3d1201dc5e30bce240a018c65b11ad008e2368448801b00c4403803b08c2015c0218023001a0104028813d0ffe113403182bf022211fc29c87890146377c361810280a31134021803b00ae010423080808083010422680511c4e04f40a64051827a1fc2020c44d00461174006867b08c211fc3c9875319e201fc3f9403b8076015c011845d0cf60034028804080af010c02b844d05fa09ec044886080af010c02b805110d2184c4504057801a008c05e8463024e0144434883304220bf40d082d901f20af4213870d0e1e0a4c0ac873f02f621dc12b82e504060584127404380ae010c02e813d01b61ffa051c0950589018e3fe81050ffd017600680430406018c230817700ae04bc031804300ba028c083405d801a080c230817704f62c3c02e404380ae018c2308042810303c423f405780ae020409e87e881030204031881101471134044c2e10156008a02bc08100c611840068cbd1a7e21bc16a805710dd020603180810d72036409e81630ff90206011845d001a0424028844d0145018e028881a808301fc400403b80a2036c45040158c0a0e02006c00d027a018c028803b0082035400680150102118441f8135008703c4021406381120106006813d01aa014401d808108c2003400a806301620e842c080cd06ce2e3402040cd80a200ec05d883e80c7035422680510076003400a8063045e20e434180cc81e31e4c3a98cf102a90356028803b01020b7c230816500190206006801501b6003409e808100a200ec0068893114202c405dc13501e10206028800d023621da02bc44d09b9003604087ed0102003402b80bb0102003422682df08c21fbc26e87470fe6089c3fd40bb8102014440040818102035422682e10176008c055883e81ab020402888468103042c040800d08a209ec231802301b60354428410b8102003402880db10b10206006810b0102008c0448463021e0354448410f85ba008c2b386bd011204d435a82a5021e2144437888f062a0f9a040c10b05ba03640408129089a09e2094c02301e2026c094408181022232085c05111420034028885905ba118c011844d039e3c5c26e8893013621dc35e80f0820b114423085a481ab010c23781048083010406d896c80c70104085884480a300c4031805102d20052028c023048e03540318041028a014435588c280a3018c0208145025a231402882d103f50516231805105a21644096806310ad014609680d50112018c02888c1130e260c22880d500c6014417e8aa712fd04b635280d5828a018c00680150fde04b400680630082214c23181f301a904b60318051001a212a031c0630d5605740968169977e008a096c15d02d2018c35180db0162008c066889902362244096818282d3018c02886a302ab036c43a406382aa018c0b486a5112d05a60aa816900c605b40118683048e02c408d8269111d05b60aa844d02d20adc011806305da20bc0fa86010ff905a60aa805110e505560ae806302d2008c352816302aa22320b4c16d02de0adc07485e702d210a41f28779092a0bdc3e385b70ca505be15b825509060a443c487370c6105b6011805102c605544374169889a0adc021821f0f120a4439b822a80c7036c44e847b00a2008c0b1889102ba0bc4031415d997a01460288145848e008a083c1691121014635486b3004600340a2801500820c3c42987ef10ae118c0e782dd10a21abc056885501de014417e8f170bc6207c424809b02ba082404a808d0436034c29c8107001d051606d814482d3223c2a887f8828b0034357889d01de15fc07485e7062232a200dc0c5003504d622e867b03b60e0c05682ea8237) (ReplayFast.packedGroup 6 0x46403d80fb02da073c00280cf00ca3c9c08b857b1b060496002818302da037608b80b480cb045c2bd8c2b19b2337c1ca8065110a169c537409d838e306a01fc41706ed00160588119039e060c0b6807b01f6058c08b80c901a2033c002803f00c319740c086da807f105c1d387390072162c0304005871a0fac70b8e99000a1f0c7938e57031100161f58e9901ba3c8c00280370fae02740a58cd517ea318c092803e829719cc0a5409d99b219cc04e40dd82da074406e8cd883a305b40e880dd19b9074608280dd17e9073e05886ad030507260688bf719b607240828141095a38f466b41c999a6034466d814f17ed071e0a08db0823307b408b815d00f6071c08c8187140e202a0e3c1c9038e01ec0ae814d05c237d20e4c0b10d4e071c0ae8876838f01ec08b81ed032f3dbc0d98196823321d408c8a0680f7060c03d81c683231a9c400407b80f6058c08b87fb10061fbc2a3868c80f7058c0ae87f3030605b40b1815d016207240e782150d5a074c15d87fb100211940c887f702b20b5405881ed05ce0be43a587df08da074403d419185aa06420e9c1630ffd073e0b681630ffe058c05881ed05761fc40e986ad1001072613f81c702c6045c22a87fb10060eac3f841c782c605b43ff418382c61ff40c181c382ba21ca0c1cf6f1bb61d2c0c181170dce200a0c1c15d022e07b44d7818312a9065e6ed8196833f067c05841c1839224620dbcd7d180a053c6bb41b38572200a0d6cc551b820e546db419b982a066c60d41ab891a02c200fc459019e032432e839d003e15da0cfc46d019e03240cf40838192033c041865c801b16d4006410d88d6376c0868bca834f11ac209841a807703bc01d41a58c360cdc67785130b32374208dc663052a046a0d1c8f90bc623da024c52b009213840e28f90834300e401b8062833f3d942df865c833316f426c40a5814a18bc0a241978e9632ea0c8c1ed074506266f0824a830f0b0440141838572281a0c0c5bf1d3905fe03780751b6d05962608c22815311b40544153858e06ca05ec3490179053e1ac880c82870d5c406406b80d620320a0c353101904fe1a8880c82730d3c406412f869a2032096c34b10190496197880c820b0d7440640758a02203201fc353007d006632a8074801b006400640498092053a040c5bb010104061ff83e081e71a9c05840ed82ca3d8206ac2e1044902de05b813f0ff1031e35680b08173031428240a5832e0512005c3fd0802059a003c007001601ca031c2ef199d010627d84ef020900e6020837d101900a608b80b100c6024435d80a50c8a00e40d8856f018e00a401b80b8818f02c40a080a50c8a031c145848f0fce3292063c11700c6024405886bb014a191401c81b1059606b43478e7a807300ac0a980390173123c063880d0a4a0102052c2cb00c602e405240c786fa2a1c28f40b98122045c05c8df3030232745ed40a5816204fc35d86a7014a05b442188970ffa078c44f40a58162050435b887280df0f1c406406381621aec08b80a50286034c0aa86a708da1adc0b2817f01da0b2c09680630d2604bc046856f01e601bc2af8139024a040431e867b018e112406a8375075e098408b81699c662012097ca77066e2aea096c49b067203541ba4125816211b40aa86b70d4e059408b80a50286034c076808d020205fc0a086bb059619ec03186930ade03cc06a844906ea0ebc07c812502d235ea092c12503063552092c5b70b5a35fa031c101059619ec34781b100c604942668cbf0bde1a72076c14301da02c40aa86b70d4e203405281170286034c09f817f02821aec0398ec900b238d420380f9025a0a24063812e81e738d4079805907be003a0aac48f016103ce0798b73086d050e05886b7018a02c40a18117014a04040bf81650cf6055408283b107ba061c247837c830f203420e804082ab02c424780b102aa13b4062817f0d760ddc2924155814a045c27580b1018a050c080817f0d760594165867b0cd214741ef83b11ead029606080a481db02c435b86bb02ca03b407040a581620b2c05286b707ee05fc35d80cb091e05540c88e2f06f9055605886b70d760594406819901da061a052c0cb01621adc05281170a7200f42b7817f011a1aec0b2867b033e055419d800f01be0ec40c4419f8182066640680e1030d064e2748440814b02c435d817f0ade1adc052814319f6064c19d81548327203407080cb030f123c02040e19846110428e40a581620bb42b786a70d6e1a3c0cf86bb0596002c07080a50abe064c406841d019603040c3419381620ce40aac0cb1ead03860aa80cb0275029609c80e1014a09b431e41558436203406580c1091e01040aa8c230272094a0c8c33915ca13a40824189816215bc35d86b7091e03541be418780821f5c61183bc82ff0bb40bf856f0655060e2d58d5c82ff0b2c05882ed04b60fda0bdc005000e06da0bbc5e30bd2263a01dc57f0fce00ec6544175876605d461a8191189d05d60c781931a3505c63938e6e82230dec088880c820b0de4082880c82df0c5c406400980b200244f9416d8d6e02c2078c46501e1045616a81fa80cf31bc08a84fb09f2019a08ac25f022a058e09f80b08237080470641119df2046c0888c10807700ec0b1893882d335642d78d8c82cb116c05841638d0600ec2f4890080bb01745c3402388b2)) (q (ReplayFast.packedGroup 6 0x3212015cc511b6e359464380551a9500760aa81a70012131c01c80c50196058c0ae8005000e126c02c83470992031c0b6857b031a00ac0eb8c511b6e3594643801d044201dc043402b800a14e4010802b02de01bc6d08c851abe343445481b9037e012c6d2402b911221b43fb888b08aa34ec08687d2800f002424d81a7098e132424f85bd0b96159400340219896050c62a400781c204a40aa803900b20d1c0b180c5036a001c31d84d51d663b22003c155007203140b1801501c204a4092818b0042048c21e8873000e06cc6f1824b145600c406a8177016100860158021032235e2010c0391dde0082015c043087a00860f281688013069c0aa81c3024a04a407080150b7a172c0048ed700720164062801b00720314065808d04a60874010835b023619c2010c21d0072031406581630b4607941798123004200ac0d4819d0ddd00860c6818b019a0714312872f0c06386c08780211872027c696410f8bce043a091c1e51c66210a087c03900d20714091872f0e0e386c3e6864b010630e404fc1d706e6343200dc7550afa14bc0da40098b46006c3aa8009068d006e0c6801b007238741b88e5302f606840878288803717f402c825d019603140c58c730036071425c872f1c36027c0a4801d1895071671981f71abe35ac0a18d648387069c0aa81c181fe06de76b803881ff016406280ff068e06dc0148579094a1bf20dbc57504621bb2085c16d0d22042a0d3c4ed0b8e3492068c155025e097406841a58b8e0e9a0cfc0c515a1005e00b819f181604b4608419f802e05040a78d98832f1bfc20341958b6e16d46e041919aea050c6c0410d8fbe36a42c0810c806b00d43a5418b9b7a37140a18da6831335e46ba814f1805060e6de8c1f029e369a0a2c111007219ec0998183063a0cfc0a28ed30e4d060e2058ba8830331546e183910b5e221209fcd611aca04b46af412f825e36746cc813f1b4104be0c08dab025e36da0c0c12d028636ba0bfc1d7025a345a064cdef1ed902c606480b080a30144058403f807e02c2086c10d016102a605480b082f705ec0584023804602c206dc0db0161015e02b80b081130224058413b827602c20b9c5d9016105661e780b0829734540584035806a02c20a3c6db016104e632e80b0826b1afc058413388d602c2098c411016104a635880b0824b1b1c0584119891202c208bc459016103fe0fc80290df1022e1ef808a81c31b0405840dd9c2e02c2068c0b1091e0442067c7bd0362131c11840c98d821ac44e640bb826e1f0441340b5829627ea057c2d3026204ca041c4b1028d01e60c58f4b1dfd01d62f588de80c306c409b8802809336e46d1812d1b61007e1cf82da802f367460a81391b55005635d80b0800b00540028810802b034400b8155002a1734677401781a2005a00cc10502b1005e06780c9003e005410381550b9a044451585c50b46045c00b80610092041400c8bee8093322c0248d4e80c3044451580390c1e31446a581d7190e07140ca88d8803f055400a85cb0b8a173406480d114ee018200ccbed01fe2ff200ac0cf02aa02c40688019027600e429280b10032055406880390cde04ec00a801f022e15ec06e81b68033055405880d108d601d421f8125003202ec0d28e008033045c00a801f016a05540588075087e03440648117002a007c2bd881508d6058c0bf8019075e072c094865900ce0c0c13f80ef0fce04d465a85ab195d0066063846b034e101400c811080eb02c40aa80c91d060cdc0688015003e045c2bd81cb016a01866e08db9020a306a00fc0b1022e11641c180c9019e01841d24015902a0554058867b08b61adc00a80c9019e01e400f839d02b604640708075176d01e605886b7102d005600a8453002a108c05886a702ba045c0f6886d03660bfc445874b171a16040b18155016204343fb4015810602bc0c0811702c6205405886a70d6e055423581ed1006221c445853f0a861fdc17f874b0fbe0b340b98da9091601e42c180148303045c40a85491005020e05886b701062052057c0b10d6e20540aa80af017605fe40b80750a4a3702057c0b10d6e045c0688155017602ba0acccb1023a3372085c10b0515052e5d08105176d02be76b80af007104d664f8c5f184e03fc659412582ba056208cc39d053d020e0b1815d0106229a05dc0d1019202ec05840838162168c06480d1010602ee20881348107205c04180b102ba21b42d18525091e05fa041c817016211642d1815d03da0324067801f0e7a056c77282470b0201d429c81c0803f045c05880c9010602ec00f4065915a1214458400580ca00141038163022e07b40cf81190d6a065c40187f70fda12d43ff4119822e01940d981ed140e07b4058811702c600141038065033e1ac435d87ff0576281c15d8119090a22dc45f84b511a1046645e88b5096a233a032c0050162046403286c103850466002815d01621ac443b4065961e0492002c16302ba04643f9811902c601943ff8005022e200c055c455064d001605580048233045c0f6819700f70574405406582ba01940798877023201ea092c16302ba1fca08ccb0f000901ee0ae806502c61fca032c00502c6045c05881ed0366281c2428190800b049406881830162019420b8117023205b4002857b00f603ec1f5816303921f0c7938325036d01961f5818302c6) (ReplayFast.packedGroup 6 0x31c2c0816d0036007c0b18337003a1fcc012c86f054621da00ec01d0fd20aec11a881a803b22443ff82a31141006e0b6808102aa000428d80c7000a01c406584e903620074139801b0b41007e0aa8005007e19ac04880ce803b06c4638861e803706140a94019818e052c0ac809b0b02226c3b087fa80270e242534011800a034a004c1190771001e0a6810303ea200a001c0cb027100060008003005a02fc06581728003000c002800101a600440198dcd06523c8c0a58147093e02d40118509073604641a1801e8003000c000811109820c8c00080c1000604440ac813900620592000c00500022ffc60a80c100060edc60e85af000e17f42198012800f00140008bff182a0edc60e85af0182002400381390266000c0608001000a2ffc60a83b7183a16bc004800717da27f44fd815d02ce0f6c1ee8e9917f6063c05980970142250a003c885000e066a004c3b700020304001800502ae04cc0028bff182a30742d789fd13f6000c00485cf02e213ec009cbfd1d3206f400d4001803a058c0608013004a04140008005076e000c0ab80090b9e077c00c4009822e171c7724001800a017c00083b70006009c09983fd0056171c004402b800600142e78bb902ce001a013c02b000500960098163000600740828025004e00ae7bb87c30099009e060800500be000400183fd004e130445980231c79009e060800500be00041db80031ad6370c5dc85af0762008c53c81ad1109009600e80c10026000c0448063003219bc79f401d80d603040028013076e000c6b28c511b7600746a5804f1b72131c0128e4319590096060800500be00040b180031b722e8c18a85c919c2002c3e1401d811232b40338d78802700740a08111004a007406081110b8e05046dc8c51000a3594022800300261e9c0134013800a05046b28c511b72168c009804503ae0cd40dc8027842e352c02785c11b7500760888dab003a02742e38dab003a02740608c4d000a358400181110982009c68b818f0a4a00c46d9802b1a9213bc2904031818e0082015c5af0e59009e74c8002804300145ed852c803b044406085390006002609c8e3c8007000c00e80050012032c0628c2519023214643839101ba22142da80071919000e01080030062007401581ab1c1e001c0ca80268057032c0044021801200740108e3b000a032c06e800700c1009e3e088848043026c0c9400380060074012400380060014004816101360082012c5250cde35e2004c01d00a9000e00e802b0006352c02a835b0bfa2e845d1800919b20ff401180cb03ae00146ce84bb18a208f402581ea8013075c6ce84bb004a011c065825918a2052403b87130e321b7c37d8720800700ac04d80490286053c00480391a9e0d6c69680251b0213ec02c815f1e7a32c40398e7f19ba009c0dc80d70006315201cc01d0a4a19bc015809b0092053c00484ed003a0dac00280431a89002600e80050072034c5fe804113fa27ec29285fd023219bc03783fd1e12008c5f9800915c22e9412984a7035614ca037c063005e2c6c4528408809300ac00e8d470092015601c85250cde0622024c4fb000a357c00e80491b4216dc06580dd110a012e00387c080930d6c00e8005008734d42908d25004e13ac1d380ba80570074002812f002e04fc021804b1a8e30dc2778d351a1a3494013804901ee00aa025c043002e0014097801d025a352461b84ef1a6a1484692802709d60e9c0ba80748087005c002812f003a36746a58c3709de34d40bf85211a4a009c15884eb074e01d2015cc51189604b4626401d803a032c021806e803b01540158017009613b400e87d71eee3bcc0318079029e2fcc76283e3030501e66558c0b023a334202ac02b022e0152037c02b033e005a02ac5c7192d012e015801709da00743eb8f771de632b2021c0050056069402180d3003a0772021c02b018a005c00e8432806300146b581431abd00ae097803900b200ac00280cb000e31cc030402b8072032c06e401d802a03842e08007003a04cc27680050a46130c03080cb0182060c0158941077e10f40c4402b800a079471981a2803b005433080c880372fb45fd88a918310026081806f0185001e00380d1097a171c08c8e230af200a42ba4007800e1a3c004802b006100260d38155036e097402c80690012001c34784c50bbe069c0aa800501fe03142d180e10b7a006c129818d0ba615fc26a822301ea00747248f3d0242048c0e287070e5e1f3470d864d0106050c6864031834e05540db402b80b20d1c37c80e11bdd0026003868f034e06ac0aa8011001203842de85cb1742131476b8def0bee38142bf8edd0072175402c83b1068e135400e8f3d0043032c015401d853201ca004c155000e13140d381c0800f069c0aa80090952126c26384c90072001c00e8043004209644014021800e069c00484a90936131c2648155007201641a3801d008615ec34880c501960574002849d023206ac008803100420ebc3368de302160642010c1b500421f6421e8190806315ec0798539007a00e402c8347009601e4010817904ca099c26a4021804200c46af8d6b1ade05ac6a14031804201540a180311a8d01560c08da08087055401c80c501960574002818d00521b2c5118e7f0056008402181431a8e00c46af40439b4234b4645839103d500c60a184db19c6))) (q (q (ReplayFast.packedGroup 5 0x3440140138022000c02b88030026006400b80fb111a006e01a825080330044001815d02c6004c00b8469179e1c346ed877d0e96094407c888d07b2054400c40179136003c449401385a6057406380f301f20a6c007889080230004028831b022e05740b180050fe604641c18ee50182056c1df85fb008a160419d8a6f004e023c0098876800701440008005002e173c00a800306ca0cdc0b1804101c204a40ae83b700220254017803102ba00b45264003802e05540018110802f00041b1802a8027045c04580a6801b00140fa85a3057206341f58163001a003c3fb85491ada15ec0b680f300861ff2007c467001d00360fa8005165e2cc40098093001a00140fa80130196058c15c83eb002e37da009c16303ea0ae41f5800500261f0c72b8017994203a46ab8a0701561fbc3ff8f2701e60192009c16303ea06340028ccb01f603f40098df7194203a402980ab0fe21ffc3f78137042a1a3c348824c802707d40028b2f16620094011400f81f602ba003c007001e016c0a5400f800e052c00781630226038c0028007004e044408b80c1014e05640108ee4801f005c0008007063a004c36e8f7101c602b4054800e800f005c000803302c6000401b801302c604440008f71000e19bc06c804a800f004c36e801707b63dc400e8111002e1ef4003803b00360022003c007001100ee742824b0075004e0d58047009a01241ff813300b6044400b84c10002132c03f8163039a11243358eb30c5e004a024c049000101360238001002e00ce00880330cd5011e0a58111002e130400084cb00fe0404002805b008d012e000871d02b200247b880378f8619aa00ec037003a01f2024c17b0cd500060aa8000808f009c0114045820e1fca021c80101e202da020c01502ba1fcc3ff8043022a0102021c1291001010607087fc807f00c40174039800a35ac6b080c5010a3202018c88f0bf207ec448402f90de21dc4398b0f0fe500b60c38e9710e900ae0a581170ac5009e095817c802f0ddc00b402581be2c6c744802f01b9003658d8022800f1704003801b00523de427481351c5e03b414540078052001c11c8024800f006c00385250faa130409d400789d2006c0148f79000e38bc076400780520b5c0148f79003614940aa8005004a058c09a80ef1b06018c6ab87c3000e19ac6518bf106c600346ba402580523de400280cb00ba200a00dc16d0036007e0b187e8803b2c6c36e401b82aa0004063851b003619540aa815d003a1604059806d004a06cc11a8a4d126900762c080e5003a06cc11a80a11136222c1d188a0803b21d40c3886d10e221dc084883880370554000815d0a36) (ReplayFast.packedGroup 4 0xb8406d400380f6005c00180050ace03840948539003200342f1801b0015003600688908037181c2f187d30ee6223a00cc001000a06640014017800a058c02080030a720004002812901c2159c2b581b302ba058c1698017113a228458780db007d005e2888686800b00140b187fb05a60574000801701f2225c09881fb113203cc00e4017800a058c3fd82d3000614e400080c71136005c06d888c802f3dbc3858ddf02da181c44c401185fe07cc6818844801b058c44e87ff161e2282002c005000614e40b188190fd203ac303400b82c61ff2002c029100607d4079800d02aa168c000816d071a00146ab8d65001603d405e876d1cc2000c2b6815d000206ec1458289028a00e419e80a480170014001868f02aa35c417f874f0e0a03cc006867b0a7200f40908ccb023e01a407385550016001a006c029001a06cc0b185f905f61fe401a8892801b00a40aa8018800705540018163002211540108023002e1fec05b87ff001a00a440140178022115401080230006005c4488899001e015c40140178022115401080230006057401480f31006005c0b6801b01f1008e0ae81630fe621d443780f310ee2c3c0b6887280230044010c11700023b94060815a803b0004051889a8027128401481b280230044001816300261fec05b80570033)) (q (ReplayFast.packedGroup 3 0x57400386e7100600a436540078e9600443ef800b00320004098833714ee1a2c06280068033007c2c08da91035004600f874b1bb63dbc408400b801a007c00580f3003222445268f6f0366376c3a580108033002c00bc00d0006058c00b874b0e9a376c6ef869f0279005e0d7801e8017000404c800a801b007c0ae887105a6003444b801701e607ec44c40178002057400680f9026221c400f82d300390036006815d10e2055400f82d3018e0072006c15d10e205b444c82bb003e2934446400b800204c419b800b0e12031400381970d15001600f80050001002e0008099066e04c431a85150e123dc424f80b8800b) (q (ReplayFast.packedGroup 2 0xb4c000800701c204a40ae816301b6005401f4003800e03840948003110e227c0048005111d0026229801f08d219e403d81271ede03ec1ec870d0e2229bc215877d0b020dfc1f7832d0011001e0ae880b000e031c40d8005001a007c00b800b001e200c01488188017005c003816d1121001e006800b003e) (ReplayFast.packedGroup 1 0x3d80070252007c0018001149a2c3c0094001800601ec00f82d3000e04a40fd8001002a2282000c01f00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31413 : (runProg 6 (evenMask 217) (s31413,get4 s31413 0) p31413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u42 := (R (R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84) u106 106)
  have good : Claims4 f s31413 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5072 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1231,Z6008,Z1231,Z1231⟩,⟨Z2233,(R (R Z6831 u28 28) u104 104),Z2233,Z2233⟩,(R Z2998 u106 106)⟩,⟨⟨(R u65 Z233 65),(R (R Z5156 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1446,Z6180,Z1446,Z1446⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7111 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,(R (R Z5349 u20 20) u84 84),Z531,Z531⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6416,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2645,(R (R Z7514 u28 28) u104 104),Z2645,Z2645⟩,Z3390⟩,⟨⟨(R u93 Z1070 93),Z5588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6560,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2787,(R (R Z7712 u28 28) u44 44),Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5090 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1304 u81 81),Z6052,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6876,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3031⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5192 u14 14) u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1490 93),Z6218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z7231 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3263⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5379 u20 20) u84 84),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1757,(R Z6452 u28 28),Z1757,Z1757⟩,⟨(R Z2677 u84 84),(R (R Z7539 u44 44) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3503⟩,⟨⟨Z1133,Z5714,Z1133,Z1133⟩,⟨Z1969,(R (R Z6602 u44 44) u104 104),Z1969,Z1969⟩,⟨Z2835,(R Z7748 u44 44),Z2835,Z2835⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5111 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1350,Z6084,Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z6973,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3050⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5236,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),Z6274,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R Z7312 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u128 Z3307 128)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5441,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u103 Z1808 103),Z6484,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2742,(R Z7570 u104 104),Z2742,Z2742⟩,Z3589⟩,⟨⟨Z1160,Z5788,Z1160,Z1160⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6640 u44 44),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u128 Z2871 128),(R Z7818 u44 44),(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5132 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,Z6132,Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z7054,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5323 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1569 29),Z6378,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),Z7390,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3327⟩,⟨⟨Z936,Z5523,Z936,Z936⟩,⟨Z1846,(R Z6520 u28 28),Z1846,Z1846⟩,⟨Z2770,(R Z7653 u44 44),Z2770,Z2770⟩,Z3644⟩,⟨⟨Z1195,Z5976,Z1195,Z1195⟩,⟨(R (R Z2133 u97 97) u106 106),Z6682,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u42 Z2952 42),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u72 Z1241 72),Z6016,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2238,(R Z6840 u104 104),Z2238,Z2238⟩,Z3004⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5163 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z6190 u28 28),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7148 u104 104),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R Z3181 u64 64)⟩,⟨⟨Z555,(R (R Z5359 u20 20) u84 84),Z555,Z555⟩,⟨(R u128 Z1645 128),(R Z6424 u44 44),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2652 u20 20),Z7522,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3460⟩,⟨⟨(R u93 Z1083 93),Z5613,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6572 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,(R (R Z7716 u28 28) u44 44),Z2805,Z2805⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5096 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1329 u28 28),(R Z6060 u28 28),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2302 45),Z6918,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3035⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5198 u20 20) u84 84),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1494 93),Z6238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R Z7245 u28 28),Z2522,Z2522⟩,(R u128 Z3294 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5386 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6460,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2681,(R Z7543 u104 104),Z2681,Z2681⟩,Z3536⟩,⟨⟨Z1139,Z5724,Z1139,Z1139⟩,⟨(R Z1974 u104 104),(R Z6610 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2844,Z7761,Z2844,Z2844⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5115 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,Z6092,Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R Z6987 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5273,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1533 93),Z6352,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z7325 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u128 Z3311 128)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5471,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1818,(R Z6496 u28 28),Z1818,Z1818⟩,⟨Z2750,(R Z7598 u44 44),Z2750,Z2750⟩,Z3613⟩,⟨⟨Z1172,Z5816,Z1172,Z1172⟩,⟨Z2044,Z6656,Z2044,Z2044⟩,⟨Z2879,(R Z7825 u44 44),Z2879,Z2879⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z5137 u14 14) u78 78),Z141,Z141⟩,⟨Z1403,(R Z6140 u104 104),Z1403,Z1403⟩,⟨(R u45 Z2398 45),(R Z7084 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3093⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5328 u20 20) u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1591 93),Z6386,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R Z7493 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3339⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5533,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1853,Z6536,Z1853,Z1853⟩,⟨Z2775,(R Z7663 u104 104),Z2775,Z2775⟩,Z3656⟩,⟨⟨Z1199,Z5984,Z1199,Z1199⟩,⟨(R (R u42 Z2162 42) u44 44),Z6694,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,(R u42 Z2965 42),(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84),Z35,Z35⟩,⟨(R u29 Z1255 29),Z6024,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2273,(R Z6849 u44 44),Z2273,Z2273⟩,Z3012⟩,⟨⟨(R u72 Z285 72),(R (R Z5181 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1473 29),Z6198,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R Z7156 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z5364 u20 20) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6432,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2660,Z7527,Z2660,Z2660⟩,Z3467⟩,⟨⟨Z1108,Z5652,Z1108,Z1108⟩,⟨Z1937,Z6582,Z1937,Z1937⟩,⟨(R u103 Z2821 103),(R Z7721 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5100 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1337,Z6068,Z1337,Z1337⟩,⟨(R u109 Z2315 109),(R Z6948 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3042⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5207 u20 20) u84 84),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1498 93),Z6248,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R Z7272 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5403 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6468 u44 44),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2714 113),(R Z7548 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3547⟩,⟨⟨Z1144,Z5749,Z1144,Z1144⟩,⟨(R u103 Z2016 103),(R Z6618 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2852,(R Z7777 u44 44),Z2852,Z2852⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5121 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R (R Z7009 u44 44) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3080⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z5284,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1555 29),Z6362,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,(R Z7355 u44 44),Z2574,Z2574⟩,(R u128 Z3315 128)⟩,⟨⟨Z927,Z5479,Z927,Z927⟩,⟨Z1824,(R (R Z6504 u28 28) u104 104),Z1824,Z1824⟩,⟨Z2756,(R Z7614 u44 44),Z2756,Z2756⟩,Z3618⟩,⟨⟨Z1180,Z5938,Z1180,Z1180⟩,⟨(R (R Z2054 u8 8) u39 39),Z6664,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u49 Z2895 49),Z3868⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5144 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,⟨(R u109 Z2420 109),(R Z7088 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5334 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1595 93),Z6394,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),Z7502,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3353⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5542,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1860,(R Z6544 u44 44),Z1860,Z1860⟩,⟨Z2779,(R Z7670 u44 44),Z2779,Z2779⟩,Z3691⟩,⟨⟨Z1205,Z5992,Z1205,Z1205⟩,⟨(R Z2212 u44 44),(R Z6753 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2985,(R (R Z5061 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z6038,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6863 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3026⟩,⟨⟨(R Z298 u78 78),(R (R Z5188 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),(R Z6208 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7207 u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3237⟩,⟨⟨(R Z563 u76 76),(R (R Z5372 u20 20) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1735 u33 33),Z6440,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2668,Z7533,Z2668,Z2668⟩,Z3495⟩,⟨⟨Z1125,Z5668,Z1125,Z1125⟩,⟨Z1956,Z6590,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R Z7734 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5104 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,(R Z6076 u44 44),Z1345,Z1345⟩,⟨(R u109 Z2319 109),(R Z6952 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3046⟩,⟨⟨(R u103 Z344 103),Z5225,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1502 29),Z6260,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z7307,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z5415 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u103 Z1797 103),Z6476,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,Z7553,Z2734,Z2734⟩,Z3570⟩,⟨⟨Z1148,Z5784,Z1148,Z1148⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6632 u44 44),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2862 u64 64),(R (R Z7798 u44 44) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5126 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1383 u28 28),Z6122,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2357 109),(R Z7018 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z5313 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1565 29),(R Z6370 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z7370 u44 44) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3319⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5505,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1831,(R Z6512 u28 28),Z1831,Z1831⟩,⟨Z2763,(R Z7637 u28 28),Z2763,Z2763⟩,Z3633⟩,⟨⟨Z1187,Z5960,Z1187,Z1187⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6676,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u113 Z2934 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5148 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1411,Z6156,Z1411,Z1411⟩,⟨(R u109 Z2424 109),Z7092,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z518 12),(R (R Z5338 u20 20) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6408 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z7506,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3375⟩,⟨⟨(R Z988 u81 81),Z5557,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1867 u104 104),Z6552,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2783,(R (R (R Z7705 u28 28) u44 44) u104 104),Z2783,Z2783⟩,Z3715⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z6000 u104 104),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2224,(R Z6798 u104 104),Z2224,Z2224⟩,Z2994,(R (R Z5067 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u72 Z1235 72),Z6010,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2235,(R (R Z6832 u28 28) u44 44),Z2235,Z2235⟩,Z2999⟩,⟨⟨Z244,(R (R Z5159 u14 14) u78 78),Z244,Z244⟩,⟨Z1452,Z6182,Z1452,Z1452⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7121 u28 28) u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3158⟩,⟨⟨Z550,(R (R Z5350 u20 20) u84 84),Z550,Z550⟩,⟨(R u128 Z1639 128),(R Z6418 u104 104),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2649,(R (R Z7515 u28 28) u44 44),Z2649,Z2649⟩,Z3433⟩,⟨⟨(R u93 Z1076 93),Z5602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6562,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2792,(R (R Z7713 u28 28) u44 44),Z2792,Z2792⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5091 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,Z6054,Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z6887,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3032⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5195 u20 20) u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),Z6222,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R (R Z7240 u28 28) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 Z3291 128)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5380 u20 20) u84 84),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6454,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R Z2678 u84 84),(R Z7540 u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3505⟩,⟨⟨Z1134,Z5716,Z1134,Z1134⟩,⟨(R Z1971 u104 104),(R (R Z6604 u44 44) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,(R Z7749 u44 44),Z2840,Z2840⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5112 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,Z6086,Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z6974 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3051⟩,⟨⟨(R u72 Z382 72),Z5244,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1527 93),Z6278,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R Z7313 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u128 Z3308 128)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5460,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u103 Z1809 103),Z6486,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2747,(R Z7571 u44 44),Z2747,Z2747⟩,Z3591⟩,⟨⟨Z1165,Z5811,Z1165,Z1165⟩,⟨(R u103 Z2029 103),(R Z6644 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2873,(R Z7819 u44 44),Z2873,Z2873⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5134 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨(R u45 Z2386 45),(R Z7061 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z5325 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1580 93),Z6380,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),Z7489,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3331⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5528,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1847,(R Z6524 u28 28),Z1847,Z1847⟩,⟨Z2772,Z7655,Z2772,Z2772⟩,Z3645⟩,⟨⟨Z1196,Z5978,Z1196,Z1196⟩,⟨(R u42 Z2156 42),Z6683,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u42 Z2958 42),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z1243 72),Z6018,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2239,(R Z6841 u44 44),Z2239,Z2239⟩,Z3005⟩,⟨⟨(R Z270 u8 8),(R (R Z5164 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z6192 u28 28),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u80 Z2474 80),(R Z7152 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3182 u64 64)⟩,⟨⟨Z556,(R (R Z5361 u20 20) u84 84),Z556,Z556⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6426,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R Z2653 u20 20),(R Z7523 u104 104),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3462⟩,⟨⟨(R Z1091 u81 81),Z5615,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6574 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R Z7718 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5097 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1330 u28 28),Z6062,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2312 45),(R Z6925 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3037⟩,⟨⟨(R u72 Z332 72),(R (R Z5199 u20 20) u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1495 93),Z6242,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R Z7250 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5387 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6462 u104 104),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2682 49),(R Z7544 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3540⟩,⟨⟨Z1140,Z5741,Z1140,Z1140⟩,⟨Z1975,(R Z6612 u104 104),Z1975,Z1975⟩,⟨Z2846,(R (R Z7769 u44 44) u104 104),Z2846,Z2846⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5116 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,Z6094,Z1357,Z1357⟩,⟨Z2329,(R Z6994 u44 44),Z2329,Z2329⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5276,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1535 93),Z6354,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z7336 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u128 Z3312 128)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5472,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1819,(R Z6498 u28 28),Z1819,Z1819⟩,⟨Z2751,(R (R Z7605 u44 44) u104 104),Z2751,Z2751⟩,Z3614⟩,⟨⟨Z1175,Z5871,Z1175,Z1175⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨(R u128 Z2881 128),Z7835,(R u128 Z2881 128),(R u128 Z2881 128)⟩,Z3861⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5138 u14 14) u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1404,(R Z6142 u44 44),Z1404,Z1404⟩,⟨(R u109 Z2409 109),Z7085,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3094⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5329 u20 20) u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1592 93),Z6388,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R Z7494 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3341⟩,⟨⟨(R Z962 u17 17),Z5539,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1854,(R Z6538 u104 104),Z1854,Z1854⟩,⟨Z2776,(R Z7667 u44 44),Z2776,Z2776⟩,Z3668⟩,⟨⟨Z1200,(R Z5986 u28 28),Z1200,Z1200⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,Z2973,(R (R Z5058 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1278 u17 17),Z6030,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2274,Z6850,Z2274,Z2274⟩,Z3015⟩,⟨⟨(R u72 Z286 72),(R (R Z5182 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1483 29),Z6200,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2491 49),Z7165,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3209⟩,⟨⟨(R Z560 u76 76),(R (R Z5369 u20 20) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6434,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2662,Z7529,Z2662,Z2662⟩,Z3488⟩,⟨⟨Z1111,Z5653,Z1111,Z1111⟩,⟨Z1938,Z6584,Z1938,Z1938⟩,⟨Z2822,(R Z7723 u28 28),Z2822,Z2822⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5101 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z6070 u104 104),Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6949,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3043⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5213,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1499 93),Z6254,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),Z7279,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5406 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1789 u33 33),Z6470,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2719 113),(R Z7549 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3550⟩,⟨⟨Z1145,Z5750,Z1145,Z1145⟩,⟨(R u103 Z2020 103),(R Z6620 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2853,(R Z7778 u44 44),Z2853,Z2853⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5123 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1378,Z6116,Z1378,Z1378⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7011 u104 104),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3082⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z5299,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1556 29),Z6364,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7357,Z2575,Z2575⟩,(R u128 Z3316 128)⟩,⟨⟨Z928,Z5480,Z928,Z928⟩,⟨Z1825,(R (R Z6506 u28 28) u44 44),Z1825,Z1825⟩,⟨Z2757,Z7625,Z2757,Z2757⟩,Z3619⟩,⟨⟨Z1181,Z5954,Z1181,Z1181⟩,⟨(R (R Z2055 u8 8) u39 39),Z6666,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u113 Z2921 113),Z3873⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5145 u14 14) u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1408,Z6150,Z1408,Z1408⟩,⟨(R u109 Z2421 109),Z7089,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3098⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5335 u20 20) u84 84),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1604,Z6396,Z1604,Z1604⟩,⟨(R u113 Z2613 113),Z7503,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3357⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5547,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1864,Z6546,Z1864,Z1864⟩,⟨Z2780,Z7680,Z2780,Z2780⟩,Z3708⟩,⟨⟨Z1210,Z5994,Z1210,Z1210⟩,⟨(R Z2214 u44 44),(R Z6757 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2987,(R (R Z5062 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5087 u14 14) u20 20) u78 78) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),Z6046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6864 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3028⟩,⟨⟨Z300,(R (R Z5189 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1487 93),Z6210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z7208 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 Z3242 128)⟩,⟨⟨Z564,(R (R Z5373 u20 20) u84 84),Z564,Z564⟩,⟨Z1750,Z6442,Z1750,Z1750⟩,⟨Z2671,Z7534,Z2671,Z2671⟩,Z3498⟩,⟨⟨Z1127,Z5697,Z1127,Z1127⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,⟨(R u103 Z2830 103),Z7735,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3773⟩⟩,⟨⟨⟨Z87,(R (R Z5105 u14 14) u78 78),Z87,Z87⟩,⟨Z1347,Z6078,Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z6953,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3047⟩,⟨⟨(R u103 Z345 103),Z5231,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1504 29),(R Z6262 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2532 49),Z7308,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u128 Z3304 128)⟩,⟨⟨Z776,(R (R Z5416 u20 20) u84 84),Z776,Z776⟩,⟨(R u103 Z1798 103),Z6478,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2736,Z7554,Z2736,Z2736⟩,Z3572⟩,⟨⟨Z1154,Z5785,Z1154,Z1154⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6634 u44 44),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2867,(R (R Z7799 u44 44) u104 104),Z2867,Z2867⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5127 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,Z6124,Z1388,Z1388⟩,⟨(R u109 Z2358 109),Z7029,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3086⟩,⟨⟨(R u65 Z434 65),(R (R Z5316 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1566 29),(R Z6372 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),(R Z7372 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3320⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5508,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1834,(R Z6514 u28 28),Z1834,Z1834⟩,⟨Z2764,(R Z7638 u28 28),Z2764,Z2764⟩,Z3635⟩,⟨⟨Z1190,Z5962,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6678,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2939 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5153 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,Z6162,Z1412,Z1412⟩,⟨Z2435,Z7093,Z2435,Z2435⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z519 12),(R (R Z5339 u20 20) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6410,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z7508,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3382⟩,⟨⟨Z1042,Z5558,Z1042,Z1042⟩,⟨(R Z1869 u104 104),Z6554,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2784,(R (R Z7706 u28 28) u104 104),Z2784,Z2784⟩,Z3716⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R Z6002 u44 44),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2225,(R Z6799 u44 44),Z2225,Z2225⟩,(R Z2995 u106 106),(R (R Z5069 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,Z6012,Z1236,Z1236⟩,⟨Z2236,(R Z6834 u28 28),Z2236,Z2236⟩,Z3000⟩,⟨⟨Z247,(R (R Z5161 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1462 u76 76),Z6184,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7130 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨Z551,(R (R Z5353 u20 20) u84 84),Z551,Z551⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6420 u104 104),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R Z2650 u20 20),(R Z7516 u28 28),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3434⟩,⟨⟨(R u93 Z1077 93),Z5605,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z6564,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R (R Z7714 u28 28) u44 44),Z2796,Z2796⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5092 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,Z6056,Z1315,Z1315⟩,⟨(R u45 Z2298 45),(R Z6894 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3033⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5196 u20 20) u84 84),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1492 93),Z6224,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R (R Z7241 u28 28) u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3292 128)⟩,⟨⟨Z618,(R (R Z5381 u20 20) u84 84),Z618,Z618⟩,⟨(R (R Z1760 u97 97) u106 106),Z6456,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R Z2679 u84 84),(R Z7541 u104 104),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3506⟩,⟨⟨Z1136,Z5721,Z1136,Z1136⟩,⟨(R Z1972 u104 104),(R Z6606 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2841,(R Z7750 u44 44),Z2841,Z2841⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5113 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,Z6088,Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R Z6975 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3052⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5245,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1528 93),Z6284,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z7314,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u128 Z3309 128)⟩,⟨⟨Z883,Z5464,Z883,Z883⟩,⟨(R u103 Z1810 103),Z6488,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2748,(R (R Z7581 u28 28) u44 44),Z2748,Z2748⟩,Z3594⟩,⟨⟨Z1167,Z5813,Z1167,Z1167⟩,⟨Z2041,(R Z6648 u44 44),Z2041,Z2041⟩,⟨(R u128 Z2875 128),(R Z7820 u44 44),(R u128 Z2875 128),(R u128 Z2875 128)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5135 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,Z6136,Z1400,Z1400⟩,⟨(R u45 Z2394 45),Z7082,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3091 128)⟩,⟨⟨Z455,(R (R Z5326 u20 20) u84 84),Z455,Z455⟩,⟨(R u93 Z1581 93),Z6382,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),Z7491,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3333⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5530,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1848,(R Z6528 u28 28),Z1848,Z1848⟩,⟨Z2773,(R (R Z7660 u44 44) u104 104),Z2773,Z2773⟩,Z3649⟩,⟨⟨Z1197,Z5980,Z1197,Z1197⟩,⟨(R (R u42 Z2159 42) u44 44),Z6684,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,Z2959,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u72 Z1247 72),Z6020,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2240,Z6842,Z2240,Z2240⟩,Z3006⟩,⟨⟨(R u72 Z276 72),(R (R Z5179 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1468 29),Z6194,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7153 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3183⟩,⟨⟨Z557,(R (R Z5362 u20 20) u84 84),Z557,Z557⟩,⟨(R u80 Z1649 80),Z6428,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2654 u20 20),(R Z7524 u44 44),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3463⟩,⟨⟨Z1095,Z5616,Z1095,Z1095⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,⟨(R u103 Z2816 103),(R Z7719 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5098 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1335,Z6064,Z1335,Z1335⟩,⟨(R u109 Z2313 109),Z6946,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3038⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5205 u20 20) u84 84),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1496 93),Z6244,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R (R Z7265 u44 44) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5388 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,(R Z6464 u104 104),Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R Z7546 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3545⟩,⟨⟨Z1142,Z5742,Z1142,Z1142⟩,⟨(R Z1976 u104 104),(R Z6614 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2847,(R Z7770 u104 104),Z2847,Z2847⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5117 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7002 u44 44),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u72 Z391 72),Z5281,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1553,Z6356,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R (R Z7345 u28 28) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u128 Z3313 128)⟩,⟨⟨(R Z908 u17 17),Z5477,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1821,(R Z6500 u28 28),Z1821,Z1821⟩,⟨Z2752,(R Z7608 u104 104),Z2752,Z2752⟩,Z3615⟩,⟨⟨Z1177,Z5872,Z1177,Z1177⟩,⟨(R (R Z2052 u8 8) u39 39),Z6660,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u128 Z2884 128),Z7844,(R u128 Z2884 128),(R u128 Z2884 128)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5139 u14 14) u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1405,(R Z6144 u44 44),Z1405,Z1405⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7086,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u128 Z3095 128)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5330 u20 20) u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1593 93),Z6390,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),Z7495,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3351⟩,⟨⟨Z979,Z5540,Z979,Z979⟩,⟨Z1858,(R Z6540 u104 104),Z1858,Z1858⟩,⟨Z2777,(R Z7668 u44 44),Z2777,Z2777⟩,Z3689⟩,⟨⟨Z1201,(R Z5988 u28 28),Z1201,Z1201⟩,⟨Z2209,(R Z6724 u44 44),Z2209,Z2209⟩,Z2976,(R (R Z5059 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5084 u14 14) u20 20) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),Z6034,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2276,(R (R Z6856 u44 44) u104 104),Z2276,Z2276⟩,Z3018⟩,⟨⟨(R u72 Z289 72),(R (R Z5183 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1484 93),(R Z6202 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),Z7205,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z561 u76 76),(R (R Z5370 u20 20) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,⟨Z2665,(R Z7531 u104 104),Z2665,Z2665⟩,Z3489⟩,⟨⟨Z1114,Z5657,Z1114,Z1114⟩,⟨Z1940,Z6586,Z1940,Z1940⟩,⟨(R u103 Z2823 103),(R Z7725 u28 28),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5102 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,(R Z6072 u104 104),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6950,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3044⟩,⟨⟨(R u103 Z341 103),Z5219,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1500,Z6256,Z1500,Z1500⟩,⟨(R u49 Z2529 49),Z7283,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5407 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6472,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2720 113),(R Z7550 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3559⟩,⟨⟨Z1146,Z5757,Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R Z6624 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2856,Z7789,Z2856,Z2856⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5124 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1380,Z6118,Z1380,Z1380⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7016 u44 44),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R u128 Z3083 128)⟩,⟨⟨Z406,Z5302,Z406,Z406⟩,⟨(R u29 Z1557 29),Z6366,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z7363 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3317⟩,⟨⟨Z929,Z5503,Z929,Z929⟩,⟨Z1828,(R (R Z6508 u28 28) u44 44),Z1828,Z1828⟩,⟨Z2758,(R (R Z7635 u28 28) u104 104),Z2758,Z2758⟩,Z3620⟩,⟨⟨Z1183,Z5956,Z1183,Z1183⟩,⟨(R Z2056 u8 8),Z6668,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u113 Z2927 113),Z3874⟩⟩,⟨⟨⟨Z194,(R (R Z5146 u14 14) u78 78),Z194,Z194⟩,⟨Z1409,Z6152,Z1409,Z1409⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3105⟩,⟨⟨Z512,(R (R Z5336 u20 20) u84 84),Z512,Z512⟩,⟨Z1606,Z6402,Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z7504 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3359⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5549,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1865 u104 104),Z6548,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2781,(R (R Z7690 u28 28) u44 44),Z2781,Z2781⟩,Z3710⟩,⟨⟨Z1216,Z5996,Z1216,Z1216⟩,⟨Z2217,(R Z6772 u44 44),Z2217,Z2217⟩,Z2990,(R (R Z5063 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5088 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z6048,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6865 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3029⟩,⟨⟨Z314,(R (R Z5190 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1488 93),Z6214,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z7209,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z5376 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1751,Z6444,Z1751,Z1751⟩,⟨Z2675,Z7535,Z2675,Z2675⟩,Z3500⟩,⟨⟨Z1128,Z5707,Z1128,Z1128⟩,⟨Z1967,Z6594,Z1967,Z1967⟩,⟨(R u103 Z2832 103),(R (R Z7741 u44 44) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z5106 u14 14) u78 78),Z88,Z88⟩,⟨Z1348,Z6080,Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z6957,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3048⟩,⟨⟨(R u103 Z346 103),Z5232,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1505 29),(R Z6264 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),Z7310,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5417 u20 20) u84 84),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1799,Z6480,Z1799,Z1799⟩,⟨Z2737,Z7555,Z2737,Z2737⟩,Z3574⟩,⟨⟨Z1155,Z5786,Z1155,Z1155⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6636 u44 44),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u128 Z2868 128),(R (R Z7800 u44 44) u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5128 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,(R Z6128 u28 28),Z1391,Z1391⟩,⟨(R u109 Z2363 109),Z7039,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3087⟩,⟨⟨(R u65 Z440 65),(R (R Z5317 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1567 29),(R Z6374 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z7377 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3321⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5521,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1837,(R Z6516 u28 28),Z1837,Z1837⟩,⟨Z2768,(R Z7639 u28 28),Z2768,Z2768⟩,Z3639⟩,⟨⟨Z1192,Z5966,Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z6680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2942,Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5154 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1440,Z6170,Z1440,Z1440⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7099 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z522 12),(R (R Z5340 u20 20) u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6412,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2626,(R Z7512 u28 28),Z2626,Z2626⟩,Z3384⟩,⟨⟨(R u29 Z1044 29),Z5586,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z6556,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2785,(R (R Z7707 u28 28) u104 104),Z2785,Z2785⟩,Z3719⟩,⟨⟨Z1229,(R Z6004 u44 44),Z1229,Z1229⟩,⟨Z2230,(R Z6811 u44 44),Z2230,Z2230⟩,(R Z2996 u106 106),(R (R Z5070 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1237 72),Z6014,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2237,Z6839,Z2237,Z2237⟩,Z3003⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5162 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6186,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u80 Z2468 80),(R (R Z7145 u44 44) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3180 u64 64)⟩,⟨⟨Z554,(R (R Z5358 u20 20) u84 84),Z554,Z554⟩,⟨(R u80 Z1644 80),(R Z6422 u44 44),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2651 u20 20),(R Z7517 u28 28),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3439⟩,⟨⟨(R u93 Z1082 93),Z5606,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z6570 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,(R (R Z7715 u28 28) u44 44),Z2802,Z2802⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5093 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1327,(R Z6058 u28 28),Z1327,Z1327⟩,⟨(R u45 Z2300 45),Z6911,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3034⟩,⟨⟨(R u72 Z328 72),(R (R Z5197 u20 20) u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1493 93),Z6226,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7243 u28 28),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5384 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1761 u97 97),Z6458,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2680 u84 84),(R Z7542 u104 104),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3527⟩,⟨⟨Z1138,Z5723,Z1138,Z1138⟩,⟨(R Z1973 u104 104),(R Z6608 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2843,(R Z7751 u44 44),Z2843,Z2843⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5114 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R (R Z6985 u28 28) u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3054⟩,⟨⟨(R u72 Z385 72),Z5262,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1531 93),Z6350,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z7316,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5469,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R Z6494 u28 28),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2749,(R Z7590 u44 44),Z2749,Z2749⟩,Z3595⟩,⟨⟨Z1170,Z5814,Z1170,Z1170⟩,⟨Z2042,Z6654,Z2042,Z2042⟩,⟨(R u128 Z2877 128),(R Z7823 u44 44),(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z3859⟩⟩,⟨⟨⟨Z139,(R (R Z5136 u14 14) u78 78),Z139,Z139⟩,⟨Z1401,(R Z6138 u104 104),Z1401,Z1401⟩,⟨(R u45 Z2395 45),Z7083,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3092⟩,⟨⟨Z459,(R (R Z5327 u20 20) u84 84),Z459,Z459⟩,⟨(R u93 Z1590 93),Z6384,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z7492,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3335⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5531,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1852,Z6534,Z1852,Z1852⟩,⟨Z2774,(R Z7662 u104 104),Z2774,Z2774⟩,Z3651⟩,⟨⟨Z1198,Z5982,Z1198,Z1198⟩,⟨(R (R u42 Z2160 42) u44 44),Z6690,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,(R u42 Z2962 42),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1249 u84 84),Z6022,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2241,(R Z6848 u104 104),Z2241,Z2241⟩,Z3009⟩,⟨⟨(R u72 Z277 72),(R (R Z5180 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1469 29),Z6196,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7154 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 Z3195 128)⟩,⟨⟨Z558,(R (R Z5363 u20 20) u84 84),Z558,Z558⟩,⟨(R u128 Z1650 128),Z6430,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2659,Z7525,Z2659,Z2659⟩,Z3465⟩,⟨⟨Z1107,Z5651,Z1107,Z1107⟩,⟨Z1936,Z6580,Z1936,Z1936⟩,⟨(R u103 Z2819 103),(R Z7720 u28 28),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5099 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1336,Z6066,Z1336,Z1336⟩,⟨(R u109 Z2314 109),Z6947,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3041⟩,⟨⟨(R u72 Z334 72),(R (R Z5206 u20 20) u84 84),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1497 93),Z6246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R Z7267 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u128 Z3297 128)⟩,⟨⟨Z724,(R (R Z5389 u20 20) u84 84),Z724,Z724⟩,⟨Z1773,(R Z6466 u44 44),Z1773,Z1773⟩,⟨(R u113 Z2713 113),(R Z7547 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3546⟩,⟨⟨Z1143,Z5747,Z1143,Z1143⟩,⟨(R u103 Z2015 103),(R Z6616 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2850,(R Z7776 u44 44),Z2850,Z2850⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5118 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,Z6106,Z1359,Z1359⟩,⟨(R u45 Z2331 45),Z7004,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z5282,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1554 29),(R Z6358 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),(R (R Z7346 u28 28) u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u128 Z3314 128)⟩,⟨⟨Z926,Z5478,Z926,Z926⟩,⟨Z1822,(R (R Z6502 u28 28) u104 104),Z1822,Z1822⟩,⟨Z2754,(R Z7612 u44 44),Z2754,Z2754⟩,Z3616⟩,⟨⟨Z1179,Z5907,Z1179,Z1179⟩,⟨(R (R Z2053 u8 8) u39 39),Z6662,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2889 u104 104),Z7846,(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5142 u14 14) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1406,Z6146,Z1406,Z1406⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7087 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u128 Z3096 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5331 u20 20) u84 84),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1594 93),Z6392,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R Z7501 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3352⟩,⟨⟨Z980,Z5541,Z980,Z980⟩,⟨Z1859,(R Z6542 u44 44),Z1859,Z1859⟩,⟨Z2778,(R Z7669 u44 44),Z2778,Z2778⟩,Z3690⟩,⟨⟨Z1203,Z5990,Z1203,Z1203⟩,⟨(R Z2211 u44 44),(R Z6741 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2979,(R (R Z5060 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5085 u14 14) u20 20) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),Z6036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2285,(R Z6857 u104 104),Z2285,Z2285⟩,Z3023⟩,⟨⟨Z292,(R (R Z5187 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1485 93),(R Z6204 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),Z7206,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z562 u76 76),(R (R Z5371 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u42 Z1723 42),Z6438,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2666,(R Z7532 u44 44),Z2666,Z2666⟩,Z3491⟩,⟨⟨Z1119,Z5659,Z1119,Z1119⟩,⟨Z1943,Z6588,Z1943,Z1943⟩,⟨(R u103 Z2827 103),(R Z7733 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5103 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R Z6074 u44 44),Z1344,Z1344⟩,⟨(R u109 Z2318 109),(R Z6951 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3045⟩,⟨⟨(R u103 Z342 103),Z5221,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1501 29),Z6258,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z7285,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u80 Z755 80),(R (R Z5412 u20 20) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 Z1796 103),Z6474,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,Z7552,Z2731,Z2731⟩,Z3564⟩,⟨⟨Z1147,Z5758,Z1147,Z1147⟩,⟨(R u103 Z2022 103),(R Z6630 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2859,(R (R Z7797 u44 44) u104 104),Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5125 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1381 u28 28),Z6120,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2337 45),(R Z7017 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u1 Z408 1),Z5310,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1564 29),Z6368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z7364,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3318⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5504,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1830,(R Z6510 u28 28),Z1830,Z1830⟩,⟨Z2760,(R (R Z7636 u28 28) u44 44),Z2760,Z2760⟩,Z3632⟩,⟨⟨Z1186,Z5958,Z1186,Z1186⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,(R u113 Z2933 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5147 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,Z6154,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7091,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z513 12),(R (R Z5337 u20 20) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6404,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2615 113),(R Z7505 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3373⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5550,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1866 u104 104),Z6550,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2782,(R Z7692 u28 28),Z2782,Z2782⟩,Z3713⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5998 u104 104),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2223,Z6774,Z2223,Z2223⟩,(R Z2993 u106 106),(R (R Z5064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5089 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),Z6050,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2293 u76 76),(R Z6866 u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3030⟩,⟨⟨(R Z321 u8 8),(R (R Z5191 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1489 93),Z6216,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z7221,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5378 u20 20) u84 84),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1754,(R Z6450 u28 28),Z1754,Z1754⟩,⟨(R Z2676 u84 84),Z7537,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3501⟩,⟨⟨Z1131,Z5713,Z1131,Z1131⟩,⟨Z1968,Z6596,Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z7742 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5109 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1349,Z6082,Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R Z6971 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3049⟩,⟨⟨(R u72 Z380 72),Z5234,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1507 29),Z6270,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z7311,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5422,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1800,Z6482,Z1800,Z1800⟩,⟨Z2738,Z7559,Z2738,Z2738⟩,Z3575⟩,⟨⟨Z1158,Z5787,Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6638 u44 44),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2870,(R Z7810 u104 104),Z2870,Z2870⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5129 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨(R u45 Z2383 45),Z7047,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3088⟩,⟨⟨(R u65 Z441 65),(R (R Z5318 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1568 29),(R Z6376 u44 44),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z7378 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3325⟩,⟨⟨(R Z934 u81 81),Z5522,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1839 u44 44),(R Z6518 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2769,(R Z7645 u44 44),Z2769,Z2769⟩,Z3642⟩,⟨⟨Z1193,Z5974,Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6681,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2946,Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5155 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1443,Z6178,Z1443,Z1443⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7100 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z524,(R (R Z5342 u20 20) u84 84),Z524,Z524⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6414,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2628,(R Z7513 u28 28),Z2628,Z2628⟩,Z3385⟩,⟨⟨(R u29 Z1057 29),Z5587,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z6558,Z1871,Z1871⟩,⟨Z2786,(R (R Z7708 u28 28) u104 104),Z2786,Z2786⟩,Z3722⟩,⟨⟨(R u72 Z1230 72),Z6006,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2231,(R Z6822 u44 44),Z2231,Z2231⟩,(R Z2997 u106 106),(R (R Z5071 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31413 ok31413)
