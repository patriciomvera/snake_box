import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s17251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659421818926) (lf 57349) (lf 57349)) (lf 15771984011) (lf 130306155323533) (lf 1843393)) (node (node (lf 13490135177) (lf 1114120) (lf 13490135177) (lf 13490135177)) (lf 8929043885775664726162) (lf 47834326425623) (lf 3473761)) (node (node (lf 99516071190675) (lf 8707745990788493377558) (lf 99516071190675) (lf 99516071190675)) (lf 1515673) (lf 7047258181) (lf 12080930868)) (node (node (lf 157234323701774) (lf 130857453863016) (lf 157234323701774) (lf 157234323701774)) (lf 125907840344261) (lf 131407344877742) (lf 8264843990133075312664))) (node (node (node (lf 1335443) (lf 7822284278442500816950) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 1504262754050588742) (lf 3408159)) (node (node (lf 112710479093893) (lf 114358605185036) (lf 112710479093893) (lf 112710479093893)) (lf 9002857885867424759972) (lf 1827037) (lf 3342711)) (node (node (lf 7822230220957885309074) (lf 130852890460196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074925) (lf 1892455) (lf 14362632278)) (node (node (lf 11611185285) (lf 108863999754296) (lf 11611185285) (lf 11611185285)) (lf 963880284776317062) (lf 7986913395) (lf 7084324429206577840156))) (node (node (node (lf 13221666949) (lf 8265105220901695832128) (lf 13221666949) (lf 13221666949)) (lf 131404458762415) (lf 44535388905489) (lf 3457327)) (node (node (lf 95667109314694) (lf 114358739402766) (lf 95667109314694) (lf 95667109314694)) (lf 135801968320663) (lf 15101304989) (lf 107215269134352)) (node (node (lf 118209782145171) (lf 1441840) (lf 118209782145171) (lf 118209782145171)) (lf 516143) (lf 9076870068535266164902) (lf 819740897712504848)) (node (node (lf 15503646887) (lf 129756331606096) (lf 15503646887) (lf 15503646887)) (lf 128106595147973) (lf 13798700558169410289718) (lf 139648446742556))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 14295916691) (lf 3547567)) (node (node (lf 10035389090457605750796) (lf 114359142055956) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12416639157) (lf 123709958095056) (lf 783720904101576748)) (node (node (lf 101715094462601) (lf 1622086) (lf 101715094462601) (lf 101715094462601)) (lf 1441187618913452080) (lf 130307900154029) (lf 12080021520)) (node (lf 15637717129) (lf 13758980235) (lf 2007225) (lf 112161729380396)))) (node (node (node (node (lf 1106053) (lf 139649654702126) (lf 1106053) (lf 1106053)) (lf 59926672416805) (lf 8707854109071898132676) (lf 3293443)) (node (node (lf 13624270987) (lf 107761266884616) (lf 13624270987) (lf 13624270987)) (lf 31339638464533) (lf 1540295949585891350) (lf 3309923)) (node (node (lf 117110136283283) (lf 8781541974282720559126) (lf 117110136283283) (lf 117110136283283)) (lf 1414164371881738282) (lf 6778560549) (lf 13087719478)) (node (node (lf 157234323701774) (lf 108862657576996) (lf 157234323701774) (lf 157234323701774)) (lf 117111747289221) (lf 7449976913) (lf 9371729699350954491928))) (node (node (node (lf 4630585349) (lf 112162400469046) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 1712209) (lf 3522847)) (node (node (lf 918820095354028164) (lf 107761535320076) (lf 918820095354028164) (lf 918820095354028164)) (lf 1499191) (lf 1827019) (lf 3416479)) (node (node (lf 1237015) (lf 107763280150566) (lf 1237015) (lf 1237015)) (lf 12953559213) (lf 7986864231) (lf 15033983072)) (node (node (lf 125906229502117) (lf 114361557975096) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 1108019665060905138) (lf 7084369465202851627036))) (node (node (node (lf 1543577607) (lf 112163608428616) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715651750) (lf 6510223433) (lf 3178809)) (node (node (lf 26939175854093) (lf 130851414065166) (lf 26939175854093) (lf 26939175854093)) (lf 9076626847213796245654) (lf 1008927826794610844) (lf 10939990040)) (node (node (lf 963870386017198226) (lf 134152230699056) (lf 963870386017198226) (lf 963870386017198226)) (lf 12953575599) (lf 15638257865) (lf 810742494416699408)) (node (node (lf 8486322024707295297670) (lf 129757942218856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128106595147913) (lf 17114783927) (lf 7084360466799689891884))) (node (node (node (lf 7305658333200028598407) (lf 78074452492296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702701) (lf 1744981) (lf 3408207)) (node (node (lf 12013707411) (lf 91269531746326) (lf 12013707411) (lf 12013707411)) (lf 12416639129) (lf 1990885) (lf 11544059948)) (node (node (lf 828746454143238280) (lf 134153707094086) (lf 828746454143238280) (lf 828746454143238280)) (lf 614467) (lf 1067481769849749676) (lf 954868679756480528)) (node (lf 828759099600830600) (lf 44535388872717) (lf 2089087) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 9371810779537410097204) (lf 1597573) (lf 1597573)) (lf 90673421238059478307651596) (lf 8707854107422429315212) (lf 3293449)) (node (node (lf 24740957921293) (lf 135249057988616) (lf 24740957921293) (lf 24740957921293)) (lf 99517816152213) (lf 1108007568553951430) (lf 3309929)) (node (node (lf 117108257235077) (lf 91270471270436) (lf 117108257235077) (lf 117108257235077)) (lf 1564851) (lf 15638241445) (lf 13087801408)) (node (node (lf 1368227) (lf 8781541983078813581350) (lf 1368227) (lf 1368227)) (lf 8412670170696942895236) (lf 7449747505) (lf 7527136356769936703512))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 61026184060943) (lf 5436448785) (lf 3162407)) (node (node (lf 1171471) (lf 82472901722126) (lf 1171471) (lf 1171471)) (lf 65424633159703) (lf 6510321749) (lf 3441023)) (node (node (lf 5838659603) (lf 127554489745446) (lf 5838659603) (lf 5838659603)) (lf 12684992669) (lf 15638257863) (lf 774702701744422928)) (node (node (lf 10846928735012479320070) (lf 129755526299716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 57729796874311) (lf 16443547861) (lf 7822284264148849655836))) (node (node (node (lf 2617434119) (lf 116561923440716) (lf 2617434119) (lf 2617434119)) (lf 8781505959233624260750) (lf 123709085556937) (lf 3522875)) (node (node (lf 44533509398543) (lf 8781388847497343172622) (lf 44533509398543) (lf 44533509398543)) (lf 31339772813337) (lf 139653010940118) (lf 783715955829489692)) (node (node (lf 1253401) (lf 1507384) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 1908937) (lf 954857684640038928)) (node (lf 11879637129) (lf 1044949476249747652) (lf 140204310192311) (lf 100067101294636))) (node (node (node (lf 40133852274697) (lf 8559964864919107715080) (lf 40133852274697) (lf 40133852274697)) (lf 105564995961004) (lf 121510330671253) (lf 3359063)) (node (node (lf 14161436819) (lf 1228822) (lf 14161436819) (lf 14161436819)) (lf 106115288703129) (lf 1990887) (lf 810743601377476654)) (node (node (lf 1279072875734867988) (lf 130855843250256) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 1663171) (lf 1040495) (lf 13422362640)) (node (lf 1044936280432230536) (lf 114912724082885) (lf 1720444884563640382) (lf 100067235512366)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 103915728511117) (lf 7449747471) (lf 3375389)) (node (node (lf 95118293049483) (lf 90169349013516) (lf 95118293049483) (lf 95118293049483)) (lf 103915996881045) (lf 1108007568553853078) (lf 3457393)) (node (node (lf 117110136348821) (lf 108862657576996) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 16443547845) (lf 13423370312)) (node (node (lf 10773348923200854310916) (lf 8707755012281399296048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127008023060679) (lf 7047094321) (lf 8265105198911463276568))) (node (node (node (lf 10000375941) (lf 112163071557696) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122169870) (lf 6510223377) (lf 3391789)) (node (node (lf 3154255887) (lf 96766553096206) (lf 3154255887) (lf 3154255887)) (lf 101717107859607) (lf 6241820701) (lf 94568939094032)) (node (node (lf 118207768879251) (lf 101166881374256) (lf 118207768879251) (lf 118207768879251)) (lf 532543) (lf 16040911015) (lf 10200743952)) (node (node (lf 12282355879) (lf 8707908146763358076998) (lf 12282355879) (lf 12282355879)) (lf 44535120437257) (lf 2023543) (lf 112160655638556))) (node (node (node (lf 11208302727) (lf 139651667968076) (lf 11208302727) (lf 11208302727)) (lf 3288719405) (lf 123159329734856) (lf 3440961)) (node (node (lf 44533509398537) (lf 90169885884436) (lf 44533509398537) (lf 44533509398537)) (lf 1405158271937331224) (lf 193520556802128) (lf 10469531676)) (node (node (lf 31337759285257) (lf 108864805060676) (lf 31337759285257) (lf 31337759285257)) (lf 11806208975238779568176) (lf 16040943819) (lf 954858784151683088)) (node (lf 15637733513) (lf 1044949476249731208) (lf 16577896633) (lf 8265006130714777223212))) (node (node (node (lf 13490004103) (lf 101164197019656) (lf 13490004103) (lf 13490004103)) (lf 16308936883) (lf 1098999269653364884) (lf 3391835)) (node (node (lf 46731190542357) (lf 91269531746326) (lf 46731190542357) (lf 46731190542357)) (lf 12416622745) (lf 1925315) (lf 11677491246)) (node (node (lf 120956816359564) (lf 1949806) (lf 120956816359564) (lf 120956816359564)) (lf 46734412128261) (lf 140203773485231) (lf 14227767312)) (node (lf 11611234443) (lf 130305886871693) (lf 17114718399) (lf 9371810776238875213870))))) (node (node (node (node (node (lf 286727) (lf 9371909855430677545006) (lf 286727) (lf 286727)) (lf 1417261) (lf 130306960629957) (lf 17047486656)) (node (node (lf 900803497552822404) (lf 127552476479496) (lf 900803497552822404) (lf 900803497552822404)) (lf 1482805) (lf 65426781003799) (lf 3490145)) (node (node (lf 117108257235091) (lf 108861718052886) (lf 117108257235091) (lf 117108257235091)) (lf 516157) (lf 7047258149) (lf 13087703092)) (node (node (lf 19193315342) (lf 134156257230956) (lf 19193315342) (lf 19193315342)) (lf 112713432342661) (lf 139654017663150) (lf 85772107743256))) (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 8707655931444491223180) (lf 1504246260973486094) (lf 3440927)) (node (node (lf 112711552835717) (lf 1146892) (lf 112711552835717) (lf 112711552835717)) (lf 9002857885867424759956) (lf 1810643) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 134151425392676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4094074909) (lf 7449944167) (lf 14362001475)) (node (node (lf 15369347237) (lf 8560181064089500958776) (lf 15369347237) (lf 15369347237)) (lf 1035937878814244998) (lf 16577880275) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 131403519221903) (lf 6510223437) (lf 3506479)) (node (node (lf 11678113930) (lf 1163278) (lf 11678113930) (lf 11678113930)) (lf 7010591510958326464662) (lf 14832804045) (lf 1335312)) (node (node (lf 118209782145159) (lf 127555160834096) (lf 118209782145159) (lf 118209782145159)) (lf 8523341871) (lf 1908841) (lf 864776894657298448)) (node (node (lf 15503515783) (lf 130855843250256) (lf 15503515783) (lf 15503515783)) (lf 110514274869385) (lf 16577880279) (lf 7084333445201925619756))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 4362477613) (lf 16309215443) (lf 3195205)) (node (node (lf 10035389090457605750792) (lf 1212436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12953526455) (lf 106994141370981130044981282) (lf 878297596391964716)) (node (node (lf 101715094446217) (lf 127556637229126) (lf 101715094446217) (lf 101715094446217)) (lf 12953575601) (lf 130307497500845) (lf 12214255632)) (node (lf 12416589961) (lf 15772246155) (lf 16443580601) (lf 116559775957036)))) (node (node (node (node (lf 1138821) (lf 100067638165556) (lf 1138821) (lf 1138821)) (lf 59926672416781) (lf 8117504253868195217548) (lf 3350935)) (node (node (lf 13624500363) (lf 108860778528776) (lf 13624500363) (lf 13624500363)) (lf 64325255864357) (lf 118211661586583) (lf 3178857)) (node (node (lf 86321931657349) (lf 114359276273686) (lf 86321931657349) (lf 86321931657349)) (lf 1564861) (lf 15906709733) (lf 1144014371850010678)) (node (node (lf 303139) (lf 107763280150566) (lf 303139) (lf 303139)) (lf 8412670172896167502018) (lf 7449976881) (lf 98966247473176))) (node (node (node (lf 2483134469) (lf 9371864823832450269238) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 5436448841) (lf 3178789)) (node (node (lf 918828891447050372) (lf 114358605185036) (lf 918828891447050372) (lf 918828891447050372)) (lf 31339772698647) (lf 1728715) (lf 3359103)) (node (node (lf 3691192343) (lf 108862791794726) (lf 3691192343) (lf 3691192343)) (lf 12953559197) (lf 7449927719) (lf 17046986878)) (node (node (lf 125906229436549) (lf 108864805060676) (lf 125906229436549) (lf 125906229436549)) (lf 44535120453701) (lf 2007157) (lf 8264961085922410414108))) (node (node (node (lf 2617319431) (lf 9371864833728054919240) (lf 2617319431) (lf 2617319431)) (lf 8781442908838841073806) (lf 53331750363153) (lf 3277113)) (node (node (lf 44531361898509) (lf 134149948997646) (lf 44531361898509) (lf 44531361898509)) (lf 9076653869361651826838) (lf 15101321431) (lf 10201096216)) (node (node (lf 7896026202252887867526) (lf 107764488110136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17114341567) (lf 1908967) (lf 819749693805658128)) (node (lf 11879637157) (lf 114912455598217) (lf 16577781975) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 81372987424776) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 64327135043605) (lf 3457359)) (node (node (lf 14161191059) (lf 96767089967126) (lf 14161191059) (lf 14161191059)) (lf 1515703) (lf 1876163) (lf 13087637548)) (node (node (lf 101165338640520) (lf 1704016) (lf 101165338640520) (lf 101165338640520)) (lf 680003) (lf 130307833036972) (lf 12885426192)) (node (lf 1044936280432230564) (lf 59928820162573) (lf 210015244697710) (lf 139649520484396)))) (node (node (node (node (lf 1138823) (lf 109963242962996) (lf 1138823) (lf 1138823)) (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 3375377)) (node (node (lf 42333143965709) (lf 78074720927756) (lf 42333143965709) (lf 42333143965709)) (lf 134702322573461) (lf 999917328870719638) (lf 3342697)) (node (node (lf 117110136316053) (lf 96768029491236) (lf 117110136316053) (lf 117110136316053)) (lf 1564843) (lf 16443613413) (lf 1144019869408149568)) (node (node (lf 1400995) (lf 114360350015526) (lf 1400995) (lf 1400995)) (lf 8412670172895966150788) (lf 7315726417) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (lf 61026049777679) (lf 663625) (lf 3211559)) (node (node (lf 1140973579) (lf 82472901722126) (lf 1140973579) (lf 1140973579)) (lf 93696104730989123407855638) (lf 6510321741) (lf 3473791)) (node (node (lf 5838659591) (lf 130853024677926) (lf 5838659591) (lf 5838659591)) (lf 1564735) (lf 15638257831) (lf 810731499300257808)) (node (node (lf 10847144912193109418018) (lf 135253084520516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 44535120453641) (lf 16443547829) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 9371900864724097204300) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 14027423944) (lf 3350935)) (node (node (lf 26939175837705) (lf 8707655914397899292686) (lf 26939175837705) (lf 26939175837705)) (lf 35737953558553) (lf 1843297) (lf 878297595318222876)) (node (node (lf 13745439023113) (lf 127555697705016) (lf 13745439023113) (lf 13745439023113)) (lf 1144019871287656622) (lf 7449960523) (lf 11543085072)) (node (lf 15637815463) (lf 936859236700815496) (lf 9372058511608756486326) (lf 9371765739143089799212))) (node (node (node (lf 9740205138888510980100) (lf 8707538817509052563464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 134704470204565) (lf 3490135)) (node (node (lf 945853788350218387) (lf 127553416003606) (lf 945853788350218387) (lf 945853788350218387)) (lf 12953526453) (lf 1892547) (lf 864786796906020910)) (node (node (lf 1279072875734867980) (lf 134154378182736) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1728707) (lf 8523735087) (lf 1144024264971190288)) (node (lf 1044936280432214152) (lf 130306155323595) (lf 17114783983) (lf 7527136368864564609070)))) (node (node (node (node (lf 1204363) (lf 123157382692916) (lf 1204363) (lf 1204363)) (lf 130304007577741) (lf 5033746447) (lf 3391773)) (node (node (lf 112710479093899) (lf 96766418878476) (lf 112710479093899) (lf 112710479093899)) (lf 134702859460757) (lf 761939) (lf 3482023)) (node (node (lf 117110136283269) (lf 114360215797796) (lf 117110136283269) (lf 117110136283269)) (lf 4362575925) (lf 16443547813) (lf 13691805772)) (node (node (lf 10773348927598900822020) (lf 8781541988576371720240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 118210990497927) (lf 1657385143260282928) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 9371864829330008408128) (lf 11074117765) (lf 11074117765)) (lf 91277957943850287122137102) (lf 663569) (lf 3457325)) (node (node (lf 385039) (lf 101164599672846) (lf 385039) (lf 385039)) (lf 100617327796375) (lf 6241755165) (lf 107213926793232)) (node (node (lf 100615582834823) (lf 107763951239216) (lf 100615582834823) (lf 100615582834823)) (lf 8523358271) (lf 16577781959) (lf 774704900767711248)) (node (node (lf 11745419399) (lf 8781695123058330501190) (lf 11745419399) (lf 11745419399)) (lf 57729259970569) (lf 69826975260759) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 5839167571) (lf 3473729)) (node (node (lf 10035244958226898321416) (lf 91269397528596) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 106115288719541) (lf 23623114832) (lf 13087506460)) (node (node (lf 1261038683667218452) (lf 1605700) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1441187619047702584) (lf 15772246187) (lf 11677319184)) (node (lf 11879620745) (lf 1663051) (lf 2023657) (lf 105564659515436))) (node (node (node (lf 10268778629) (lf 107761266884616) (lf 10268778629) (lf 10268778629)) (lf 12282388627) (lf 1098995421161226388) (lf 3318163)) (node (node (lf 46732801155093) (lf 96767089967126) (lf 46732801155093) (lf 46732801155093)) (lf 12953526425) (lf 1925283) (lf 13087653934)) (node (node (lf 120958896808084) (lf 1998964) (lf 120958896808084) (lf 120958896808084)) (lf 97926681079912863791333380) (lf 140203773452463) (lf 14362001424)) (node (lf 15772000427) (lf 121510062301381) (lf 1148553160883421374) (lf 109962840309806))))) (node (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (lf 59926403964941) (lf 121509793800333) (lf 3219847)) (node (node (lf 9597722763) (lf 129751499767816) (lf 9597722763) (lf 9597722763)) (lf 31339638579237) (lf 65426780905495) (lf 3514795)) (node (node (lf 99516339626131) (lf 8560181045397803286550) (lf 99516339626131) (lf 99516339626131)) (lf 499755) (lf 7315693605) (lf 1144013272338382900)) (node (node (lf 19193643030) (lf 135255903092846) (lf 19193643030) (lf 19193643030)) (lf 125908377215173) (lf 139654017630382) (lf 94568200896536))) (node (node (node (lf 7158066364012550996100) (lf 9371810780636921724982) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707709976289488486540) (lf 1504262754050588686) (lf 3473695)) (node (node (lf 112711552966797) (lf 129751768203276) (lf 112711552966797) (lf 112711552966797)) (lf 9002839869819446395028) (lf 1810635) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 96768163708966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094009373) (lf 7986815079) (lf 15033720928)) (node (node (lf 15369412773) (lf 8707755016679445807160) (lf 15369412773) (lf 15369412773)) (lf 8486466154191170060422) (lf 16577880243) (lf 95667980976156))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 131403384938639) (lf 53331750395921) (lf 3522863)) (node (node (lf 11678113926) (lf 127552879132686) (lf 11678113926) (lf 11678113926)) (lf 9076653869361651925158) (lf 14832803997) (lf 548880)) (node (node (lf 819738705199775878) (lf 129754184122416) (lf 819738705199775878) (lf 819738705199775878)) (lf 1040447) (lf 7047274569) (lf 10469212176)) (node (node (lf 100617059360903) (lf 134154378182736) (lf 100617059360903) (lf 100617059360903)) (lf 128107132035271) (lf 16577880247) (lf 8264925065921484406828))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 14430134419) (lf 3391821)) (node (node (lf 10035389090457605734408) (lf 134150351650836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106115288719513) (lf 1892581) (lf 810742501865848876)) (node (node (lf 84122707067016) (lf 129755660517446) (lf 84122707067016) (lf 84122707067016)) (lf 869299194305118384) (lf 130307833233612) (lf 1144014369366392848)) (node (lf 15637815433) (lf 1053954476615417994) (lf 1908921) (lf 9371900847131911159852)))) (node (node (node (node (lf 1204357) (lf 7527136372163099492404) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 8707800064226900869260) (lf 3482023)) (node (node (lf 909820592747806859) (lf 114358336749576) (lf 909820592747806859) (lf 909820592747806859)) (lf 64324987297813) (lf 135804116164759) (lf 3211625)) (node (node (lf 99516339658901) (lf 127553416003606) (lf 99516339658901) (lf 99516339658901)) (lf 1548467) (lf 16443580645) (lf 12886237248)) (node (node (lf 319523) (lf 8560181054193896308774) (lf 319523) (lf 319523)) (lf 7822338331541218279556) (lf 7449944145) (lf 7084369463003828371480))) (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 26941189316623) (lf 6510223437) (lf 3195173)) (node (node (lf 918828892453707914) (lf 129751768203276) (lf 918828892453707914) (lf 918828892453707914)) (lf 65424767508519) (lf 122060556353738) (lf 3383707)) (node (node (lf 5838675991) (lf 114360350015526) (lf 5838675991) (lf 5838675991)) (lf 12685058221) (lf 7986798631) (lf 17046683715)) (node (node (lf 8412526040113556504708) (lf 114362363281476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259987013) (lf 16443662549) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715651726) (lf 5436416017) (lf 3391803)) (node (node (lf 26939175854089) (lf 135249460641806) (lf 26939175854089) (lf 26939175854089)) (lf 1515577) (lf 17114603743) (lf 13087473688)) (node (node (lf 963870386017198214) (lf 108863999754296) (lf 963870386017198214) (lf 963870386017198214)) (lf 12819292335) (lf 15638241481) (lf 864785690750451728)) (node (lf 12416508069) (lf 128106595131529) (lf 16577781943) (lf 7084369473998944649260))) (node (node (node (lf 13745036271623) (lf 6493929528659879837704) (lf 13745036271623) (lf 13745036271623)) (lf 12953460911) (lf 12544308438262509879364) (lf 3539279)) (node (node (lf 12013723795) (lf 101165136543766) (lf 12013723795) (lf 12013723795)) (lf 12416639129) (lf 1876131) (lf 1144008874291871788)) (node (node (lf 101165338624136) (lf 127557308317776) (lf 101165338624136) (lf 101165338624136)) (lf 1614019) (lf 130307430383788) (lf 1144019866924613648)) (node (lf 1044931881714614408) (lf 59928551661581) (lf 210015244697662) (lf 98967723868206)))) (node (node (node (node (lf 1204359) (lf 112162266251316) (lf 1204359) (lf 1204359)) (lf 97318390292621) (lf 7449747527) (lf 3457297)) (node (node (lf 42334217707533) (lf 81373255860236) (lf 42334217707533) (lf 42334217707533)) (lf 103916265447573) (lf 1108007568553951382) (lf 3285391)) (node (node (lf 99516339626117) (lf 101166076067876) (lf 99516339626117) (lf 99516339626117)) (lf 1466539) (lf 15906676933) (lf 1144021520621748288)) (node (node (lf 1466531) (lf 101166881374256) (lf 1466531) (lf 1466531)) (lf 1630279) (lf 7315726385) (lf 112160387203096))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 91276186993368266130636814) (lf 5436416017) (lf 3260711)) (node (node (lf 3154255887) (lf 90169483231246) (lf 3154255887) (lf 3154255887)) (lf 101717107957911) (lf 6510321693) (lf 3506559)) (node (node (lf 5838921751) (lf 134151559610406) (lf 5838921751) (lf 5838921751)) (lf 4362592311) (lf 16577847527) (lf 864774695634010128)) (node (node (lf 10847144907794593103878) (lf 114362497499206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 57729259986953) (lf 16443416757) (lf 9371810766343270563868))) (node (node (node (lf 9597689991) (lf 117661435084876) (lf 9597689991) (lf 9597689991)) (lf 35737416622125) (lf 15034097868) (lf 3375425)) (node (node (lf 44531361882121) (lf 8781442890692871716878) (lf 44531361882121) (lf 44531361882121)) (lf 35737953542169) (lf 193520556802128) (lf 810737553593761820)) (node (node (lf 31337759301653) (lf 129754720993336) (lf 31337759301653) (lf 31337759301653)) (lf 1581121) (lf 16040960235) (lf 1144008871808172048)) (node (lf 12416508041) (lf 1044945627757707400) (lf 2023669) (lf 7527136367765052981292))) (node (node (node (lf 10268778631) (lf 90169080578056) (lf 10268778631) (lf 10268778631)) (lf 12282405043) (lf 1098999269653364932) (lf 3539287)) (node (node (lf 1220629) (lf 129752439291926) (lf 1220629) (lf 1220629)) (lf 12416622745) (lf 1892515) (lf 11677319203)) (node (node (lf 103914386137229) (lf 1900648) (lf 103914386137229) (lf 103914386137229)) (lf 46734412161093) (lf 909359) (lf 13690830864)) (node (lf 3154485291) (lf 114912724082829) (lf 17114783935) (lf 8265006131814288850990)))) (node (node (node (node (lf 1335435) (lf 139650057355316) (lf 1335435) (lf 1335435)) (lf 130303739076749) (lf 7449698319) (lf 3473693)) (node (node (lf 112711552835723) (lf 101164465455116) (lf 112711552835723) (lf 112711552835723)) (lf 134702322458773) (lf 761931) (lf 3162487)) (node (node (lf 6641530511650192507012) (lf 1343524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575917) (lf 15369543845) (lf 14228414548)) (node (node (lf 88255274414894044026257412) (lf 114361021104176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127008023044231) (lf 1657385142991847472) (lf 139648178307096))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 97318524477583) (lf 53331750395977) (lf 3359023)) (node (node (lf 95667109314694) (lf 107761669537806) (lf 95667109314694) (lf 95667109314694)) (lf 135801968418967) (lf 15101305045) (lf 95668450738192)) (node (node (lf 118207768879239) (lf 108863462883376) (lf 118207768879239) (lf 118207768879239)) (lf 516151) (lf 16577781927) (lf 783712100156669968)) (node (node (lf 15503581351) (lf 8781713137456840015942) (lf 15503581351) (lf 15503581351)) (lf 57729796874249) (lf 69826975031351) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 123159530176596) (lf 10134610055) (lf 10134610055)) (lf 4362477615) (lf 14430150867) (lf 3506497)) (node (node (lf 10035389073414974177288) (lf 101165002326036) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12416639157) (lf 15101321425) (lf 1144003926019784732)) (node (node (lf 1261038683667202056) (lf 127556503011396) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 1441187619047702576) (lf 1071986469458493610) (lf 1144009971319816208)) (node (lf 15637815461) (lf 630859) (lf 2023609) (lf 9371810775139363586092))) (node (node (node (lf 110511187370117) (lf 108860778528776) (lf 110511187370117) (lf 110511187370117)) (lf 16308953267) (lf 1098999269653250196) (lf 3375457)) (node (node (lf 46732801187861) (lf 101165136543766) (lf 46732801187861) (lf 46732801187861)) (lf 1581241) (lf 1990819) (lf 1144021519413788718)) (node (node (lf 120958896808076) (lf 2015350) (lf 120958896808076) (lf 120958896808076)) (lf 97926681115941660810297348) (lf 139654017663206) (lf 15033171984)) (node (lf 11745452171) (lf 130306155323589) (lf 2089185) (lf 112161863598126))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371954891426951331886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 26941055082509) (lf 130305886822541) (lf 3285391)) (node (node (lf 13624254603) (lf 134149546344456) (lf 13624254603) (lf 13624254603)) (lf 31339638579221) (lf 1540278906820018198) (lf 3539297)) (node (node (lf 117108525670547) (lf 8707754997987748134934) (lf 117108525670547) (lf 117108525670547)) (lf 516139) (lf 7852564517) (lf 12215148598)) (node (node (lf 19193643022) (lf 107763145932836) (lf 19193643022) (lf 19193643022)) (lf 125908377247941) (lf 7449976937) (lf 95667712540696))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 8707709974640019669132) (lf 1504262754050555918) (lf 3490079)) (node (node (lf 774704907278172292) (lf 134149814779916) (lf 774704907278172292) (lf 774704907278172292)) (lf 9002857885867424645268) (lf 1827027) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 101166210285606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953559221) (lf 7047274535) (lf 15033172035)) (node (node (lf 99517413499013) (lf 8781541992974418231352) (lf 99517413499013) (lf 99517413499013)) (lf 1035945575395639430) (lf 16309182643) (lf 98966515908636))) (node (node (node (lf 1006706695) (lf 139650862661696) (lf 1006706695) (lf 1006706695)) (lf 7010555477762724118670) (lf 5436448785) (lf 3424567)) (node (node (lf 9346855575561) (lf 129751902421006) (lf 9346855575561) (lf 9346855575561)) (lf 9076653869361651925142) (lf 14832738461) (lf 1597456)) (node (node (lf 963853893275631750) (lf 130853695766576) (lf 963853893275631750) (lf 963853893275631750)) (lf 12953575607) (lf 1621353597059760200) (lf 783720896249823248)) (node (node (lf 127005875364007) (lf 135253889826896) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 17114783959) (lf 95669054717996))) (node (node (node (lf 13356032135) (lf 76974940848136) (lf 13356032135) (lf 13356032135)) (lf 4362477585) (lf 8929188018558074372242) (lf 3359055)) (node (node (lf 10134659219) (lf 114359142055956) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 1925349) (lf 864785697394393132)) (node (node (lf 101165338640532) (lf 130855172161606) (lf 101165338640532) (lf 101165338640532)) (lf 581699) (lf 130307833233580) (lf 918839882200645648)) (node (lf 15637880969) (lf 59928820162629) (lf 135256306679992) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (lf 90673421184014633310388236) (lf 8707854109071898132620) (lf 3547567)) (node (node (lf 1155085) (lf 127552476479496) (lf 1155085) (lf 1155085)) (lf 101716973740181) (lf 135804116066455) (lf 3260777)) (node (node (lf 117108525703317) (lf 129752439291926) (lf 117108525703317) (lf 117108525703317)) (lf 1548459) (lf 15638241477) (lf 12885450816)) (node (node (lf 1351843) (lf 8707755006783841157158) (lf 1351843) (lf 1351843)) (lf 8412634141899923931268) (lf 7449944113) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 9371900852629469298742) (lf 4630814725) (lf 4630814725)) (lf 61026184060967) (lf 663629) (lf 3326245)) (node (node (lf 918828892453707908) (lf 81373390077966) (lf 918828892453707908) (lf 918828892453707908)) (lf 65424767508503) (lf 1810525) (lf 3408255)) (node (node (lf 47832447000599) (lf 1359910) (lf 47832447000599) (lf 47832447000599)) (lf 12685058205) (lf 6912794663) (lf 17047249022)) (node (node (lf 1368103) (lf 127556503011396) (lf 1368103) (lf 1368103)) (lf 40136939708425) (lf 16443662517) (lf 7527136358968959959068))) (node (node (node (lf 2617368583) (lf 139651399532616) (lf 2617368583) (lf 2617368583)) (lf 8781505959783715618958) (lf 6510223377) (lf 3506491)) (node (node (lf 44531361898505) (lf 8560027918612425900046) (lf 44531361898505) (lf 44531361898505)) (lf 35737953558581) (lf 17114587351) (lf 1144003925751349272)) (node (node (lf 963870385950048390) (lf 114361557975096) (lf 963870385950048390) (lf 963870385950048390)) (lf 17114325175) (lf 1908965) (lf 900814488306286608)) (node (lf 11208532105) (lf 128107132035209) (lf 16577650871) (lf 7896026213243641315372))) (node (node (node (lf 40133315338247) (lf 82472499068936) (lf 40133315338247) (lf 40133315338247)) (lf 12953460909) (lf 117112149942421) (lf 3391829)) (node (node (lf 14161207443) (lf 114359276273686) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 1925351) (lf 1144021519279570988)) (node (node (lf 1286173) (lf 129756331606096) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 1957999) (lf 918844280247222288)) (node (lf 1044936279761125512) (lf 100344827939109294114947084) (lf 210015244632126) (lf 8264961095818015064110)))) (node (node (node (node (lf 1335431) (lf 8265105214304626065460) (lf 1335431) (lf 1335431)) (lf 97318390243469) (lf 5436399631) (lf 3424537)) (node (node (lf 42334217805837) (lf 82472767504396) (lf 42334217805837) (lf 42334217805837)) (lf 134702591025301) (lf 1108003719927611542) (lf 3375473)) (node (node (lf 117108525670533) (lf 107763145932836) (lf 117108525670533) (lf 117108525670533)) (lf 104466222563498) (lf 15906676901) (lf 13423108168)) (node (node (lf 1351717) (lf 8560181059691454447664) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 7315529777) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 7822338327135587500096) (lf 13221568645) (lf 13221568645)) (lf 91277957943850287122169894) (lf 794705) (lf 3326247)) (node (node (lf 139279) (lf 91268994875406) (lf 139279) (lf 139279)) (lf 105015777091735) (lf 6241820749) (lf 3539327)) (node (node (lf 100615582834835) (lf 135251071254566) (lf 100615582834835) (lf 100615582834835)) (lf 4362592303) (lf 16040911047) (lf 918817891967762448)) (node (node (lf 10847144912192639614982) (lf 127556637229126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 57729796874309) (lf 1103514964915290292) (lf 109961632350236))) (node (node (node (lf 10134560903) (lf 123158993305676) (lf 10134560903) (lf 10134560903)) (lf 26941189365777) (lf 15034097864) (lf 3408193)) (node (node (lf 44533509398541) (lf 82473304375316) (lf 44533509398541) (lf 44533509398541)) (lf 1405154423445291032) (lf 23623114844) (lf 10940022812)) (node (node (lf 31337759301641) (lf 134152767569976) (lf 31337759301641) (lf 31337759301641)) (lf 11806208975238779568176) (lf 15906726091) (lf 864786790262095888)) (node (lf 15637880999) (lf 1044949476249747592) (lf 16577896681) (lf 7822284272944942678060))) (node (node (node (lf 110511187370119) (lf 96766150443016) (lf 110511187370119) (lf 110511187370119)) (lf 12148170899) (lf 990909030104334484) (lf 3359067)) (node (node (lf 29139004497941) (lf 90170020102166) (lf 29139004497941) (lf 29139004497941)) (lf 1515701) (lf 1990891) (lf 11678277678)) (node (node (lf 103364630315148) (lf 1933420) (lf 103364630315148) (lf 103364630315148)) (lf 55531042086981) (lf 8523735087) (lf 1144026463994478608)) (node (lf 11745468587) (lf 112713566560397) (lf 17114718431) (lf 105564793733166)))) (node (node (node (node (lf 1597579) (lf 7527136373262611120182) (lf 1597579) (lf 1597579)) (lf 6936768500368374268044) (lf 7449665551) (lf 3359007)) (node (node (lf 95118293049477) (lf 108861046964236) (lf 95118293049477) (lf 95118293049477)) (lf 6936804533563976614036) (lf 190221686292554) (lf 3277175)) (node (node (lf 7822122132367603810436) (lf 129753378816036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575901) (lf 9003074085041038983332) (lf 14227767363)) (node (node (lf 12148121765) (lf 107764488110136) (lf 12148121765) (lf 12148121765)) (lf 1035945575462789314) (lf 1657384043480219696) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 9371900858127027437632) (lf 11074183301) (lf 11074183301)) (lf 131403519221927) (lf 5436448841) (lf 3408175)) (node (node (lf 9597698182) (lf 108861181181966) (lf 9597698182) (lf 9597698182)) (lf 105015642742935) (lf 15101305037) (lf 105564055535632)) (node (node (lf 118209782161559) (lf 114361021104176) (lf 118209782161559) (lf 118209782161559)) (lf 8523341879) (lf 15503777959) (lf 810733698323546128)) (node (node (lf 12282290311) (lf 127557308317776) (lf 12282290311) (lf 12282290311)) (lf 114912455614661) (lf 13798732086116386390102) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 139652204838996) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 16309199059) (lf 3522881)) (node (node (lf 82209907429028706310520840) (lf 107762072190996) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 101717107974297) (lf 15101305041) (lf 1144021518205829148)) (node (node (lf 84122774184073) (lf 114362497499206) (lf 84122774184073) (lf 84122774184073)) (lf 1441187619047669808) (lf 7315497005) (lf 864790088797028368)) (node (lf 12416491657) (lf 15772262603) (lf 2007273) (lf 109962706092076))) (node (node (node (lf 13490004101) (lf 114358336749576) (lf 13490004101) (lf 13490004101)) (lf 16308920467) (lf 1761367) (lf 3408225)) (node (node (lf 86321931657363) (lf 107762206408726) (lf 86321931657363) (lf 86321931657363)) (lf 12953526425) (lf 8929278100447367282850) (lf 864790095440904244)) (node (node (lf 990895282651824268) (lf 129757942218856) (lf 990895282651824268) (lf 990895282651824268)) (lf 117111747322053) (lf 1144045712696983726) (lf 17046683664)) (node (lf 15772016811) (lf 114912724033677) (lf 2089153) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p17251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4611681b48933090c06142198d22151a10ac219042a0c5a24bc497094e1262524c067149129f622e849494030db450046118cf61842165c53b00b60e92164c2c906220b2a205c18b081529ee006800902890e7e0048146854f0dbc1cf42a5854e0c341524a79868a29de2f68a7593c20612539c4bd14e3132c2704a6f821e131423c4a6d88a2253a535c80f14cf0c6c18e87ca829b25440ac88e28293053400a814894c70ce41604a2b91c625440aa88f093e7039c08e494f897a13822b6c01b0136281a2b5c56d09ce15aa31dc69b0c7524f60bc80e7140d24c628e81ac925b11bc2564929869a0b0a474c0e7028d23164e189bf0b0e270245ec9f3047106660c5802b041a0662450c0e70245021604280bc8d1f0214055453d820e1a3a0e4c1910a7a0722093c349024d194635b83090cc21942351c6b10c8f1a8c323468f898a05ea325c36d0a3a298c08383928153088411481f90151192617e836488bf117c2d44631810a02fa2f9c5f30af918be0c981f9004918b615681b68aff0d241b24241848217e42bf461784ea0c5a303c5850d1518160c581988b03015c04145238b0207dc18b440b8512140c016819a80a3063402882ab036a0b5e16b86310d4a192206bc40b01ae0324460440b9126034445040af81ce047a056c0ad001602ba160c2c109ad0e9e261837f08150df619e812b03090dee1a080bb030d0b6626c82c186ba0ae634186850cb9049e0fb826b04990486090800d024d08fe020838c847b006c00a80be83a715641f241cb810e0fd4055404b80ca012a06ac4d9018b17bc037c9df0cf901b61358a2a809b1a8c30b404b86de123c29d83a680930d442fd40478a1e0e2a001c04b009a011c0698003117e24f4495804500d9000e06980490096011c0228003116223a4475806d847a0312001c0d301aa012c0238045000601b449f88c103960312036c00301a601bc0258047008a01b40e5892f008a14fc0e98a3d018a0b0446288c9119a149452b8581077e155445e837b118d072e0e588b7048624ca0e5c23f047a2322036c8b9124a251c12280c4800724a406980d500da01bc0258047008a000c000837d127e2304496823d03a628f44b682b90396148c4a7891b0a06151c346868f0c0a181c316864b03320b64101835504e10df60258047008a299c1be89310c5e074c06288c492631a4c498462f847a074c462437d94ce01bc0258047008a18bc1be80c5116d0df6022853f018a0df2317ca6700de012c023892f047a14fc022837d94ae0efc45e862f039622d2002c00500020df2534c5b50bcd297e13a82c494ab010409149658036051a494c9290552034c06a806f009601340238045000600044af88bf127a24ac11e81910392139427785210a7214cc0e5896712c62464281862f0a8e295434686050c5a0664101820d14be2592494c929009624ba494c2a901a603540238045147a24a449f823d118124a602282a9147a14fc069804b008e29a449483bf14ad29a61548045147a01bc0238a67047e08f40e981cb1192231431788b494cf034c4a04a6589a61152531c36d031e010c0124a6188ba12b252fc3fd0ad1100e28a8403072529762a386a70d1928ee28e8043071d1a9e353862c8d270f14331c53114ad18be29185010006000451d8547012a1a4c0cc860b8c1618ba1bec5010a8e198c1be437b87da0dea044c089017d0e861b783a094af0dbc1d14a4986de295a307c62909b2183c343461f9492187a52dc56f04992966211860d0c4927ee33e84d88cd727ec335493b8aaa15f2494c8bd127608f44944a578a7e0e8a52ac959147a24a2529c191039129460738144949f11442704a4d89822742525c33106bd2926356867c948f045c08380248223040c088802486bf13141af4a45898611da521c53b14830dbc1d34a3f86de14fc1d34a3d832214fc0e44a3b8a460dea333c6ad0ccd28e625f840a8ce31ab43384a378c3619fa306c60d0cd518e635486388ce71a143394a35898e0cac0be4a298aa20f624e9c4c713a50dee00280010a020dec2a386638cc61a9c346469784da28a22cdc6970b3528ce0fb8248946307dc2b181a3044128be27884f70af928b627284e70af91aae2ce86978d561ab434b411b82360e2423e46998c1a1a622f5c5710bd528ae194836494530bec1b24a27814205f2512c193032a0c5a511c1f7044928862b889d6943f0f842564a05866a281250ec60d0c2a038250dc6570c371aa430d4a19865a07dc134819f142e10041104a17833e0cb410f4a1586e20dcc2564a1388b61222508c26706b9283e13a8a0d83ee0cb418b4a0b865e04340bd4a09865a067c1134a0782fa05e41978122940b09cc1594a03822605b2500c519072127fe31585858d4a18c22c1c58309de16124f3c0b713cd030e0618013018927f635b83590cbf183c32f46458c1e19124f9c9f30bdd27ee34d86b293f30ba44fbc07513eb04ec0b549f38d66190634d86408c7b1ab431e49f188ba11e24f7c26706720d744f6c18713d719544f4c6ad0c3d279e2b889e5868a278e2f7818713c31ad4313c6850c4d277e35686aa93bb0bbc4edc32706c92766196822093af0cec2f7835d13ab1aac356865493a702944e8c33102f90d8621b84d886bf043c0bd430386c20c0c1af49cf896a0c7c0b849cd867206124e5c08102d9) (ReplayFast.packedGroup 6 0x3de19180f68d230cb456e404f809e1a4259cc32516712b1619f8ac4836b014c0da452f80ae14ba563c4c5158d28be195835e8077145c01d49318a3228ba021c043126101be578806f06c12da6259844309b12ce625d8b388d4710dc351429594760a5410f4b67822e05fa45ec275023222f25b2c1b912510abe4f489df030a0abc2f64b5789762d5a572c33115c92d8e33e84d696c304ac4e64b5f8b920b1a5aec4b509ad038e0c38ab701c52d6e0968184824f136406a867d0ade27a409380b1030d2d6626b806f0bd92af61a68abc95cf16d45734b57812605ca01dc03b043a06b2517c041145d2d562aa85370af92d4e0048a5696a3134c3014b4f86fe0f625a6c02f0a1218125a5c05f0c612d2617082f902912d1e09f8166968b13bc2b34b3f93d60d6a112c3fd04490f2e28a803707962cfa5a1c5cf058d2d061ad82b985720d823a3c74704ba09643a647478e8e098c3ab48bd85c20a8a2f9c03f117914d629a85f293e701044f94b3f87fa0e3a59ec31f04330ce41ad4073843201ca59dc12d03052ce604b8172966f064c0c88246966b12d407b48bd853a2c6205cc1f5017222f2599c4b5163d22f612b834311792cc651b84d6965f10e4596c4b5163e2cae51b84d8965302dc21c8187164f187c26d4b25814205fa591c4ab09521252590c1870427187c26b420f84260c141074b1f864a02440b94b1d821a0a9258dc4f70b6d2c6628d81ac849f06ec0f4424b849e0c4c1254b17821e2592582c32f16092c560dc82c89627181c1244b11827a05aa587c2630abe10bc57d4b0d8982282a11cc577047122f62b988bc8d2f0d2434b4b0b84da0d920c4c3450b7a0622584c573160f0d142f74b05821a05da569c55f08862b4a322c2390c8a1092581c0bb11a92c060758aff8b46119a569c25915a5062609a85f113c2062252dc0b114b5190e11c86270c852bf60fa825904212bee19d86a295f307144944a9b868e2a6a244c67309112bde4ef8af095eb0f7424f4af3872a1242578c34515bd2bbe0cf829e95db1954575c9df15bd2ba628a83908d4715c42cd42b38b7a0acc35185ec95cf044c23c4ae5898229340bd8039013203fc0124ae3898205ea570c46101e52b7e2b885ee85f70bec03a816a95bb067c1504adb88ba124a56cc3dd08492b5e4c3840e95ab044c1514ad38ae6166a568c06514a1166e2cd85ee91a314d44684acf868e0b9c1b24acd8a760a9a334c0bb0aee1094334866d0c1a193431486b30312120c2f84acb87ba19aa07bc0f702e119ae2f7866b08492b2622e8474958f04640bd4ac58b7a17b2322c6450cd919ce33986b4958714ec1d14ac180821a124edc34705b6276a55fc1290b720b1a55ec1b9048d2aee260817c957301941d04ab78c2a1892297c15f11d106d629781b48c230184507451d8a3a184255ac03d07192ace28e80430725074e04381d28c23010c1c842198c22086234fc0410d3d2aae2878aaa955f0a2c5574ab180ca198a557c50703350f7e1ef855c955b09d41634aab87820e3a547ca8f010500ae01582070c092aa613a834d058d2a9e2508494954b04e40794aa3894e138252ec0350445102e205850314b92a1602d8a849543043454fc32f153b131c0bd441380aa18c2206c40d094a104a54dc2e506c92a6626b864d0cfd07fe0ff84fe945f11cc1c9498989de1592354c5b508e91a2645a89890d521a241e4891892430d3c18b46898d1222d2468ca2f0ba5233e30d89ce8d131a2402d891b1242233c2c68a3111a1248602d891b0832290429b8920946314dc5204a27897a11da502c4bf081106de28081b69313105c48d46a98d5222d24c3c4a909c11ab61318a208d531a6c344c68912351a7e2398a008d37016c1d0469587c2023233dc67b12351a2620b89188d0b14541c74683898205e233dc9890756261a33cc5310749192e021864a8237130c08d419d898e289a0c5c18b0339066e0c5819a83630b3c502418d831a06c20dac18d036906ce0c681b28cc309a451846298cc218a233bc6850d05001e33d80068c2b1a6c30a464d8d521932304c6a90c1119963548664893f1ab424f464f8d2a1a7a271c68909c5127e33b849e8c9b19e424f43098c9e0c22304c64d0611001e3048006952f14dc1534a7f80a629fa165c36f059524c60c78930833314140cc41d386e2074a11fc36d047d01b61a4806c88070db4201404786da011a1f2c37107c906b60c781ac871b0db41c6439386da0e4a1d2c36f07490a060ca828088cf0dcc233438f86da0e3a1c5c36d07152a3629d8a8c947b019c51e4a3b86da28ea303c31506260b12149c45d092106de293818d0c0e06da114c293062d088e111830f04512a5602d8a409527016c507c53714ad0a5628a82948ca70d3450746378ca618da548c4cf0091181e3038546951f002c060456d898e15b2337c6a90cdd28fe0338a3e925b03ac256447188e224b22f9c5550be52a361b78065091e0e92545c4c308f10e8e1b7805b07451a460c686909513029408f4a8786962772542c36f0a620f241d1447d8b9e0b2223dc47b094611f2541c5cf092d0e461b6839092cb13140bc4405895612a4248429586da00f4202428f852a0a3c18b462d831a18b2352c965017d1016203838e87ef10141fb84ac8d3b1a9434e462d8a5a18b2540c1ff062d29fe0c6852f036d)) (q (ReplayFast.packedGroup 6 0x27541a6827517ca2114070879b067205743f48261168619540d74b43908a0ce44f48b5b030a2d0c43049d597ca2114070879b067205743f48261063a20c416989d497cb0bbc5f24b4382522d0a4eac35713aa19525f3ca5102f52f960ad8b0b864e14461a48b0a8a1b144428682a497c711745f0c37f14892f7e2898566835704540d582a497bb018c1254b37817e2cda5ddc5170acd2e560de824a971309d42d985af038d2c962b8843b0b352afe22e8aa189860dfc23a4a61816e10ec50e87f493ab27a43fa48078a5e07a23fac33d16ed18f626189f08c77130c5304623898e0cbc592456d88ca12b211ac9d5035f0c741ae418193d218f40c08235025206bc161453984ea0d3c5dd415b82ba14e431d404d8c4601340ad419d958e0cbc2638aa1033a15b43fa45398bfe14e23facb9515b904662da84c5023114e63fa83410a711fd64f388068f8b0d1455f463b8c7609c45c4451b853e146c151430986122e2a31dc7c50c761fd2321c1f50c85046608c89f08613189c1844bdb8d6a17c20f9c1eb03e601645294bd9956e036a3ecc033023d18ee12d82570fb1084631d821097af0cec1ae4239868608e25eac4c30811113622680e48c8715d43214bc5816e2f125e9ca1b06b52f460fb826904412f3e2a181ee81f312e407c4bcd89720c7c07cc0f902e12f2e22a893e95f304ec57c41a7865a069c3c04bb7868a09d41628bb7179316e453bc12914ed2e7e23185c30b5e2e7a06bc45701ad29d61a28a75160d19661a28658976f09d41614bb1865a045404f817696ff249445c8233128d02a62b280a896f3015c0a24b1d8062020a57ec46709592a1e1a28ac5026a29d24f1c3410475277605a88ba93b725dc4bc858712e90a461488316927309d42e482c48fdf15440f7465983ee091c51980b10ade278a0aec15d108a09bc4ed815d108a20c419e865910ca08ec40287bf869209bc4ee465982ba21141378a868a8f0ea42a341c180b207220aec2f706aa1efc40283370e521c94070879b065a0574169883104ea1a445db85af03820d3c29cc865047715cc5c589e1160d07060fd84ff0b8a0704162415d86aa099c18186550c7a1efc4028337033e1ca439280e10f3614e419687ef04ea1a445db829f0b5e0454082815d00d601c4426855103de06bc0df81c10c5e009427f809907c6023418b80b1069e08ec2b9886482bb067c19687ef04ea0a7c07a835504ce0c0c32c804d01c205743cd47ef86aa099c181865513d21efc402833701c22bf23dfc35504ce03843cd826912720b4c32988308f03027c10f45fb898a2dfa29cc2670a721efc18f8a208a7314e432980e106722e743c0453981c214e416682e106061fbc58e4539865a0384432819f16f209d42e4834f176e1a4414f82c7058a16d42d780e700c6047c0a38011099e14e42fd4b79867203843c08b1d8caa27a457ec79b100a2de441847ab84ee039c14f478186060d7418f878105a61eaa504c5d10bf5038607085e90c0521762da811305490aae1338a2081c30aac17c886506a22ec407040e38b922e8a070c0e301c210ec3f48aa110ae15ac22a855f12dd038615580e3021a0cbc5cb885703ee20c419a8267088e2ddc05b86250c2a03840478269142d038e3df831f10620cd417c843b04ce2ddc05b862101c6186c035885d02d90aae17c82ab04ea2194402834f0b92096c19b82c5035e02d4347862513d2190432a8235060a0d72155cbc90fde2194402825b05561fa418e835d065e043450486570c722bf4550855f10ad2826047809502fe131c42b42ab900a02d4086832f172e215c17c8bb504b620c43f7844705560384047817f09422f2c50485650aaa2c742ea85fb06222bba58ec19f16392f2e18a8aee97931fbc402825b0f7e0c7c1ae865513d22f2242ec0f5022605c425c885c97931a3c4024bc788762ddc32dc0b714390aae309861513d218f432d818106060d74155830504692f1621d80e0978702dc4494bc1827a0e6c24b4abf93d2277c2f58abf030912ae25184ab08212efe0ca8b9894b72c1c52d8186977b27a45c94bbb8b9204a41634bb9895e282a5dbc32d035216cc1504b97814a2e5a5dac1a90b660a9250eca1d0c492ece4f58184976317245d24baf84ee28325d6c54d0b66179a592c11516491a3e05a8341030d18ee31d861c810b0214004868e9757041408a802497530c541244b8189862e025d3c9e906f52a2601c8a888a7314e40c884ff03f707ec18b43818ac60e025d2c275174706e41624ba1825e23b25cfc2790b512a462e38a90973b19545cdc9e916ed2e6613b80248c870dec1a08642972f131c0bf4b95820a00925c7c17b171e05f20ffca2503fe0c5a3e2c25b04c21f123f7c3370fdd2e4e19c8b76972301841ea4b8f807202aa5c6c17d02f600e434740d7816e2302065c0d7113624fc06588b88fdf0cd43f74b8b816a061a5c4c0c3016e22e25c3cb3f06f92e164f58356970700f41c94a9587b22a541e84b8186fe10225bfc11902fd2df62bd84fe87bf07ec1ef4b7b816e27ba5bcc0b5025606025bbc0b7030d2dd632f835c96e704a40b34ac7865e2b1a5b8c13503092dbe255840888f7044c23d4b6d82322daa1c0c3810a3d2dae1bf847a838f13fc2e281c70589173619c835c8b8b17142e684fe95bb0cbc0bd456d801615b245ec5b51179) (ReplayFast.packedGroup 6 0x13e427987110af9103627c84eb06da2d0c2b3840c91af0cac1b24711932603ec394415982b2235a384c4b514351c0e43389eb04311b361758b1481f710dc07d85ff0e2103ee36382670a7203ec36d4539896a0c7c28340fb80a61b3419c8b7b06360c7438186eb13a603ec63d821305ee14e438440539916014a3b7c4430edd2d7e0968212964b1b1c59986ea81f712cc38d404d81f6013250dc4d5146e2cd24ffc4c7142911ee2da847a933f0c9c4cf49c784ea0d3c5af4883875e220a4e2ca1b02e1267e13a82db054524e622784d88cd30d3c49c443187ba10c433449938bfa1cbc4f386c68e33274c2b3405380a61c6233dc345164915fe265849285e30bc42bf405386da256c1b68c9d1922325c64d81e7133e078433d81d9075600bc4c980530bb6177c4e389ff1389267e4cf83ab135127fe4ff862c993f107c4614c918752324422b4c9d86de258233dc36f06da19ea64dcc9b135a0eb44df4c9b87620eac4d74027804e2aba64cc4cf0959325e1b7836d192b256c4b083af1101324e19e80d299230dc41b984dd191f137c25649ff93fe2aba646c275065a2bba2cec2670b39322e1b7836d0aa202041ea4c8986760d6a066c94111020334461460592ea25ac1d889608a0b14143024c8785da059a642c8c3082e25aa641c3c30d3529a61708a68990314742288ab28c0b082430245198a3231da63fc55f0ee92f6e19581768aef0d0c1bd85770c4e2f6a321c57301a9141e19c82d885a302ec321418b816e10e4625404d82560df4168804c805b00b4283818a85af0b5c53f4c7d89962b6a3b7c449089e1dba5a5c01516952b2625e8ac898f704ac19e821298f313040bf4c77897a27c263ac263035d3146131835897a714c4153465183ea19445844b6d864605c249cc2e112712c662da8b6c85d30ba458c48bd865e22f259ac3231669049e1a281268cd30d143344869863e21a25adc5cf0921031606284d6912722241db888e90ff12d436d4877827e2a0a42ec2f910b921a65e981728203040443f486786722d6a06cc06311d1034e62884d8819321dc064886901a6224a01ec03d071d03462038866819f033c068886901b22302100c2010ab90c46188830b054131ce00d800d015531c6075811e98df0cec06a457f864e15fa636c4b50e8931ae25a87b68bf70cbc2fd4c69877626b25d5cbab02f5319e18f817290ff119443f452b8a56014257ec4b1107909e613b827915f92efe1978bbf05460a840c78baa98cb063c0c881ee98c70bd408989ca98af063c62b4c618c1e060a35ecc610d7a095435c4c6184c2096c3704aa584ea0d3c161487f84ee2a92068c0cf019a034443f4c5f896a12cc3dc4c5d89661dd23ddc4b509621eea62dc94112d616644ba4c5990462dc44214c57832207a262ac9b5137e0ed44464b838a2a0e2a433c5151705032606680c910cd314e18f831d0f45314630f8184819f22e4067893e8427084c0c249ed867227b2490c2751241313e2598838989b27a41be4b99865e28945cc8316926708c4116893298970ce45f5c4d90c3e061a428c4b309622142590c339164118fe33b84da8b5b16b45f542b19672286c0d742378ae609cc19f8259185a07d435786210c7e17c40c282b1046d2c6e58d856498930c6c5bd4c478276071416448b1816e22c2622c10f02fd310e262817c951f0154547460785d606e43038abc988301740a3478180c6294a28bc043035a145c20441a183421e022d2c09f021605da15ec2bd0b4921de44d8877018e22e261fc00b001202fa61ec01d017d169607685a5050130ee180816a95970d1422380b7159530e628985b6986b131c0858c34963304dc58c49fd93fa2b12565c57115952b562da8ad4856704d41594b9786622e5a5b3c4c50662027c5b34b8b86862e2a61bc30d02f930d60508178986719544ef8be89863170c2318490985f2f9458e4c2d83ea0c843044c2b85d62d92614c00b0036048a5e4c34d03720d145b28bc90589309e42b855f0fd1309618f8b7a982f068460b4b85859e2e1259bc01d002e2cda611c1a3043d155610f85550a2e1592610c945128e161c4a14c1f803a005c05e4c1d8b8e29f260dc0b513dd30662e88a7c982f028c10f4c158b4e11941404c1393d22fd213ec27d0589196613481b9069a1962519c26903720d345194c11878e020a607c47708f216c41c7427f84fe0c5a606c4f509f615f252dc9e913be296a324c349065209a43244c0b86362882604c5510cc503de16a8bd301ed301e0c7819103d530161ee843108492f3e13d82c6836316f40d8461d8c3a18545e2419780d6065c5e74c0385d60b1201ac1eb006a07c2504c34f141130061a28bc697ff15d42124bfd86722f1a5fdc9eb16e12fe62a881f096270d340dc826d05c62fe431386b50bd62c1c2dc856f16252fe6171826d068a056c0c280b102522fde55e831516c92c6613d8b64806b00d458c42b3867e0aca5fac34516ed2fce2d885ad16f92fc619184b901fa05c25f7c33506b5296e1a28a5a96e30cf45b84bed8c3605c25f5c5b109fd033e067887697d30cec56f4b7d8af22df25a5c009023d09361268b4b04912f96009800901552d0e00f8011014d275619f82af855e18621abc345030905761a282ae82b70d140c340e197ca211419c815d0fd2098418e80e1059a2e741ab40e182b6))) (q (q (ReplayFast.packedGroup 6 0x63c0028347069a06dc175822d000a0d1c1a6819102ea0b242eb82ca82eb0ea4007801701060544154800305d600141a6830b09ea06540c7815f027e0a7c1d281750792227444a889f11320a2416b43c9801e00740538a9d015505d660f8191031e249c48888b702ea236a1d4c005068e0d341758551059709c460341b784e207a20bac289061100161168003001e007400280a7114500160c882eb032a0b1400184ed001e064c00b84fd003a0aa42e785c90bae301c63282530e2a0c5c2db84c502ea05e4055800512be06da002c191031e25d4002892e836f01ac0c88195058604a416282cb0e2e181421480e50c2627a44e683570e250016293846907520dfc1e48005036d0f264a589170816237a0bac175114508b61758003001e064c00b8195031e007445389571246029c4af872907922524116831702ea239414486e504c21bfa116c191126a0d3460f822d11950f2600e800f05d6005c00188a7014e1ca44af895704e2063c4918193032a0d3418b817511ca0a243804309816a1bc2116c6bd045a1bca142ca57092d000e05b80030612005c0c7801d017e083645a820d118d06664f6830280070bac001418d84a62cda001c28500061b8460f89dc8007063c14289150322249c27d84ed032a0aa4115834d16ca0b1400186330d4e06642b38954800729fc0d9818d129a149c0018a8d12a60f2443c4285850a1ba220ac415117d0f3e04087ee850f0b3400b8021032a15442e78c0704e2051c5b24285859a0a141438193032a0f3c18b42078416247c1038944841708341058912879f024436b832f06561b2438082d50e190c2627d84ed0acd0a1e0478191001e005c0c78347069a307c13881e9180e032c1e78082850b02441668191032a260c1428287154a24a436e80b90da10a1e0c88195031e0a1c14f82a102be315c0f783090bae0b12184c347069a09c2143c09103220c2c5db86690db90a164c18091059a06440ca818f0daa21d4184812902be221c16285b9050a0a1c2e486dc850f06440c98345030a188431386b50be215bc61686d113260942142c287050a2362443c30902520c84199834d030a307c3688621016a07d43048287115d0c2619082cd032206540c782c312520d3c60f86d10dba02d40fa88b5050a0c2243ac98301221b544c284fb10ea08344e2888717be22124e2c0c709f613b44c98567118d264e00b8c3c90eb005c0c7801d10e926160c789849307023c0c78b0513061c044c2c28b123921d643a80c7017e22d24c1c08f160a13b427e8b170b6e13ec0c78923041a159c4c1495f868e0cac5124937885e2b6222fc5d1099e117c37e8048926731fc3a9447b967e061216fc47b14762172151c27505be0a8a32dcb770872196a225c44b09b523b6073817a91bb116c57a48cf8962007a466c61f1271008e17e802291670be40b340f9863e271407c48ad88f227cc23a48ab825227a44e6469d951e22ca315caaf0b4218ac34e85c0915313342c1407d80fa01dc012487f89de0b8413a84f109ca071a030c0610741200e25884d68e5f116c243429389960a4a043c557010e0f92008c01117551ca60088bbe8e2b00445cc45ad802216b2381c01117111bf60088b7c8df700445f9419d802206720ffc01103fd1bbe0088ae4838f00440e345c580221712088c01102211b8e0088a468c5f004431744ff802213fa012c01100491b7e52b84ef07c91b6e1708a5e8da700dc1c646c7859e2fba360cac309251aee02d8301163910262ba857110050fb616a870287d7099c20443e991da21e40a988dc873f00341cf43e787d20fac45583e711510fae1f583ed13590fa64e088ad07d226c2328c10d15dd190e58489e106f515a616f8aa8881b107454c41af84c206ba204c43905b103ee13a87c4803f113c26c8c130cf9004658a8409002203ec38a86c1089e136c33e89df081a007c2f7440d802203ec1a287148813103420486c68a23313433e44098676113c20444f9919e19fa279c31b05aa0d6a268c2e10f89102620484da883f12cc037440d81f61cba204caeb0cf90dbe2b88c6e81f30c7c644401f802215c438a4019816203e2008c6c7003200444c9872901f6007c1a4826b03ee21fc2278408803f264c394801901f6007c36986fd047712d4037401f8032264c39480fb13261ca41a080b5030e27a433e844f09b208ec25a86de803313cc008801f003202fc4c98729086e0dbc4e9845506e323044b8841f12bd014e1a3805285b70b6c52f43438686190a119c937130a08cc466436d86521a5a07cc93316fd0046008840c81830c9407c405385b62ab2011c26d11ad0046060837100a60db4263832b004600440bd812306e70bcc58540c1803e006406084f306de13e21b8c99308aa0dc21b6c32b098a28541b6837305fa11d42ea851113261ca407d805309a22b3c12985690d761bbc4f186e28ad30b4437d44f992f2327c4b044d186de008c00c8145092e1342206c3710852264c394840d0db513ae1a1865086130d14184440d896a2cac59244098e5e296c4fd43718ad20dc44ff840c86e315a427c84eb06e20db4250856708111bae1958a9a8ad313e4275856916861bac4b74b43932610dc39447198e32159258ac9930e510b96172806c81ab0cfc06a471b867231d2375c6eb0abe1c6a50dc9d308a91c462b28bd089e7) (ReplayFast.packedGroup 6 0x2dc36244fd86321c9a27dc0bd12c913d607a8c868713132c53e40d581aa00741c4847689db0a9c1d084e500120e3a275c06514ad117e05b845e897300dc02d8082896f02ec22fc36706d229640c343c98ae229d218cc5fd06310ea625f8a4e86b32bc4359860d0d8a0d9c1b480b70876108a18cc6c513ce1cb216bc08102d50afe070877c855f0fc44968a54855309a455e424187fa2e0a11cc31d18a108261318208845f007408e81230132310a10acadf08761aaa001c003057d0836001845e80fb000c03e41f5800621fa008c0030021071e00185ac833b000c1e4419580061bf20c9c0030df50646001819c831f000c0e341118006171206ac003022102f600186e2804b000c3774021800613fa00ec0250007000c06a8940802f10dc2ba80bb055e312a007c1f50471001618d824080071b0c129818f0e1a000c36b81910041000e0c7870d041a00141a886c304a6003c0c98017003a1c54512870106320cc405e8725089e000c3838335059e0d6431f865c817b083400283510326007400b800f0e2a0aa2002c18f0d86094c00286f7017a1c32002c18f04e21bdc3868195000a29341178214841b1cac4f386c2831f1b0c16b834b07521b0c12984fb09da005c00e85670dd2000c383833d017e063c5e380b7041908be2ba822e88f7055c44042bf898a1b8c4f842bb857e0aec18b443188a22f52212ca3716b9107618e841c87f3133c1fc441d84c6298a1e4c2e10791008e1a4802288170f1c35d42d184b20b421fcc13f183105d6176817485b70d1c16d428d85c2271a016c28d0059021e1fc808687bf15841ef43ed878e2a4a0e3c34d038d0f261a6870280230cbc008436385f22b52193c0b7164e2cea184c08f045b0ce41164305863a2dea161c10f172d06be19c81ae855f0cdc24e84250c8a19b41828b7484672e9c33e40d581aa1bdc12f86c281ab102c06a82330e190a7e1a8831681ab094c06a422f92f217e4606401980322dfc464822f116d0a2e25d886884830ce45c28b70846f19fc49c4235919a1a3a05ecc1f0326065405a8c1b11720c6405e831684670d241d4419986462d5a05ec363017a0d3c3014191889e14e205ec25306c613ec27a8241046a0d4c2fa870d002e007405e81910d861bdc11980b5116e06641568706846b0d8c1a88602841310dc29c40f9867211ea010c725000b03e401086d706aa0a2c002832d063e0c9c2fe823481f30d541044021832200841aa828b05f205d40c7885d0dae0d5414585fd063e0d5407c830b065a08dc11aca210e5503e619c831f032a063c14f80f50e561c7438384b901f20abc0b8414b85ba2e92010c5fd06aa0a2c0a582cd0586001419680210d921ba41698707061216e419d80d50bda094c11a42378322064c1298237181a0922010c3550516052c16682c3000a0c2c0c880170042065436782d307921c2a161c14b0dae063c1aa828b10ba0b3418f8191032a1c84395871d067612e422d83ed086210741858a770585107619d835505160c7c0ca818f053e03d40b8861913d2277c24f8187083a17c2218c72b0e422a1c383414b8dae052c19c818f06aa0a2c42e82f9063e1c84395871d09720fb423d8129086204d4383443185f206440ca89290aee1bda205c2670d850fb60c88195031e16e42de870705920b14094830b030a0a7c31080f517d9052e1aa828b09ea064400b802109fa06540a585d305c2001418583c9828e0b0a0a5c35505160bdc010801706aa0a2c184814b0dae1c841e4870b17421b3a1e4c33b063e0d6c32a89df158a1c1a184c19105c20c2416442ef85a62e1a15cc2b90605082617b828a81ab03541778940840f081c10488a48417197c38d420984162264104889a85df0bbc193c26704c61ae2177c6bf04ca1b9a11bc2370dc2098c379423784b2097437340d5832a063c06a830b046e0bcc15085df05dd08de06a8349068e0d2c374872b0e021c1c11b86f685df0bbc60340d585fa1ba41b28319064e0cac3808c070dae06440c981950c0217fc2a885db0e4a1cac38b8c03096a1124383827309d61bdc124856f01a90ea60c9819506520c5a184c0170042051a145c6c30bfa0a2c2fe826706110c460e584ac86131c04605872a85af279c39542cb897e2b5a154c2a90d86312438042a98c021c32145c9e70e250a2618d83ec850f0bac12bc5510bcd08b61338bc6836f25844be848511e106360948356830312dc2184175827e11f207bc6270d6a2b7a06dc32301ed009e2678c1c800b003c0108195031e0a8414f85b5023d000e0c8800f002e06540c7801d00060bac00285ab004e06dc16282c301b60a8439482a5064e029c0af889d050e020a06dc2eb036e05d4013806b00061b940c88195058604a406d818d016e2f640c140db832a1bc418481f50682095c06d81810c2506de0ba802700d600142d582eb0006063c1a3834f069a0c4437f870506121bc4372826117b22e2a0bac017003a02fc1758195032200140db8175069a0b1409485c9032606441a6824704da0bac0ca8bc90dda1c4c0f4c33917661c6a0bac18f02e906de1758191032a00140c7892902eb307c05b88bb051622d2013c00505d6063c0c881e903de0654154855102ea09c41a68b65058a2a344a8892f12c2063c53f86330d4e2474013888082eb06440ca83470bb60b12002c2eb0322)) (q (ReplayFast.packedGroup 6 0x18bc52882bb0cd10fe600887bb03150dee1fc876b00220fe4636852306f60d8433f86870c36197c4e78b350c8a03d439c84590ec50dee00883f906f6148e00883f918da0d84343865f0a450dee18d83390ba219f434389e90cbe27341bd81870c8a08641ae81290e7a02c43a082cd04a62fda2e8cc6d06c1148e33e867f13d2186c29189cc87f317e400886ad0d7a17443d984b5127219f433f89e90c3606645b68b3501ea2f8c3c8801f0fea20ec1fc881e8ba31af4356801108721b0c25a89390cfa19fc4f486670c362fc400f80b70fea20fc6308821099e04a42e846c388721ec425880b7003e24e45f58c610f6a19f419e8129099e199c2e887a88d7b1ab44074607899e17462e88a090c0e125a356cc4900221a161a187a68c0f15bc1ca84268bf30f4c3b5843700220f4c63684d90cfa27a44e681290d0e197c33f861b18960ce4291831b0c8a13cc283821904a60b342fc89cf01ea059c39c45f981621d0405d85cf0c0e1cf2291c1290e7e0c7c4e7821901ea0b340aa81670e6511661768b46887b12d43d943d38872134c1ce413d892a124409e8a0e873b115c4b54237888a08da14fc31f0f8108be01b868483f7134c22c41bf863e1d120bbc177037e0eb444141bf92c60eec43e417792b225741da887a81db171c301409d873a027400e401186622d4400880ed098a2d9c087817f0132183c013411583ee0a7a080c21306720d043ab40ed80222d44076813f02ea06fc35640ed8022134c0808a1b00222d442e384cf066203b45e086ad02720b6c4e985a50c5e183c2bb80c306a201242bc86cb0486159451140ed93a6004436185a5071a10f2008cb51045e03b45a884cf0b8e004436340ed96a203b426989d308aa1b1c0bb81150d7a29441cd805707a60f5c2a6839282ef039c52a8123006628a2076c4d30d8a128c198817713a611545a885c7099e124403282db0c6203b43638399118625ac0fd841912f107ee2fc81fb0a451b2e27284e909ce0a0429146c980ba2942363c4d313a6116622c876f12d508be01385c7099e11742488065098a04645b383310d8a041c11746c5866205ea356c5c7099e1aac24a84650d591b0e361843912d51af617086bc8d87274c5324011892a004404f46bf83de2acc1ea46bd869e17441988bb112422ab40fc81430282007235dc877149205d221ec7790eea1dc41ba843d13591ae6321875a8023125c355839b0022274235ac4f30ec11ab616d89d08d57128c55345618ac61584010439d873a007233ac4b10ef119b60fb8269043d19ae52a803307a9194623184948c531b7c256439d8c5e1a520d0c1f704d206820e1c39d038615022d4c4630b51068619881a0834f07dc1348a17049e069c3144569827e15a2127c2f504d2067c03a824e8c8b0c6c363460f827a183a16dc09905b5188625886208c53026400e409f8662128c23289d102f6027c091462780b63042293c52709b11886259885285f704f417d461f88ba130c573461d8042160c1ef4619803a2f042ee85a28c27016c24b460f827200722ebc13901fe059a080cbb10201168e00e807d162104060868101160a026400e813d116515de04c808d094a2742008c099002114e6198865089c702dc06188c088cf00540048122888315c433543ef8882175a093c095024d0d0e25a818a85b7027c00e41278abe0fba06cc5a301de119a049c2e1155102463bd8091012609943f3409389c6024c3bd809106da097c400409381221dec13388428123024c3f3877b01b21ef404883431802218a06cc1270c02210c04987e709c6049c586881906420d0c06c412790c2024c3bd82db024e1dec27188610686218c51788cf10b50d0e2ff812781261dec3f383051085024e3bd85770bfa024a06cca2110c5024e430877b012603644e983430bfe049a1a1c8610ef6024c4e987bd096a113c40082378c1e1a3a06cc09310c21dec22788430a72274c3de409390c21dec27188550c26036440082f1103208dc3de80930c3a066211bc8610ef6215430980d9046e200206cc4b3089e0d0c06c461390c212cc0c588428beb12fc26e84ac8be3015c0a745a586621692178c26b05e108de135877b13a6113c5e54007800e08da2f6c9390c3e1fd22d6c10b013e2f6a271c77b0aee17f42d641e9825607a211bc23709c5001e11b8006889b01c422644fd84de13f206ecab701b9175e50e815a8a770f4429d8a94847f2ad411f86828b8b12d43de45ad8ef616b42e287991082038419c8817173a13ca2e2c5ad0ef6210c19c8b288b5b17fc3bd857793ce218a093c7bd10c612d4227812685b71ef459787e681b317fc43140538b72014c06c82da89fb0d1c17188d6896f0c74356433784ba0cdc16c401784ba005a1b5c27505ba2f22145c4bb068a0a2c4ea8c66846f08dc27e84b506d5121e094802688bf16d455f43698b6a267a1b3c5cb0b86008209dc13b014108e661982388143026c050801c86b30c044e5423786b208da18cc345165108de11b872d063217fc38743198e460ce418c8727086e136c25b867d0df2199c548856f06ce0da42104237846e1b621b5cb6306d60da424f4237890e08dc51784fd0d8a1c3c19c843908bd08de27e871f046e1b12293cb9b0cf908de258836b06d2193411b44878d9604b424344ff886e136a243c36706d6121c33a86290306) (ReplayFast.packedGroup 6 0x9b63ce820f93ce1ce20a1c32d028504be6398be5028d049e19f85bd024e126c5ac4127958a04bc093420d84de1d1a0d5c31d096610b41318506832f07f41bf4143833e19b2072c0950abe09942cf820f032e03920a0c74d16721d0a093c5bd0911045e1a28b5e805b00b40938794805b049c01682b1002205042678a910b8e0ca42b78437022e20a4169833517de197433b84d9093a21440a1845d15e5050e194835b0caa199c2104117805a050400882b1060e049c08b414184da2d4208bc093022e0ce44288329102a0b545a041178b8e2a44267845d098a009c0c9847909220fe423a8117141e2aac1c285e7056a0832049c5cf069a0cbc17081f504ea2e7c0498143150200840a0819d0a3606ac00e82a103fa0a421b7c33905dd0d965988b34860f0ac409387b905330c7c25a833909ae2d0414c8212856309b4093883884db049c1b7802d0046317c03740978abe098c18e82b1060e025a108c3751361049e09384430022134c22a856b06ca25ba093c127096600b4108844509b219f43338a910ade02dc49b4211886e004426984550421049e21b8011096600b426c867d0d0e27a432f826d0efe049c1bc81af108d0de61be87d306f21f72171c1290d99049e01680110efe12cc09384d884db12cc26c8af70cf908462b5893312dd049e222867d13d20df433f8665096609b410883dd024d09b61a4867d0cce27a405b8c05030615bc094826d05c606e45d48b6486ff0d3430b4379939a04a41bbc5cf0d990a1638d879e842301bc3e940979672025c1084227900628dc060402d844e0a14016836f8bfe2162113c643044e01ba142c42d050a00b42ff84b306cf01bc404434b86960f921b2c55f0f090d2e2ad8316868315c42ba878886530c743f0429982aa13e2119c43904650236317808c84df099c13741a9866206a2148c2990521096617a8538801f0964007431586fe10c2189c01101210aa61e184b8852b07dc154414b869a052a0fac34d03e90a3e21c873684ff0b4c13f402d886e0a3c01682951012089c1b74295805a0a3c3f9841f0ff100b600b828f005a12cc321883a800f0de41bb8006851f0a3c19c8295044e136433e868713d2197c0c281290f0e2d8427983038fe20a343f64295802e0a3e3fb8c4f00590a16259802d868200b213fc31f17dd09be12f82650f8508ce2168766806b178401a4231973e16cc010420187c60802112c5dd092d08862ee849481470dec64c4011802219240514139806e0e4a080c4370466136a051c0c3002209bc1948acf04621164008826f065204040518a3d03aa073c0ec83650626087c110840708020f42080c459046200440518a3d04de0ca417e810106ca0f5c1ea831307fe0892051c459002209bc051832913a631b413f834b02720d9213fc583003209fa118c13908b2004413780a306520d944e9834b18da134c21b84570b0609fc4b888c1046224fa13fc06f0eb907ee51d8295044107260fb8c1703ee19840dd819504fe02720e0c157121506a629e82da8347163c4b8414d806e00cc23b413985fa004202fc05f00aa07c2051c0110c92028a054c14d1101028e06180a30aa2004413782fd051e0ca42698acf027201e403f81a30382073c52981c90bce13c427284ef015202743d580e717c616da0d1c0110bfe160c05184d3051e04e4137855105fa07ac0d1843903f606a422a83df06ce125c2f385410252071c3dd830283f70f1c62d415d89ca262209cc32904de2b3c2a882fd03e228f42a8826f07aa0f5c22a83ff0191046e471897b08d6256a065c15d12a1028e00882fd00da030c27181fb014601ec03a809d0272032c2ed854b0509032e008826f0bfe134c2c18457087206a2051c4e303f6004413783290196177c2ed854b03c20c54051811a862b088c10f8561062a16a2065c4e303f6004413782fd0bfe134c06580a30106016c02c8057092e07ac2e585c303461872065c26f08ae032a271c0c3002209bc2698457019d11f62ab8564839328f40e4849687a712cc3ca438391ce22340a9890a8703176c1ea409f88ba027a147c9d30022008c1474143838a050c23e437b982a0c5a147c4d308721154271408d803a0b6c046422789661ff20fcc1f90aed06a64e1899d0b1e26fa08dc08300ae184a080ca3d0bb614cc3c08496805b02ec5f5401182021dac5a8801106a217a40fb837b040611fc5cf8a910b8e06540d485b307a615345d6897d0702134c2278455123625cc4b6828f0b42149447085bf005a182c35040d784660d82008c01102021daa008c227023610e4269801106f6035c11386030f76133c0768b9f01860e0c0948303816e318206bc44f09a6030c06b42278202089c3b542bb87a200dc1eb42278202113c0088c5f09b219f44f4868f0fed04065a8810106f60d445d784cf173e2a442e381950b66134c11382f9175a179c09e845908ae143c28584a316dd089e0d481f7065a11642b1822713b2028c1298243013a0fe45448bb5059a0c0c32e84370c7d04065a885c7099e11641bd8b9f00220aec636839d01860e0c094810087071aac5918497092a15b41cd8399013a1584051838309550e762698437073911662698455086e25aa1fcc45d0922019453e42bb80220fe408d8c5f0315046e1bd85b508ba0cb4269861f1516046c08480ed0c06133c013849100ca)))) (q (q (q (ReplayFast.packedGroup 6 0xdd441641358196014c0b781e9032a02440d78339042604d43e841e9821a0cbc13a834d08860a8a0cac16f06aa134c02980cb021a0654301416f80a6032c5dc810d02de17fc0ca809103d2135c33e89e916e2208a0f4c35105f20434197827503ea0a8c28d81fe82df0dcc57e816e838b183c03a8168835f12c43f140cb835e032c3a941af8f76135c343865f01961c6c3b5806f0bfe1dfa0cac2f9173e171c548857b0af20654118850d0bcd05be0378846829701bc3bf40cb82961e8c0a587bb09ae19f402982f9068606bc065809102de09d40e2834d0f8a1f720e2c27506921f143f5416f89ae19f44f48b7101821f4a065c1af02961eec26b867d00a60be40b787d101961faa0d7c343029617fc3ed414b838a1eec26b86870cbe06bc597867f0c3619f44f4805305f2052c04887b316e20d243d682750f8a10c20e2c7bb09ae1a1c32f81af165e06962ff87b2833b01bc3f5414b965e1eec029814b02df173c2b4415b867611520a5c5ed0f59051e2f687cc82832e4c3b141338872149a08bc05d17b9044614d8228821305043b340d38ec6108459687d080a7014c14183030ca6014c18980c501a60a3c1e984d90cfa27a45b8878e81a70a0c18180530f7e0c4c06289d308be04243c680d30e69042639c83430f05031602982830606194c029801102920c4c09688f08183135c33e89e9068a03145ac815b081a0d5a049c4b10f2d014e22c805301822b1c04987850f261e5c131831d0962298a049c0930182014c54f8105158e188c197810905060c0c1a6827505c22a040ce837f054207f400e81c50db606940884109821231ec411820b1059024e14183030182014c5638093021231ec411841d0fa104262588afd0fc607a4416405380a60424048828306060d2408b867d08b5045e17989e916e21e3c13a85ff0f8a1e72084c053018217fc08c8797068e1e72029c0c1021202440b7805308d217ec45e8b19011e045c26d867d0d0227a430a837d083e1f443b182650899045e22784490ee1014e0968053096219d422784db0cfa27a41ab85ff10bd014e096828306060d24197811709ae31ec33e8671026609d42ff8a8110be06745098053133d04ce20d882c8213030414183030bfe04640498109096219d4093c9e710bd042663d806f1065030608480c10f261e0c10487848213049c060814b02121ecc3de84d50f45042606084b5053204cc42385b518f6208c334828d00c604240a3414b868a0c940a587b309aa1ef20a5c4b50532045c42141318b92052a093c12702620b7c629829906720bbc38d87c10f5a1954455828c826303040998131108d049e060828306060d1411d87b30f46314c177871b0f5a19541a6827509a103062ff80c10f3a117c03740c18182049c3f58345064b1f9c3d184b516bd049e09383630f8212d426b8c7b0cfe20cc30d832506d10d8e3e0842506c5049e060828306062c4c21684b50b8a049c3d6442d868a10b2192c0f5064910b65af8090818303043f5828306062c4c3d187d1096a31ea060c2830606138c06085cf02950306060842d0f8203d425a8b310649138e1418303162613e42da8abf00de12d463587ad0892138a27cc7bb00dd082e19c84b110062d7c343820b0f9d135643389eb0e35132611e8c4089732fb433f44af876626da0ffc5af03fd1216448886f090a222a221ca8103390c9619284b502e10a3e221828e890726cc24288fe88db07f434a446b89d213942e9445f896a1e0a22dc4db089e1ce20acc15910dd1086227876286cf274c22c436390be12e43e043038202001a060c7bb09ae19fc30d8c7b105a1f4406087ac85bf1e1414c87a2844f2dcc4e641338fb61e4c41e82270f6504c626785c7004e117c22e842d07f21244528866314d1001e00387ec81f72b142de813508d5001e07d8007026208ec40441318f4a282c2578366800f17fc00340d3889e13e2059c11305f2187c4e582de800f03ec17c8421065a004400381130b6a0d8c151827702ce17c45014007800e1fdc241875a800f1084189832d01f604345cb86f50fee1d6c3ff84c90ffa0ce422d844509aa034c33e867f025204d4098813313d2277c33787f10606061c1518809016616ac2f580c508da127c29485bb0aa6001a210c0fb05f2134c210811310ba16d4501816718c601d40f082df0bce187c084814f0b92180a241c3430f4910863ff87c709621fdc3ad8339063a0faa20dc45b025a12c421b84d50cfa19fc4f486710c9a106c59d4347896201ba07dc7ed0a0e1e1c2ff845905e620243ad80fb0cfa108207dc9e906fa1fc41a380fa881b120c20645078f0e141c3fb82990f49141e22c89d3041a09c44a044f9826a324a271cb2706f9132625887fe8503169c1404279899209e220dc41b0e5d12e606087ea84372e0410d83a689370bdc2f344898f760d82084c46102122a2a235c6731425115625a831f07d510c63e087eb16661dfa216c5b50c791086225880316ba1fec3ff8b190f49107e3d68827163220b206ac4c301a9101e09b8bce87c7224c44643c380820e3a1c9c065028d0e16004811c81b712ec06d427b84f6040c5704379867627f2159c273059e0aca1bacbfb0e3509f61a681b905d6044413e435b861e07f45c7433f84c6099c39843298b222602183c5371492092a158cb710ef50a4613685fd0f35) (ReplayFast.packedGroup 6 0xc4c024404d800e1f02016c763117a1d82013c0070efd005e01389e7002d009e01380071011009e00b868f0c4a183405a8235089e12745ff401782021d6a008c33105b6288a003c007002e014c059801103ee0cb41a88baf09a6067c12781a704d2285c5e8885d0c62093404382470bee034c13c8a0c802f009c01680170d0a1d82016c02d004e005c2ff8a6b16f6051a016c9d3002e0ce40138761102a12cc0994017804e17fc4074007800e009c00b4007804e17fc00380c5101d001e01385ff026e001c0b48792800f009c00382350bfe02b2013c04d026a013405d82d5063600b4144821901f21ef432e81290cee009c24440bb805a0692049c0b7017501362ff802d012602f4024831b16f631b402640bd82961e0a056c0d70ead024e01685ff0f6610f43b58793086e136409980b70cfe0cf4630861b104604a427a8b6c805b024c0568049005a0c6c05e8b7b0e7102f618d82d5051203e42438090815b274c016831b16f6317402640938126004401680bd060a02b205ec0490e721d4c33a80bc8127024c04840bd85aa05ba026c43706720c6c1f58337009a1d6a049c02d06ce012418d828906720cfc04982c0809b1364343865f0c8a19f44f48c4b028202c414a402d809a05fc26785c7005a117431d83f907c202f427d83f7148905fe2ff809102fe1dac21c83270f2505fe2ff804d098a012408782c3066205a45b3817f0ed608cc04c818709b219f44f481ff18b101362ff818d0b8e00440248afd0ed610e40c3804d016e0b8c630418d8bfe02440c6883d08361e4a0c6c18d0327274c024418d8bfe2bf4016818d107219f404888dd1079063640184d90ed2111441b4187846a1fda0c1c481084505ce13382630ea100b60168011009105a66278afd058610f20a5c79306861ce20a3c0b30ec104de02480b30f1504d625a8364824f0ce432d40fd8fea2e4c41240dd816e03743fa40bb81761d6a07dc4c518890136411883d009a1e4a01ec03d162d005e00b800681c70bac07140f189d209f2062c15101890396078828081a709140e4409b87f60aba04ac66b024501be2b88214809301bc2ff804880df025404d806f096a034c49c406f812a12d404d806e81a719f44f4875317ea1faa04dc0490bfe025459784b5029502560248095145e026c2ff87c0813728bc4f3874480fb01f44fa801c812b02543f18095009217fc258819c812b026c04a80490bfe049a04dc779012b02541ce809b009217fc17f84b1089e08d426c867d13d20204011816b031a202204dc0490bfe0bfc3bf834501a61dec2eb809b12661dd4569875b0692235c12986a281a701242ff877f05fe034c011875b15a602041ac877502d603fc09d8a34813730d451a809b0b45025602485ff012a2cbc04a84b1003e1f0204ac0b30ec20c8404a874481a71dfc07d8762812b12c407e84b909ad01664058819150e2072024c0590fb6012425980590ed6111426c867d13d20c0404a87f510450256259876b088a136434086990c2a19fc31c82370fee06e4072404980b2012441c405980b202cc53380490fc2034c259833916d219f434389e90cbe27340c3864504320d7409480b1012a0b341298bf70419034e25980b303161d2204ac3eb0e9501660d58049063a2dec3ba404980b21f6c04a805901a604dc3b58147021e112c41a8b6b17c2089c25381930baa0122069c67d026e016406981350cce27a421c80b70fea060c09486071045034e09a867d13d202dc0c1812901a61a0430a8137012a131c1328bc5011e0d3c17685c9186e0b1a0a3cafd127104de09a805913ce211a09ac76b00b3016409a8655177a016209ac3390166299c508405980b21d4a056c1af0315016618280b3012a2d443b0805901221c6c20e8655041619d202cc135021e131c38d865504c627a400289cd0ec604a417681090b920d3c0b482c9058e0164056413586720c7433a8a631682084c590825304aa0b34167812901621d6c5fb876281c70d4407140ad81420c340bf4095815a02543b58b2f0fb502b63d98095815a025405884b51641042609b827a815b025405880b30672061c4f48655050a0c6c1ae826313de1cea04ac147041208cc04a84b509b219fc30d8109163e04d40cc87d4812b02b43a187a10f5e02545e14135816604d20a3c4d30166082411484b504621d343e48147086e08d41b080b706461f0c33f88c118c2186c22b812917e205cc0b887d7011e03d413d846d00fa0592118cb2f0ed508a63d9820984520d0c1048752845302cc114873b18921e7a114c31d06721c6c13184370caa0b644f48b9318d901be0378754844f0b443fb420b9156009a0ffc5c903f90496496812483fb0bb4623834d080e007206ac4c3095a0f8406a403d821e131453784770b6200f20fac76b03d30acc3b1419580960e02098c31b026105be13182b8826b2cbc3e44131859e0de2089c4390e89032e543882281670a0c1818053019602cc51788bd0bf604640478091022604c438d865513d22dc40a041318fa21d4c1338a6082271f6c411876b04ca2982069c0910cfa1a1c4f4865f16e2316419c871b030e02dc3a540b389fe014c06582f9022619f44f4822700a6032c2da8113016604c41b5899f108d02ce02980cb0166024433e89e916e2034c3d640cb80a6032c0f4819502de024409a841d0962)) (q (ReplayFast.packedGroup 6 0x7dc2d28331099e0d44548837b027a12545e0860f002207e202cc5a50662173c09f81fd0d5602640be402d800a024401685c70b4a274c3018025898229c40128013002a1864229402d8186001404885a5066207e4307849716461aac0bd802d00b61694002809103f2183c61d401183ee0cc4002809106a22a4411e8631011215e424c82450022308c0ba8565098e028a021c0070ef900b608580ff0119008e12e875a800b0014007cb0d00d9001602c8601000a016400789d314d617f4407876105562072007c005001e008c02c85fd102a207458787ca80470164002876106122932007c00500b21d7c40685fd15962042002c0590c02016400789d3004617f4002802d00b217f4011800f13a6032c002400f8602003a016c339005a19544f489df158a0502007c059004611fc007804300ee08fc04980ad0ad607a404288270fa220a4416855f042102b62b58835016620e4108883c80ef043c58b8be500ed024e02c800f004617f4002c005108d01de341816718e6053a002c77f0fd609840024043804611fc02183590102154407f816b029e018c03286be801f01640128075001d00b605a81e8800b0014419400f80b200940b5806500c601740948a4b005a08fc00781f7004617f413481f1048e045c2a183330ade01dc0498a750852033c3b9842b0eed024e04985ef0d621acc3238699036216743b14093992a213a03bc0cd0ed500b602c802500ee05ac0078063005900f641c8acb0ed500b61348bf8804701640168023007a010e0878358805b0164007847f008630d44e982ed09820ba44fb802d003a1a0c55d83e1061a02e203ec7db04ca19ea021c059008608fc04982ed001e0d342fe84c108fe06e44fb80250ad60d6c03e8253015a02ec5c680bf04860c3410082c501e2063c2ea85db0a3d02ee128856f01760c6c4eb40bb816619ec3b540ad85da076c0ee816d02d617cc2f382bd179101f6260835b03720d3455e8249187e2e343188a2d061a1a0c0d688071855010e02c82ed001e01f40568abb061a010a05ac31b142102ce3ed855f107101f60128a4d0b4a026400a807c8127016400780930046292c1af830d008600f6229803d094e253a049c2ed00b21304007847f012602cc3418abb021603fc1868af9003a02d41f080b9869a06e461582c50a5e176c57f81ef0bea145a05ac05901662aec186868301260bb4007834d0bfa11fc0dc8c2b00860b142978ab9047e176c0bb884e80870bb41a681b9079e020461582c500860652059c2ed001e02cc016c2e9005902ce0478059012617f4260800f06b62f9431880ad157a094c0598bfd108d02ce229856b0ee624cc21989c0815b01640498be50c621304007835b08fe0bb41a681b9010215441288a310d7d024e4fc802480b3014c007805906561a5a042c26702610166003802718921df2007c085161a003c3f680850c02024c04285fd161a003c23f80ad016a02cc02c40b581260214586800f101e29ac60d40b385da2c340128a4d13a6169404c8015011e01f44078815102602d412d83ee815b02142fe8b0d001e2072049c085161a003c3b04085801e014c036c007057d014e003881a809b001c070404993a6114a011c10f0d060bb4011402d93ee0282011c1090276059a007c0230636003c3ad802d05562022016c007001e17f4402400f801e008c18d8c1a801f008c18d802d04ba17f43bf8573160e04c435987630c820bb44fb80250ea6024c007402d800e306c3be4023805a1804003804913a6008c3be880501721fa2024c02d0c02001c016802310ae1df4402857304be111c1a280b50312166c41884fd184d00b6011802d13a6083413885e90186160c2b888d5016e17a42c187570ae22c0a016c0230ed61fdc41c80b504be00b45258b170ad609c404287db0abe234a016c839030220f2013c0071089008e01185ff000e18044324023800e211400fc5fd108d005e2e78ba2800f005c00380b300a60bc40264007800e08ec00f4007800e02ea00fc007003e1e9a003c023000e009c01684b509ae19fc30d8b35096a135c33e89df0e721e3c5978ac506261e12016c023000e007c3c187ad0a2202f2013c023000e034c0164007802e01240fb806d16ba19f40038027015a01b45ae867d13be001c56281f502b6208a003c06d015a2d7433e89e9000e2dc4419406d818200b2011c04d0046031425a84d70cfe186c59a82e7002e1ce4597806d0f09034e003879d0efe10e438440c5809a00b458980168047008c02640c1803e0c643a240bd8226136a026c00716a100b600f804c804f0d240134023802e0b94024401f804602f425b8367005a007c06287ca817b00b400f80c50177001c40e402d8046007c16a831b043219544ef8be9003e008c16a831b043219544f480f902520dbc1448355000e024401680fd0ec900b61bb8016804700b405d801f0046005c2b88a7502562c4c3b140bb8ed600b64f38023805a008c00b402d800e211a013c26b14b5007e00f89e7004d007e003879d0326009c4f3801f0966012419880070c4228bc07d883b011e099c093401f803e062c0568049002e001c0998439016e24e419e8c610cfa00b41ee883b105609ac375402d8cce060c24f40278e72009c00b8049015a0db405d8a87005a02b40138675018102ee01380ad0092005c32c81f4815b) (ReplayFast.packedGroup 6 0x1c05a80690066154404f405f808a00a40dd833103b2073c2f3866d17a2144c04c80a50aca13dc02f8c38813f19e4078406983f624c412b4045805206ec19881d5039a075c3368bd103520344019ca3f021100a60138331098205ec0138045099600a40198199023e01a453d8a511142027c1fc406980d2009c02284cb092a00a4019809f8bb6044a034c027008a047c04f405595c6009a022c0270332047c0a480290066001c0228027023e001c024c12d012101160ab886e8053009c19884c102f6009c2608029023e06641348033066205f453880070bca07b410e80cc8053009c08f819904d200cc19884c10092154422881ed000e05f404c821d00523204325846f077e01543648c7d008a024202ac027023e1304034824b0292074c0724029804e00cc08f819904d215440f68331098205f410e80070052015412581d3019a039626584ac819b02440a4804480ab01543184045825a23ac479859511e900a6013811f0aa207b419884c102fa087400380e5013e0b6c04881490bba011402a897d0346033409681ab11d625d40148595120106ae439886d0b2a21c20aac0cb092900ce1348027066207dc260817d0826091c1a8802700660cc4260817d0826092c0d380330332055404888d1036d069e02d8a308067009c0cc8155023e1304265816f0066032c249862714e105be013833115c50556013811f066213044768b78822709a40f840f1892e03c4048848502aa05ba087c10f02261dd2084c3d5021106965268026834714944ba404380860e94084404394820f52013c027008506760058009006213ea02fc4fb006206a40554027804e17fc4f3805e8333274c02e415792a2055c47841398a2a04e20cbc269172904c6232857e8047099c011406d961a01b208fcb0d0021022e045813081ff006c005845d0196047c19780fe832b22044ad815512c1064e4d6888d02aa26d20c5c4190829004e272818b0026295a0c7ca851299063603288e90151022e04584ac8317139c1c383e482d3137c0b4897483130fc4238418788c211e20c1c4cb16b500160028090830311441d3415382a625d20b4c95b02d225aa071c03701c5054e4b0815312b505fe25186ab158615fa0bbc4bd181d05d626580e10d82033a0b7c483135502361dd808c82db10cc046416b877202320b4c3b7011905961da808c82b70ecc0464159876202320aac3af0119054e1d6808c829f0eac046414b872e02320a3c5450119005e1a6801680db0d5403640d9891a0362056c50f0159050626086830066281a09fc69b17a6009209ec015070904ee2fe85ff004e010a093c127135104de2e18650826b12fc1118c81081d04ce53c80b282630d2c256407180e20232087c4350119019e29f806709962902086c3a1157205ac5a540ef82da02a400340b587d2043c05a40e581d603bc0b280fc80e701cc08680e4824f07044464117825a1022012c02507b20232089c43f0119043e0aa815710d504362cc81a28217042c4a2896f0b3225fa085c10b0b26165449f410b9286165c4b6407392860ca44b64029805214041dd8072809b0f5c026808c821305dc04640e5927e16344a3408d811a1804072883481ff065c61440e58ee20c143ef808d0bfa1dc408487b701ca274c07f4109984a1dc2080c33b09e619544ef82d5051217ac08080f881cb0cec07287b715da0c7c19d835d04ce1dc2072c0e513ce274c25b874e81cb1dc40728848820304a42dc8389012103fe072884a81fb035c00340e5811a2b2c2fe884e81c70e3c28c838c8117022c18b4053860e0e8a026cc5501c603944454027804e013402940279892009a07dcb1d14b9024e296809281e3240c4d08157111503b616e8c8c81cb0ec444740e3877a12ba051c0a3119103862518aa281bf254423d88f081af238c440815311e1034e2528986819f1aac53840cb88ba119409140c7937a16544dd40c586761102060c0e5095902f618a84a914d902ee44288a5018e231a05cc4e5168902d60ac88fc81671fac2af8858815b0f3401b83908147105c4b34093855a168431585c100021a8431b862c800f001c148408d800e213202fc00710c9015602a8b9080bb28cc134805d014602341868269052a06e4175855100be07c40408092814709a402e8a330146023418681b9069a176c60140a380ba28cc134808d061a028c0ae80e31275028e14a8a3304d201742298223147618441f386051091024e0dc8929069a005c352405d85d609a414a863100ba017c2ed86cc811b07dc2aa8a22803f001c422876b13ce007a01ec4c1141600f2042c587121901f6180816c80ef004400282f504b204340488277160a169404c81c505b501be2608adc80db0014048806d098229c421485fd007a00443b0877f04c60cec2658afb047224cc16783a90d761d8a036c0070efa00f6008806d0fb600f4002809100ee132c1d486bb098e29c421485fd002201b44078321108e01f441a8823068a09942b88af1016e09cc03786af0d66182430a860d040a109c1da80de807b01dc2fe806d007a211a03bc02700db00445338b7a80b30ffc55a402587c600944df83b9135d00961de8c6880230014048801105fe175c1b68024805b0cc431782db043d00962d682fb003a030c0fc4011800a02444e985a5004a001404880ed0c060014048802d00b2))) (q (q (ReplayFast.packedGroup 6 0x308203fc5e506020bdc22985dd0bc2000c02c80810242034403f82208103090405c808080ff114c18080fd0552102c255405986020bdc22985dd0bc2000c02c805b00ca119c07e405988a60344180808d13a60bdc2ee85e100060bac52b80b900b2088423280a10955016622980d1010e122c0d783f514f624f2001c08701a211740c383f902c6000c456404181a212540c3804101ad013e03f8079003900c60c580a2801b003401881408057001c02c815303b2079c01585db059100ae048815303b207840f281490092240c47f88fb11ee23e40a7814b005e1424485804f0c661a9c282802b169a243c44b8203080230ba027c1b5009e08ac34e408d87fe041c078832f0312026a040c3a300d501160438112808730ec0408045072a010c34d4045811a114c0228091014a176c0db40a5811a114c0228091036e0c040b3808d08a60114052809f02a60fc425681891601011e023897480270094009804c813b13c42758136812718b44c5407780ee2582046c16d12d501ee36280ab01e1010602080eb140e31c203bc97502b225aa03ac6c50ad501661cf858080a3114c028815d07460144117813080a3057402c80ef1582114c01280510bb60a9c55880ce80b31794229804d004a01645c1406b910225d4046895a808f22040b289608027011c276845d01a203342568013071e0f0c0048168808f011c1c586d3071a13945a9804c80a3064c0288889029e222a02cc0e509da04fa028c19302b605ac4d5404580860e54068808702fa014422e814d035a01140ab405180d20164021839500a2067a02cc043072a01440a981d902c211fc2ed85df12fa01640f281e1021e265202cc0d100860e5402881530bb6124407084530852057c2ef811b0d7604a4618813b00d6153c2a5802100b215bc49d8a7509561dfc417808f01b901661ef81731079014601b80ad15d20e4409d8a2d13b50116068860f091a058a021c0690086020402c80ad06020114028405981ca117422983f10341014602180810d7601d403d80d10da60e4428e808709ca044c02c83f10ada007404e846d04e207ca022c07501120144022807700da007a03bc03d00ee1d4a028c3010086020403d80d102be038c0438113035e117406c80ad1402179a022c0d1018608ac03a808900f60c0409d8043010205440bf817502ce0f2c0d7869f08ba049405683910506179c5168ac300a2074402280c70b1e162c4dc405181aa051c04989a5120e01444c740d5931a26ec4d1852b1209024e0a38587134e26440288908808b266c4cb85871331010e180813b008a010c04086bb00ea01ec034809301aa054c5078ac30746179c4ed80d1010e0fcc2b6801d02c6118c24580b902ce30e450c862f0221024e049804281ab034422e81ab02060352049c08108a501160f3818f03b201141158a850bb624ac4be847f055a14b40d986350c9e17042d085df12d101162a7854b03ca01a40ec81e1008601d403d80d108fe02942ed85df008a25f42b6801d035e118c010810f034608041f6892b1232024c4b441a3841a118c040856108a5043e489892501262522021c08101a6010c0d1810f12d5067e0cf8152836323142c685891391067e2ed849682230d4c08841778d721dfa0b4c0cd02ee002c3144163810e287a09cc42f08761dd203ec31f0b99010e0728043022606c403e802502be0384068849302c6021c0ae82d7074501f62ed80cf01c20344248806501c203442ed8c090921010e02185df01ca01f408980870272044c04081688087010c1808113010e0a940cf856a808701f406880e10086176c542849080870394089808700fa04e40b4807d0602059c089808701ca04e41e8848f0bce010c58d41b18082100a098c95b12c2053c4b540278262009a036c06d004d06be647802682d305a401340e381c6009a0bfc17f004d06b663e802683030604013417782ee009a0d5ca27004d060e0c1802680cf019c01341418282009a080c101004d04d609a802682eb05d401341a99472009a0d1ca05004d033e0678026817b02f401340e181c2009a069c0d3004d01be0378026807b00f401341a18bea009a0c3c389004d05f61d4802682f70b2c01341578526009a0aac8a9004d047e5648026822b31dc013411394e2009a083cabb004d03c6341802681cb29cc01340d18996009a066c4bd004d032e26680268183138401340a589be009a04fc4dd004d02662608026810f12fc01340698c02009a02fc5d5036d011634984048087142c28985e680670b6c0d2402d804e132c52881548053009c5268029037a06e40168033008a017c2e984f708d60cc40528043039e1c4202fc0270662130426680c10229010e013811f000e06ec16d81b9029206f419884c101be07340eb85d917a2010c0688107030d011601380290372047c016814906620694003808717a207340e780de805b00cc01481bd037609a40d0833103ee170c022802d1446308c2b0847c805b009c0d08029037600b402281b9023e0cc4260808717a207345f38027023e037c0034045804e132c08f8331098212b42b680cb05b631e2016c027099606ec13481a1066213040e7866d17a200b42328087095900ce01981a5004e132c01481bb0372047c19884c105b611945f384948067009c02280290372047c0a481bb04d20cc40fb805f13a6) (ReplayFast.packedGroup 6 0x2e07385e50bba0424005815705ee2952005c00102922d2415b82b508ce11bc045400980ca00240b780e700650026001800100ca0264060801108a60efc00c80090bc2002c00e88e9025e03c200ec0030002006404c811f09160c44012400b800600641758a7a8013000400180110ad6019402580990182114c1e28019000e04ec03480a90bce039c56888e90732122c2568089001200740058039171e032405d830d04e22f24059401d8006000404c80c1003200740e58201038e0092008c00300020264060801902fa02340038011004601ac55881948047000c00c800d0b010046000800300e20264060801911020034313819f0055003e00180b713ce01a409d884700060a7c4f7400380d21dac01480070006003c008806d0ea5000e3a280030caa2bdc017400380061dd404b8b3d00fa1d4c011805d0ec60b3c3b08143011e0a2c017402980521de4018876302761dfc01a8745117a1d8418d8100806b00c43b1813b0efe0cec014877900061dd406d80970ec21d4c2da827505c21a42018c0290ef2000c3ba8335006206fc3a284bb01b609fc3b086550cae16d44f4861b02e203d408a82b0806304ac09d877f05a600a43bc8a8701f2024418d81190ec100a6001877500522f3430d8657063e025c13f87530ec604ec02e877f00462f5a014c74502761dfc001877502ee2c3c1e48753025600a43298762801315642be4003827600043bf803117d20d5400480030d6e197c04380c1096e1d4c107817714321ad2001c0030efd00c6034876a8007000c1e4402f82761dfa012c0991279006e04c8074802f0bac00b400d833a003200cc069007900261a283390ed9001602a81070072048a000c0690012000406588468003000406580090efd000661280d10002001406587c100130d1407b8001068a0614001c1290085000600c800100360094017809f00062d3c004402f81a212842538c830bc211d2012c01b00020064033803101a212a425084a7004a1a6c64183c7152a11d423b86a909de14bc0178181017a00ec5ef821b03d500be068802e804b006c0008019006203440c680d1004a179c04f8acd169e04e40934025816a11cc04f80248037000400c803101a212842538531150a2f4c1e08a4108ea01942f180de8003006400d8001006a006c0008041003200c40688045015204345a58a41148615242f3404585ee006a020c0d1003201bc0828393006200d417b80de806b034434d8a8519060f1c29d849a8003006c00c803101a200040378105052e0e4c06f869b078e016c0c8802f82720124477400180360064033803101a200041cf814900ca0e4c0258ab9169202bc36d8a4101520c2c2778549078e1eac07681db1776042a000c00101ae0a5c06f40018506019c068869b150a320c1e3853b152a25f429085e112ea28ac4a8829d0fb208f434485030a8e1a3434586a70b0a066c000802f0125006e018801b006a048402085e11455010600d801901a201940204035803600c402280350bc202a201ac04500aa0c3c18584a102f21b1400d801900ce034454281a7082609441388034808b006c00c80d108ce010652084f109ca16da00dc01901a2006c0208467148228c41d08549013e25e44b5858d12e9010600c803101a21284253805502f20c3402080d701e61a6c1e3805b01420022020c01901a2010200dc01900620344090801b0083052402582871571006e06880d714561a6c54281a7078e078c0394019813e0104068809100be0114020803101a202440658047036e25ac2ee85db145625d415d8019024603a42c6897902aa30ac4684019808e03440488041036e176c02680450bba00c451582bb12d604e403c81910fb2006c11e80e90d22029c0bd85350031011e02080d1012206dc2ed8076808b01040688091013e129c0db896b0baa176c09c8aa100ed010604f80d1099232144b04037803601ea018c0cb04d900660188370802715bc4f24009827225aa001c00900060c0400980370106015c00ac225012217740db40138bca000c0a940098006179402340038bca000c004869b00d50026009800305ee0c0400482a9002a04ec55c8a970742027c046813d01ae026a00ac4530011004e00183010bca018455c82a7152e139427781970122159c4bb800712f204b404240098602001c2f28013004a006428a800315720a9c1d084ef002a0024020871905ee0472020c16d0705006600185e5152e06c44bc40138d36000e2f283010006006400981e30552016c58e81a900a2042a009c0030bca004c00180448033034c001c2eb05ee0c0409d85e508a617742f0800300fe010400c83f31646019403581e301f6189a00cc5e502760c0417585dd05ee114c2f0800300b201fc02081211492034404e808116aa15840e1806b03c6189c00580bf1186006408d8053016e1d62040c5e502760c0417585dd05ee114c2f0800300fe01040438411081601aa020c453010e034415483fd07fe0fc409a856d04d2160c04080650081026e1a089788103160c1548145008325e4020834080ff0c0417b84530bba178400182eb00fe019452b84e50102026c53d839081371794035408180fe019450785e505fa0c0417b84530bba178400180590102048404384290276078c15481df081610441ed809b0162081c08d87e5018a1f5a04dc053041a)) (q (ReplayFast.packedGroup 3 0x2400c8011000e026406084530276002c0cc80c30b0600345418979022e22c2006c00100060264060801108a6006400380090019002e005800d878e0bac06f400b8ad62a0c04881b70b7225dc096813280130004001809901820044229813b003201a40948009078e015c006801701ce14bc019804f0306002c2b580ff0039005e00180110012003400c8129027601a40b7805501e2006c186812f002e002c00ec27104de2512006c00300ae0064006809916f2294401b40098252004409d80090ad625dc005c3c90165002600080030012006400880990182114c19881a502de039c0198063001615440f7821717f1) (q (ReplayFast.packedGroup 2 0x177400a813707360e6408f822116461194019856b05ee00b40028c3f007e00e4187851f01760084059855d016e004a00ac04911e100360078009002a000c0078019000e002451588f10006000400480190022001c04c80c108a601a4024849715b6009c2ed8095065e041c047801f045a000a005c0010006) (ReplayFast.packedGroup 1 0x600040078099003203040088453000e002400683c701be000400180190022001c00480990182114c1e380d7077e0f14005813b0bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17251 : (runProg 6 (evenMask 217) (s17251,get4 s17251 0) p17251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s17251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5575 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u93 Z1088 93),Z1966,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1304,Z2204,Z3761⟩,⟨⟨Z488,Z7357,Z488,Z488⟩,(R u124 (R u84 Z1459 84) 124),(R u49 Z2525 49),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z7475 u16 16) u80 80),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,Z1750,(R (R Z2836 u103 103) u120 120),Z4916⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5656,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1143,(R (R u39 Z1998 39) u47 47),Z3462⟩,⟨⟨Z291,(R (R Z6938 u16 16) u80 80),Z291,Z291⟩,Z1355,(R u109 Z2313 109),Z3857⟩,⟨⟨Z508,(R (R Z7407 u16 16) u80 80),Z508,Z508⟩,(R u29 Z1505 29),Z2575,(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R u84 Z921 84),(R (R Z7698 u44 44) u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1813 u103 103),(R u49 Z2895 49),Z5091⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5738,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1183,Z2043,Z3540⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7074 u16 16) u80 80),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1406,(R u109 Z2359 109),(R Z4008 u72 72)⟩,⟨⟨Z554,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z554,Z554⟩,(R u29 (R u15 Z1567 15) 29),Z2626,(R Z4756 u72 72)⟩,⟨⟨(R u84 Z971 84),(R (R Z7798 u44 44) u108 108),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1847,(R Z3023 u60 60),(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5855 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u109 Z2116 109),Z3620⟩,⟨⟨(R Z377 u16 16),(R (R Z7194 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u124 Z1443 124),(R (R Z2483 u80 80) u108 108),Z4314⟩,⟨⟨Z599,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z599,Z599⟩,(R (R Z1632 u16 16) u64 64),Z2770,(R (R (R Z4836 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1031 84),(R u109 Z1906 109),(R u128 (R u124 Z3091 124) 128),(R (R Z5479 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5586 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1108,Z1971,Z3325⟩,⟨⟨(R u65 Z233 65),(R (R Z6841 u44 44) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1321,(R (R Z2212 u44 44) u47 47),Z3773⟩,⟨⟨Z495,Z7366,Z495,Z495⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u49 Z2532 49),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z7532 u44 44) u108 108),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,Z1756,(R u56 Z2843 56),Z4978⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5678 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1147,Z2030,Z3467⟩,⟨⟨(R Z295 u72 72),(R (R Z6994 u44 44) u108 108),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1360,(R u109 Z2319 109),Z3875⟩,⟨⟨Z512,(R (R Z7413 u16 16) u80 80),Z512,Z512⟩,(R u93 Z1528 93),(R u49 Z2586 49),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z927,(R (R Z7705 u44 44) u108 108),Z927,Z927⟩,Z1818,(R Z2942 u125 125),Z5127⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5759 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,(R u56 Z2047 56),Z3581⟩,⟨⟨Z356,(R (R Z7078 u16 16) u80 80),Z356,Z356⟩,Z1410,(R Z2381 u126 126),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z561 u79 79),(R (R Z7431 u16 16) u80 80),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u93 Z1581 93),(R u124 Z2662 124),(R Z4800 u72 72)⟩,⟨⟨Z988,(R (R Z7818 u44 44) u108 108),Z988,Z988⟩,Z1854,(R u124 Z3032 124),Z5432⟩⟩,⟨⟨⟨Z139,(R (R Z6733 u16 16) u80 80),Z139,Z139⟩,(R u84 Z1228 84),Z2136,Z3682⟩,⟨⟨(R u65 Z440 65),(R (R Z7294 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u84 Z1447 84),(R u113 Z2508 113),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R Z615 u108 108),(R (R Z7458 u16 16) u80 80),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2783 u120 120),(R Z4852 u72 72)⟩,⟨(R u84 Z1036 84),Z1937,Z3211,(R (R Z5501 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5607,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1119,Z1975,Z3357⟩,⟨⟨Z261,(R (R Z6867 u44 44) u108 108),Z261,Z261⟩,Z1341,(R Z2236 u108 108),Z3799⟩,⟨⟨Z500,(R (R Z7398 u16 16) u80 80),Z500,Z500⟩,(R u93 Z1489 93),(R u113 Z2552 113),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7601,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1762,(R u56 Z2850 56),Z5003⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5700 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1158,(R u39 Z2034 39),Z3498⟩,⟨⟨Z300,(R (R Z7053 u16 16) u80 80),Z300,Z300⟩,Z1380,(R u45 Z2330 45),Z3883⟩,⟨⟨(R u15 Z525 15),(R (R Z7417 u16 16) u80 80),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u93 Z1534 93),(R u113 Z2604 113),(R Z4736 u72 72)⟩,⟨⟨(R Z957 u20 20),(R (R Z7749 u44 44) u108 108),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1824,(R u124 Z2986 124),Z5141⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5800 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1200,Z2067,Z3596⟩,⟨⟨Z363,Z7091,Z363,Z363⟩,Z1416,(R (R Z2433 u79 79) u103 103),Z4134⟩,⟨⟨Z565,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z565,Z565⟩,(R u93 Z1594 93),(R u124 (R u84 Z2674 84) 124),(R Z4806 u72 72)⟩,⟨(R u84 Z1021 84),(R Z1865 u108 108),Z3044,(R (R Z5452 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,Z6773,Z159,Z159⟩,(R (R Z1251 u72 72) u120 120),Z2180,Z3716⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1451,(R u113 Z2512 113),Z4370⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7464 u16 16) u80 80),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 (R u39 Z2795 39) 56),(R (R (R Z4866 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1040 84),Z1951,(R (R Z3237 u47 47) u61 61),(R (R Z5530 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5641 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1135,(R u39 Z1987 39),Z3451⟩,⟨⟨Z281,(R (R Z6932 u16 16) u80 80),Z281,Z281⟩,Z1350,(R Z2240 u108 108),Z3829⟩,⟨⟨Z504,(R (R Z7402 u16 16) u80 80),Z504,Z504⟩,Z1500,(R u113 Z2556 113),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R Z906 u20 20),Z7655,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1799,(R u56 Z2859 56),Z5042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5723 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1172,(R u39 Z2039 39),Z3528⟩,⟨⟨(R u39 Z310 39),(R (R Z7070 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1394,(R u45 Z2336 45),(R Z3990 u72 72)⟩,⟨⟨Z542,(R (R Z7423 u16 16) u80 80),Z542,Z542⟩,(R u29 (R u15 Z1556 15) 29),(R u113 Z2614 113),(R (R (R Z4749 u62 62) u72 72) u126 126)⟩,⟨⟨(R u84 Z967 84),Z7782,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1831,Z2999,(R (R Z5163 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5816 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1205 56),(R (R Z2082 u72 72) u120 120),Z3616⟩,⟨⟨Z372,(R (R Z7188 u16 16) u80 80),Z372,Z372⟩,(R (R Z1438 u20 20) u60 60),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z579,(R (R Z7444 u16 16) u80 80),Z579,Z579⟩,(R Z1628 u64 64),(R u113 Z2719 113),(R Z4819 u72 72)⟩,⟨(R u84 Z1025 84),(R Z1870 u108 108),(R u124 Z3082 124),Z5459⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z6782 u16 16) u80 80),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u93 Z1287 93),(R Z2185 u108 108),Z3735⟩,⟨⟨Z472,(R (R Z7325 u44 44) u108 108),Z472,Z472⟩,(R u124 Z1455 124),(R u113 Z2516 113),(R (R Z4415 u62 62) u126 126)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1730,Z2828,(R (R (R Z4887 u62 62) u72 72) u126 126)⟩,⟨(R u93 Z1076 93),Z1960,(R u128 Z3246 128),Z5541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5576,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1095,Z1967,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨(R Z189 u72 72),(R (R Z6787 u16 16) u80 80),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1307,Z2205,Z3762⟩,⟨⟨Z489,(R (R Z7363 u44 44) u108 108),Z489,Z489⟩,(R u29 Z1468 29),(R u49 Z2526 49),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z7480 u16 16) u80 80),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,Z1751,(R (R Z2837 u103 103) u120 120),(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5661 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1144,(R (R u39 Z1999 39) u47 47),Z3463⟩,⟨⟨Z292,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z292,Z292⟩,Z1356,(R u109 Z2314 109),Z3861⟩,⟨⟨Z509,(R (R Z7408 u16 16) u80 80),Z509,Z509⟩,(R u29 Z1506 29),(R u49 Z2576 49),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨(R u84 Z922 84),Z7699,(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1814 u103 103),(R u113 Z2933 113),(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5741 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1184,(R u56 Z2044 56),Z3542⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1407,(R u109 Z2360 109),(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨Z558,(R (R Z7428 u16 16) u80 80),Z558,Z558⟩,(R u29 Z1568 29),Z2628,(R Z4757 u72 72)⟩,⟨⟨(R u84 Z972 84),(R (R Z7799 u44 44) u108 108),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1848,(R u124 Z3028 124),Z5420⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5862 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1216 56),(R u109 Z2121 109),Z3633⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u84 Z1444 84),(R u49 Z2505 49),Z4316⟩,⟨⟨Z605,(R (R Z7455 u16 16) u80 80),Z605,Z605⟩,(R u128 Z1641 128),Z2779,(R (R (R Z4847 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1032 84),(R u109 Z1917 109),(R u124 Z3093 124),(R (R Z5492 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5596 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1111,Z1972,Z3328⟩,⟨⟨(R u65 Z239 65),(R (R Z6849 u44 44) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1322,Z2230,Z3793⟩,⟨⟨Z496,(R (R Z7370 u44 44) u108 108),Z496,Z496⟩,(R u93 Z1484 93),(R u113 Z2549 113),Z4510⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7590 u44 44) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1759,(R u56 Z2844 56),(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5679,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1148,(R u39 Z2031 39),Z3488⟩,⟨⟨(R Z296 u72 72),(R (R Z7009 u44 44) u108 108),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1368,(R u109 Z2322 109),Z3880⟩,⟨⟨(R u15 Z518 15),(R (R Z7414 u16 16) u80 80),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u93 Z1529 93),(R u49 Z2588 49),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z929,(R (R Z7734 u44 44) u108 108),Z929,Z929⟩,Z1819,Z2946,Z5133⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5760,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,Z2048,Z3585⟩,⟨⟨Z357,(R (R Z7079 u16 16) u80 80),Z357,Z357⟩,Z1411,(R u109 Z2409 109),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z562,(R (R Z7434 u16 16) u80 80),Z562,Z562⟩,(R u93 Z1583 93),(R u124 (R u84 Z2663 84) 124),(R Z4801 u72 72)⟩,⟨(R u84 Z1016 84),Z1857,(R u124 Z3033 124),(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z6757 u44 44) u108 108),Z141,Z141⟩,Z1229,Z2156,Z3684⟩,⟨⟨(R u65 Z441 65),(R (R Z7295 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 (R u84 Z1448 84) 124),(R u113 Z2509 113),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2784 u120 120) u126 126),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1037 84),Z1940,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z5508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5615 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1121,Z1976,Z3392⟩,⟨⟨Z262,(R (R Z6886 u16 16) u80 80),Z262,Z262⟩,Z1343,(R Z2237 u108 108),Z3800⟩,⟨⟨Z501,(R (R Z7399 u16 16) u80 80),Z501,Z501⟩,(R u93 Z1490 93),(R u113 Z2553 113),Z4550⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7605 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1763,(R u56 Z2852 56),(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5707 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1167,(R u56 (R u39 Z2036 39) 56),Z3500⟩,⟨⟨(R u15 Z302 15),(R (R Z7061 u44 44) u108 108),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1383,(R u45 Z2331 45),Z3884⟩,⟨⟨(R u15 Z530 15),(R (R Z7419 u16 16) u80 80),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1553,(R u113 Z2605 113),(R Z4738 u72 72)⟩,⟨⟨(R Z958 u20 20),(R (R Z7752 u44 44) u108 108),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1825,(R u124 Z2987 124),(R (R Z5146 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5801,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3613⟩,⟨⟨Z365,Z7113,Z365,Z365⟩,Z1419,Z2435,Z4136⟩,⟨⟨Z567,(R (R Z7438 u16 16) u80 80),Z567,Z567⟩,(R Z1604 u79 79),(R u49 Z2693 49),(R (R (R Z4811 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1022 84),(R Z1866 u108 108),Z3051,Z5453⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6774,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u29 Z1255 29),Z2182,Z3722⟩,⟨⟨(R Z455 u77 77),(R (R Z7301 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u124 Z1452 124),(R u113 Z2513 113),Z4378⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7465 u16 16) u80 80),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u113 (R u65 Z1705 65) 113),(R u56 Z2796 56),(R Z4867 u72 72)⟩,⟨(R u84 Z1041 84),Z1953,(R u128 Z3242 128),Z5533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5645 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1137,(R u39 Z1990 39),Z3452⟩,⟨⟨Z282,(R (R Z6934 u16 16) u80 80),Z282,Z282⟩,Z1352,(R u45 Z2298 45),Z3830⟩,⟨⟨Z505,(R (R Z7403 u16 16) u80 80),Z505,Z505⟩,(R u29 Z1501 29),(R u113 Z2557 113),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R Z907 u20 20),Z7656,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1800,(R (R u56 Z2864 56) u64 64),(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5724,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1173,(R u56 (R u39 Z2040 39) 56),Z3531⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z7071 u16 16) u80 80),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1400,(R u45 Z2338 45),(R Z3992 u72 72)⟩,⟨⟨Z546,(R (R Z7424 u16 16) u80 80),Z546,Z546⟩,(R u29 Z1557 29),(R u113 Z2615 113),(R Z4753 u72 72)⟩,⟨⟨(R u84 Z968 84),Z7783,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1834,Z3011,(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5841 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1209,(R u45 Z2084 45),Z3617⟩,⟨⟨(R Z374 u16 16),(R (R Z7189 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1440,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2726 113),(R (R (R Z4824 u62 62) u72 72) u126 126)⟩,⟨(R u84 Z1027 84),Z1871,(R u128 (R u124 Z3083 124) 128),(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z6783 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u93 Z1292 93),(R Z2186 u108 108),Z3756⟩,⟨⟨Z475,(R (R Z7336 u44 44) u108 108),Z475,Z475⟩,(R u84 Z1456 84),(R u113 Z2517 113),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1735,Z2831,(R (R (R Z4892 u62 62) u72 72) u126 126)⟩,⟨(R u93 Z1077 93),Z1961,(R Z3263 u125 125),(R (R Z5549 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5579 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1105,Z1968,Z3320⟩,⟨⟨(R u65 Z221 65),(R (R Z6788 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1309,Z2209,Z3763⟩,⟨⟨Z491,Z7364,Z491,Z491⟩,(R u29 Z1470 29),(R u49 Z2529 49),Z4466⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z7484 u16 16) u80 80),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,Z1752,(R (R Z2838 u103 103) u120 120),(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5662,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1145,(R (R u39 Z2001 39) u47 47),Z3464⟩,⟨⟨Z293,(R (R Z6941 u16 16) u80 80),Z293,Z293⟩,Z1357,(R u109 Z2315 109),Z3866⟩,⟨⟨Z510,(R (R Z7411 u16 16) u80 80),Z510,Z510⟩,(R u29 Z1508 29),(R u49 Z2577 49),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨(R u84 Z924 84),Z7700,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1815,(R u113 Z2934 113),(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5745 u62 62) u126 126),Z88,Z88⟩,Z1193,Z2045,Z3543⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z7076 u16 16) u80 80),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1408,(R u109 Z2362 109),(R (R (R Z4043 u62 62) u72 72) u126 126)⟩,⟨⟨(R Z559 u79 79),(R (R Z7429 u16 16) u80 80),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 (R u15 Z1569 15) 29),(R u56 Z2634 56),(R (R (R Z4766 u62 62) u72 72) u126 126)⟩,⟨⟨Z979,(R (R Z7800 u44 44) u108 108),Z979,Z979⟩,Z1850,(R u124 Z3029 124),Z5426⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5868 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1217 56),(R u109 Z2122 109),Z3672⟩,⟨⟨(R Z379 u16 16),(R (R Z7199 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1445,(R u113 Z2506 113),Z4318⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7456 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R Z1653 u80 80),(R (R Z2781 u120 120) u126 126),(R Z4848 u72 72)⟩,⟨(R u84 Z1034 84),(R Z1920 u103 103),(R u128 (R u124 Z3096 124) 128),Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5599,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,Z1973,Z3335⟩,⟨⟨(R Z244 u77 77),(R (R Z6856 u44 44) u108 108),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1327,Z2231,Z3794⟩,⟨⟨Z497,(R (R Z7377 u44 44) u108 108),Z497,Z497⟩,(R u93 Z1485 93),(R u113 Z2550 113),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1760,(R u56 Z2846 56),Z4991⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5691 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1154,(R u39 Z2032 39),Z3489⟩,⟨⟨(R Z297 u72 72),(R (R Z7017 u44 44) u108 108),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1369,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3881⟩,⟨⟨(R u15 Z519 15),(R (R Z7415 u16 16) u80 80),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u93 Z1531 93),(R u49 Z2590 49),(R (R Z4731 u62 62) u126 126)⟩,⟨⟨Z934,(R (R Z7741 u44 44) u108 108),Z934,Z934⟩,Z1821,(R u124 Z2975 124),(R (R Z5136 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5781 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1198,(R u56 Z2049 56),Z3591⟩,⟨⟨Z359,(R (R Z7080 u16 16) u80 80),Z359,Z359⟩,Z1413,(R u109 Z2411 109),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R Z563 u79 79),(R (R Z7435 u16 16) u80 80),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u93 Z1590 93),(R u124 Z2668 124),(R Z4802 u72 72)⟩,⟨(R u84 Z1017 84),Z1860,(R u124 Z3034 124),Z5443⟩⟩,⟨⟨⟨Z146,Z6767,Z146,Z146⟩,(R u84 Z1232 84),(R Z2157 u44 44),Z3688⟩,⟨⟨(R u65 Z446 65),(R (R Z7296 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u124 Z1449 124),(R u113 Z2510 113),Z4366⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7462 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2786 u120 120) u126 126),(R Z4858 u72 72)⟩,⟨(R u84 Z1038 84),Z1943,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5519 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5623 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1124,(R u39 Z1983 39),Z3395⟩,⟨⟨Z263,(R (R Z6902 u16 16) u80 80),Z263,Z263⟩,Z1345,(R Z2238 u108 108),Z3823⟩,⟨⟨Z502,(R (R Z7400 u16 16) u80 80),Z502,Z502⟩,(R u93 Z1493 93),(R u113 Z2554 113),Z4552⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7636 u44 44) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1765,(R u56 Z2853 56),(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5715 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1169,(R u39 Z2037 39),Z3503⟩,⟨⟨(R u15 Z308 15),(R (R Z7068 u16 16) u80 80),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1389,(R u45 Z2333 45),Z3885⟩,⟨⟨(R u15 Z531 15),(R (R Z7420 u16 16) u80 80),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u29 Z1554 29),(R u113 Z2612 113),(R Z4740 u72 72)⟩,⟨⟨(R Z959 u20 20),(R (R Z7769 u44 44) u108 108),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1828,(R u124 Z2988 124),Z5147⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5805 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1203,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3614⟩,⟨⟨Z366,Z7114,Z366,Z366⟩,Z1425,(R (R (R Z2457 u16 16) u44 44) u47 47),Z4138⟩,⟨⟨Z568,(R (R Z7439 u16 16) u80 80),Z568,Z568⟩,Z1606,(R u113 Z2708 113),(R Z4812 u72 72)⟩,⟨(R u84 Z1023 84),(R Z1868 u108 108),(R u128 (R u124 Z3079 124) 128),Z5455⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6779 u16 16) u80 80),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u93 Z1281 93),(R Z2183 u108 108),Z3724⟩,⟨⟨Z459,(R (R Z7302 u16 16) u80 80),Z459,Z459⟩,(R u84 Z1453 84),(R u113 Z2514 113),(R (R Z4413 u62 62) u126 126)⟩,⟨⟨Z714,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z714,Z714⟩,Z1723,(R u56 (R u39 Z2797 39) 56),(R (R (R Z4874 u62 62) u72 72) u126 126)⟩,⟨(R u29 Z1044 29),Z1954,(R u128 Z3244 128),Z5537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5652 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1140,(R u39 Z1993 39),Z3455⟩,⟨⟨Z283,(R (R Z6935 u16 16) u80 80),Z283,Z283⟩,Z1353,(R u45 Z2299 45),Z3850⟩,⟨⟨Z506,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z506,Z506⟩,(R u29 Z1502 29),(R u113 Z2558 113),(R (R Z4666 u62 62) u126 126)⟩,⟨⟨Z908,(R (R Z7660 u44 44) u108 108),Z908,Z908⟩,Z1811,(R (R u56 Z2865 56) u64 64),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5736 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2041,Z3536⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z7072 u16 16) u80 80),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1402,(R u109 Z2356 109),(R Z3994 u72 72)⟩,⟨⟨Z547,(R (R Z7425 u16 16) u80 80),Z547,Z547⟩,(R u29 (R u15 Z1565 15) 29),(R u113 Z2616 113),(R Z4754 u72 72)⟩,⟨⟨(R u84 Z969 84),Z7787,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1837,Z3018,(R (R Z5181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5845 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1210 56),(R u109 Z2110 109),Z3618⟩,⟨⟨(R Z375 u16 16),(R (R Z7191 u16 16) u80 80),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u84 Z1441 84),(R u128 Z2469 128),Z4186⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z7447 u16 16) u80 80),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R (R Z1630 u16 16) u64 64),(R Z2731 u125 125),(R Z4825 u72 72)⟩,⟨(R u84 Z1028 84),(R u45 (R u39 Z1873 39) 45),(R u128 (R u124 Z3085 124) 128),Z5463⟩⟩,⟨⟨⟨Z182,(R (R Z6784 u16 16) u80 80),Z182,Z182⟩,(R u93 Z1293 93),(R Z2188 u108 108),Z3758⟩,⟨⟨Z478,(R (R Z7346 u44 44) u108 108),Z478,Z478⟩,(R u124 (R u84 Z1457 84) 124),(R u113 Z2519 113),Z4420⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1736,(R (R Z2834 u103 103) u120 120),(R (R (R Z4896 u62 62) u72 72) u126 126)⟩,⟨(R u93 Z1082 93),Z1962,(R u128 (R u124 Z3296 124) 128),(R (R Z5557 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5580,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1107,Z1969,Z3324⟩,⟨⟨(R u65 Z227 65),(R (R Z6790 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1310,(R (R Z2211 u44 44) u47 47),Z3764⟩,⟨⟨Z492,Z7365,Z492,Z492⟩,(R u29 Z1474 29),(R u49 Z2531 49),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z7524 u44 44) u108 108),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,Z1755,(R u56 Z2841 56),(R (R Z4977 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5670 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1146,(R (R u39 Z2002 39) u47 47),Z3465⟩,⟨⟨(R Z294 u72 72),(R (R Z6943 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1359,(R u109 Z2318 109),Z3868⟩,⟨⟨Z511,(R (R Z7412 u16 16) u80 80),Z511,Z511⟩,(R u93 Z1527 93),(R u49 Z2579 49),(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z926,Z7701,Z926,Z926⟩,(R Z1817 u103 103),(R u113 Z2939 113),(R (R Z5125 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5752 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1195,(R u56 Z2046 56),Z3575⟩,⟨⟨Z354,(R (R Z7077 u16 16) u80 80),Z354,Z354⟩,Z1409,(R u109 Z2364 109),(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨(R Z560 u79 79),(R (R Z7430 u16 16) u80 80),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u93 Z1580 93),(R (R Z2652 u20 20) u60 60),(R Z4799 u72 72)⟩,⟨⟨Z980,(R (R Z7801 u44 44) u108 108),Z980,Z980⟩,Z1851,(R u124 Z3031 124),(R (R Z5429 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6716 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1221 56),Z2133,Z3680⟩,⟨⟨(R u65 Z434 65),(R (R Z7265 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 Z1446 124),(R u113 Z2507 113),Z4326⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7457 u16 16) u80 80),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2782 u120 120) u126 126),(R Z4850 u72 72)⟩,⟨(R u84 Z1035 84),Z1936,(R u124 (R Z3102 u108 108) 124),(R (R Z5497 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5606 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1118,Z1974,Z3339⟩,⟨⟨Z247,(R (R Z6863 u44 44) u108 108),Z247,Z247⟩,Z1336,Z2235,Z3797⟩,⟨⟨Z498,(R (R Z7378 u44 44) u108 108),Z498,Z498⟩,(R u93 Z1486 93),(R u113 Z2551 113),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1761,(R u56 Z2847 56),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5692,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1155,(R u56 (R u39 Z2033 39) 56),Z3496⟩,⟨⟨(R Z299 u72 72),(R (R Z7038 u16 16) u80 80),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1370,Z2329,Z3882⟩,⟨⟨Z522,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z522,Z522⟩,(R u93 Z1532 93),(R u49 Z2591 49),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z936,(R (R Z7748 u44 44) u108 108),Z936,Z936⟩,Z1822,(R u124 Z2976 124),Z5139⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5788 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1199,(R u56 Z2050 56),Z3595⟩,⟨⟨Z360,Z7089,Z360,Z360⟩,Z1414,(R u109 Z2420 109),Z4118⟩,⟨⟨(R Z564 u79 79),(R (R Z7436 u16 16) u80 80),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1592 93),(R u124 (R u84 Z2669 84) 124),(R Z4803 u72 72)⟩,⟨(R u84 Z1018 84),Z1863,(R u124 Z3035 124),Z5448⟩⟩,⟨⟨⟨Z148,(R (R Z6772 u44 44) u108 108),Z148,Z148⟩,(R u84 Z1238 84),Z2171,Z3708⟩,⟨⟨(R u65 Z447 65),(R (R Z7299 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u84 Z1450 84),(R u113 Z2511 113),Z4368⟩,⟨⟨Z671,(R (R Z7463 u16 16) u80 80),Z671,Z671⟩,(R u113 (R u65 Z1701 65) 113),Z2787,(R Z4859 u72 72)⟩,⟨(R u84 Z1039 84),Z1948,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5638,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1133,(R u39 Z1984 39),Z3434⟩,⟨⟨Z267,(R (R Z6925 u44 44) u108 108),Z267,Z267⟩,Z1349,(R Z2239 u108 108),Z3826⟩,⟨⟨Z503,(R (R Z7401 u16 16) u80 80),Z503,Z503⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2555 113),(R (R Z4582 u62 62) u126 126)⟩,⟨⟨Z883,Z7654,Z883,Z883⟩,Z1773,(R u56 Z2856 56),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5718,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1170,(R u56 (R u39 Z2038 39) 56),Z3506⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z7069 u16 16) u80 80),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1392,(R u45 Z2334 45),Z3886⟩,⟨⟨Z541,(R (R Z7421 u16 16) u80 80),Z541,Z541⟩,(R u29 Z1555 29),(R u113 Z2613 113),(R Z4742 u72 72)⟩,⟨⟨(R Z960 u20 20),(R (R Z7776 u44 44) u108 108),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1830,(R Z2997 u126 126),(R (R Z5155 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5809 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1204,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3615⟩,⟨⟨Z369,(R (R Z7181 u44 44) u108 108),Z369,Z369⟩,(R (R Z1437 u20 20) u60 60),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z573,(R (R Z7441 u16 16) u80 80),Z573,Z573⟩,(R Z1627 u16 16),(R u113 Z2713 113),(R Z4815 u72 72)⟩,⟨(R u84 Z1024 84),(R Z1869 u108 108),(R u124 Z3080 124),Z5457⟩⟩,⟨⟨⟨Z176,(R (R Z6781 u16 16) u80 80),Z176,Z176⟩,(R u93 Z1286 93),(R Z2184 u108 108),Z3733⟩,⟨⟨Z471,(R (R Z7313 u44 44) u108 108),Z471,Z471⟩,(R u124 (R u84 Z1454 84) 124),(R u113 Z2515 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1729,(R u39 Z2807 39),(R Z4875 u72 72)⟩,⟨(R u93 Z1070 93),Z1957,(R u128 Z3245 128),(R (R Z5540 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5654,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1142,(R u39 Z1996 39),Z3460⟩,⟨⟨Z290,(R (R Z6937 u16 16) u80 80),Z290,Z290⟩,Z1354,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3855⟩,⟨⟨Z507,(R (R Z7406 u16 16) u80 80),Z507,Z507⟩,(R u29 Z1503 29),Z2574,(R (R Z4667 u62 62) u126 126)⟩,⟨⟨(R u84 Z920 84),(R (R Z7690 u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1812 u103 103),(R (R u56 Z2866 56) u64 64),Z5089⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5737,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1181,(R u56 Z2042 56),Z3538⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z7073 u16 16) u80 80),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1403,(R u109 Z2357 109),(R Z4006 u72 72)⟩,⟨⟨Z548,(R (R Z7426 u16 16) u80 80),Z548,Z548⟩,(R u29 Z1566 29),(R u113 Z2617 113),(R Z4755 u72 72)⟩,⟨⟨(R u84 Z970 84),(R (R Z7797 u44 44) u108 108),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1845,(R Z3020 u60 60),(R (R Z5185 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5852 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1211 56),(R u109 Z2115 109),Z3619⟩,⟨⟨Z376,(R (R Z7192 u16 16) u80 80),Z376,Z376⟩,Z1442,(R u128 Z2475 128),Z4188⟩,⟨⟨Z593,(R (R Z7453 u16 16) u80 80),Z593,Z593⟩,(R (R Z1631 u16 16) u64 64),(R u56 Z2750 56),(R Z4827 u72 72)⟩,⟨(R u84 Z1029 84),(R u109 Z1905 109),(R u128 (R u124 Z3089 124) 128),(R (R Z5471 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6785 u16 16) u80 80),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u93 Z1299 93),Z2189,Z3759⟩,⟨⟨Z486,(R (R Z7355 u44 44) u108 108),Z486,Z486⟩,(R u124 Z1458 124),(R u113 Z2521 113),Z4426⟩,⟨⟨(R Z722 u77 77),(R (R Z7474 u16 16) u80 80),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1749,(R Z2835 u120 120),(R (R (R Z4903 u62 62) u72 72) u126 126)⟩,⟨(R u93 Z1083 93),Z1963,(R u128 (R u124 Z3297 124) 128),(R (R Z5570 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17251 ok17251)
