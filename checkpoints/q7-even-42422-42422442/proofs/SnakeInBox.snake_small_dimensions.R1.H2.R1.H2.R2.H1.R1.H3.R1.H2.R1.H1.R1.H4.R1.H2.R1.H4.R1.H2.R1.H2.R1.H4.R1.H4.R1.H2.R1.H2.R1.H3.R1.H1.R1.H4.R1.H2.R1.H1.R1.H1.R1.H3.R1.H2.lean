import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s15754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560447045686) (lf 57349) (lf 57349)) (lf 1098981675319574676) (lf 16040911015) (lf 3309943)) (node (node (lf 11610988683) (lf 1130531059349127182) (lf 11610988683) (lf 11610988683)) (lf 1441187619047702576) (lf 8523735087) (lf 12214362166)) (node (node (lf 120958896734348) (lf 1130537662458789992) (lf 120958896734348) (lf 120958896734348)) (lf 7718215763) (lf 1144050110474928310) (lf 117653516058654)) (node (lf 127554691580040) (lf 6510338135) (lf 3506479) (lf 11543248940))) (node (node (node (lf 4630585349) (lf 14362001472) (lf 4630585349) (lf 4630585349)) (lf 1107986125593821334) (lf 1049465172316979368) (lf 107214463729694)) (node (node (lf 2080497671) (lf 140754333909014) (lf 2080497671) (lf 2080497671)) (lf 5839069255) (lf 62129856946225) (lf 1144024269602144328)) (node (node (lf 95119098552453) (lf 1153040261392826382) (lf 95119098552453) (lf 95119098552453)) (lf 1761367) (lf 9445872513899808129212) (lf 17046683678)) (node (lf 59926672416781) (lf 843877) (lf 3227973) (lf 1080959575597252654))) (node (node (node (lf 2617434119) (lf 139651667968076) (lf 2617434119) (lf 2617434119)) (lf 1548459) (lf 68726792233005) (lf 1080956277062172707)) (node (node (lf 12147925139) (lf 138001997414448) (lf 12147925139) (lf 12147925139)) (lf 57729259986953) (lf 9224480056519836713138) (lf 1135039060579942512)) (node (node (lf 88859811120682653817520134) (lf 1153040262869221412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076770979996205891734) (lf 17249059068) (lf 11274813480)) (node (lf 131403384971431) (lf 1876069) (lf 3359067) (lf 819754092523339828))) (node (node (node (lf 13490004103) (lf 1130481580922486792) (lf 13490004103) (lf 13490004103)) (lf 16980091061) (lf 130307497500845) (lf 11677319203)) (node (node (lf 100065692762246) (lf 1130534361642156102) (lf 100065692762246) (lf 100065692762246)) (lf 1679437) (lf 2023543) (lf 1135001672419213342)) (node (node (lf 26940786663433) (lf 129755660517446) (lf 26940786663433) (lf 26940786663433)) (lf 1810635) (lf 3244303) (lf 6715398563727063498796)) (node (lf 62126769446953) (lf 7449944167) (lf 3178857) (lf 117659824472116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371909859828724056118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7986405427) (lf 13282160193960349040712) (lf 3219847)) (node (node (lf 1155205) (lf 137998641954836) (lf 1155205) (lf 1155205)) (lf 614467) (lf 140203907735783) (lf 109964249595968)) (node (node (lf 303139) (lf 1130538762373087342) (lf 303139) (lf 303139)) (lf 14430134419) (lf 1040507) (lf 13422362654)) (node (lf 11745468587) (lf 778327) (lf 3359035) (lf 117659287601196))) (node (node (node (lf 4630814725) (lf 1135039055815114816) (lf 4630814725) (lf 4630814725)) (lf 450613) (lf 16040960235) (lf 116561319460894)) (node (node (lf 11745222791) (lf 137999849750566) (lf 11745222791) (lf 11745222791)) (lf 127008023044231) (lf 1657386792662171696) (lf 1144026468625399884)) (node (node (lf 125905424130181) (lf 1153040261929697302) (lf 125905424130181) (lf 125905424130181)) (lf 65426780905495) (lf 14093884496544365527102) (lf 7895981175048344272936)) (node (lf 130303739076749) (lf 1925349) (lf 3293511) (lf 112161863598126))) (node (node (node (lf 10134560903) (lf 139652204838996) (lf 10134560903) (lf 10134560903)) (lf 2056383) (lf 132507057873101) (lf 107213926957100)) (node (node (lf 14295408773) (lf 138005219033136) (lf 14295408773) (lf 14295408773)) (lf 128107668906183) (lf 68727329169461) (lf 17046683715)) (node (node (lf 100616656707719) (lf 1153040263003439142) (lf 100616656707719) (lf 100616656707719)) (lf 53332287348821) (lf 3195139) (lf 109962437656616)) (node (lf 1071961176664260774) (lf 7852630117) (lf 3318163) (lf 9371765743541136310324))) (node (node (node (lf 1006739467) (lf 1130512367248523272) (lf 1006739467) (lf 1006739467)) (lf 1564735) (lf 8855504637150434525356) (lf 107214463828020)) (node (node (lf 117659959222406) (lf 16846225512) (lf 117659959222406) (lf 117659959222406)) (lf 1495254455082893324) (lf 13798700558169410289718) (lf 918829986595848222)) (node (node (lf 57727112241161) (lf 129756868477016) (lf 57727112241161) (lf 57727112241161)) (lf 2056415) (lf 3473695) (lf 6715425585324827770924)) (node (lf 12282405043) (lf 7986864231) (lf 3342697) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 7986405399) (lf 13282160193960348811304) (lf 3506557)) (node (node (lf 1679501) (lf 137998776008726) (lf 1679501) (lf 1679501)) (lf 1728707) (lf 140203773452463) (lf 131954482479168)) (node (node (lf 1351843) (lf 9127362568) (lf 1351843) (lf 1351843)) (lf 48933972254741) (lf 2056427) (lf 14227767326)) (node (lf 15772016811) (lf 8523603999) (lf 3375425) (lf 7379517380278345973806))) (node (node (node (lf 11074117765) (lf 9298077857433082495048) (lf 11074117765) (lf 11074117765)) (lf 434217) (lf 9224444023324234301610) (lf 1597470)) (node (node (lf 1155209) (lf 1130522264866586662) (lf 1155209) (lf 1155209)) (lf 8486466154191170060422) (lf 141303419347177) (lf 1080981571400237142)) (node (node (lf 6641602578041397330052) (lf 108862657576996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 135804250415303) (lf 141304358887647) (lf 9371729708147047514152)) (node (lf 1062952877763674252) (lf 1990887) (lf 3457357) (lf 117659421818926))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 1126004373065187498) (lf 139104396091621) (lf 11544059948)) (node (node (lf 2080563219) (lf 138003205521476) (lf 2080563219) (lf 2080563219)) (lf 127557845983430) (lf 134706483601589) (lf 1080956277062172702)) (node (node (lf 127005338427527) (lf 13288128580) (lf 127005338427527) (lf 127005338427527)) (lf 6510288969) (lf 3482023) (lf 9298077839840896450600)) (node (lf 8781505959233624260750) (lf 6778560549) (lf 3490145) (lf 1080962874132135988))) (node (node (node (lf 11476787339) (lf 1130534357481406472) (lf 11476787339) (lf 11476787339)) (lf 4228309023) (lf 1957999) (lf 1144021519816441908)) (node (node (lf 729111) (lf 16846340214) (lf 729111) (lf 729111)) (lf 1062970472097464460) (lf 140204310323415) (lf 98960341893150)) (node (node (lf 57727649128457) (lf 135255768875116) (lf 57727649128457) (lf 57727649128457)) (lf 1126021967398977738) (lf 3227941) (lf 98967589650476)) (node (lf 16308953267) (lf 7986798631) (lf 3408241) (lf 9372080995515052818484)))) (node (node (node (node (lf 1335443) (lf 1144026463994478656) (lf 1335443) (lf 1335443)) (lf 135801968320663) (lf 132506789388457) (lf 3506559)) (node (node (lf 112711552835717) (lf 1130533258909286422) (lf 112711552835717) (lf 112711552835717)) (lf 97926681079912863791333380) (lf 1144046262788341934) (lf 138551552344128)) (node (node (lf 29140078370853) (lf 1153040261258608652) (lf 29140078370853) (lf 29140078370853)) (lf 134704738771093) (lf 141304224719085) (lf 786462)) (node (lf 59926672416811) (lf 193520556818520) (lf 3522881) (lf 9371765740242601426990))) (node (node (node (lf 4764803079) (lf 9371909871923351961676) (lf 4764803079) (lf 4764803079)) (lf 1007679) (lf 68727060930637) (lf 900812289282998307)) (node (node (lf 12013707411) (lf 1130537658029604902) (lf 12013707411) (lf 12013707411)) (lf 57729259987013) (lf 7986913395) (lf 1144031966183538774)) (node (node (lf 8412526040113556504708) (lf 130852890460196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122609976533143) (lf 9445881521099197104318) (lf 9371756729744811786280)) (node (lf 61026184060967) (lf 1925315) (lf 3424597) (lf 1144009971320225838))) (node (node (node (lf 13356032135) (lf 17046683744) (lf 13356032135) (lf 13356032135)) (lf 8389107765) (lf 139104396091565) (lf 918841538044854318)) (node (node (lf 47832447049751) (lf 138005219033156) (lf 47832447049751) (lf 47832447049751)) (lf 15772262603) (lf 134705544077493) (lf 810742494416699422)) (node (node (lf 8486322024707295297670) (lf 2097220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 778323) (lf 3293449) (lf 117659019165736)) (node (lf 62126769446959) (lf 16443613413) (lf 3195235) (lf 109963242962996))) (node (node (node (lf 1155085) (lf 16845471756) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 7584210991) (lf 918841538581725238)) (node (node (lf 253979) (lf 1130538760896692312) (lf 253979) (lf 253979)) (lf 1504262754990112838) (lf 1144050111280365782) (lf 1144013269854748702)) (node (lf 128104447402121) (lf 16980353229) (lf 3260711) (lf 100067101294636)) (node (lf 7852171285) (lf 15638257863) (lf 3162487) (lf 12214337590))))) (node (node (node (node (node (lf 286725) (lf 8855401025763917086774) (lf 286725) (lf 286725)) (lf 1098977826827436180) (lf 16577781959) (lf 3342711)) (node (node (lf 13758472331) (lf 1130534357884059662) (lf 13758472331) (lf 13758472331)) (lf 1597507) (lf 110621361578709332567834670) (lf 13087719478)) (node (node (lf 10551960965571011592206) (lf 1130538761970434152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 14430150867) (lf 9372058511608756486326) (lf 131948912050206)) (node (lf 127554691563656) (lf 794719) (lf 3178801) (lf 1135001672419377196))) (node (node (node (lf 1409392645) (lf 1135024762163740736) (lf 1409392645) (lf 1409392645)) (lf 1107989974220062870) (lf 1080992019110232232) (lf 13086752798)) (node (node (lf 3154370575) (lf 11006148635) (lf 3154370575) (lf 3154370575)) (lf 98531217821732469624815622) (lf 62129856913457) (lf 1080976073842098252)) (node (node (lf 125905692598437) (lf 90169885884436) (lf 125905692598437) (lf 125905692598437)) (lf 65426915254343) (lf 9335178535360133824700) (lf 6641602578033813061672)) (node (lf 95119232770189) (lf 942181) (lf 3342661) (lf 11677466670))) (node (node (node (lf 4764917767) (lf 8855401042256591503444) (lf 4764917767) (lf 4764917767)) (lf 2056381) (lf 110016824881924623630630988) (lf 11275624488)) (node (node (lf 14295408787) (lf 2056240) (lf 14295408787) (lf 14295408787)) (lf 57730333745221) (lf 2007157) (lf 16912449603)) (node (node (lf 88859811120685952352403462) (lf 108862791794726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9076798002144061472918) (lf 17249059056) (lf 1134999473396121640)) (node (lf 131403384971407) (lf 7315726437) (lf 3391835) (lf 8855256909476329340980))) (node (node (node (lf 13490004101) (lf 1130485978969063432) (lf 13490004101) (lf 13490004101)) (lf 1548461) (lf 139104127393965) (lf 11678277678)) (node (node (lf 117657878806662) (lf 1130538759688732742) (lf 117657878806662) (lf 117657878806662)) (lf 59928551661581) (lf 69826975260759) (lf 810743593928343582)) (node (node (lf 57727649128487) (lf 130855172161606) (lf 57727649128487) (lf 57727649128487)) (lf 2056413) (lf 3277079) (lf 783720897457799212)) (node (lf 11215908654132681343016) (lf 7986815079) (lf 3211625) (lf 9298122882434240004148)))) (node (node (node (node (lf 1106053) (lf 12214599734) (lf 1106053) (lf 1106053)) (lf 7986470967) (lf 13282160193960349040680) (lf 3391869)) (node (node (lf 11610988677) (lf 16845537300) (lf 11610988677) (lf 11610988677)) (lf 680003) (lf 132507192058031) (lf 112163272884288)) (node (node (lf 319523) (lf 140754334695542) (lf 319523) (lf 319523)) (lf 1744981) (lf 2072827) (lf 13690830878)) (node (lf 11611234443) (lf 6376054815) (lf 3391803) (lf 11543511084))) (node (node (node (lf 9463472261) (lf 16912449600) (lf 9463472261) (lf 9463472261)) (lf 4362526761) (lf 15906726059) (lf 117660831105054)) (node (node (lf 9597722761) (lf 137999849914406) (lf 9597722761) (lf 9597722761)) (lf 1035945575462789314) (lf 132507192107241) (lf 14227767363)) (node (node (lf 99517413499013) (lf 91270471270436) (lf 99517413499013) (lf 99517413499013)) (lf 103366625961301253300994070) (lf 115457101795695841518534718) (lf 7379481348182792060968)) (node (lf 846771849111306380) (lf 1876163) (lf 3342663) (lf 8855392014166615818286))) (node (node (node (lf 11208302727) (lf 14362083414) (lf 11208302727) (lf 11208302727)) (lf 1466539) (lf 132507057873069) (lf 918841537910636588)) (node (node (lf 14295670933) (lf 138001997414468) (lf 14295670933) (lf 14295670933)) (lf 119310502125705) (lf 13724936101522781798452) (lf 17047249022)) (node (node (lf 127005875314855) (lf 13288128560) (lf 127005875314855) (lf 127005875314855)) (lf 5973401685) (lf 3293443) (lf 9298059825442386935848)) (node (lf 1071952929991475342) (lf 7315693637) (lf 3375457) (lf 900818886352961588))) (node (node (node (lf 2885787659) (lf 16845438984) (lf 2885787659) (lf 2885787659)) (lf 4362592303) (lf 9298240007368015970476) (lf 12080021539)) (node (node (lf 188437) (lf 16846258284) (lf 188437) (lf 188437)) (lf 129757137707210) (lf 140204310421719) (lf 11677319198)) (node (node (lf 3288670245) (lf 134154915053656) (lf 3288670245) (lf 3288670245)) (lf 1728715) (lf 3490079) (lf 810742495222071340)) (node (lf 12148170899) (lf 7449927751) (lf 3195245) (lf 9372026952319524274228)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 65424633159703) (lf 13282160193960214593576) (lf 3359103)) (node (node (lf 13758734477) (lf 137998776172566) (lf 13758734477) (lf 13758734477)) (lf 55531042086981) (lf 1144046262788374758) (lf 1335360)) (node (node (lf 1368227) (lf 108860778528776) (lf 1368227) (lf 1368227)) (lf 64327135043605) (lf 2072701) (lf 1135023662652096542)) (node (lf 8633859947400709554314) (lf 17114587351) (lf 3408193) (lf 7896026214343152943150))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 532521) (lf 1941613) (lf 138551552344094)) (node (node (lf 9530605704) (lf 1130531060959739942) (lf 9530605704) (lf 9530605704)) (lf 1035945575395639430) (lf 132507124990184) (lf 14362001475)) (node (node (lf 8412526040113757855906) (lf 118758262374436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 119311441649815) (lf 9445881521099734106334) (lf 7822230227550390878248)) (node (lf 1062952877763625100) (lf 1892547) (lf 3359055) (lf 9298122879135705120814))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 4362575925) (lf 132507057823949) (lf 13087637548)) (node (node (lf 2080563207) (lf 138004279394372) (lf 2080563207) (lf 2080563207)) (lf 118760746303624) (lf 139104664461525) (lf 11274616862)) (node (node (lf 127005875298439) (lf 14496235588) (lf 127005875298439) (lf 127005875298439)) (lf 119311441764553) (lf 3547567) (lf 8855392010868080934952)) (node (lf 35737416622125) (lf 15906709733) (lf 3514795) (lf 12080119860))) (node (node (node (lf 13624270987) (lf 1130537656016338952) (lf 13624270987) (lf 13624270987)) (lf 4228243487) (lf 7584211051) (lf 100059853537315)) (node (node (lf 172041) (lf 2097403) (lf 172041) (lf 172041)) (lf 129757137707148) (lf 140204310323383) (lf 1080962874132037662)) (node (node (lf 7046766601) (lf 17181802604) (lf 7046766601) (lf 7046766601)) (lf 14832804045) (lf 3162407) (lf 9297969755648862617644)) (node (lf 16308920467) (lf 6912794663) (lf 3457393) (lf 918834384642506806)))) (node (node (node (node (lf 1597587) (lf 963886874261880896) (lf 1597587) (lf 1597587)) (lf 855784546461073558) (lf 132506789159081) (lf 13086752803)) (node (node (lf 13758734477) (lf 1130534358420930582) (lf 13758734477) (lf 13758734477)) (lf 97926681115941660810297348) (lf 1144045712696983726) (lf 139651063988288)) (node (node (lf 88255274378863047984037892) (lf 90169483231246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1098999269854716114) (lf 139104664527069) (lf 139646433230878)) (node (lf 26941055082509) (lf 193520556818520) (lf 3547567) (lf 918829986595995694))) (node (node (node (lf 1543626759) (lf 13690994764) (lf 1543626759) (lf 1543626759)) (lf 94905178124558540946620442) (lf 68727060930605) (lf 918826688060915747)) (node (node (lf 945853788350218387) (lf 1130538757541249062) (lf 945853788350218387) (lf 945853788350218387)) (lf 40136939708425) (lf 7986896979) (lf 786499)) (node (node (lf 88858040197222780681601030) (lf 134151425392676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135804116066455) (lf 9408965512754617893054) (lf 7379517376979811090472)) (node (lf 61026049777679) (lf 1990851) (lf 3359063) (lf 131953073193006))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8389107757) (lf 132507057627309) (lf 954870335063883822)) (node (node (lf 84023517546408279781031942) (lf 16845946950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 13758980235) (lf 1135041812513980628) (lf 94562295316510)) (node (node (lf 1384489) (lf 140751984590916) (lf 1384489) (lf 1384489)) (lf 12765696389844098957338) (lf 3326217) (lf 9298122875837170237480)) (node (lf 35737416605737) (lf 15906676901) (lf 3260771) (lf 112162266251316))) (node (node (node (lf 1207006482449645572) (lf 1130494775464869902) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 17114325175) (lf 8523735147) (lf 954870335600754742)) (node (node (lf 1220749) (lf 140751984590875) (lf 1220749) (lf 1220749)) (lf 1504262754990112782) (lf 1144050111280365750) (lf 12214255646)) (node (lf 128104447385737) (lf 1810637) (lf 3309863) (lf 954857684640202796)) (node (lf 134702322458773) (lf 15638257831) (lf 3211639) (lf 1135007169977516086))))) (node (node (node (node (node (lf 548871) (lf 117659958689846) (lf 548871) (lf 548871)) (lf 1098981675319459988) (lf 15503777959) (lf 3449251)) (node (node (lf 13758472331) (lf 1130538755930636302) (lf 13758472331) (lf 13758472331)) (lf 565315) (lf 140203907735787) (lf 1135014320695902262)) (node (node (lf 10551960982613777399830) (lf 1130534364192292972) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14295916691) (lf 2056315) (lf 524318)) (node (lf 3154485291) (lf 8523620447) (lf 3244337) (lf 112161729380396))) (node (node (node (lf 4630618117) (lf 786496) (lf 4630618117) (lf 4630618117)) (lf 9076653868811560468630) (lf 1080992018976014504) (lf 109964249595934)) (node (node (lf 9961448981879698046982) (lf 11006861348) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 127008023060679) (lf 62129722695729) (lf 13691805772)) (node (node (lf 99517145063557) (lf 90170020102166) (lf 99517145063557) (lf 99517145063557)) (lf 65426915254295) (lf 2089087) (lf 7527046293573482151976)) (node (lf 130303739125925) (lf 106994141370981130044981282) (lf 3162439) (lf 1135002771931004974))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (lf 1564851) (lf 110016824881924623630630956) (lf 13087604776)) (node (node (lf 117110136283283) (lf 138003205521456) (lf 117110136283283) (lf 117110136283283)) (lf 48933166948361) (lf 68727329415253) (lf 16913031292)) (node (node (lf 100617059377319) (lf 118758396592166) (lf 100617059377319) (lf 100617059377319)) (lf 9076798001593970114710) (lf 17249042672) (lf 7527172394363048755240)) (node (lf 131403384938639) (lf 7852597349) (lf 3440987) (lf 100067638165556))) (node (node (node (lf 13490266249) (lf 1130494775062216712) (lf 13490266249) (lf 13490266249)) (lf 16980091053) (lf 9298240007368016167116) (lf 13087653934)) (node (node (lf 117659959222418) (lf 140754334302278) (lf 117659959222418) (lf 117659959222418)) (lf 1495254455082893380) (lf 69826975031351) (lf 819750793317302302)) (node (node (lf 2751782921) (lf 17181491270) (lf 2751782921) (lf 2751782921)) (lf 1827027) (lf 3359007) (lf 7895990184446622285868)) (node (lf 11216124826914795126824) (lf 7047274567) (lf 3228009) (lf 12080382004)))) (node (node (node (node (lf 1204357) (lf 1144014369366736950) (lf 1204357) (lf 1204357)) (lf 3691307031) (lf 108807456308923179341512744) (lf 3416479)) (node (node (lf 13758472325) (lf 1130531059751780372) (lf 13758472325) (lf 13758472325)) (lf 1630403) (lf 140203907735727) (lf 116561319460928)) (node (node (lf 352291) (lf 7305577260705321746440) (lf 352291) (lf 352291)) (lf 46734814781461) (lf 2089211) (lf 1144026463994478622)) (node (lf 15772000427) (lf 1040479) (lf 3506491) (lf 139649520484396))) (node (node (node (lf 10000343173) (lf 17046683712) (lf 10000343173) (lf 10000343173)) (lf 532535) (lf 16040943819) (lf 1335326)) (node (node (lf 1171597) (lf 1130512369261789222) (lf 1171597) (lf 1171597)) (lf 963880284776317062) (lf 141303419363565) (lf 14228676692)) (node (node (lf 125906229502117) (lf 11006246948) (lf 125906229502117) (lf 125906229502117)) (lf 103367511432038939215151126) (lf 141304358953199) (lf 7895990182247599030312)) (node (lf 1062952877763674276) (lf 1876131) (lf 3375437) (lf 116559910174766))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 2056371) (lf 139104127639757) (lf 963877534184423468)) (node (node (lf 954862087049461892) (lf 557083) (lf 954862087049461892) (lf 954862087049461892)) (lf 128106595147913) (lf 139104664576213) (lf 783718697226534942)) (node (node (lf 100617059360903) (lf 14496235568) (lf 100617059360903) (lf 100617059360903)) (lf 6510288983) (lf 3416479) (lf 7822338313941447966760)) (node (lf 1071961176664260750) (lf 7852564549) (lf 3408225) (lf 954862082686713908))) (node (node (node (lf 9597722763) (lf 1130522262853320712) (lf 9597722763) (lf 9597722763)) (lf 4362592287) (lf 9298226494919463764140) (lf 12080144436)) (node (node (lf 188425) (lf 16846274670) (lf 188425) (lf 188425)) (lf 120960038027404) (lf 140204310421687) (lf 1135002771930857502)) (node (node (lf 3288670217) (lf 135254426697816) (lf 3288670217) (lf 3288670217)) (lf 2056403) (lf 3522847) (lf 7896017206044386557996)) (node (lf 16308936883) (lf 7449927719) (lf 3285391) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 13422362688) (lf 1597575) (lf 1597575)) (lf 100617327796375) (lf 132506789404873) (lf 3383707)) (node (node (lf 11610988677) (lf 16845553686) (lf 11610988677) (lf 11610988677)) (lf 46734412128261) (lf 1080995317913796782) (lf 548928)) (node (node (lf 1400995) (lf 118756383326216) (lf 1400995) (lf 1400995)) (lf 12544308436063486623764) (lf 1711436586065756220) (lf 14362001438)) (node (lf 1417261) (lf 17047478486) (lf 3473729) (lf 8855256906177794457646))) (node (node (node (lf 1105927) (lf 9298113888429124780108) (lf 1105927) (lf 1105927)) (lf 516157) (lf 68726792478797) (lf 139651063988254)) (node (node (lf 1204243) (lf 1130533259983028262) (lf 1204243) (lf 1204243)) (lf 1646665) (lf 140753663541484) (lf 14362894422)) (node (node (lf 8412490009117514285188) (lf 127554355527716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135804250415255) (lf 9445881521099734106302) (lf 8855247895680004816936)) (node (lf 1433647) (lf 1892515) (lf 3457359) (lf 9371909855430677545006))) (node (node (node (lf 11208417415) (lf 16107044960) (lf 11208417415) (lf 11208417415)) (lf 4362575917) (lf 132507057823917) (lf 1135014320024813612)) (node (node (lf 3691241495) (lf 138004682096708) (lf 3691241495) (lf 3691241495)) (lf 127556839325832) (lf 139104664461493) (lf 1134999473395925022)) (node (node (lf 8486285992611741450374) (lf 15570108484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564376788) (lf 3178761) (lf 116559507521576)) (node (lf 62125695688749) (lf 16443580645) (lf 3539297) (lf 1135006070465888308))) (node (node (node (lf 13624500363) (lf 1130538755527983112) (lf 13624500363) (lf 13624500363)) (lf 8523341871) (lf 8523751535) (lf 107214598045750)) (node (node (lf 729109) (lf 1130531064315183192) (lf 729109) (lf 729109)) (lf 5033746447) (lf 140204310192311) (lf 12080021534)) (node (node (lf 92919941079177) (lf 17181818990) (lf 92919941079177) (lf 92919941079177)) (lf 16980353237) (lf 3211559) (lf 9371756731943835041836)) (node (lf 1482805) (lf 16040927463) (lf 3482023) (lf 954863182198341686)))) (node (node (node (node (lf 7158066364012550996100) (lf 14227767360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220161190) (lf 1080992019110461640) (lf 1597475)) (node (node (lf 1171471) (lf 1130537656955863062) (lf 1171471) (lf 1171471)) (lf 97926681115943859833552900) (lf 1974385) (lf 963880284506996808)) (node (node (lf 88255274414891845003001860) (lf 9530015758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 990910679573217428) (lf 9445872513900345131196) (lf 16107044894)) (node (lf 59926672416805) (lf 23623114846) (lf 3178821) (lf 954858784151830574))) (node (node (node (lf 2617368583) (lf 1144026463994642508) (lf 2617368583) (lf 2617368583)) (lf 1564861) (lf 62129722466349) (lf 918841537642201128)) (node (node (lf 1220629) (lf 140754334040102) (lf 1220629) (lf 1220629)) (lf 57730333745223) (lf 16577896691) (lf 1597536)) (node (node (lf 88859811120685952419553314) (lf 135250937036836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 9076798002144061571270) (lf 141304359002353) (lf 100066832859176)) (node (lf 91277957943850287122169870) (lf 1990819) (lf 3424599) (lf 138550143057966))) (node (node (node (lf 9740205152082650513412) (lf 137998641618964) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12685058221) (lf 139104127590605) (lf 963877534318641198)) (node (node (lf 118209782145171) (lf 1130522267014070342) (lf 118209782145171) (lf 118209782145171)) (lf 15772246155) (lf 1135041812513980596) (lf 1080958476085461022)) (node (node (lf 26940786663461) (lf 118760544075846) (lf 26940786663461) (lf 26940786663461)) (lf 1827037) (lf 3195149) (lf 11275075624)) (node (lf 62125695672361) (lf 16443547813) (lf 3309923) (lf 116560312827956))) (node (node (node (lf 9887797121270128132100) (lf 1130512367651176462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 17114325167) (lf 7449960495) (lf 12214255651)) (node (node (lf 1810581) (lf 1130533264412213352) (lf 1810581) (lf 1810581)) (lf 1728595) (lf 1144050111280234678) (lf 1135007169977434142)) (node (lf 92919873962120) (lf 2072797) (lf 3326247) (lf 963864884029161516)) (node (lf 846776247694688404) (lf 16577847527) (lf 3252619) (lf 109963377180726))))) (node (node (node (node (node (lf 155659) (lf 9298122883533751631926) (lf 155659) (lf 155659)) (lf 1499191) (lf 1908841) (lf 3187075)) (node (node (lf 112711552835723) (lf 1130485979774369812) (lf 112711552835723) (lf 112711552835723)) (lf 581699) (lf 132507192090799) (lf 1144021519950659638)) (node (node (lf 10551960982613777399822) (lf 1130537662727225452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16309215443) (lf 1024123) (lf 138546787123230)) (node (lf 90068884478223274941366282) (lf 6510338079) (lf 3309873) (lf 116559775957036))) (node (node (node (lf 4630683653) (lf 16107044928) (lf 4630683653) (lf 4630683653)) (lf 4362526773) (lf 7449976939) (lf 112163272884254)) (node (node (lf 11745222795) (lf 16845668388) (lf 11745222795) (lf 11745222795)) (lf 118210990497927) (lf 1657386792662171752) (lf 1135019269370642508)) (node (node (lf 125906229469349) (lf 8707754997987748134934) (lf 125906229469349) (lf 125906229469349)) (lf 65426781003847) (lf 14093884496544902398014) (lf 7822194198753371848744)) (node (lf 130304812884133) (lf 1892581) (lf 3211591) (lf 1144009971319963694))) (node (node (node (lf 9597689991) (lf 9298122900026426048596) (lf 9597689991) (lf 9597689991)) (lf 1564843) (lf 139104396091627) (lf 1144021519011135528)) (node (node (lf 12147925125) (lf 138004279394352) (lf 12147925125) (lf 12147925125)) (lf 57729259970569) (lf 68727329415221) (lf 17046986878)) (node (node (lf 96218610196615) (lf 9002983976757023670310) (lf 96218610196615) (lf 96218610196615)) (lf 1777753) (lf 3187075) (lf 7822320299542938452008)) (node (lf 855780147877691534) (lf 7047258181) (lf 3490139) (lf 9297978767246163886132))) (node (node (node (lf 900812293645844612) (lf 137997836648456) (lf 900812293645844612) (lf 900812293645844612)) (lf 2072765) (lf 9298240007368016167084) (lf 1144021519413788718)) (node (node (lf 963870385950048390) (lf 16846094424) (lf 963870385950048390) (lf 963870385950048390)) (lf 1495237412451287052) (lf 13798732086116386390070) (lf 95661806960670)) (node (node (lf 7046766631) (lf 127557845188696) (lf 7046766631) (lf 7046766631)) (lf 1827019) (lf 3408159) (lf 95669054717996)) (node (lf 1466419) (lf 7047274535) (lf 3309929) (lf 1144013269855109172)))) (node (node (node (node (lf 1597573) (lf 131953610063926) (lf 1597573) (lf 1597573)) (lf 7986405415) (lf 13282128667113555558440) (lf 3441021)) (node (node (lf 1417357) (lf 1130494776001740822) (lf 1417357) (lf 1417357)) (lf 1663171) (lf 140203773485231) (lf 117660831105088)) (node (node (lf 417827) (lf 90169080578056) (lf 417827) (lf 417827)) (lf 64327403610181) (lf 2056435) (lf 1080980466318344222)) (node (lf 11745452171) (lf 778271) (lf 3350935) (lf 98967723868206))) (node (node (node (lf 11074084997) (lf 1144052852273938496) (lf 11074084997) (lf 11074084997)) (lf 532533) (lf 16040943787) (lf 548894)) (node (node (lf 1171593) (lf 16845684774) (lf 1171593) (lf 1171593)) (lf 1035937878814244998) (lf 141303419363561) (lf 1144030866671910996)) (node (node (lf 125905692565637) (lf 11006410788) (lf 125905692565637) (lf 125905692565637)) (lf 135804653084887) (lf 141304358953183) (lf 95668786282536)) (node (lf 1062944631225090188) (lf 1925351) (lf 3391821) (lf 8855401021365870575662))) (node (node (node (lf 10134610055) (lf 9298239994716249522262) (lf 10134610055) (lf 10134610055)) (lf 2056363) (lf 139104127639725) (lf 1080971124496269356)) (node (node (lf 1237015) (lf 2056260) (lf 1237015) (lf 1237015)) (lf 128107668906121) (lf 139104664576181) (lf 819747494782369822)) (node (node (lf 127005875364007) (lf 140751984590896) (lf 127005875364007) (lf 127005875364007)) (lf 6510288981) (lf 3449251) (lf 112161460944936)) (node (lf 1071961176664227982) (lf 7852564517) (lf 3473761) (lf 963869282075672628))) (node (node (node (lf 13624254603) (lf 1130533257969762312) (lf 13624254603) (lf 13624254603)) (lf 8523358271) (lf 9298240007367613317292) (lf 13087703092)) (node (node (lf 5972877321) (lf 16846323828) (lf 5972877321) (lf 5972877321)) (lf 129756131049612) (lf 135805995245751) (lf 1144009971319816222)) (node (node (lf 7046832169) (lf 17181638744) (lf 7046832169) (lf 7046832169)) (lf 2056395) (lf 3178789) (lf 8855247897879028072492)) (node (lf 12282388627) (lf 7986798663) (lf 3342703) (lf 139650057355316)))) (node (node (node (node (lf 1204363) (lf 13690830912) (lf 1204363) (lf 1204363)) (lf 135801968418967) (lf 132506789404841) (lf 3408255)) (node (node (lf 13758472325) (lf 1130531059885998102) (lf 13758472325) (lf 13758472325)) (lf 97926681115943860034904130) (lf 1144046262788374702) (lf 1597504)) (node (node (lf 1466531) (lf 90169349013516) (lf 1466531) (lf 1466531)) (lf 12544308436063486509076) (lf 1711436586065690684) (lf 1135024762163740702)) (node (lf 26941055131661) (lf 193520556818520) (lf 3506497) (lf 100067235512366))) (node (node (node (lf 2617319431) (lf 117661435084876) (lf 2617319431) (lf 2617319431)) (lf 499739) (lf 68726792478765) (lf 774711497837576227)) (node (node (lf 10134659219) (lf 1130534359494672422) (lf 10134659219) (lf 10134659219)) (lf 48933166964805) (lf 1990771) (lf 1135024766928781398)) (node (node (lf 8412526037914533249156) (lf 129753378816036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 118211661586583) (lf 9445881521099733975230) (lf 98967321215016)) (node (lf 26941189316623) (lf 1990891) (lf 3391829) (lf 11677728814))) (node (node (node (lf 13355901063) (lf 16912449632) (lf 13355901063) (lf 13355901063)) (lf 8389140541) (lf 139104396091597) (lf 107214061174830)) (node (node (lf 5838725143) (lf 138005084799044) (lf 5838725143) (lf 5838725143)) (lf 630859) (lf 139104664330421) (lf 783720896249823262)) (node (node (lf 8486322021408760414342) (lf 15972810820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14564360392) (lf 3211529) (lf 9298113868637915480104)) (node (lf 35737416622121) (lf 15638241445) (lf 3162467) (lf 1144013269854847028))) (node (node (node (lf 909820592747806859) (lf 1130485979237498892) (lf 909820592747806859) (lf 909820592747806859)) (lf 8523341855) (lf 69826572574767) (lf 900827140072210486)) (node (node (lf 729097) (lf 1130534362850115672) (lf 729097) (lf 729097)) (lf 7449665551) (lf 135805189939383) (lf 1135006070465789982)) (node (node (lf 128104447402149) (lf 1153051261475323992) (lf 128104447402149) (lf 128104447402149)) (lf 1810645) (lf 3227943) (lf 819749694476828716)) (node (lf 7852171301) (lf 16577798375) (lf 3195253) (lf 963870381587300406)))) (node (node (node (node (lf 872488965) (lf 1135023662652096576) (lf 872488965) (lf 872488965)) (lf 1107989974220161174) (lf 1080992019110461608) (lf 107213658325022)) (node (node (lf 2080497675) (lf 1130538756467507222) (lf 2080497675) (lf 2080497675)) (lf 1630279) (lf 62129856946281) (lf 13423370312)) (node (node (lf 99517413531813) (lf 118756785979406) (lf 99517413531813) (lf 99517413531813)) (lf 1098999269653364884) (lf 9445872513900345000124) (lf 16912449566)) (node (lf 33538393350157) (lf 23623114840) (lf 3195205) (lf 963865983540789294))) (node (node (node (lf 4764852231) (lf 131955086458956) (lf 4764852231) (lf 4764852231)) (lf 1548467) (lf 59930162339885) (lf 954870334661230632)) (node (node (lf 5704687637) (lf 16844881968) (lf 5704687637) (lf 5704687637)) (lf 48933166964745) (lf 16577880275) (lf 16107724912)) (node (node (lf 88859811084653856798556166) (lf 17181212708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076798002144061571222) (lf 141304291885296) (lf 9297978760649094119464)) (node (lf 96218744414351) (lf 8929278100447367282850) (lf 3539287) (lf 139649654702126))) (node (node (node (lf 11342520455) (lf 138005084799003) (lf 11342520455) (lf 11342520455)) (lf 1548469) (lf 139104127590573) (lf 1080971124630487086)) (node (node (lf 118209782145159) (lf 1130531063107223622) (lf 118209782145159) (lf 118209782145159)) (lf 1053954476615417994) (lf 1103514964915290292) (lf 11543085086)) (node (node (lf 3288670247) (lf 127556637229126) (lf 3288670247) (lf 3288670247)) (lf 1810643) (lf 3244301) (lf 138549740404776)) (node (lf 62126769446957) (lf 1892455) (lf 3342691) (lf 9298113875234985246772))) (node (node (node (lf 1155211) (lf 16845488142) (lf 1155211) (lf 1155211)) (lf 4362575921) (lf 8523735143) (lf 12215148598)) (node (node (lf 1810573) (lf 1130534363923857512) (lf 1810573) (lf 1810573)) (lf 5839167571) (lf 1112522164304265398) (lf 116553870213150)) (node (lf 127554691580068) (lf 1826911) (lf 3195179) (lf 1080958476085624876)) (node (lf 1098981675319574692) (lf 16040911047) (lf 3277175) (lf 112162400469046))))))
set_option maxRecDepth 524288 in
private def p15754 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ca239c20d0281089e18c822687d712e427341978216065a1a1c29905c624da197ca270b5109fe19a80e683c70c4c49d406b926a078c0354037806e083c2aa41e3925e078c1e6893b147e24fc28c8544844f24ec1e6892e83c724dc1e5892e80d7078c035420b8c1217641d242098226055a077c0ef1265078e0b6892c80d724d4517806a833f042c01b819787e2281a0acc28500420a6a035c3eb126a01ac4958931146205620c3c321040e039a0acc3f3021600e4143805d0aae156c2ac86090b1e17242ec85ab0af617bc09f820f036a11f2035ca1f126a0fec08983eb126200e414383d3086622944518a3100ba155c2ad85590c12163c2e4859f0afe17dc2d5858709fa081c0ac81b5125a28fc497829b05320c2c1708227127a0fbc104820b05460b5c1c4832706b6170c2e385c10c1a174c30a85f10b1a16b4174819703c6079413f84a7047611cc086806b030d065e0cf81970475089e0da8207114e0cbc49d8227141624fa113c3b7096e11a423281950a26078c11384ca865f12f41a184ff09b60a44147832f0a360dc227ec931007228c402e855b0b1e16ac2ab86090b3e0a1c27e8a3107f6044c1e988a714860564341892f05360c2c1a1893b0626248c0768a4512490d0e25e8a4109fe13ec1a1832f04fa14e223ec93d07ee28d41db84b7074a11f449c84ab0929291619a89cc948708645144a41897a146426d4a3f896224fa1f5c935145e0faa51ec19104a128be50f83f9051a0b2415743eb926e24d449883eb143d17be08583f302810fae01c8a3100ba156c2c785ab050e0fac27ec93d07de0a8c1908039146201742ab86090b3e0a1c1aa848386160a6c49743eb807228c402e855b0b1e17bc517892b14520fec0898219066a056427e81b50a4a24b449f852d1272109c25083eb090528be01c8a3100ba15642e4857b0ab6163c2d5828702160fcc517893d14360504492820707e60a1c2ad858f0b560a8c19080e4945f0fcc08580391466156451785c9040e15ec0a04a2f87ee0fcc0858559145e172451e892c8aab05042aa8572947b15ec09f81b9147724e451cc4af127d28de0db813e94170a1c27f8a0b064224e41f582a2946b0a1c08583f302820a8c103832109fd28be1f9810b050e155c2ad85590c12163c2e485d90b5615ec151813f064206d451784fe8aab181c2aa8a3380ba28c6010892e945f0edc25b8495074a109c49c4a2d850e0fbc19182a28817102c2be4a2b80ae28a60768924944f17242bd4a2587fa140c1db849a944706e409f4a21850a0f34187829a943f03dc49943658a5a24fa1a1c4fb091e0efa1a0c34106ca0d0a50ec05913750c46188829a8817163c2f4840a94370fbc19482a28ac3012403342238806013415842218442091411140a5821606dc09f80a50aee17f42b0400b8016038a155c28d0555081602982ae8407081411f8202943303e4284838504ee149c4c381048b7701642dd4a1786620aaa29bc5370faa096c3b5453784ae094c12a877281d30d8c1ae827b0a6d0396074801101c904c60888031026111be136838713cd11ae23783a908d528561f2840e942709e410d4a11816e038a507c58f0bd1283606582008a031434285854089fb13f41d8850094170ff429684fa941304540c5801c940f083c0a04a05850e01141514a0383d20942500c11308020efa2f2c5e50b0b17f42c249ff881a04fc4fec4990bc1182e30385828b7318142dc44bf877e143c25f83708a9b182c2a685cd073527ee142829893f3181c2d2411b8212046a4fbc3f5083927d61e382c3081d27ce26b851e85cf0b5c17349e793ce0e6a4f8c37305d927be286839309ea14da4f6c0f904e2035408249cf81f209cc051810689a709ac4e744cd89a613341df49eb84b6110428b49e9873a279e14085d10ba6165a290c3790a412796285851f0a4212f41ec83be93c710b416f49dd80ae27724f0c39d0a52277e30985ca93bb0a3419d84030565276e13e853a93b3128c1f0841093af09ec00249d586320d524e9c1f104a127460f4821c939f095c14049cd816e039a29dc50d0a75272e0c481aa9107220c1b849c987f226fa4e3c0b904a1271605b803303f603324e1c28d055926fe14682ae93770a344df4565937615924e0c471039915462a88568937f101415749bd816e03822d9c5b3137718542e549b98192030c00e49b7831207324dac373063926ce14682b29363153c1ce49af831211640d849ad8bfa157a4d5c6150b6526a62858520934f18242cf45bb880a055a2dac6150b7515462a885b4934b172c1ce454f931a173229ac54f0b79001628685348003001400083c70532103c4d1c59f0c12178a230c189039110961fb841c8247062423081230359108e21183a7084926861d883b70925267e1d383a90925267625485f38aa217ca4cdc115022e09424ccc1890361260628484751301265e285826508c6148a28ac5070a29265608f825d0355264e147829106e126460f485d7831209741284599931a164a2b7c56f0933181c2b94497892e0ebc24c45538aa616622a3c5470bae0e924c7c0b700392636306860a931716444c4c6150ac9261e30c856b8ba615aa309c6150c25261612e81ac93070e942f086070bad2606137838d0a5225fe14086130c2a16424bec383073925ee07c838704da04124bcc2d905d5) (q (ReplayFast.packedGroup 6 0x12400382ad055e0ccc1ff893312720eb40d781b3861a246a0d7c00707ce042c01e81bb027e15f42c785e9053905061618298805705c4492802b00960504057891b007626ec03e4141924a03c44998171056a0b2c0a08043126105fe0d782410365059624f840880572494495804102ca0ad40b8892b008201f40268007080e03ac491817f005505960a08165126509fe2028171009a26fa0a0c17100fa001c19680e7127a0f8c13f8939028224ac4968163059909fe1658223809a055e1ff89be82830b2c02689ba81cf0b2c1468331044501f603e8933064605c40738007125a058c0ab8925009224c41f2807d12660af405b81410c0e178414e415780fa055a113c279132101f60038931044e001c0738167065a0d1c49883e5114a228c03e8365142a248c075827f125d039e07380071262089e15c892e81cf24ac14d89231262089c49980f1124a02dc07385a90b92179c496800707ca05bc14ec9f5125d089e4968923065a001c49883e5050e05bc50a85e30bc21824303859f0b4a0a8c190817106aa089c241892e853724b407a8933065a001c0b7800712620f941438a150bc6178430486070b3e1694151832106aa0c2c4978027053508662c7857c82c305bc0b0418782ce0a720a0c10b050e15cc2d28141030e0a8a073c1710096001c15e83e5050e0a8c5168321127a086407343ad82c624b2178c2db05e101f61968171000e0f940b3840f0bc2181c2b9829d124a012405b807c865b001c1e3892e861b02bc0b842cd821606e425189fe8533009c4fa89a3059909fe01382870bc6178430486070b3e169414c829b05460c341c482d706b609fc196436582ce065c4fe840e862318342db42cd850a0f1c188417182e224b2164c28505350a860858140853b042c1f3847282e3243c07b81708407042c511417182e224cc487820302e2243c07680f3124a248c02b8a1084ff16f430285c484070ccc51441f9878e0f84251840c83070f1450a41719262001c48782c1030605c420382d50e91060e00384070305078e2f385c90ab201720d0ca0f0ab50586252840c814b15f41d2858f0bbd008e146805706760ac2003c007126a0fe401182b5051a029402682ae814b243c0038a2b000e008c15a89c9126900de1c289e0800f24c40038037121e011c48d8935014a05820b2c0f1124905864968007006e243c025892b00922494106893107e6011c48d8035126a057c166857d0b1e180c0b08165127a0bdc49c81a107aa10644cf893b0a4a0faa0d0c023056a24d451c841c82c3008c15a893502c2108a0b2c007126200dc4878047123624d40b2841905ee24e41b2899e82cb001c01b890f1262011c48d8023056a24d420e816185ee28ea06dc6090bd500de01b893080d711f40f24007800e24c2015c02d00cd001e015892b07e601140858287126a24b40af8037121e001c06d83ab075a0e9c1d483d3125e24dc035891b036e04fc2ba85730c12181c2cf858302c206840b28923016e00b400e82f7137a24e44cf849504f6063c0e34165925e0f040b280270539068617183ee81b700ac01b890f125624b40af83f3008a042c01182b5126a01ac48d81b7027e15cc303858303c502961fa82f7127101f6022827e800f00ac01b890f125624b40af83f3008a008c49a8925041a0b342ba85790c1217b42ae856303f20f4c4978937015e246c03e80a5000e0a8406d407d8162245c04f802503420b8c03e41f9805624ac022892d02be249416685730c0e160c01b890f00460ad449a80af123606dc0f1c2f702c227dc49c4161893a24d451f81e5126e06841f7406b806e02bc487403782c2008a015c023056a24d403581e307aa0f4c497893b126e0aec48781790ac200b401589230406245c0b281f905c61f7401b87da80d7249449a8023056a03b4487817900d6019a0f1c93507f6008c15a842102f2243c0b0c2bb125d03be30a8589047500de1b982f2804724d4011803700a6246c026890f00ae249402c892b006a0054077892d05920fe40b08a330ab217242bd81e307e2285c49e4037804600dc49a4483804a0fbe058891683c7042c0b08a3682cb0f540f1892e806f00dc024892502ae012c02482cf00be24ac492820d09f900de4878931143e00d45148055125603cc49183f302ca042c518828700ba00dc2ab893d0c120cd42cf8355044f089c24142cd841a17ba035c02d01d6248a011c06b121e24d4011828d07f20b3415743a3822616ea191c0f51245055e0788932804701ac4878935126213fc27382cf126624bc07889250162245c057892d1236008c01f8025050e044c1fd8157040e086449e83ef064628b42d385a90c1217242cf8601144213a449d83a305ee0f5414c8939083e0b8c255893689cf019c016802b1246245c0758925015e24b448d84e7004724ac0af802289cf0fec27383c1084113fe0bc892b125a056c28d8925016213fc48b427f8bde065c103827f1279146e1f98045050e08342f7857d016202bc2c78917123616ac03480a501ae0a8a27fc4cb00470fcc022810b050e06dc034813f0aea15f4304858f0a9216ac15183211422038c49180b50046002227ec92b015e24b448d815f036e1cec3958a1304f2092c0e344e7925e00941fd828708420f4c49b82e3053216842fe855f125a068403e8069099702bc48d447d8c16) (ReplayFast.packedGroup 6 0x249608b88a48c2b053c230458187de16042b845d78a220634128455f813618520f3c11f0866130c2af40ef83ce03ba07fc1eb0bad025e063809680df03fc04d806e82ab01540aa492389b6080248dc0c1018e0072405c22d1015245e12f8a0c835b10a40d6490f849609040ff42ad83da0ab2453c1ff040200cc09a48a583d60072451c25d0bae266c0f683be86d70dcc1b5831a837b0abc13981bc8c2b0dec080460789e6181a028c1c900a2073228ec27d0a1a13cc276899b0a3a0942028c0510411183e0f682508c1b04b40bf460b81960402304c491077d181e27683be8c0b123c16c40d981b20e2c082436b86d60baa2ecc43907e1161e262820a890f121c24583be806f142401b434b85720d2a0b4c3e702d115ce13a858682cb0f840b243c5878a1762229c38b08a5139e12e8572895700f427344078722101a09fc045027d10be013842e8847058c25540438086108a2d8c37d0b6115560bd8554867f09dc4c48613067d15d62ba89df12f90cfe1c88407020a1384067833e8c070324080440784ee101a2ffc145142517f61c889890c26041410884068bf30e141cd45f781aa25ea2fac381073517c61c580d7020915b61cd89df080d156613c855880db07240e6806d0ad9157e12e855f03fd001613e848d00090d2e1f283c7142a00842f185e1134e27e4164834b0bb905961e1816488430fdc21045ef809227322f6c02907a2046a2f5c3c713f517a64d883f08bcb00c41ed81a9026915c61c8810682d30f0c0b4840c8a73016429c406b837201ac0fb41e583ca15c20e7c033039d177e1e3840e8bbb00e415145db885228022ecc3e3081d174e17182c713f517461c385ba8b930fec0aa41a180ca106c16a405d87ca0f1c0d0805c88a7035c081411d86ea098408e44498892114c1df45c786820d141818356839f07ec0e745c5831e07322e1c451088e0efa2e0c4cf09aa0efa26fc3b1074e137a2dec415054a0b4204bc097020116ee08385b98aca0e6a2dbc145039516c613381b28b5f0bfc1a5831480df01bc1b8459f86fa167a0e7c3dd0271072e0e78247039516b62a684188b57115c17545a985fe0b7a2d3c145044115a624685688b4b09e40a2802b039115a613e829a86b70d6c2b445a3861202ea2cdc59b0c1d0fbe13b839107dd160604e89c0837b06f42b58580847f090411e823f028a0724296821c8b430f741ed80fc8b3f099c4d442e985ae0ba22cdc5b9062916660a68a128b1f0a5414980090659112e22a844b077d163613784068b17096426485148103022c0404589831209f40e64575871e09dc2ba458788ee0fba040c0810039161608f817c8b0707a4100457f89c2033c110457d8b320fc2172c2d705c915e630983ee8aeb11d41f7413787b604da2b9c11f03fd0bee16b82fa8adb014400e456389020fba2afc24b035904ce1ee81328abb0a641b8455b819e138410f4559828a071a2abc057138515561eb802f0269152e027898e827f0fcc09f44fd80a6055a217c31309f906860d0840e87ab00c409a43b7866626ca159c03307ba07ec09b406f80de0aca0f2c58503c9064e217819284070edc1d484de83ef0fb4101410983ee04221e7c3d5083904261e7810885b30b6413f454983d2087a1d6c2c90b460eb402e4539880a0552299c041041a0a82295c5b9061914a60f285e50741149e1d389be8a4b00bc033452384ba2662290c09305dd104e1eb813485e70fd420942ef85de0d84179451f87360b742e6451d83220efa218c3fd0861146e18d80cc8a2f09ec12841878082061a062c0c5017513fe1e2840e89fb0f3416444e7836e04fa209c4af083910460ef89808743104c1d0841089970b6c03b44c1801215ea25bc483078e009c2f189a7059112ae01e81b707ce04fa241c3c7081911f619782cc88e70f14209407f80fe0072218c9a109f105861e1816086cb0f9c1b24423850e286a20cc50713d5047628589f2820f03e408341098212047214bc285052d041607c8104820703e408141438216050a09dc10b02750a8e14382a2827f042c09f413d821604f2204c5090a55101e284852687e3141c28b43ef8a1214a21f5c59b0ad90f062e985d0875b163c2ad40098b9200221d2c5c90b510d6e2fa85b085bb183416e423b8c1a08ea1a1c60d0b5d0b7e30a82de867317b42ff43378bbe0e92196c5dd07490c8e2ed83a4861b17141ad42df8b820d6a16ec5c306b508ee2c5823a8013152c00442cd808a17ba102c28d04090ace14789e28563142c29042af871e273a156c50f0981064e08a8192853b1434299429b8a1a14e20aac11302a90a6614782de8273044409c4137822204da099c111026504d6088813484ff144421841b38a16147a0d7c50b0a3905c614682b081fb142c29140238806008a03ec27b13dd00b61bc89968057092c123821c800f001c498807d007e06ca003c007125a05bc0b8802b009206bc13f800713ba24f41f18405051a0acc190892f078e0ad420785e30bc21824303859f0bf200b4274820700ca0e8a016c02b035e1014146817100920acc19c833713ba24f413f82cb126603d449180b7022600b400e8007125e0f1c14282b5114e12dc25c893b01fa0dc416e806f077e245c1ec8025068506be0d7892b000e05c449783c7056a0f9c01589dd127a0d9401e84ca835f24ac14681710056))) (q (q (ReplayFast.packedGroup 6 0x231447c820f101e128c11188f682e3093c12481c9049a087446c88ab117e235410784a303721e5209fc2c3119d04ee45888c511f223dc468820f03720f1c205813c81eb083c0dc879681cf11cc01e803f91b60ae4467403d82ea05ec0ad8249049a103c24c803f1166231c15088970276237c01e80e70596240c10e80f502e104ee01f817b02b6103c24c81751166231c4fc850d008a0fcc09f82cd140a07dc25581b5040e177c1908a2511fd00f601f817b02b6103c24c81751166231c15088970a1e14341928881036e00f4255813b032e0f7c103833b12050c960bd8175007e231c146815b081e12644598511049e0dbc1b4824906c6044424181c911fe0fb40dc813d064a083c25f8902864b23fc46988f5118e0d8c1b683db07ba23f4480831b061e128425987aa8543144428680410a6608340fb83df02760c9447f403f881e12640ad803f08620f9c2998894807f00fc1f38430807f056c20788c30932143c286803f0862108c15082070bbe17b4201833b8676140a2f6c9f902b612640fb82a1040e108c1b7850f06d20d8c286836d0bda140c1fe80af110517b619082a3015e21f22efc15b081e12640cb80af110910c60ba88ae807f10c401f8065004500fe20788c3093200fc05785de807f05d4456803f015e21ea2efc423008a21f22bdc8af008a236a218c0af0861120e03284fc886310c40ba840f118612644578423041e2212218c06502ea0934124821d0ff9103e0ba817b02b6178421888c711520f9c20783c7117d10c60bd817502b6178421888e888e705ec4744325836a126a07ac8b3041e093c12483ff039223fc0dc8791054a0b2c3c988f5064a03d444b85ef111910c6218828d0a22143c0888473077e0f7c1ff85df13b22352239c3db07ba05841f388b511721294239416182c213fc48344318bda292c52481b5148e236c505857b074a281419088cf008a14341e3848306ca127421888f094970f941f388ac949314341d0849d092d291e456856b115517b64ec88ec82bb0fcc0ae84ab0ade17b2522c4390bd115ae1e382b9142910261c88275055e12042b58408842b092c10a4a4384da0e1c4f4418581460612506c25b087617a2451c50d114526b61c38a0c8aef26b42bb495992ca25bc14f8958948302441774a0587e628124acc959056e259251fc3850c32163251ec0d504e2266a51dc1df130d28e612b81df087615f44c3459b895217cc2e742d9889a0b62264c58b0992166a4d8c5fb09d118160c88604871b09d41c6406d936201b2027c04f142115e61c28579073505c61998170946f0d343c44a3584b61452519c26d0be105c602b8170942f285c1ce4a31880a0efa509c277006d03f613080fc8c33284c30c45798af2172a517c3850b1928b61be80fc945709bc01b4051849607a4028460b84be182a062c305018924f612b893c924b0f6c23640bb84be246c49280ba945309dc2e84a279316261a423c34f069a211a511c2610b8203f22b6c3850ad9080612f8925040207fc088891a94370dec17541eb8222286a046c08d003903160f580c4943f0e1c2dc81029437044c0be422b8e0a08ac3694a178aca04124cdc3870b72041228bc50d03d2145a491c923104120ce1a783511065229612f899b114a0942509c3c107391c461a78710941f0e1c1368a0d873a15940834a0b82c604fa115c22b0df5281e1a7881c92470d2440e40bb820200741af80ba8b770e1c13685ba897b080425e81bd124521161a6834f108928061a688208b03184c4c4818904f21602266c26f04da1c6a1bac375099a06ca2b1c37d0ac527fe1ee84dc863b0ddc18e460387260a6a2afc2630abd02561bb8263012a180a4eec27913b927ae4f587e493fb00cc0d5492b84ae0fc225fc403097d048613c814504ee0e442ff892b04390266090809893ef0994128407380e60a6204cc099035511860a2827908c107ce28781f304a127d64c486130b0127ce12c85d893df131c10549eb845e2092497c27b125d278e1fc83be93c305142ac81cb0c1f092c30741c38ab2092c2ff4071838601c210ac215038d277e0f7825093bb2624309855b049616024e7c43305dd160613b858081b309c406c49cd85220c6a304c48f0c11229e13088a701f90f5607d83d493930e4413b81049383098426b837501f915c613b8570932f265c01781fc937f202c41249bd831e021604284ca937711c404e81ca93670d4c18189b48c1f14b430749b1822a044c0e449a1829a166402781ca933f097c30580cb07a9265e0fe81bd026926462888a3c931f14b4128860f83820872200c30306a608261b9831a8327143c3074125839a071c200820880e301c40c9409786f6097c04b40c784be031c092498784aa0a0248bc4d7122d260626180bd0b5d0f560de83d503f9156e1c882771312184c2ad41bd83fa0f741004185830a06f2453c1ff07b6229a204c619081124fe1bc845701f924f61378280927713d42a441bd88f206f249cc36d06c60c723aec75d104906a612e81fb0352040249bc3b30772124a495c4e1019e24aa49ac47107dd24ce0f4821a87ef0fdc27d48a384fa228a305c3770c1524c612b8514925f13d429d475d84661d72496c11f02fd228e248848f1145158e4c989e4824b04940fe42b188ae0ac21c6c38d0ac524ae20389870209156e203855b0209) (ReplayFast.packedGroup 6 0x179447588cf078e0a1402080230a1600e401f875f0087143c286804302ae23c2021c3c509720f8c2f080430e4a18dc21a8546808710dc220863b0a8d00fe47788cf06c6142c1b688e706360c3c3a6872708821d5a013c50f0a1a055a010c021004e23a401cc16f118500be1ee801f026a00bc0b9886a804f01041eb806b07ae0084288850f0222009c1df83fb115e057c4614027803e003c20980270042093c12181b11186007c00a824f049205b40af886b115e02ac0e685c8804f009c25788f2804f14441fa850d09250086467803907ae00fc1e58021004e02f40208023003e0444023804d061624e4164859d13f203cc435802f059e15842108042809b143c28584da808f02f4288850f06c6142c1b6831f11de1d24189874f0eae18fc21c83bf082a1d4a01cc03f004202f40208023003e0d8c285836d00720f7418f88e907ca23bc18987570e9a10e425b403991d20f9401f80210046143c28588c3094a00e201fc0210082008c288850f0a1623ac1ed8465093a00fc47483e5007312dc185831309b623ba010c01f11160acc026830b0082008c47783cd1186011c435803900420eb2026c88b0082008c026886b0072008402b8879014a017447440a5803e029447582e30e9d02961eb806b8a22142c01f846480af007c15988ef079a010401181110bca23ac461805707ae1d24288850f11e601dc20a8645077d015e14f82870a1623a416a83e5094a1d1c31c874b0e8a103426284351305013644588c30082011e023801f056600cc011824f048601344748413016206c2026c8eb11de0f341f281610bc6269c02480b110f10126012813e808f144428583db08ca011c47684ad11e5011e17b80af10fd00fe25888f2804700fc011886b0576233a011c02311b5010600f80410bca0dbc1b182ea80830dbc1b182ec807f008c46d8041004600fc0258047002a1444287811111d215541eb8195077e013424e803f00910136124824f038e21fc286849705ee23b2020c2b50081012647488c3115e15ec1fa815f00d623b2011c8cf051a1444127836f0a1e0da412483630a1a0934088828500920f1c163802302b212fc1df83df07fe02d401a805700a601341548863044a0744430886510ea21c410981bb02161e4c3cc814308f6138c05240b580920b1c15a886b0083007c292402380920b0c16382b507ba0f6c1d383c7050a092412682050a4e00d402b8059009a218c432886d10de21cc43083e7008221c421381bb016a21d410d8022816b042c25c8213066e08640a1404991d200f608883d7030d008e287850d0806039a00fc03d003e0ad450e801f016a00f40bb802310d2012446f401f816a236c4618111007a0564093812907ba0f6c02c8405119e067c0bb815b0a2214340c080f502ea007a07ac15b007a05dc0cf811102b20f6c1ee88cf080a01640948127030203d200fc13b003e03b444e401f8742178c4d3842f003e03b444380fb10ed060647488ef11d602dc252888b0742268c2174175893a12942518493120902de1b1836d016e0edc28d41598a22143c1468a3081ef036c2c38442816b008c435803d02ee02d44744043912a010c47840b582b20b041f2815b0a0a03dc010834b02ea217c07980b482eb056c0ba81fb0696008416083e50a0a03cc42e80b58ad6178c2f089a713f202d42f585dd05fe0c5416b83890a5505d6287850b13fd03de0ac88d701ee03cc07688d11112224c18c89c482b30b041f2803d02b6056427f85e113f2177419080f301da22244498055142105660ad82c1007200840f1818282af0cc427c40b5878e0b1c0ac40418a22093c124850d07fe13f40e3849a807b008c0c0803d082e01dc479403d82220f5c0c3819f007a008c288850f077e236c02082bb02ea055c1268249043a02d40db841b0d3d06de03b88bc82af093c124850d119222ec34f841b02ae072448481b90cce11d432f417580820aec0ad850f0a1a13e427d8321066a081c0ba847d140901060ad850f0a1a22ac1f981b711b213e427d8321066a081c02082cd065e17720dbc8ab04920934270820f043a1a0a0cfc02310d5061e288850f051a278a0bac0f7116105c6205819e82af143449b401f803e0f0c2e9413f85c627ea09dc0ed113103d6076889681cf0cc42814049858e232a01ec24d0492086c011836906da060401e8049082e0fd41fc834501ce01dc48540e78492093410d80e7049e09240e488c1115a03d447040e7849e09240e4850d01ce223c45b821106521e5c40484771005039e10780e711361e5c0dc889081cf083c19488048093044412682490436008c0c083d7007a144428783bf03020a3412682490436039c024813b016a21d447182bb11b104ee43288ad057622aa073c24d0492086c20d8077117a242c05ac20f0d0501de285850d0a7d01261b4836d051a0d1412682490436143433b869d0d42139445d820d113d0106020886d11ba0aec46840418082219c15f88ca80830adc1628868807b143c28683f6804711cc01e803f004611cc0ba804d051a00bc127836f022202c40578077003a02d44678285112a22bc43c887f0082061c085802500d21302011c03d056a039c01183330aad008e01e82b501ce008c024847302ea056c0b8849d027e22c41f38157027505c615a81b70586055c0b841b7849a092410e82b51162)) (q (ReplayFast.packedGroup 6 0x3d60b980f500d60e4c1aa812f02b21a22097c1730d7a01ac1c9837f01ea04bc0b9806b07260d540ac41738d7a00e436586bf02e609bc23a857882e71a6c34885750c4505c612b846e82df1abc1c6865a82db1a5c117866e82d70e142b94169811e06aa026c0d50099059e1d983bb09f60a3400d801501c20d041ca416594521ae20b1c54d07e1056e0ad88ed05ee21fa0adc28d11b5055e4c98243049e00040d540038d7a000c238810b9456284c31140038006043c36541098466191a037c22f0ce100fe31385bb0d15003e1368a3a800700fc001806f051e286c2cf800f12e500fe01f8936800701bc49b850d0212000c2988992800724dc03783b90756119c234850d0006042c13385b10726275405b410987720eac0ab8468801f003c3608655087a1a9a037c937007e098c00183b907661254037835d07260d54084826302b60ee41d584650b620c640b0c08f020101be1dc83b3126e12540ad82630a1a0eac148806b08ca01bc4cc415f8b360e7a0aec57907de09bc311403f8a6201ac2a2400387660eac146803f00061a7a0adc28f06f6026c176415987660eac146803f85a600fc168415786f2119a0a0c377139904fe12b85d8827b095c4f3413b870e15341dc83ab0a26119412b846f07e217640ec800f0cb204d613181088267162c334412f8d3a18941a685b9146504a61a680d71335043e34b801b002a043c29e806b0726038c31882670b620df42cf845908660ac4094810100f21a9435a82e906b628ca094c03d01f6073c4ea8919128224a409480d70c9904a60cd894e821f03cc0874127891a16da087c6a50d2e1434093837713260dfc1ce85cb02522624246810e824f1434093899307260dfc16b86c50d5a18c435a850701f20bfc1a4851e824f049c1ae83830ad20e742b2810e81eb0ad407a40db84fa036a093c6970a1a049c4c9853102530e0c3628631141e0e7404e80a30b9a19944c684190b12194a093c37707061a5c1ce85cd0baa26342a983ab0776136c28686c50d5a10642c586530cde08b434181e9044e199426981d709ce191208dc6790b6e18f2087c631055e1992086c383072e172c4c480f30d1616b43248a3d055e19d4113865682170dec4c94109811e2662013c379004d03d61ab800281e70a3c1bd809105d9039e048860a81b712340e640b18162182a05bc37b01220402055c29106390296133810080d7142c1be899280cf0f041cf405d8bce2852024c09d02050116137856c8053033c2708340804f0a3c2d5401f8c4208bc311400f801e1a8c220864e801f10e421d864a8007007c15a83b30756000c014841d008a007c00780030052009c2578957015e0bdc48e400f80060a344a84003803e009c15a8015001e0adc0018066808b0a344ac4029851a254415e8954803f254c05580a5004e01740bd800702f2056c15a83b30052251402280b712d201ac00f83cf12da01244b5406b815602dc4b4805d051a01aa05bc0ab004e029402e8179128a05ec003894d016e02bc48f40498092065a05bc19d02b902d613d89e081570a344ae40a5804e0ad400a800f00cd01ae258895880bb254c15c896680af0e4c1b84027804e015a02cc1fb02fd015e48a828d12a60aec4ae404d870e09c450b40498ade0422001c027051a0d1c4ac815b12a20b0c4af817b02f2001c4a1894b00520f4402489630372013424e84b112c206740f28002809b0a344a882c312be0ad41d983ab0839012614689510586257c1a38959056a0eac1794027804e0a3448882b71225009e1628026808f0434087823a808707642694041851a068201fc065083d00f61a686b480730d3c356402f869e0e6a013c28d057e2542011c42908560732010c3a7075e11a200fc2b507a61092001c19d02d6046a000c0210046007c288824f06de143c1b4824906c6142c28681110082236c467828d007a23a4017800111d60f6c232844b02b212fc46183df07fe22bc0e488f111da058c0dc81f90e621cac2f082a509321cb4272813c800300bc0ca88cf0042236c01e88e9078e0a141468023003e14441b7836906c60444219803f11de00044768427093e0f840b285e30bc2036c22288c3096605bc32085470972131c4788735025a12fa000c02111b600f44748043005e044428785110042236c14683ff077e04bc096803d11d200e401f81950046007c1d085e30bc2230c00083e7115e14e40da8528800323bc46789a7085e222c47483c7050a0d8c285836d0002009c473831b14420c3c00182970eae1ccc21a89ee800323a447788cf078e0a1428588f10972011c1d188af02160d941078547000210d439f40478492093410e821f00b202da021c4a5118500fe01088db007a23a414688cf0046007c288836f0a1e0da41b1811107ba0acc0ac84bf077e222c1ef83ff11da127c47888af078e0924126821d02ce083c0b8873b028221ac16588e6805f233c01088db007a23a41e380410046007c121850b049a0444023887900ae23ac1718049134e178c01f88ef07ba0acc017813302b21d443928997115e10ec0b4886a807f233c1e38049134e178c17182850986059447683ff009a00e4021803e809b142c3a88831009a05cc165886a80af14442858924809b130c46783630a160db4473831b061e20d2023c02111b600f4474801f006204d41ee88ef074e) (ReplayFast.packedGroup 6 0x3ee35d80fb0d9218bc1c98695070e08b4340892f08e206e40dd41cf84f624ea0e6c48902e503ee07d86b283770a1c14482f8837316cc1cf41b788c6148207dc62f05160a2407c838b01ae03ec2df853507d6041411c830c824307a409041a789860fc4219836a834b25e402040fb85160a1c06b832a819b03ec4fe80cc8347182c065825f133e068c0fe41a188b214f42cf419f85120a2c16e417b869e162c264861106b20f040174175845208b43e94037890200da00dc59707820e141ce40138026006a09ec0130279056e00981748237004c0ad406b802601aa013c013004d00a600980288007004c00141158026046a05dc01301750436009810c8217004c0854111802605ea084c013021103ce00980f28163004c05840ab802602aa046c0130119022600980888107004c041408180260202020c0130081007600e8013802608cc34940138c86004c08a811101c105760ae84d2833b028c507419b8c2626241c881050afe101a0cbc9470a3225220cac1ef0b4506461338a2c80ff09b451c401b84f206240e3814d0a16099400d89df00fd006e132850b04f206244e9801a830f023c305409b8136157c016c463005a0acc0bf418588ae29020c1c27b0c1d04ce1a481328277000409d4181848a08520bbc1d5030905be29e8176802309f40b7400d801a00420bdc50b0ac505a612f83d480a30914028413d8726276c0b1815a822f14f41584113827a172a071c50b13ed03861318168815f0e1c4f640198ae226ec1f740138ca205ec34980cf03d6004c0578113022a006408b80e301c215640c0821d09c206420c0c27b0c5a06040e9866283031b1c134818082f705ec0c18692814b0df40524183822608840c1417b83d602bc08a84e1030e15640bd819189ea1b1c31684090cc5061e3498183845a19fa0c0ca27139105ee1da8113077a045c10d822104f613e20bcc543135105de223817705360d741b389a9048209fa0bbc23d048e26a41b0827e82eb03cc4eb417389e205020b7c48d0a7505b60a289d081d7073407581c682cf07a42cc41658a0e0b720b1c19105b1055e220815682bb262c1574011802e0044097415b89e213ac0204159869a17d20abc2570afa0a0200dc189136e071c4cc801b035505061c9829c827b2624157413b834a069c128406b87fa26a4214806a80a7014c4e1413385fe0e0419540038006152a097c0030401046e0018a228177000c05d410f80062292086c00306e9042e001891a8213000c30440f58006228a079c0030c0d03b6001851c80db000c03640eb8006176a058c003089502ae0018486811b000c2e1408980061122041c0030b81020600189b880ff000c040406f80062822035c00313c9010600183be803b000c00e403f870a058a01ec18904f2094201cc24b048207f2014c00301060232013c003011201fa00fc737045e1d0200dc00307b6176a005c00d0015005613783850279000e00f86bd004e0ddc2868993072600f408780f3073e17344c685cb1312006c00a80e306fe000c1dc83ab051a00a4311868f0d221a2c15780f90be2035c22982d70cae08d411c809d0bb20b7434c858908d219242cf843d0a5e25c41938926805318c400f86bd004e0ddc2868993072600f4087839f0baa154c2e5898906fe000c13681071466027405186b10cba003c2c4864c803f1a5c00f86bd0d9618c41a3839f0b96184c4c4897b0ae20fbc013828d02da03ac07680b101960bdc486401f804e02ac065801f00de1a6a00fc01f0d7a0e0c01c82910052042c1ce84810b96195c19f89dd02cd00a635e828d134a2624309897b0052163200fc0270156032c00f4039804e00e4315801b002a038c01f4039804e000c0208039068e1af41ca837713260594124824f013a028c0e6865c8083006c00a80e3004e00fe1ca837700d6264c1d9828d0776150427c88e511420ca44854039804e0eac1dd83950156050403580cb09b9009e07a804106d21af401c8027007e0e0c087839b0b9a263408686330b761504084410d81ea1af4087800304ae0fc42198541096900fe35e8383073617344c6810c804f1af407a80390706043c1468283004e00fc30d868d0d361a2c28482d7073e172c4c4810b0c4611ec23f80f904ee15c44cd80d301a2027c16f82f702650426001828d12ca0bdc4ba403f81ea1af4013838300720e6c2e58613021e000c08486a9071a1964313803f147a0274119811a82131af401c86bd01ea0e0c1ce85cb0c26043c00181090c5205bc2dd8a3d0466027433d85b70c7d042635e80f500820e0c1ce81091456172c309858d0a12043c1ca8321025d04ce180858f12a104be1f48383073a172c4c482d7051a0a0c116863101f216ec4bd80d301a20b7c04f82f70602254427482950c02187400441098b96262407a86bd021e000c3578635069e16ec1578a3d013a199c34385b70211010607a806b02760d5c07a86bd025e0d8c035813b068e043c1c1839b0b9a2634086804102ad043634686230d32043409941578d7a0e0c1a3839b0b96184c0ac815702ba1b2a0acc2330c3d055e35e828d0b760bdc2a0896482771af40878541007225ba097c0f500060ee41d5806b01e6264c09780ad02ae11b428084b4825f000c0ad40f582e61af401c80f50a8a1a5c35f80f30c6209b451e813b13361a1406b807d0d6d)))) (q (q (ReplayFast.packedGroup 6 0xe1c18182d7105a0e4c27a819500ae11c4247807305320a8417c807506a60a7c12881810b8d004e13c81890026038c04a80a7015207ba00cc2630312023c04a80e113320a1409b846508521182008c0090a8a01f415485cb105a00ec2c083870aea20a410c877e801300ec008801900121234088400981ba0e1c062839d070e172c2e6898913da05d40dc8813131225ec06880d3070e09b408389ed0c260c841f78407070e0022062c387073a09e4133837d04da0e1c2e5898913ba25ec08380cf013a09140f4899100a2072c112848b09de023408a40518a16099c13c81e904a2063c4c8814f029a020c0858582803300441c3803b0032067c1ce848d04da0e1c2e585cd131226344f6897b020e08bc067809d0b12072c3e2805101aa1064408401980220e1c01d80f500320e742e5898913da204a00cc03b00220e1c1ce80f5070e0c842e585cd1312184c4f6897b0ae20fbc00c8407045e033c06980d108e206bc3e280510013200433e80090ef1014630580c5004e051c0a88051133d06be2e58989070e27b42e6898d026a10cc495881081eb09b41c380f5073a172c2e68989131a041c04e80eb025b216c20c878c81d709e41318189011e04d4108828501d503d61c389dd134900461c3803b01ea0e4c1418011033e14f427584f10552172c2e68989131a27b414680b1026903d607a882c81ff09e40e585c5029a020207ac03b070e0aa42e5898913da27743fc40dd811e06ba045c27906ee262430989f5003209040c7814d01020374080406d84fa03fc13e818901ea148c4c2808b025a01b2158c7070b5a1b6a157c6df087a0ba2156c34f0fb9035615380d485530e1c1ce40d581aa1de2153c34f0f0d0a961a787ac854326ac4c480f905ae0be414f833d06820bf406782df0472041214ec4550c190a6e1a88708852f020c156429586ae20cc4b74293870628320d1c24b0345082e12a8410835f09944d7416d84f205b207bc3c901ed0686135826f04da1bba056c0ad006505ce05185d0829714f40b78261013e020c1af81af08a2023408d82ac82271c1c51e87fa813f098404181b281330e1c089839880130fa4284834301f20b5c04f847b05ba12ec27480090bf60b9421f820a807702640a581730076068411787a90f1e0e1c14987bd04321d9a149c387073a17344c6808f0f7a24ac2198233125a1cba0d0c6e90dde1bb41c2839d0432173436b898d011e24ac11784330dc608cc49686cc807705cc0a5822f0f1e052c3d481b9052605cc14a814b04da0e1c1ce85cb131204140688a0f007617341888343147e28ac1f4850901f20b5c16e84bb0cc21eb41a781a0852b052c04c87be8527052c37541a1813e11ec00482e505ce10cc03c8191014a130c05e83168297052c0fc81a082af055c36941a1829602640ce872080130a54149800880b308ec04780590149037606e8026813305cc04c838704da06841ce85cb1312041406785f7045e1e5c0e7878e83cf08b43ff41a1813206740b940998e161bac0b9809903421b7c0a0871e834308cc38f86d312fa055e12b85cd131a24ac28a81e7048505061358156813305cc04c826b0dbe09540e9838313d104460b7853d072605040888602813305cc1c9826503420a3c49784f504f608cc12180990da50a460ec871c851f08b437d423d870e0e742e58989047a17344c689ed051b1fec20c8776847b27b43f9417382961e8a088c173047a04420a5c383073a172c4c482af0e09026608f89d1029602620abc1d302ad09d6116880e83e709ac0e98986835b0e0c10c8780831b098426a81ae806f09d401b41398f4a1d8c3cd8383043100ce08580a4806304e401980310149026604c849482470e0c17d4099831a06b2043c189013206240918147021207cc04340578a1a015a145c34f10010a261a78754832b0e4c49740dd81ba0652143c11f121e2652142c1b107b606aa141c3930ad103d61c9844f08be03d408d89da84131364104428186f2045213fc1090279067e1c9819e849b1bc437f80bf0e0d021e1268087003901be0d8817f006601ba036c0f500d901ce216807282eb09fc0ba87f884ff05d411787c484e308b43cb426984de17f42e5424f83d20892126c24d003905ee116822f0f9102fe05f817a849b01bc2654017802e0c242ae4249869e2122122c22f0fdd090e11786f4847716c40c884590a85088e15382d2800b03cc002421f8ab6172a05cc189019a02e4071421b869e210a109c845109507fe12a89e683df07bc00e41d7860a075a09dc13b03fd0026004821284330e742a78418842b08bc3f042118a1e274a07dc4e90672084207bc0fb01ed084e07d832c841703ec105421181f60c8a004c0fb0011083e1168804841b0abc3d841a7834e145206ac0d5133508164ee85ca84030e3c23c80a3055e154417d41fb84aa0e340e9897e83f3120451541f7894228aa0f5c4751455079613980a31359078e13681d3144e0aba0ebc0c31369006e00d893c83a3091c2ad41bb860e0ab20b7c48502dd067e27a801081f703ec35d416184c6058207dc19f03a203ea035c52d00d5067e07d819f069a1b0c35981b9037619b20e8c34f0d55067e07d862f0a0e03e41c3819f0ace1a54078897a837708bc34a40fb81f61aec1c28509050a0a2c14483970b96233416f41b986060ddc26b80cb063d) (q (ReplayFast.packedGroup 6 0x4e404e851f091a063c17e82ff039616dc0a6810b007610640d1881e80771e0c3bd85150986014200fc7010efa208c1c38218800f003402680070e0a01640ba87d307020d341cd85cb1312114c04e827d06fa099c118801f028a072c0358048800f001c01d804c80ab044c1468419147a1b6a01dc381069a0e6c2e6898d01c1001e026800d000e14f4133837d135211440b78059000a05d2003c04d00320e041a6800d056208f416b834d07020ac407c81290472147c17f839b0b962624229809d01c606b402c8783103e12342db80db0e8600ec08c8131000d013600488208033006402a8009011e182c491804d07020e6c02b870480ab05d400cc00d0a1a00641138019001202b41c0834d0736173418881e904ba003413d808f0c16028402a80a5017a16bc261813b03210156047860b01420d3402a80c305fe0e0400483550a8a23ec06540c380aa023c30580a105fe26341c0800d018605fc21983f1046e032e16b8164818709ec12e81e90bae023c14e80f30c1600ac2868251031604ac2a489d102aa054c1d884db025d02b63cf808f0c161c04491809881431bfc062879c80ab1e940628706803301540568381069a0e6c2e589890142004c0758019013a114c12640ad80121f3c05080131046006405f881a80ab002402c805480df031438240598e0a03143d140558f3e0794380405186ee0c7a01ec25504a61dd2006c00d01a200244298381069a0e6c2e5898914661c8201cc1e9023e07f44c084e68057023c08f89950072062c085805f02921612006c0d100560d3402284e501921bec07a80d100560d342fc85d50aa617344c6804509c20324137800d03e6261c20c81db007a1bac13c805113a100f605886ec801b003401580c90dbd00ae00680d10012083c07a80d10012097c01585930b2e26341e085f90f121064428821301960352015c1e904de015401e87b10f12261c0ed80f1005613845178a190c2e263420c8717122e084a01ec25f04de15e4238803d0a1602b43d8403d8bf217344c6804509c209bc02c816d007a261c20c81db0eb5016606e876480ab07cc3c4403d84661ca2015c16d0eb1003607a80d104de0024006802b041e0d3406480450bf215e427285cb0c2600f4407823302d6097404786e50d9e047c4e5403d88b204d4061402b801a03d4068800900560d3413785790192142c11380c2805700ac02a81e90a16097401e87b080ab0e1430c816b109900ae22c8058801b03d4068800900aa00341c2806f069a032402284e500561bf2037c08f0c160e140158807108e28f438b402b84ae291413a400d81ea034402a800900560e14047860b00de095c522821b001901be0f5884e801b17e42e6898d008a1384006405581ea034400480f700aa0d3402284e5019217e42e6898d04662044047893109860a1c367405581ee00ae1a685f90b9a263402284e10192023c38f800d84ba095c49883f1098610cc2c1800d036201bc123802b00aa152207bc20f03f202843d840f581a20024117821501921bd2071c76b0b5a1f52070c8270fa627cc415404d8e0201343fb40df829a017c0be40dd88321eca06ac4d70b05034e03080b281a3002441080d1105902b60368051031e072c05480ac81a31c14064c277025103161398128818712043754065897203dc4d8403b831e09041bb810101fe02a4040401780fa067c2a2400980ca00240f38065001200ec06180c51082005c11787da818b00ec06180c5002601940048785041620fa061c0c50012151403e8841018600ea062c009007602840cf88410f0a0194137800900761c2c4ee8591045e261c3ed81db02421d3a061c385073a081438540658012205a013c0650165005e1be826704fa0e4c28684f5032a145c247818f0382005c12780df004e00ca024c1450b4e08740678049030101b613c8a0280bb0624070400980da0174004828e80bb25f403685d50aa6017411985cd131a04fc004803b0e3e004c36f8a3b04de090c39086d309ea05b2058c16d0da9028613c82630312023c4cc8285042202c4055861480bb01b42e6898d001200ec050871d00ba090a050c0a10dbe02e620c871e8143098c0478999086624ac38f406d80121c1202ec26706fa09e40f480511322017408a808d060e13bc14b405d83d209e427b821c8023032406180a701520072004c387073a002400883870b9626244f6880f0baa154c02e800f0ef217344c683870b9626244f6880f027e00ec1318189011e03844cc800110220df40ba806d035208ea03ac147039501ce03980a7015202ea039c1cb0b8a051c05d405d8022015e1c385cb131227b43fc401180220aa2010c1db0e69004601d8387002209b42e58989020e0274075897b019e09e400480570a16099c02e81e913220944010854309ea06540e0824e80bb00ec00485cb00220e1c1368989020e027407585d50aa608bc3b88a3b0fd1015e1c3826d0b962624083809d01d617344c6854500fa277409640118022002402b4013802601ca02bc38700ae0e72010c37d0b3e008404f4057807617342e785f30b96277402b807305ae0d0c4d58387064220b41c984f5032a11c4150812305f20d5c05082b5104e1e0421e82e5094e12a41e383e503ba0a8c1d2805c80e7099c2858279011e089c05c80a480af00ec2e589dd1356099c1be850b04f2) (ReplayFast.packedGroup 6 0x151413e807706f2015c04b80910086012c05380a9037e043a025c091012e0394037804b0165010e130827d0086229c12884cf031e042401980a9039501660fa80130a8601642a24057874e0ea402b400384fa07a405a8517028a05b4499818f000612f202dc05f028e016a037c1250496063c0b480ba80ab0de40f48055114d010e12581ed02120722011c26108ae24fc26a84cf0156058c0e584b307f6020a009c0230026010c007406384be02da021c0c5003205642ea855300c6028c0374039830a0062011c013001e01e4011806f030e031412e81590b9a175418885530466010c38786d1045a00e4407404384660974021822d0e261b5401c86fc804701e4011801880f3004c00780790026031400740798642026c1c08089108a1c1403c86de8113039c00c407984d607fa002c2e10009002600483470e22022414d401380260062016c98d034d004e007802d0026028403180e700f2078c15340a18026003c07380a0802700b400780130e29023e13081168027039c382801300c61c4413586df07061c7c12d808e80271c1422b89c100261c4439081b70bf217542a980a383e61b7a016c00f03ca00b2050c273140e05ca03cc0a30b75019e2e5839e805b1c54016806705221c12033c00901ce1c44382806709a61c7a016c25f001202dc048807908c624b4016407980f2026e04d81d903a61b7204dc70303aa1b6a03cc1b900f1019e033859680f31c441cf85d50aa61c1413589870dbd01ae17f80d7069e0e1c07c83991336172c2e68239131216d416e809f08a5003e007878e80cb10dc032402984ee00a2007c0190f46003c12f8091016e0dec07382a50dd60e1c3de839b0b761734119809d131a1cbc059892b00be10cc178810a801f061400c800f0f4608cc138802b0e5d003e00780e70a8a0a943d186eb00d61eec3df87670f7a077c00a406b84da0e1c1cd8a3d025217542a980a100fa1ec2007c019001e008e0498463125a026a007c379001e01ac22682610a8606cc0418079016e02b40d080230dd502e60ef846e80470e1c06080970122008c01787ac80470e1c2e585d51312184c2a9897b146602bc08380cf0142027401184e109ee101c3da40238a9208841238153004502b637387a10aea1e9a007c0e7054a0e7c2e585d51312154c3d186eb04da25ec06785f1015e02840e787af001e1d92050c795001e1d82044c373060610042de820909a202240d2409f85ea04ca047c1d313cd01e613084d7023a24fc2a140638126116c177406181de156a029c06300c20072006c9bf13d60034015875c80532624029819b0ae2052404e80290047132c00e400d8f1620944df89eb001a01e43ae871902421eda006c079004627ac00684cd03f501e601189eb001a2162028c37902da014402a80fc80472094011885480d709840bc405584c209f426a805480b30164226845d04fe046c26781ba80b30de407e860505021354248813c80ab133c02a810913a2058c0a7808280ab0de4035816301e50146226845d01e5008e3c58055004601442668a3b0b22262412a8059071e27b4208880c80b3133451d8591131202441c78107020a0274067817700b226f4117807903d21664019407984aa10443f3405984aa10443dc402380aa008c105883c80ab202c38c826700b20244285805500f2023c0ca807d04f6263a047c19503e2042422e82ee811b09440e0822480f305dc3db4059804620ea02bc45d05010146105871a80471c6440588550f160b8402b8051071e150c1368a3b0b222624083809d04f2167c2d883d9004611a202bc85504da015c3c5819508e210f40ef8a3b133a165202bc78b00ab09b451d8591131217c4425403184ce0df42d08030802714f40e6814a801b05bc29e800d01d213cc009405384960742028c2010f6d01361c485a8809324d425a403b8556014c1ff8a1d0395007e10b80ec801b14f40b7809f074e003200cc0050e1600140048837025209b440b401389da03cc046818c801b12240ad400780120014003883902b2172c4c4881914661c32003c005000e03243854007801220dc002c019000e0034004801307020d341cd85cb0b9a17544c483430aa628cc00f826706fa143436f81f3045a1bac37d80050e3a10f40ef82af0486057c03c806d03d211c4052818f1342042a00fc009001a001c00c801307020d341cd85cb131228cc11986d3048600ac14740138026007a002c16f0a7a001422889a8803f1e2438a8255045a290c507880503a6077c0ed809d0f622134093875880270e0c1ce85cb13121c542fb820d0026201200cc0070012006400f8381069a0e6c2e585cd1312263451980b8803f0e0c10c8850803300640038009146e1e241c0839b0b96262451986de8033007c003834d07020e6c2e589891466006438f401f800e0024119822f041e1d6401587e080330e041a6839b0b962624519823302ad001e02680070e0a002450083810736172c4c480d90ff1001e0048007003201345008705003e03e4094823907020b5c28f82ff1039007e0f489168033001c00c8009001a007c1a68381073617344c68055068600ec23580510db6012411a812880a315141a68419105210f4174897700f2182c1aa40498f0629143bf403b87020d341cd85cd131a172c4c4825f0a2e0b5c15880f90252031422982350472))) (q (q (ReplayFast.packedGroup 6 0x1c048800f06f6017c0048433005d002e01280210002004c003837b001e017c0134001800a000c1568011000a000c01280010a6e005c00e802104de17e42e6822d131a002c01f89310cd600ea005c011000600140128001004208b41c286f70fbe002c3e3402180060014008800f00261dd43f886f902e209b42dd899b03b6009c04e80cf03861ce200bc003000a009400085370022003c00b838504de01142bc89e709c211c411680210b4a1da43e18a390f8d005e0008011000a000c00b400180060094009800701220dec0078001001209e42198027005f004400280030bf217344c6892b0dee28f43e340278022000c009817a804b004c00381850026001c0078059002200140018017004a008e008825504de0e140028003001e008c4f381df0de500960098007001e01640088005000607ac3b7401780261be43f58775007a02e2008c0050006004c0038027004a009c002800300221f5400987d7000e0244007802f0026001c1bd805f002e1bc2013c005000600443ea80130fae001c048800f0f9a0d3c013802f8a6e00b64e7803e804f1f341a78013000e0dec00086f104f2005a012c34d06a21f3c00c87ca8023000c0028013000e1bc40c280428017003c102802e800b08bc00280bf0016009c40e400b8016001412c802d0a260e141cd803f0b9610cc30980130a820124382400b800a096401680bf0026001c0078827103a0244013803f086610ec3c0800984c62662002c82b007200140018174800b00240028013000e003c2a18027105602440058207036a01342d8859f014a0f7c0a784c30632004404080350049009e009800706a2280400c8814804b256c48c8197124201a40128027028500263828013001200b40098543000e000c2d8859f0406137c22e804103e220740078279070a087c017402d802620b2000c05d000200c2007c00f0dd600dc00780130e41003e0f2800f045e1e8a00cc0910059004e0018012802f28f43e0401380a2004c00e8019002e08b43f087c5032a01f42568a408027000c00980170fd1004e00b805300260064023805b0fd9014e00b87e9002e1bd4009801900b2014400b877104aa077c521404784fa14341bd80470061014600b87d28027005c00986f500a2005c0ce800e80a3005c00987d2808f09f41bd809104c6058404a805d031226640088137038e01542c4403184c605840c489c70199005e11780170032011c13380b700a207d4382882700a61e0401881770f46002c04082290ff208c406f874080a706dc00c4047845e005c00c8383140e2074382839f0452011c03585cb0ff220844c4805300fa06540678103013a08c40c185590e81014e133805303e209fc22e8a4080a709f428684f5011a0652016c9f105b6014a00bc057017e0964032822f0032207438281e50f46005c3fc80af147a159c1a3802c80cb015c11788210e0a280406b80c5147a287c3d187f9013a0074075882705261e02029c9b306a6075c02982230101017e0b0801101d5016e00182930ee10166049846304ca266200ec01d069a0e041cd85cb1312000c3e9800314661bd200ec0190122016412c834d07020e6c2e6898d07e210cc170822f0039016601c8057845e20aa004c0091051010e02187d08037095c1c3801b03ee17a2009c1f5002501560e2808680a3099c08b404d84ce167c226810c8097074c0ae404781321e8a021c5750fad0086010876f03c21c8a010c1df004100ce0ef801a80470e1c1cd820504aa0e1c1cd846f04d2077c407401d85de205a004c575105d000e001818703ea004c00c801d001220ca00ec00303ea004c00c809304ba06240d5800100da00740118995147a08cc39e4023940e28f43fc401d803207d4009800304ba0624049899503560004036822a8007000c00c40098016018c048810b0152034a001c0e7004600741a6800303ea004c0048845045a0a2c0cf8249024208cc144400980121c52011c01d01ce281a00ec00303ea004c01980f9070e007413680230a0e095c1cd8a3d0b7604a44cd85cd04660274067898d008e24ac498803b00c626f4085816710261cf4246807480770f24022857907d212e421380fa804700cc00e800303ea004c0318a3d0b7602744de810b04da266c06785bb013a059c0118810803b00cc1c380f9000607d4009801d0a0e28f41cd85cb131216d401d80e7105a1fe40cf881d1042035c229809f009900ee0198387003a0e6c2e6898d0b96262451e82e1000612740fa801304ee03242bc856d139215c427083e9019e02740738063137a042c02187770ce61fd412d8a3500ca00fa00ec003003a20b4047882a803b00cc51e80330006018c060809704ee07d4009899b0ba215b4067809d09c226f400e803b008709e40a6824e8077008c3fd40338e0a00cc1c1839b0b9a26344958433148100ce00180330e3e097c08b872080670e1400181f50026061438386e104de011412a89e709c208b40ed80b10df9000e00c80e7000607d4009800b04be024405b810b0152034c14a40278aee01ea001c0e70005002e0c780a70109000e02c81f50026150c13e8027006601440a28933001608fc00140338a8a009c0fa801300aa150a013c1f50026150c02c80e50086151413e826100ae025c04880730212064c0c780710066009c01d805a808707d4009854300b2) (ReplayFast.packedGroup 3 0x438c400f80022092005c0010fc90026000878a800f00043db400580022152001c8590003004c0038003000a0004004834d06a21f8400c87d88013001400180170dea004c00380910006001401280090a6e002c008822d001e00b43e3400f803603e40018005004a002429b8011001609bc1c28509001e09e400e8015007e0e6c0cc80610b9500760078001003a002c012800500061f8c04580668037000c002800900160044116801d001e0e14000876d0ed20e6c04585ca802f002400580250022001400180170db21bcc01986f6802f002c011800900160094008800500061dbc00d87728013002c01280010026)) (q (ReplayFast.packedGroup 2 0x400a825f0022000c006804b000d00360f4848d028a17fc0b6819f003e072c02781bc800707a40638001002a003c0018121000e07cc0a08591002600a40608062800b003c117800b0032005c0008015000a004403f802b00110006000800c803300044df401780021d7200ac00110ad004e000883a8023) (ReplayFast.packedGroup 0 0x170032003c117800b0056003c117800b002e001400c8009001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15754 : (runProg 6 (evenMask 217) (s15754,get4 s15754 0) p15754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h40 h46 h60 h64 h72 h76 h78 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s15754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5690 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1356 u92 92),(R u113 Z2614 113),Z3856⟩,⟨⟨(R u72 Z276 72),Z6148,(R u72 Z276 72),(R u72 Z276 72)⟩,(R (R Z1630 u16 16) u64 64),(R u39 Z2807 39),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z6664,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,(R u45 Z2089 45),(R Z3050 u124 124),(R (R Z5262 u79 79) u96 96)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u45 Z2383 45),Z3542,(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1410 u92 92),(R Z2678 u124 124),(R Z4204 u79 79)⟩,⟨⟨(R u39 Z318 39),(R Z6292 u64 64),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u39 Z1770 39),Z2844,Z4588⟩,⟨⟨Z921,(R Z7157 u64 64),Z921,Z921⟩,Z2189,Z3208,(R (R (R Z5311 u60 60) u79 79) u124 124)⟩,⟨Z1111,(R u49 Z2490 49),Z3635,(R Z5538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5815 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1486 93),Z2754,Z4297⟩,⟨⟨(R u78 Z491 78),(R Z6460 u88 88),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1828,Z2942,Z4716⟩,⟨⟨Z960,(R Z7551 u64 64),Z960,Z960⟩,Z2239,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z5370 u60 60) u96 96) u124 124)⟩,⟨Z1187,Z2522,Z3733,(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5960,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1533 93),Z2779,(R (R Z4409 u60 60) u124 124)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6588,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1924,Z2999,(R Z5220 u79 79)⟩,⟨⟨Z995,(R (R Z7771 u40 40) u104 104),Z995,Z995⟩,(R u109 Z2315 109),Z3385,Z5419⟩,⟨Z1219,(R u49 Z2576 49),Z3793,(R (R Z5640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5697,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u28 Z1364 28),(R Z2649 u60 60),Z3868⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z6196 u98 98),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,(R u49 (R u1 Z1678 1) 49),Z2818,(R Z4516 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2122 109),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5274 u60 60) u79 79) u124 124)⟩,⟨(R u93 Z1070 93),(R u45 (R u39 Z2393 39) 45),Z3589,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5748 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 (R u12 Z1416 12) 28),(R u113 Z2708 113),(R Z4228 u79 79)⟩,⟨⟨(R u72 Z332 72),(R Z6404 u88 88),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1811,(R (R Z2864 u40 40) u64 64),Z4620⟩,⟨⟨Z925,(R Z7382 u64 64),Z925,Z925⟩,Z2209,(R Z3235 u64 64),Z5321⟩,⟨Z1140,(R u113 Z2507 113),Z3649,(R (R Z5556 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5851 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1492 93),Z2763,(R Z4328 u96 96)⟩,⟨⟨(R u78 Z503 78),(R Z6488 u88 88),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1852,Z2965,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z970,(R Z7617 u64 64),Z970,Z970⟩,Z2243,Z3319,(R (R Z5379 u60 60) u124 124)⟩,⟨(R Z1196 u88 88),(R u49 Z2527 49),Z3756,Z5597⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5996,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1553,Z2783,(R Z4428 u96 96)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z6608 u40 40) u104 104),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R (R Z1948 u40 40) u46 46),(R Z3023 u60 60),(R Z5226 u79 79)⟩,⟨⟨Z999,(R (R Z7798 u40 40) u104 104),Z999,Z999⟩,(R u109 Z2320 109),Z3464,Z5431⟩,⟨(R u93 Z1281 93),(R u49 Z2586 49),Z3800,(R (R Z5647 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5705 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1370 28),(R Z2653 u60 60),Z3878⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z6248 u88 88),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,(R u113 (R u65 Z1705 65) 113),Z2831,(R Z4540 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6840 u40 40) u98 98) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2151,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5295 u60 60) u79 79) u124 124)⟩,⟨(R u93 Z1083 93),(R u45 Z2398 45),Z3614,Z5522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5759,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 (R u12 Z1427 12) 28),Z2731,(R (R (R Z4244 u60 60) u79 79) u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6424,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1815,Z2877,Z4680⟩,⟨⟨Z930,(R (R Z7531 u40 40) u104 104),Z930,Z930⟩,Z2223,Z3245,Z5339⟩,⟨(R Z1145 u88 88),(R u113 Z2512 113),Z3675,(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5860 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 (R Z1499 u77 77) 93),Z2771,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u12 Z513 12),(R Z6544 u98 98),(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1865 u98 98) u104 104),Z2982,(R Z5204 u79 79)⟩,⟨⟨Z981,(R (R (R Z7733 u40 40) u98 98) u104 104),Z981,Z981⟩,(R u12 Z2260 12),Z3335,Z5388⟩,⟨Z1200,(R u49 Z2532 49),Z3762,(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6016,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1565 29),Z2787,Z4468⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z6624 u40 40) u104 104),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,(R Z1974 u104 104),Z3042,(R (R Z5236 u79 79) u96 96)⟩,⟨⟨Z1008,(R (R Z7810 u40 40) u104 104),Z1008,Z1008⟩,(R u109 (R Z2328 u77 77) 109),Z3491,(R (R Z5440 u60 60) u124 124)⟩,⟨(R u93 Z1293 93),(R u49 Z2590 49),Z3827,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5724 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1406,Z2667,Z3885⟩,⟨⟨Z292,Z6276,Z292,Z292⟩,Z1735,(R Z2838 u103 103),(R Z4548 u96 96)⟩,⟨⟨Z894,(R Z7021 u64 64),Z894,Z894⟩,Z2178,Z3195,(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124)⟩,⟨Z1099,(R (R (R Z2457 u16 16) u40 40) u46 46),Z3619,Z5531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5806,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1476 29),Z2748,Z4273⟩,⟨⟨(R u65 Z440 65),Z6440,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1821,(R u49 Z2895 49),Z4692⟩,⟨⟨Z934,(R (R Z7542 u40 40) u104 104),Z934,Z934⟩,Z2233,Z3261,Z5351⟩,⟨Z1155,(R u113 Z2516 113),Z3710,(R Z5580 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1507 29),Z2775,Z4388⟩,⟨⟨Z531,(R Z6564 u98 98),Z531,Z531⟩,(R u109 Z1905 109),Z2992,(R Z5209 u79 79)⟩,⟨⟨Z988,(R (R (R (R Z7747 u40 40) u64 64) u98 98) u104 104),Z988,Z988⟩,(R u45 Z2302 45),Z3357,(R (R Z5405 u60 60) u124 124)⟩,⟨Z1210,(R u113 Z2553 113),Z3767,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z6072 u40 40) u104 104),Z247,Z247⟩,(R u93 Z1590 93),(R u39 Z2797 39),Z4480⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6648,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u39 Z1998 39) u40 40),(R Z3046 u124 124),(R Z5246 u79 79)⟩,⟨Z1025,(R u109 Z2363 109),Z3503,(R (R Z5451 u60 60) u124 124)⟩,⟨(R u28 Z1323 28),(R u113 Z2604 113),Z3850,(R (R (R Z5660 u60 60) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5694,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1357 u92 92),(R u113 Z2615 113),Z3857⟩,⟨⟨(R u72 Z277 72),Z6156,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1659,Z2809,(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R Z746 u16 16),Z6668,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z2110 109),Z3051,(R (R Z5264 u79 79) u96 96)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u45 (R u39 Z2384 39) 45),Z3545,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5741 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1411 u92 92),(R Z2679 u124 124),(R (R Z4212 u79 79) u96 96)⟩,⟨⟨(R u39 Z320 39),(R (R Z6369 u40 40) u104 104),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1789,Z2847,Z4608⟩,⟨⟨Z922,(R (R Z7207 u40 40) u104 104),Z922,Z922⟩,Z2197,Z3209,Z5314⟩,⟨Z1127,(R u49 Z2492 49),Z3641,(R (R (R Z5539 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5839,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1488 93),Z2755,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1832,Z2946,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z962,(R (R Z7597 u40 40) u104 104),Z962,Z962⟩,Z2240,(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z5371 u96 96)⟩,⟨Z1190,(R u49 Z2523 49),Z3735,Z5594⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5968,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 (R u78 Z1534 78) 93),Z2780,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6596,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1943,Z3011,(R Z5222 u79 79)⟩,⟨⟨Z996,(R (R Z7772 u40 40) u104 104),Z996,Z996⟩,(R u109 Z2316 109),Z3427,(R Z5420 u96 96)⟩,⟨(R Z1222 u8 8),(R u49 Z2577 49),Z3794,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1367 28),(R Z2650 u60 60),Z3874⟩,⟨⟨(R u72 Z285 72),(R (R Z6204 u40 40) u104 104),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u49 (R u1 Z1679 1) 49),Z2820,(R Z4520 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6712 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2136,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5282 u60 60) u79 79) u124 124)⟩,⟨(R u93 Z1076 93),(R u45 Z2395 45),Z3591,(R (R (R Z5500 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1418 28),(R u113 Z2714 113),(R Z4232 u79 79)⟩,⟨⟨(R u72 Z380 72),(R Z6412 u98 98),(R u72 Z380 72),(R u72 Z380 72)⟩,(R Z1812 u103 103),Z2867,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z7493 u40 40) u104 104),Z926,Z926⟩,Z2211,Z3237,Z5330⟩,⟨(R Z1142 u88 88),(R u113 Z2509 113),Z3651,Z5568⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1493 93),Z2764,Z4336⟩,⟨⟨(R u78 Z504 78),(R Z6536 u98 98),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1853,(R Z2968 u60 60),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z971,(R (R (R Z7652 u40 40) u88 88) u104 104),Z971,Z971⟩,(R u12 Z2246 12),Z3325,Z5380⟩,⟨(R Z1197 u88 88),(R u49 Z2528 49),Z3758,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6000 u40 40) u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u29 Z1555 29),Z2784,(R (R Z4457 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z6612 u40 40) u104 104),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,(R (R Z1971 u98 98) u104 104),Z3037,(R (R (R Z5232 u60 60) u79 79) u124 124)⟩,⟨⟨(R u28 Z1000 28),(R (R Z7800 u40 40) u104 104),(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u109 Z2322 109),Z3465,(R Z5432 u96 96)⟩,⟨(R u93 Z1286 93),(R u49 Z2587 49),Z3811,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5706 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1380,(R Z2654 u60 60),Z3880⟩,⟨⟨(R u72 Z289 72),(R Z6256 u98 98),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1729,(R Z2834 u103 103),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6848 u40 40) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2156,Z3158,(R Z5296 u79 79)⟩,⟨Z1091,(R u109 Z2420 109),Z3615,Z5526⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5771 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 (R u12 Z1430 12) 28),Z2734,(R Z4248 u79 79)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z6428,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,(R Z1817 u103 103),(R (R Z2889 u88 88) u104 104),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z931,(R (R Z7539 u40 40) u104 104),Z931,Z931⟩,Z2224,Z3258,Z5345⟩,⟨(R Z1147 u88 88),(R u113 Z2513 113),Z3680,Z5575⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5861 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1501 29),Z2772,(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u12 Z517 12),(R Z6548 u98 98),(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1866 u98 98) u104 104),Z2989,(R (R (R Z5205 u60 60) u79 79) u124 124)⟩,⟨⟨Z982,(R (R (R Z7741 u40 40) u98 98) u104 104),Z982,Z982⟩,Z2270,Z3339,Z5399⟩,⟨Z1203,(R u113 Z2549 113),Z3763,(R (R (R Z5605 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6020,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1567 29),(R u39 Z2790 39),(R Z4469 u96 96)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,(R (R Z1976 u98 98) u104 104),Z3043,(R Z5243 u79 79)⟩,⟨⟨(R u28 Z1009 28),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 Z2360 109),Z3498,Z5441⟩,⟨(R u93 Z1299 93),(R u49 Z2591 49),Z3829,(R Z5654 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5732 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1407 u92 92),Z2673,(R Z3930 u96 96)⟩,⟨⟨(R u78 Z293 78),Z6280,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1736,(R Z2839 u103 103),(R Z4552 u96 96)⟩,⟨⟨Z906,(R (R Z7087 u40 40) u104 104),Z906,Z906⟩,(R Z2183 u98 98),Z3201,(R (R Z5306 u79 79) u112 112)⟩,⟨Z1107,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3620,(R Z5533 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1483 29),Z2749,Z4277⟩,⟨⟨(R Z455 u77 77),Z6444,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1822,(R u49 Z2907 49),(R (R (R Z4699 u60 60) u112 112) u124 124)⟩,⟨⟨Z957,(R (R Z7543 u40 40) u104 104),Z957,Z957⟩,Z2235,Z3263,Z5353⟩,⟨Z1167,(R u113 Z2518 113),Z3716,(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5872 u60 60) u124 124),Z139,Z139⟩,(R u29 Z1509 29),Z2776,Z4396⟩,⟨⟨Z538,(R (R Z6572 u40 40) u104 104),Z538,Z538⟩,(R u109 Z1906 109),(R Z2993 u124 124),(R (R Z5211 u79 79) u96 96)⟩,⟨⟨Z989,(R (R Z7753 u64 64) u98 98),Z989,Z989⟩,(R (R u45 Z2312 45) u46 46),Z3359,Z5406⟩,⟨Z1212,(R u113 Z2555 113),Z3771,(R (R Z5622 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z6120,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,(R u93 Z1592 93),(R u39 Z2801 39),Z4488⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z6649 u64 64),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,(R (R u39 Z2001 39) u40 40),(R Z3047 u124 124),(R (R (R Z5255 u60 60) u79 79) u124 124)⟩,⟨Z1031,(R u109 (R u78 Z2364 78) 109),Z3505,(R Z5457 u96 96)⟩,⟨Z1353,(R u113 Z2605 113),Z3852,(R Z5661 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5695 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1359 u92 92),(R u113 Z2617 113),Z3861⟩,⟨⟨(R u78 Z282 78),Z6164,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u49 (R u1 Z1669 1) 49),Z2815,Z4508⟩,⟨⟨(R Z747 u16 16),Z6676,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2116 109),Z3105,(R (R (R (R Z5265 u60 60) u79 79) u96 96) u124 124)⟩,⟨(R u29 Z1044 29),(R u45 Z2385 45),Z3547,(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1412,(R Z2680 u124 124),(R Z4216 u79 79)⟩,⟨⟨(R Z321 u8 8),(R (R Z6371 u40 40) u104 104),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1799,Z2853,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z923,(R (R Z7312 u40 40) u104 104),Z923,Z923⟩,Z2199,Z3211,Z5318⟩,⟨Z1128,(R u49 Z2505 49),Z3642,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5840 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1489 93),Z2756,(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z495,(R Z6468 u88 88),Z495,Z495⟩,Z1833,Z2952,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z967,(R (R Z7605 u40 40) u104 104),Z967,Z967⟩,Z2241,(R (R (R Z3316 u96 96) u112 112) u124 124),Z5373⟩,⟨Z1193,(R u49 Z2524 49),Z3737,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5980,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u93 Z1535 93),Z2781,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z6600 u64 64),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R (R Z1945 u40 40) u46 46),Z3018,(R Z5223 u79 79)⟩,⟨⟨(R u28 Z997 28),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u28 Z997 28),(R u28 Z997 28)⟩,(R u109 Z2318 109),Z3460,Z5425⟩,⟨(R Z1224 u8 8),(R u49 Z2578 49),Z3795,(R (R (R Z5644 u60 60) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5701 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1368 28),Z2651,Z3875⟩,⟨⟨(R u72 Z286 72),Z6212,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u113 (R u65 Z1701 65) 113),Z2822,(R Z4528 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6755,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2145,(R u109 (R u93 Z3147 93) 109),(R Z5284 u79 79)⟩,⟨(R u93 Z1077 93),(R u45 (R u39 Z2396 39) 45),Z3595,(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 (R u12 Z1419 12) 28),(R u113 Z2719 113),(R (R (R Z4242 u60 60) u79 79) u124 124)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6416,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R Z1813 u103 103),Z2868,(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z927,(R (R (R Z7504 u40 40) u88 88) u104 104),Z927,Z927⟩,Z2212,Z3242,Z5334⟩,⟨(R Z1143 u88 88),(R u113 Z2510 113),Z3671,(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5857 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1495 93),Z2768,Z4348⟩,⟨⟨(R Z509 u76 76),(R (R (R Z6537 u40 40) u98 98) u104 104),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1854,Z2978,(R Z5194 u79 79)⟩,⟨⟨Z979,(R (R (R Z7660 u40 40) u88 88) u104 104),Z979,Z979⟩,(R u12 Z2249 12),Z3331,Z5383⟩,⟨(R Z1198 u88 88),(R u49 Z2530 49),Z3759,(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6004,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1556 29),Z2785,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z6616 u40 40) u104 104),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,(R (R Z1972 u98 98) u104 104),Z3038,(R Z5233 u79 79)⟩,⟨⟨(R u28 Z1006 28),(R (R Z7801 u40 40) u104 104),(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u109 Z2323 109),Z3467,Z5437⟩,⟨(R u93 Z1287 93),(R u49 Z2588 49),Z3823,(R (R Z5650 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1400,Z2660,Z3881⟩,⟨⟨(R u78 Z290 78),(R (R Z6264 u40 40) u104 104),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1730,(R Z2836 u103 103),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6856 u40 40) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2159 u46 46),(R (R Z3181 u46 46) u64 64),(R (R (R Z5300 u60 60) u79 79) u124 124)⟩,⟨Z1095,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3617,Z5528⟩⟩,⟨⟨⟨Z88,Z5800,Z88,Z88⟩,(R u29 Z1468 29),Z2742,(R Z4252 u79 79)⟩,⟨⟨Z406,Z6432,Z406,Z406⟩,Z1818,(R (R Z2890 u88 88) u104 104),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z932,(R (R Z7540 u40 40) u104 104),Z932,Z932⟩,Z2225,Z3259,Z5348⟩,⟨Z1148,(R u113 Z2514 113),Z3684,Z5576⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5863 u60 60) u112 112) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1502 29),Z2773,Z4364⟩,⟨⟨(R u12 Z518 12),(R Z6556 u98 98),(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1867 u98 98) u104 104),Z2990,(R Z5206 u79 79)⟩,⟨⟨Z985,(R (R (R Z7742 u40 40) u98 98) u104 104),Z985,Z985⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3351,(R (R Z5400 u60 60) u124 124)⟩,⟨Z1205,(R u113 Z2550 113),Z3764,(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6024,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1568 29),(R u39 Z2795 39),(R Z4472 u96 96)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z6632,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,(R u39 Z1990 39),Z3044,(R (R (R Z5244 u60 60) u79 79) u124 124)⟩,⟨⟨Z1018,(R (R (R Z7814 u40 40) u64 64) u104 104),Z1018,Z1018⟩,(R u109 Z2361 109),Z3500,Z5442⟩,⟨Z1307,(R u113 Z2602 113),Z3830,(R Z5656 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1408 u92 92),(R Z2675 u124 124),(R (R Z3962 u60 60) u124 124)⟩,⟨⟨Z300,Z6284,Z300,Z300⟩,Z1737,Z2840,Z4568⟩,⟨⟨Z907,(R (R (R Z7129 u40 40) u98 98) u104 104),Z907,Z907⟩,(R Z2184 u98 98),Z3206,(R (R (R Z5307 u60 60) u79 79) u124 124)⟩,⟨Z1108,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3632,(R Z5535 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5810 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1484 93),Z2750,Z4280⟩,⟨⟨Z459,(R Z6448 u64 64),Z459,Z459⟩,Z1826,(R u113 Z2921 113),(R (R (R Z4700 u60 60) u112 112) u124 124)⟩,⟨⟨Z958,(R (R Z7544 u40 40) u104 104),Z958,Z958⟩,Z2236,Z3292,(R (R Z5360 u60 60) u124 124)⟩,⟨Z1172,(R u113 Z2519 113),Z3719,(R (R Z5584 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5886,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u93 Z1531 93),Z2777,Z4400⟩,⟨⟨Z554,Z6576,Z554,Z554⟩,(R u109 Z1917 109),(R Z2994 u124 124),(R Z5218 u79 79)⟩,⟨⟨Z990,(R (R Z7769 u40 40) u104 104),Z990,Z990⟩,(R u109 Z2313 109),Z3373,(R (R (R Z5409 u60 60) u112 112) u124 124)⟩,⟨Z1214,(R u113 Z2557 113),Z3773,(R (R Z5635 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6136,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1594 93),(R u39 Z2803 39),(R (R Z4501 u60 60) u124 124)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z6656,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z2083,(R Z3048 u124 124),(R Z5256 u79 79)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u109 (R u78 Z2365 78) 109),Z3506,(R Z5458 u96 96)⟩,⟨(R Z1354 u92 92),(R u113 Z2612 113),Z3854,(R (R Z5669 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5696,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1360,Z2628,Z3866⟩,⟨⟨Z283,Z6172,Z283,Z283⟩,(R u49 (R u1 Z1675 1) 49),Z2817,Z4512⟩,⟨⟨(R Z748 u16 16),Z6680,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z2121 109),(R u45 (R u29 Z3115 29) 45),(R (R Z5266 u79 79) u96 96)⟩,⟨Z1065,(R u45 Z2386 45),Z3550,(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z1414 28),(R u49 Z2682 49),(R Z4220 u79 79)⟩,⟨⟨(R u72 Z329 72),(R (R Z6372 u40 40) u104 104),(R u72 Z329 72),(R u72 Z329 72)⟩,Z1800,(R (R Z2861 u40 40) u64 64),Z4616⟩,⟨⟨Z924,Z7365,Z924,Z924⟩,Z2203,(R Z3234 u64 64),Z5320⟩,⟨Z1139,(R u113 Z2506 113),Z3644,(R Z5541 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5841,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1490 93),Z2762,Z4312⟩,⟨⟨(R u78 Z502 78),(R Z6472 u88 88),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1834,Z2953,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z968,Z7615,Z968,Z968⟩,Z2242,Z3318,Z5375⟩,⟨(R Z1195 u88 88),(R u49 Z2525 49),Z3739,Z5596⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5992 u98 98),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u93 (R u78 Z1536 78) 93),Z2782,Z4420⟩,⟨⟨(R Z562 u76 76),(R (R Z6604 u40 40) u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1946 u40 40) u46 46),(R Z3021 u60 60),(R (R Z5224 u79 79) u96 96)⟩,⟨⟨(R u28 Z998 28),(R (R Z7797 u40 40) u104 104),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2319 109),Z3462,(R (R Z5428 u60 60) u124 124)⟩,⟨Z1254,(R u49 Z2579 49),Z3799,(R Z5646 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5702 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1369 28),(R Z2652 u60 60),Z3876⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z6244,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,(R u113 (R u65 Z1704 65) 113),Z2828,(R Z4532 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6798 u40 40) u104 104),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2150,(R u109 (R u93 Z3150 93) 109),(R Z5294 u79 79)⟩,⟨(R u93 Z1082 93),(R u45 (R u39 Z2397 39) 45),Z3613,(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5752 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 (R u12 Z1425 12) 28),(R u113 Z2720 113),(R (R (R Z4243 u60 60) u79 79) u124 124)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6420 u40 40) u104 104),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R Z1814 u103 103),Z2871,Z4672⟩,⟨⟨Z928,(R (R (R Z7523 u40 40) u98 98) u104 104),Z928,Z928⟩,Z2221,Z3243,(R (R Z5337 u60 60) u124 124)⟩,⟨(R Z1144 u88 88),(R u113 Z2511 113),Z3672,Z5573⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1497 93),Z2769,Z4356⟩,⟨⟨Z512,(R (R (R Z6540 u40 40) u98 98) u104 104),Z512,Z512⟩,Z1864,Z2979,(R Z5196 u79 79)⟩,⟨⟨Z980,(R (R Z7672 u64 64) u88 88),Z980,Z980⟩,(R u12 Z2255 12),Z3333,(R (R Z5387 u60 60) u124 124)⟩,⟨(R Z1199 u88 88),(R u49 Z2531 49),Z3761,(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6012,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1557 29),Z2786,(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R u12 Z574 12),(R (R Z6620 u40 40) u104 104),(R u12 Z574 12),(R u12 Z574 12)⟩,(R (R Z1973 u98 98) u104 104),Z3041,(R Z5234 u79 79)⟩,⟨⟨(R u28 Z1007 28),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u109 Z2325 109),Z3488,Z5439⟩,⟨(R u93 Z1292 93),(R u49 Z2589 49),Z3825,(R (R Z5651 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1402,Z2661,Z3882⟩,⟨⟨(R u78 Z291 78),Z6272,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1733,(R Z2837 u103 103),(R (R (R Z4544 u60 60) u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6951 u40 40) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2162 u46 46),(R (R Z3182 u46 46) u64 64),(R Z5301 u79 79)⟩,⟨Z1098,(R (R (R Z2456 u40 40) u46 46) u64 64),Z3618,(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5804 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1471 29),Z2743,Z4253⟩,⟨⟨(R u65 Z434 65),Z6436,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1820,Z2893,Z4688⟩,⟨⟨Z933,(R (R Z7541 u40 40) u104 104),Z933,Z933⟩,Z2230,Z3260,(R (R Z5349 u60 60) u124 124)⟩,⟨Z1154,(R u113 Z2515 113),Z3708,(R (R (R Z5578 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1504 29),Z2774,(R Z4380 u96 96)⟩,⟨⟨(R u12 Z519 12),(R Z6560 u98 98),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u45 (R u39 Z1873 39) 45),Z2991,(R Z5208 u79 79)⟩,⟨⟨Z986,(R (R (R Z7744 u40 40) u98 98) u104 104),Z986,Z986⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3352,Z5401⟩,⟨Z1206,(R u113 Z2552 113),Z3765,(R Z5607 u96 96)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6040,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1569 29),Z2796,Z4476⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z6640,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,(R u39 Z1996 39),Z3045,(R Z5245 u79 79)⟩,⟨⟨Z1019,(R Z7826 u64 64),Z1019,Z1019⟩,(R u109 (R u78 Z2362 78) 109),Z3501,(R Z5443 u96 96)⟩,⟨(R u28 Z1322 28),(R u113 Z2603 113),Z3843,(R Z5657 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5736 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1409 u92 92),(R Z2676 u124 124),(R Z4192 u79 79)⟩,⟨⟨(R u39 Z315 39),Z6288,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1765,Z2841,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z920,(R (R Z7145 u40 40) u104 104),Z920,Z920⟩,(R Z2187 u98 98),Z3207,(R (R (R Z5310 u60 60) u79 79) u124 124)⟩,⟨Z1109,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3633,(R Z5536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5811 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1485 93),Z2753,Z4288⟩,⟨⟨(R u12 Z475 12),(R (R Z6456 u88 88) u98 98),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1827,(R u113 Z2933 113),(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z959,(R (R (R Z7545 u40 40) u64 64) u104 104),Z959,Z959⟩,Z2238,(R (R Z3311 u112 112) u124 124),Z5361⟩,⟨Z1186,(R u113 Z2521 113),Z3724,(R (R Z5585 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5942,(R u72 Z173 72),(R u72 Z173 72)⟩,(R u93 (R u78 Z1532 78) 93),Z2778,Z4408⟩,⟨⟨Z558,Z6580,Z558,Z558⟩,(R Z1920 u103 103),(R Z2996 u124 124),(R (R (R Z5219 u60 60) u79 79) u124 124)⟩,⟨⟨(R u28 Z994 28),(R (R Z7770 u40 40) u104 104),(R u28 Z994 28),(R u28 Z994 28)⟩,(R u109 Z2314 109),Z3375,(R (R Z5415 u60 60) u124 124)⟩,⟨Z1216,Z2575,Z3774,Z5636⟩⟩,⟨⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z6140 u40 40) u104 104),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,(R u28 Z1617 28),(R u39 Z2804 39),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6660,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,(R u45 Z2084 45),(R Z3049 u124 124),(R (R Z5261 u79 79) u96 96)⟩,⟨(R (R Z1037 u88 88) u92 92),Z2382,Z3519,(R Z5460 u96 96)⟩,⟨(R Z1355 u92 92),(R u113 Z2613 113),Z3855,(R (R Z5677 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15754 ok15754)
