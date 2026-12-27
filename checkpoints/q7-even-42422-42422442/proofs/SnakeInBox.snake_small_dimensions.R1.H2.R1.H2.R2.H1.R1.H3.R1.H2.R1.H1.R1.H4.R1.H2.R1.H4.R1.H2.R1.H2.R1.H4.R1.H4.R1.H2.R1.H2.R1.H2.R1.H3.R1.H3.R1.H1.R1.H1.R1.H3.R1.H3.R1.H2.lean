import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20017 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1143993478645809168) (lf 286725) (lf 286725)) (node (lf 11611234443) (lf 1044920335097200652) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 135253218738246) (lf 44535388921925) (lf 44535388921925)) (lf 3375389)) (node (node (lf 5033287691) (lf 100066161770526) (lf 5033287691) (lf 5033287691)) (node (lf 3288702993) (lf 891802896575283236) (lf 3288702993) (lf 3288702993)) (node (lf 8523603999) (lf 9076843033735778336848) (lf 8523603999) (lf 8523603999)) (lf 3408215)) (node (node (lf 97316510998665) (lf 864786792409727022) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653868811560468630) (lf 140754334302278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266164902) (lf 810733699330375708)) (node (node (lf 10551960982613777399830) (lf 139650862661696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 114358739402766) (lf 8523341871) (lf 8523341871)) (lf 17249001705) (lf 1597516))) (node (node (node (lf 1335443) (lf 9371720694350722990108) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 10403086356) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074081079438) (lf 8560036937906308562980) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3375405)) (node (node (lf 95118293049483) (lf 6715398563727063498796) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 1044926383417786406) (lf 12148170899) (lf 12148170899)) (lf 1892581) (lf 3309923)) (node (node (lf 46732801187861) (lf 139649654702126) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 6493893499862860808200) (lf 516157) (lf 516157)) (lf 13429720636300764741676) (lf 86867056287774)) (node (node (lf 1466531) (lf 786516) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 9003056024455457079316) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 2089211) (lf 17047249022))) (node (node (node (lf 11074117765) (lf 864776895462899740) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349391) (lf 1130533258909286422) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531270608053633044) (lf 8707691956389057855526) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506491)) (node (node (lf 96216999387275) (lf 864785691555921964) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 1130531061630828592) (lf 134702322458773) (lf 134702322458773)) (lf 7315726437) (lf 3342703)) (node (node (lf 10671546515) (lf 864791189650931766) (lf 10671546515) (lf 10671546515)) (node (lf 1466539) (lf 6494001586253917896712) (lf 1466539) (lf 1466539)) (lf 1990771) (lf 95668451147822)) (node (node (lf 127005875364007) (lf 1130494775062216712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 129753378816036) (lf 1614019) (lf 1614019)) (lf 9408965512754617893054) (lf 774698306382430224))) (node (node (node (lf 11208302727) (lf 1144000075715493916) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 16846028880) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827019) (lf 1153035865627951152) (lf 1827019) (lf 1827019)) (lf 3260743)) (node (node (lf 44531361898509) (lf 94564443144236) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 140754334187576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449944167) (lf 3383707)) (node (node (lf 237595) (lf 139650191573046) (lf 237595) (lf 237595)) (node (lf 499741) (lf 7674728314962298044424) (lf 499741) (lf 499741)) (lf 2023543) (lf 12215148598)) (node (node (lf 3825606693) (lf 1130538755527983112) (lf 3825606693) (lf 3825606693)) (node (lf 12027736542807803314182) (lf 17181311024) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3547567) (lf 819734302119346192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 711654508132024348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1098963530625744908) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 135253889826896) (lf 59928820162573) (lf 59928820162573)) (lf 3490077)) (node (node (lf 7453250302387237781643) (lf 105563719991326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526737) (lf 1130533259848810532) (lf 97318524526737) (lf 97318524526737)) (lf 193520556818512) (lf 3391835)) (node (node (lf 792713258540826760) (lf 95663149383726) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362543159) (lf 1130533264412213352) (lf 4362543159) (lf 4362543159)) (lf 15638249700) (lf 85768349966364)) (node (node (lf 999886538786652302) (lf 704584) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1153022669206519822) (lf 12953575583) (lf 12953575583)) (lf 16577798329) (lf 1597524))) (node (node (node (lf 872488965) (lf 783712102706954268) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1044920335634071572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8560081973902582349860) (lf 1712209) (lf 1712209)) (lf 3359023)) (node (node (lf 95118293049477) (lf 783720899605282860) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1098969578946330662) (lf 1482805) (lf 1482805)) (lf 1876131) (lf 3228009)) (node (node (lf 99516339626131) (lf 864790090273521716) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 90169080578056) (lf 516123) (lf 516123)) (lf 15906717868) (lf 810742501865848876)) (node (node (lf 88255274414894044026257412) (lf 17046683734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 127553416003606) (lf 141300197728433) (lf 141300197728433)) (lf 25502318652) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 9371810766343270563868) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 11141341222) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672326) (lf 1153035864956862502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440961)) (node (node (lf 96217938927759) (lf 105564659515436) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1130538758212337712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315693637) (lf 3309943)) (node (node (lf 12282159239) (lf 100061330079798) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 1153012773199069192) (lf 2056363) (lf 2056363)) (lf 16577880243) (lf 13087653934)) (node (node (lf 1035927981061849222) (lf 1130504670667014152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 101166210285606) (lf 1613893) (lf 1613893)) (lf 3187075) (lf 7084333429808762830864))) (node (node (node (lf 13355835527) (lf 7084324430306089467934) (lf 13355835527) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 16846258284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056403) (lf 7305793459875714990136) (lf 2056403) (lf 2056403)) (lf 3293515)) (node (node (lf 26939175837705) (lf 1144008871808598060) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 1130517868833275972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7986864231) (lf 3539327)) (node (node (lf 1269907) (lf 12885491776) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 107761535320076) (lf 12685058221) (lf 12685058221)) (lf 13798732086116386390070) (lf 107215269396544)) (node (node (lf 7046897701) (lf 1130484879725854732) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 127555697705016) (lf 44535120453701) (lf 44535120453701)) (lf 3211535) (lf 864770298930003984)))) (node (node (node (node (lf 1335429) (lf 6641602571436743295004) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 1130494775464869902) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124496039062568972) (lf 17181769832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3440927)) (node (node (lf 42333143965709) (lf 86867861733406) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318457409680) (lf 792724804284579878) (lf 97318457409680) (lf 97318457409680)) (lf 843877) (lf 3408225)) (node (node (lf 936845489248239752) (lf 95663954755630) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416639157) (lf 1130538761970434152) (lf 12416639157) (lf 12416639157)) (lf 16040960235) (lf 1144021518205829148)) (node (node (lf 1335331) (lf 139646433132620) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 114359142055956) (lf 17114325175) (lf 17114325175)) (lf 2007273) (lf 1597526))) (node (node (node (lf 1409392645) (lf 9371729701549977747484) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 140754333892628) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 6789194543922755797030) (lf 53331750363153) (lf 53331750363153)) (lf 3424565)) (node (node (lf 774704907278172292) (lf 810742496564248620) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 828759098861748272) (lf 64325255864341) (lf 64325255864341)) (lf 1892515) (lf 3244397)) (node (node (lf 99516339626117) (lf 12080185396) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 107761266884616) (lf 1548467) (lf 1548467)) (lf 69826438291503) (lf 94568939356204)) (node (node (lf 1026919682631049378) (lf 1130480481410842632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 1153018271696814102) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826975227999) (lf 711647911062257680))) (node (node (node (lf 2617319431) (lf 85768350040092) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 12349300792) (lf 97318524510375) (lf 97318524510375)) (node (lf 680011) (lf 8707691961886615994416) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 10671480971) (lf 11543314476) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796951) (lf 1130512370469748792) (lf 31339772796951) (lf 31339772796951)) (lf 15638241477) (lf 3375485)) (node (node (lf 10134659209) (lf 100062001201206) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 8560081958509419560968) (lf 4362575917) (lf 4362575917)) (lf 7852679221) (lf 98966985949236)) (node (node (lf 2617548809) (lf 1130512367248523272) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 135251071254566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3260675) (lf 95667175669776))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 16510050422) (lf 1450033) (lf 1450033)) (node (lf 9224371956932425629850) (lf 8560226100085774745656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490125)) (node (node (lf 10035244958226898321416) (lf 98967723868206) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669479) (lf 1071964473856475204) (lf 135802102669479) (lf 135802102669479)) (lf 16040927463) (lf 79171280199696)) (node (node (lf 1279055281468424212) (lf 12885524544) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592311) (lf 134149814779916) (lf 4362592311) (lf 4362592311)) (lf 17114783927) (lf 1597512)) (node (node (lf 7046832137) (lf 1130494775330652172) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 3408145) (lf 79171280273424)))) (node (node (node (node (lf 1597575) (lf 774704903452196892) (lf 1597575) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 1044920335231418382) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040730767) (lf 17181868148) (lf 16040730767) (lf 16040730767)) (lf 3326247)) (node (node (lf 42334217805837) (lf 1144001175227121694) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 882796796832153638) (lf 1466419) (lf 1466419)) (lf 843811) (lf 3539297)) (node (node (lf 7748434236364146507923) (lf 11677646894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 140754334613612) (lf 12953526453) (lf 12953526453)) (lf 7315742797) (lf 810734798842003486)) (node (node (lf 417827) (lf 139646433230924) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 9002749779680795328532) (lf 1581121) (lf 1581121)) (lf 17248886969) (lf 786499))) (node (node (node (lf 10000343173) (lf 7084369465202851627036) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 792718756635082774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309182611) (lf 9076590809066900946982) (lf 16309182611) (lf 16309182611)) (lf 3473719)) (node (node (lf 25840603766799) (lf 7084369473998944649260) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 891809493645049904) (lf 101716973740197) (lf 101716973740197)) (lf 1990851) (lf 3211631)) (node (node (lf 47830836371463) (lf 12080300084) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 135249057988616) (lf 1564851) (lf 1564851)) (lf 17114718439) (lf 94564442988588)) (node (node (lf 3691372583) (lf 10402988040) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 101166076067876) (lf 565315) (lf 565315)) (lf 9445881521099734106334) (lf 6420241635954756255760))) (node (node (node (lf 4764917767) (lf 10469670940) (lf 4764917767) (lf 4764917767)) (node (lf 131404458762415) (lf 16845930564) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810635) (lf 8560172052492199690288) (lf 1810635) (lf 1810635)) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 94563772039212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 1130531062167699512) (lf 65424767508503) (lf 65424767508503)) (lf 16443547845) (lf 3473789)) (node (node (lf 12416360585) (lf 1144014369366638646) (lf 12416360585) (lf 12416360585)) (node (lf 4094074909) (lf 7305739390291907379208) (lf 4094074909) (lf 4094074909)) (lf 13724904574675183108148) (lf 13087703092)) (node (node (lf 7046832167) (lf 1130531058946473992) (lf 7046832167) (lf 7046832167)) (node (lf 125357547602052) (lf 108863462883376) (lf 125357547602052) (lf 125357547602052)) (lf 3416479) (lf 810727104206766096))) (node (node (node (lf 9731907717) (lf 810734800788160542) (lf 9731907717) (lf 9731907717)) (node (lf 4362477615) (lf 747687708499165220) (lf 4362477615) (lf 4362477615)) (node (lf 8523620447) (lf 8560226106682844512324) (lf 8523620447) (lf 8523620447)) (lf 3375445)) (node (node (lf 97316511015053) (lf 100067235512366) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 1130531063107223622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911015) (lf 13087408144)) (node (node (lf 990878240020267148) (lf 1144019866924777536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 8559964868217642598414) (lf 4228309039) (lf 4228309039)) (lf 1144050111280365750) (lf 13087014988)) (node (node (lf 1400875) (lf 882790748511567884) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 135253084520516) (lf 7181279307) (lf 7181279307)) (lf 3211543) (lf 9664364560))))) (node (node (node (node (node (lf 286727) (lf 139647641436176) (lf 286727) (lf 286727)) (node (lf 15772000427) (lf 1130531059214909452) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 17181491270) (lf 59928551710733) (lf 59928551710733)) (lf 3391773)) (node (node (lf 9597722763) (lf 864777995511398430) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 1130512369127571492) (lf 35737416605713) (lf 35737416605713)) (node (lf 2089183) (lf 1153049061915164752) (lf 2089183) (lf 2089183)) (lf 3424599)) (node (node (lf 114908697043081) (lf 105564793733166) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 1044949473161969744) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 819740898585133084)) (node (node (lf 10551960982613777399822) (lf 5637767240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 135249460641806) (lf 8523341855) (lf 8523341855)) (lf 2105591) (lf 139651063988300))) (node (node (node (lf 1597587) (lf 6641611578635998052380) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 747682760227078164) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159822) (lf 8707610890496253411364) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3391789)) (node (node (lf 86321394720901) (lf 7084333445201925619756) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 1130531060959739942) (lf 16308936883) (lf 16308936883)) (lf 1925349) (lf 3342691)) (node (node (lf 10182981059645083369476) (lf 819754094670823476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 6789041405042750504968) (lf 499755) (lf 499755)) (lf 15906717924) (lf 86867861594142)) (node (node (lf 1351717) (lf 17046683732) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 1153055654958497812) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2056435) (lf 6420169578360718196752))) (node (node (node (lf 13221601413) (lf 864776895999770652) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 140754333909014) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685304852) (lf 9002839861568947552294) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3350935)) (node (node (lf 9731956875) (lf 864785692092792876) (lf 9731956875) (lf 9731956875)) (node (lf 6936804533563976614036) (lf 1062946279485440048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852597349) (lf 3482023)) (node (node (lf 12282159251) (lf 864791189785149494) (lf 12282159251) (lf 12282159251)) (node (lf 1466523) (lf 6789149491433807593480) (lf 1466523) (lf 1466523)) (lf 7986913395) (lf 95663954616366)) (node (node (lf 819750800901554310) (lf 792718755695558664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 135250937036836) (lf 1630403) (lf 1630403)) (lf 17249067201) (lf 774698307187736592))) (node (node (node (lf 13355786375) (lf 10469769244) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 15570526312) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056415) (lf 1153049059767681072) (lf 2056415) (lf 2056415)) (lf 3293511)) (node (node (lf 26939175854089) (lf 11543429164) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 891820488761327684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986815079) (lf 3408255)) (node (node (lf 253979) (lf 105558217130048) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 7674737322161552801800) (lf 12953559221) (lf 12953559221)) (lf 69826975260759) (lf 13087719478)) (node (node (lf 3288637449) (lf 140747891343368) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821732469624815622) (lf 107764488110136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3178761) (lf 819734302656217104)))) (node (node (node (node (lf 1106053) (lf 711654509474201628) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 140747891376140) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 17181573200) (lf 59928551661581) (lf 59928551661581)) (lf 3522845)) (node (node (lf 1155085) (lf 10603790366) (lf 1155085) (lf 1155085)) (node (lf 106114751783057) (lf 1071946881670430756) (lf 106114751783057) (lf 106114751783057)) (lf 23623114846) (lf 3440987)) (node (node (lf 936828446616682632) (lf 95663954690094) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 1071984265065775208) (lf 4362543157) (lf 4362543157)) (lf 7449976939) (lf 10940022812)) (node (node (lf 999903581552459926) (lf 786504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 1153035863346249742) (lf 17114341567) (lf 17114341567)) (lf 2023609) (lf 139646433132611))) (node (node (node (lf 1409359877) (lf 783712102841171996) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 1130531059751780372) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 8560118002699601379364) (lf 53331750395977) (lf 53331750395977)) (lf 3457327)) (node (node (lf 702640716170477700) (lf 95669054717996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579221) (lf 1130537658029604902) (lf 31339638579221) (lf 31339638579221)) (lf 1925351) (lf 3309929)) (node (node (lf 10537312389) (lf 864790090944610356) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 91268592222216) (lf 417835) (lf 417835)) (lf 15906668716) (lf 810742495423397932)) (node (node (lf 99517413499013) (lf 17046683744) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695665) (lf 6494001593950499291158) (lf 141300197695665) (lf 141300197695665)) (lf 25502253116) (lf 9371648630159615164432))) (node (node (node (lf 1105927) (lf 85768350007324) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 16845684774) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12617996332616565440534) (lf 1153051258119880742) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3473729)) (node (node (lf 10671497359) (lf 9371810775139363586092) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 140749300785200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852564549) (lf 3449251)) (node (node (lf 100615985488019) (lf 100062001168438) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 6789194527430081380360) (lf 2056347) (lf 2056347)) (lf 9224480056519836713138) (lf 819754099167117364)) (node (node (lf 8486322024707295297670) (lf 882790748243132424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 107763280150566) (lf 46734412161093) (lf 46734412161093)) (lf 3195139) (lf 783705505100316688))) (node (node (node (lf 11208417415) (lf 774706002426953758) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 15973179502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728667) (lf 7674728341350577111096) (lf 1728667) (lf 1728667)) (lf 3375437)) (node (node (lf 44531361882121) (lf 139649520484396) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 1044942876092203076) (lf 101717107957927) (lf 101717107957927)) (lf 7449927751) (lf 10939433027)) (node (node (lf 1269899) (lf 105558754033728) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 114358605185036) (lf 12685058205) (lf 12685058205)) (lf 17114783987) (lf 12885426211)) (node (node (lf 7046733833) (lf 10403020812) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 129754720993336) (lf 57729259987013) (lf 57729259987013)) (lf 3244303) (lf 864770299735310352)))) (node (node (node (node (lf 1597573) (lf 6715389547731715719196) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1130500273023090702) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 135255768875116) (lf 16040730823) (lf 16040730823)) (lf 3473695)) (node (node (lf 42334217707533) (lf 10603888670) (lf 42334217707533) (lf 42334217707533)) (node (lf 864788446912544912) (lf 1130500274633703462) (lf 864788446912544912) (lf 864788446912544912)) (lf 827459) (lf 3473761)) (node (node (lf 1204243) (lf 11677630510) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 140754334580840) (lf 12953526455) (lf 12953526455)) (lf 16040943787) (lf 774706001822973982)) (node (node (lf 303139) (lf 6443155532) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 127553281785876) (lf 12819226783) (lf 12819226783)) (lf 16443580601) (lf 139651063988310))) (node (node (node (lf 4630618117) (lf 810733699934355484) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 16845553686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010118275088) (lf 7674638259462424887334) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3359031)) (node (node (lf 774704907479523460) (lf 810742496698466348) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64324987297813) (lf 1130504673351368752) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3309933)) (node (node (lf 810733704834072708) (lf 98962489573428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 108860778528776) (lf 1548459) (lf 1548459)) (lf 1648378493627318318) (lf 107213927055404)) (node (node (lf 1026915284114751620) (lf 1130481580922486792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151792) (lf 1153022669743390742) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 69826975227967) (lf 711647911599128592))) (node (node (node (lf 4764803079) (lf 10469605404) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 16845832248) (lf 105015240155303) (lf 105015240155303)) (node (lf 1558297153620230170) (lf 9076626843361478115376) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3195205)) (node (node (lf 96217938911367) (lf 94563637755948) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508531) (lf 936849887965347896) (lf 65424767508531) (lf 65424767508531)) (lf 15638241445) (lf 3391869)) (node (node (lf 12416376981) (lf 12214435894) (lf 12416376981) (lf 12416376981)) (node (lf 4362575901) (lf 8707655911099364409352) (lf 4362575901) (lf 4362575901)) (lf 7852564565) (lf 98966986031156)) (node (node (lf 7046750245) (lf 936833943771676680) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 17181229094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3293443) (lf 9371729694952907980816))) (node (node (node (lf 4899086345) (lf 7084360459103108497438) (lf 4899086345) (lf 4899086345)) (node (lf 3288719405) (lf 16846340214) (lf 3288719405) (lf 3288719405)) (node (lf 1810588) (lf 1153035866164822072) (lf 1810588) (lf 1810588)) (lf 3178833)) (node (node (lf 10035389090457605750796) (lf 9371756733043346669614) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669463) (lf 1130537660042870852) (lf 135802102669463) (lf 135802102669463)) (lf 15638257863) (lf 107212048171024)) (node (node (lf 1279055281468424204) (lf 1144019866924712000) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592303) (lf 135249326424076) (lf 4362592303) (lf 4362592303)) (lf 16577781943) (lf 5637767235)) (node (node (lf 7046897673) (lf 792718755963994124) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874309) (lf 114362363281476) (lf 57729796874309) (lf 57729796874309)) (lf 3457297) (lf 9664299024)))) (node (node (node (node (lf 1204363) (lf 774704903586414620) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1130531059349127182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 17181884534) (lf 16040648847) (lf 16040648847)) (lf 3457321)) (node (node (lf 81000834017446539126980612) (lf 10603986974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1130511269750145062) (lf 3691421747) (lf 3691421747)) (lf 876611) (lf 3162467)) (node (node (lf 1220629) (lf 1144009971320143918) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 140754334629998) (lf 12953526453) (lf 12953526453)) (lf 7315693645) (lf 878307491057238046)) (node (node (lf 1351843) (lf 17046683724) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 6789149498030877360148) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2105529) (lf 1597536))) (node (node (node (lf 11074084997) (lf 819740899725983772) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1130500273559961622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 133055068520594) (lf 1153018272770555942) (lf 133055068520594) (lf 133055068520594)) (lf 3359035)) (node (node (lf 25840603750411) (lf 819749695819005996) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 1130512369932877872) (lf 103916265447589) (lf 103916265447589)) (lf 1990819) (lf 3244399)) (node (node (lf 47832447049751) (lf 12080382004) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 17180983304) (lf 1564843) (lf 1564843)) (lf 16040911023) (lf 11544059948)) (node (node (lf 3691307015) (lf 16845438984) (lf 3691307015) (lf 3691307015)) (node (lf 581699) (lf 107763145932836) (lf 581699) (lf 581699)) (lf 9445881521099734106302) (lf 6641602564839673528336))) (node (node (node (lf 4765048839) (lf 1144000075715477532) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221903) (lf 13288824902) (lf 131403519221903) (lf 131403519221903)) (node (lf 2056413) (lf 1153029268558086192) (lf 2056413) (lf 2056413)) (lf 3162439)) (node (node (lf 1187857) (lf 94564443127852) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 1130533261190987832) (lf 65424633258007) (lf 65424633258007)) (lf 16443547813) (lf 3506557)) (node (node (lf 1220745) (lf 12214517814) (lf 1220745) (lf 1220745)) (node (lf 499765) (lf 8560117987306438590472) (lf 499765) (lf 499765)) (lf 16443662517) (lf 864791194952532022)) (node (node (lf 3825524745) (lf 1130533257969762312) (lf 3825524745) (lf 3825524745)) (node (lf 125357547602052) (lf 127555160834096) (lf 125357547602052) (lf 125357547602052)) (lf 3449251) (lf 98965710602256))) (node (node (node (lf 79174032212100) (lf 98966650126366) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719377) (lf 792723704772952100) (lf 3288719377) (lf 3288719377)) (node (lf 6510338079) (lf 1153035866970128452) (lf 6510338079) (lf 6510338079)) (lf 3391829)) (node (node (lf 97316511015049) (lf 864786791067549742) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651925142) (lf 1130533262130511942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577781959) (lf 711654507528044572)) (node (node (lf 990895282651873428) (lf 12885606464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 91268994875406) (lf 4228309023) (lf 4228309023)) (lf 17249001717) (lf 622627)) (node (node (lf 3154485291) (lf 1130511268005314572) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 17181474884) (lf 5167996939) (lf 5167996939)) (lf 3227927) (lf 1143993478645710864))))) (node (node (node (node (node (lf 548871) (lf 6346391615862070296604) (lf 548871) (lf 548871)) (node (lf 15772016811) (lf 1062934733606715404) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 127557308317776) (lf 59928820162629) (lf 59928820162629)) (lf 3440925)) (node (node (lf 11476770955) (lf 864777995645616158) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 1044925283906158628) (lf 4362477585) (lf 4362477585)) (lf 1826975) (lf 3490135)) (node (node (lf 114910844559501) (lf 95662612480046) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953558581) (lf 140751448268880) (lf 35737953558581) (lf 35737953558581)) (lf 7047258185) (lf 864776894858919964)) (node (node (lf 86441664369572064459407374) (lf 622664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 6789194530728616263694) (lf 12953575607) (lf 12953575607)) (lf 17249001657) (lf 10939531348))) (node (node (node (lf 7158066364012550996100) (lf 6715398554930970476572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1130494775867523092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065127054) (lf 1153012775078117412) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3457325)) (node (node (lf 95117487743109) (lf 783720898799976492) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 1130533259983028262) (lf 12282388627) (lf 12282388627)) (lf 1990885) (lf 3178857)) (node (node (lf 10537312403) (lf 100067638165556) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 9076437670186895654920) (lf 516147) (lf 516147)) (lf 130307833233580) (lf 10940039198)) (node (node (lf 3557138469) (lf 786518) (lf 3557138469) (lf 3557138469)) (node (lf 1441187618913452080) (lf 91269531746326) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 2056427) (lf 7084252365015470014480))) (node (node (node (lf 11074183301) (lf 864776896133988380) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 11007123492) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426781003799) (lf 1153022670817132582) (lf 65426781003799) (lf 65426781003799)) (lf 3375425)) (node (node (lf 87420906365063) (lf 864785692227010604) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 1130533260654116912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047258181) (lf 3309941)) (node (node (lf 10671546503) (lf 864791190456238134) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 8560036922513145774088) (lf 2056371) (lf 2056371)) (lf 7986896947) (lf 107214061436974)) (node (node (lf 1035927981531652258) (lf 1130500272620437512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 17181212708) (lf 1663171) (lf 1663171)) (lf 17249059008) (lf 94567664025616))) (node (node (node (lf 10134610055) (lf 1144000075715575836) (lf 10134610055) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 16846225512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826971) (lf 1153051258790969392) (lf 1826971) (lf 1826971)) (lf 3342663)) (node (node (lf 44531361898505) (lf 1144008871808516140) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 1130512371275055172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274567) (lf 3441023)) (node (node (lf 1286299) (lf 105558888218688) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 8560226073697495678984) (lf 12953559213) (lf 12953559213)) (lf 69826975162455) (lf 105558217089088)) (node (node (lf 7046832165) (lf 140754333794312) (lf 7046832165) (lf 7046832165)) (node (lf 15503777927) (lf 108863999754296) (lf 15503777927) (lf 15503777927)) (lf 3326217) (lf 819734303461523472)))) (node (node (node (node (lf 1138821) (lf 86871887822876) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 140754333827084) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 129757942218856) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3359007)) (node (node (lf 42333143932939) (lf 86867056361502) (lf 42333143932939) (lf 42333143932939)) (node (lf 106114751766673) (lf 1107975678689460260) (lf 106114751766673) (lf 106114751766673)) (lf 193520556818512) (lf 3318163)) (node (node (lf 936845489248256140) (lf 11677564974) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106115288719541) (lf 1130534363923857512) (lf 106115288719541) (lf 106115288719541)) (lf 7315742763) (lf 13087506460)) (node (node (lf 999903581552459918) (lf 17046683720) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 1153049057485979662) (lf 12819292335) (lf 12819292335)) (lf 17248985321) (lf 13087014998))) (node (node (node (lf 2483101701) (lf 783712103512260636) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 1130533258775068692) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388905489) (lf 8707691955289546227748) (lf 44535388905489) (lf 44535388905489)) (lf 3277107)) (node (node (lf 774698310208405636) (lf 7084360466799689891884) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864371) (lf 1130538757541249062) (lf 64325255864371) (lf 64325255864371)) (lf 1990887) (lf 3178861)) (node (node (lf 12147990677) (lf 105565196386356) (lf 12147990677) (lf 12147990677)) (node (lf 11584834534455200006170) (lf 96766150443016) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1957999) (lf 864785690951942188)) (node (node (lf 125906229502117) (lf 138004279394331) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 6789194535126662774806) (lf 869299194305118384) (lf 869299194305118384)) (lf 208914994790460) (lf 6346391609265000529936))) (node (node (node (lf 1006706695) (lf 85767544733724) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 11812429872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104422856248672278) (lf 7674674293757002055728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506497)) (node (node (lf 11745239183) (lf 94563637723180) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 882806692436803640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906709733) (lf 3187075)) (node (node (lf 100615985488007) (lf 12214403126) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7231916385199915925512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2007157) (lf 864790095440904244)) (node (node (lf 3288653861) (lf 1130511267736879112) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 127554489745446) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 3219847) (lf 783705505637187600))) (node (node (node (lf 13355901063) (lf 94568603549726) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 16846274670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056395) (lf 8560172056890246201400) (lf 2056395) (lf 2056395)) (lf 3391821)) (node (node (lf 44533509398541) (lf 810743595539005486) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 1130531062973005892) (lf 105015777091751) (lf 105015777091751)) (lf 7986798663) (lf 702640711203520528)) (node (node (lf 1286173) (lf 105558888251456) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 127552744914956) (lf 12684992669) (lf 12684992669)) (lf 16577880247) (lf 12886237248)) (node (node (lf 3825606665) (lf 738675560435449868) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 135252279214136) (lf 40136939708425) (lf 40136939708425)) (lf 3293455) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 7084324429206577840156) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 882790748645785614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382927) (lf 17181802604) (lf 14027382927) (lf 14027382927)) (lf 3490079)) (node (node (lf 24740957888517) (lf 1144001175227105310) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995960976) (lf 828753601303609382) (lf 105564995960976) (lf 105564995960976)) (lf 876647) (lf 3490145)) (node (node (lf 1543675923) (lf 1144009971320127534) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1130534364192292972) (lf 12953526455) (lf 12953526455)) (lf 9224444023324234301610) (lf 878296495940796446)) (node (node (lf 319523) (lf 704588) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 135249863294996) (lf 17114325167) (lf 17114325167)) (lf 2007225) (lf 786467))) (node (node (node (lf 4630683653) (lf 810733700471226396) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 738675561106538518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712272) (lf 8560081975002093977638) (lf 1712272) (lf 1712272)) (lf 3408183)) (node (node (lf 1171471) (lf 810742497369554988) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 882802294390292528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1925315) (lf 3342701)) (node (node (lf 1237015) (lf 12080218164) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 127552476479496) (lf 1548443) (lf 1548443)) (lf 17114718443) (lf 94568939421740)) (node (node (lf 1026919682161262724) (lf 1130484879457419272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231119024) (lf 91270471270436) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1720444884563509310) (lf 711647912404434960))) (node (node (node (lf 1543626759) (lf 1144000075715411996) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 13153894427) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827037) (lf 1153022671488221232) (lf 1827037) (lf 1827037)) (lf 3227973)) (node (node (lf 10671480967) (lf 94563771973676) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 1130517868027969592) (lf 31339772698647) (lf 31339772698647)) (lf 15906676933) (lf 3416479)) (node (node (lf 1237141) (lf 100061330178102) (lf 1237141) (lf 1237141)) (node (lf 532541) (lf 1153018270757289992) (lf 532541) (lf 532541)) (lf 7852564533) (lf 98962489499700)) (node (node (lf 3825606695) (lf 1130517864806744072) (lf 3825606695) (lf 3825606695)) (node (lf 15302435010) (lf 101166881374256) (lf 15302435010) (lf 15302435010)) (lf 3318163) (lf 7084360451406527102992))) (node (node (node (lf 9740205138888510980100) (lf 810734799445983262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 2097307) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 1153051259327840312) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 10035389090457605734408) (lf 819750795330633774) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135801968320663) (lf 140754334285892) (lf 135801968320663) (lf 135801968320663)) (lf 15638257831) (lf 10939924496)) (node (node (lf 10478020865789331144716) (lf 105558888316992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 17181016076) (lf 4362592287) (lf 4362592287)) (lf 140204310421687) (lf 10939531340)) (node (node (lf 10920724719606016802824) (lf 1130500272888872972) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259970569) (lf 127556503011396) (lf 57729259970569) (lf 57729259970569)) (lf 3522833) (lf 1143993478645645328)))) (node (node (node (node (lf 1335435) (lf 774704904257503260) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1130533258372415502) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065159878) (lf 6494001601647080685604) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3244331)) (node (node (lf 86321394720907) (lf 139648580960286) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 1130512369261789222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 942147) (lf 3195235)) (node (node (lf 29139004465171) (lf 11677728814) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515701) (lf 140754334679156) (lf 1515701) (lf 1515701)) (lf 7315693613) (lf 86866519416862)) (node (node (lf 1368227) (lf 704596) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9002758786880050085908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1908921) (lf 139651063988320))) (node (node (node (lf 13221568645) (lf 819740900531290140) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 1044920335768289302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135043605) (lf 7674674288259443916838) (lf 64327135043605) (lf 64327135043605)) (lf 3391803)) (node (node (lf 9961448974183116652550) (lf 819749696624312364) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 1130517867491098672) (lf 101716973625493) (lf 101716973625493)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 139650057355316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564827) (lf 8707601867903835865096) (lf 1564827) (lf 1564827)) (lf 17114718383) (lf 13087637548)) (node (node (lf 88859811120685952352403462) (lf 738675560167014408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 114360215797796) (lf 614467) (lf 614467)) (lf 9445881521099733975230) (lf 7084324422609508073488))) (node (node (node (lf 9597689991) (lf 85768350122012) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 16845946950) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810587) (lf 8560181059691454447664) (lf 1810587) (lf 1810587)) (lf 3211591)) (node (node (lf 9346855575561) (lf 11543412780) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 1071957876786708536) (lf 65424633159703) (lf 65424633159703)) (lf 15369543845) (lf 3539325)) (node (node (lf 1515657) (lf 1144014369366655030) (lf 1515657) (lf 1515657)) (node (lf 4094009373) (lf 8707691939896383438856) (lf 4094009373) (lf 4094009373)) (lf 16443547829) (lf 100066497560630)) (node (node (lf 7046897703) (lf 1130534357481406472) (lf 7046897703) (lf 7046897703)) (node (lf 125357547602052) (lf 129754184122416) (lf 125357547602052) (lf 125357547602052)) (lf 3482023) (lf 9371756716550672252944))) (node (node (node (lf 1006739467) (lf 9371756724247253647390) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 828752501791981604) (lf 35737416622097) (lf 35737416622097)) (node (lf 8523604055) (lf 8560226107782356140102) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 114908697059465) (lf 864786791604420654) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 1130534361642156102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781927) (lf 878288799225069596)) (node (node (lf 990895282651873420) (lf 1144019866924793920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341879) (lf 96766553096206) (lf 8523341879) (lf 8523341879)) (lf 16577896681) (lf 1335372)) (node (node (lf 90068884478223274941366282) (lf 891797947766325260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 114362497499206) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3277079) (lf 9664380944))))) (node (node (node (node (node (lf 548883) (lf 7084261378811794538524) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 1130533258238197772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 129756331606096) (lf 44535388872717) (lf 44535388872717)) (lf 3473693)) (node (node (lf 11476787339) (lf 864777996316704798) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783085) (lf 1062939682415673380) (lf 106114751783085) (lf 106114751783085)) (lf 17114587295) (lf 3359067)) (node (node (lf 114910844559497) (lf 11677532206) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655861) (lf 140754334384208) (lf 3825655861) (lf 3825655861)) (lf 1621353597059760200) (lf 85767007526940)) (node (node (lf 855771350710796430) (lf 6443155528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 8560081961807954444302) (lf 12953575599) (lf 12953575599)) (lf 2023657) (lf 6443139139))) (node (node (node (lf 1089541) (lf 7084333436405832597532) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 828747553519894548) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770662473870) (lf 6789194542823244169252) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3506477)) (node (node (lf 95118293082253) (lf 783720898934194220) (lf 95118293082253) (lf 95118293082253)) (node (lf 8929043885775664726162) (lf 1130534359494672422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1876163) (lf 3211625)) (node (node (lf 12147925139) (lf 864790089602433076) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 1152999579059339272) (lf 516139) (lf 516139)) (lf 130307833233580) (lf 13087522846)) (node (node (lf 6778429477) (lf 139646433230934) (lf 6778429477) (lf 6778429477)) (node (lf 141300197744817) (lf 114359276273686) (lf 141300197744817) (lf 141300197744817)) (lf 7852630077) (lf 702640712344371216))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 16845668388) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 8560226090190170095654) (lf 65426780905495) (lf 65426780905495)) (lf 3408193)) (node (node (lf 9731956871) (lf 864785692898099244) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 1130534360165761072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852630117) (lf 3252619)) (node (node (lf 12282224791) (lf 105565330604086) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 8707610875103090622472) (lf 1400987) (lf 1400987)) (lf 16577880275) (lf 11678277678)) (node (node (lf 1035923583015338118) (lf 828747552714588168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 96768163708966) (lf 1728707) (lf 1728707)) (lf 3162371) (lf 6715398548333900709904))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 15838961772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728715) (lf 1153056756349190192) (lf 1728715) (lf 1728715)) (lf 3244363)) (node (node (lf 44533509398543) (lf 11543511084) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 936856485035114564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 3506559)) (node (node (lf 1302683) (lf 105559559307328) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 78074720927756) (lf 12953559197) (lf 12953559197)) (lf 69826975031351) (lf 105559559266368)) (node (node (lf 3825508361) (lf 698139315498287116) (lf 3825508361) (lf 3825508361)) (node (lf 126457193447558) (lf 114361557975096) (lf 126457193447558) (lf 126457193447558)) (lf 3244301) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 9371657643955939688476) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 10403037198) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386380) (lf 135255500439656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3408159)) (node (node (lf 24740957921293) (lf 10603823134) (lf 24740957921293) (lf 24740957921293)) (node (lf 105564995961004) (lf 140748495478820) (lf 105564995961004) (lf 105564995961004)) (lf 23623114832) (lf 3375457)) (node (node (lf 936845489248256136) (lf 95663283666990) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639157) (lf 1130537662458789992) (lf 12416639157) (lf 12416639157)) (lf 7449960523) (lf 1144000075715338268)) (node (node (lf 8191210140077751713934) (lf 688204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 101165002326036) (lf 12819292319) (lf 12819292319)) (lf 2105589) (lf 704579))) (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 1107970730417373204) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395921) (lf 1153051257985663012) (lf 53331750395921) (lf 53331750395921)) (lf 3309875)) (node (node (lf 774704907479523466) (lf 810742496027377708) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325255864357) (lf 140748629696550) (lf 64325255864357) (lf 64325255864357)) (lf 1892547) (lf 3195245)) (node (node (lf 12147925125) (lf 9371810779537410097204) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 101164197019656) (lf 1564861) (lf 1564861)) (lf 69826438324271) (lf 94563100622883)) (node (node (lf 810742502000967812) (lf 698134917183275016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9445602264933595545776) (lf 9076590800270807924758) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2089087) (lf 7084261372214724771856))) (node (node (node (lf 1543577607) (lf 85767678951452) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 16845766704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778315) (lf 8560118009296671146032) (lf 778315) (lf 778315)) (lf 3522881)) (node (node (lf 96217938911371) (lf 94563771940908) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1130511270958104632) (lf 1499191) (lf 1499191)) (lf 16443580645) (lf 3219847)) (node (node (lf 819742003734659206) (lf 100061195894838) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 7305703361494888349704) (lf 4362575925) (lf 4362575925)) (lf 7852679253) (lf 98961147322420)) (node (node (lf 3825524773) (lf 891797947497889800) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 129753513033766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3227907) (lf 783705506442493968))) (node (node (node (lf 13356032135) (lf 783713203023888414) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 16375832692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663131) (lf 8560181064089500958776) (lf 1663131) (lf 1663131)) (lf 3457357)) (node (node (lf 44533509398537) (lf 810743596881182766) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 1130533261996294212) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 107212048007184)) (node (node (lf 1279038238836817932) (lf 105559559340096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 129751768203276) (lf 1564735) (lf 1564735)) (lf 17114783975) (lf 13086851144)) (node (node (lf 7046897713) (lf 747682759690207244) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874311) (lf 17181376568) (lf 57729796874311) (lf 57729796874311)) (lf 3326223) (lf 9371810759746200797200)))) (node (node (node (node (lf 1335431) (lf 774704902915325980) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 1130511268139532302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845521) (lf 135255903092846) (lf 16040845521) (lf 16040845521)) (lf 3326245)) (node (node (lf 42333143932933) (lf 10603905054) (lf 42333143932933) (lf 42333143932933)) (node (lf 105564995944592) (lf 1130504672680280102) (lf 105564995944592) (lf 105564995944592)) (lf 843843) (lf 3514795)) (node (node (lf 12013723795) (lf 95663954772014) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 1130537662727225452) (lf 1515703) (lf 1515703)) (lf 1941613) (lf 810737553727979550)) (node (node (lf 352291) (lf 786508) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 17181081620) (lf 17114325151) (lf 17114325151)) (lf 2105577) (lf 1335392))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1130494776001740822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 8707655927592038826022) (lf 5839167571) (lf 5839167571)) (lf 3424567)) (node (node (lf 17043571204107) (lf 98967589650476) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 1130511270421233712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925283) (lf 3162479)) (node (node (lf 47830836371475) (lf 12080283700) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 129751499767816) (lf 2056381) (lf 2056381)) (lf 16040943791) (lf 94563637682220)) (node (node (lf 1368103) (lf 1130485978969063432) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 96768029491236) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1720444884026638398) (lf 86871082516496))) (node (node (node (lf 4764852231) (lf 85767679016988) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 13154607172) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810643) (lf 7305793455477668479024) (lf 1810643) (lf 1810643)) (lf 3260741)) (node (node (lf 11745353871) (lf 11543347244) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 1044936279022436408) (lf 65424767508519) (lf 65424767508519)) (lf 15906676901) (lf 3441021)) (node (node (lf 1237129) (lf 12214501430) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 7231952413996934955016) (lf 4094074925) (lf 4094074925)) (lf 7852433461) (lf 107214464090164)) (node (node (lf 3288653833) (lf 1044920334828765192) (lf 3288653833) (lf 3288653833)) (node (lf 13222035588) (lf 107763951239216) (lf 13222035588) (lf 13222035588)) (lf 3350935) (lf 810727103401459728))) (node (node (node (lf 9731907719) (lf 810734800117071902) (lf 9731907719) (lf 9731907719)) (node (lf 26941189365777) (lf 2097403) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510338135) (lf 7674737355146901635140) (lf 6510338135) (lf 6510338135)) (lf 3244369)) (node (node (lf 79724190736521) (lf 819750796135940142) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1044943975603830854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911047) (lf 9664225296)) (node (node (lf 846763051944411276) (lf 12885590080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 6789077437138304417806) (lf 8523358271) (lf 8523358271)) (lf 140204310323383) (lf 6443073603)) (node (node (lf 10920940896786848202788) (lf 828747552983023628) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1663051) (lf 129755526299716) (lf 1663051) (lf 1663051)) (lf 3277077) (lf 79171280338960)))) (node (node (node (node (lf 1597579) (lf 94568469331996) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 140754333843470) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 999913480043151502) (lf 6789149506826970382372) (lf 999913480043151502) (lf 999913480043151502)) (lf 3309867)) (node (node (lf 95117487743115) (lf 6641611587432091074604) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 1130517866820010022) (lf 12282405043) (lf 12282405043)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 46731190509573) (lf 1144009971320225838) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581241) (lf 5534662808028219293704) (lf 1581241) (lf 1581241)) (lf 7315497005) (lf 107212987531294)) (node (node (lf 1400995) (lf 139646433149012) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 9002839851673342902292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1153056760913526968) (lf 17046986878))) (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1130531059885998102) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304900) (lf 8560118003799113007142) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3473723)) (node (node (lf 87420906365067) (lf 100067101294636) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 1044931880975925296) (lf 134702591025317) (lf 134702591025317)) (lf 1876069) (lf 3309935)) (node (node (lf 10256777044238822162438) (lf 864791189114060854) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 1153011673687425032) (lf 2056383) (lf 2056383)) (lf 1144045712696983726) (lf 1144021519279570988)) (node (node (lf 100617059360903) (lf 747682759421771784) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 127554355527716) (lf 680003) (lf 680003)) (lf 9445881521099197104318) (lf 774698305845559312))) (node (node (node (lf 10134560903) (lf 10469687324) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 13959913552) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827027) (lf 1153030368069730352) (lf 1827027) (lf 1827027)) (lf 3227975)) (node (node (lf 26939175854093) (lf 1144008871808499756) (lf 26939175854093) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 1130538758749208632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892455) (lf 3359103)) (node (node (lf 101165137297544) (lf 12214599734) (lf 101165137297544) (lf 101165137297544)) (node (lf 499757) (lf 1153022668803866632) (lf 499757) (lf 499757)) (lf 134706416615604) (lf 100061195821110)) (node (node (lf 7046750217) (lf 1130537656016338952) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 135251742343216) (lf 1630279) (lf 1630279)) (lf 3514795) (lf 7084369458605781860368))) (node (node (node (lf 2885787659) (lf 819742000042917918) (lf 2885787659) (lf 2885787659)) (node (lf 4362477613) (lf 882795697320525860) (lf 4362477613) (lf 4362477613)) (node (lf 6376054815) (lf 1153035867104346182) (lf 6376054815) (lf 6376054815)) (lf 3359063)) (node (node (lf 114910844559503) (lf 864786791738638382) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 140750776483867) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15503777959) (lf 878296495806578716)) (node (node (lf 10551816850382935736334) (lf 12885688384) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 101164599672846) (lf 4228243487) (lf 4228243487)) (lf 2023669) (lf 622659)) (node (node (lf 11745468587) (lf 936833944040112140) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 127556637229126) (lf 1663115) (lf 1663115)) (lf 3293463) (lf 9664462864))))))
set_option maxRecDepth 524288 in
private def p20017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b231fc6e10c7d18ce37086328c3b1af430e43fd8d8e0ff22e8c6c70ba119a636386768b8f1b342e3449f8d46127a333c6a1093d190634f849e88a71a2c229463f8d0e114a31ec68908a50ff633383fc8c5f19a41fe432d8c820cb2316c63f0659187e31e832c853b18bc14e461d8c5a0a720fec61f03f9174630e81fc8013174400445cf8b9e00222e3c5c70011174e2e980089a7b015c69e4d0f833a343a68ac05b1a2932c61c38cb08d8b0f043624cdf80d6337a2dfc4f519c90976033825c823305a408c454b8b46152a103c19f040d16e62d085b88b7b16842de443b8b4216fa0e2c19d038905de0b2817682f305940bc41b5833606d20d8c19b036106ce0cd81b287af0f041eb43e787860f9a153c1a1054d0f1e1e3843a835f066c0d7418982ce06220c7c167031d061e0b381869aa70d842d443d587820f5217ac06b05e9339e2418ce69a0f01ac68340b38b4202ca663c06f198d185e1e08616838f009425781c6999f0504012423d81f601ea11bc237066608f226ac45908450bfe1e182fe87b313541ec4ca3871a328a304c609065a1a5c32046198c861862175c2eb06990bd60ce82f5199d354616c813e9a9f0b6422389489a9b067417884fd038907260ce81c9038e0bac1284d39833a34e233dc6d50cf50f461dc83d0998713941f042ef833a0bbc6614d3989fa34e26a5c5110a45339e29e8ce68d9f142c34ec533093e1ae4367869c99db0ddc357c47919d9109636786ae8843108423084248ab3132c21e85588d771b1c35d4d49842213242058d2487b713441ed463b8dc218ec196449189220f826a3c19d198535161f080bd0bd6197a1ecc3c100860f626a1c23f0a65349628585208317062c6924d41895e12c40124d3f89d614ca69ec4eb07c134ee367869d093d19660ce81c88bab175432c4d3985e2072269bc3b9005e0f421edc3c107b534d6301860e9a6708141a643db808e0f6a683c4f519bd08b61cb848719dd088e116822306990b3633182cd0a0d1986259853e859b1a34355413f877201641f5844707c60b3409f45fd89b2341a166c2cd0cc10f8e276844707c50bfe27d806307cd0bf617e833905fd17ae36385ea859b1af42fe42c9859a0cc41644cc380de330a664c395199134c600a80ac99bb15c466e4c19983234c45df81e717d134c60f581f31771306659a8b2f03d22ca25cbcc19178a0acc5cb452b833601040d7452986ea11ec67944a38a56128c2944d2f812633e428f821b1a5b1b64312c6c30c4934ae06880249a531284251853e9a4f118c20f4d2581060362691c083015917361c385cc9a43115422c841c831712140c542e385c6347e37286378d9618da0c6c393031905f60b2817c9a3b020c0554d1b833e08040124d19870e0eb268bc0170979345627783e187760f82689c29f069934460ce84f90979343e27c8061038d196e32d86cd0bc5343621f8d0b8dae19f6365867c9a1314f406c841e9a0f0f0401e83da8a8f12f42d1854708e11b4e1b9839c8bb31b4c2ec8d058d22122a681c353073d0f3e1dc83ce9a031b3432d4cff99fe34045e681cd177d34060f281d9176933fe5db8bdb03a62f1a67ec06f083d2e061dc84c507e60f3a5b3cb6701da037c5c04b6796ce039c5b540b3890e0e5c2df40af815e0034059469b871e1a6a679ccf3091533ee1b98cd699f30d7c28f85aa99ef0d5423b8cf5891a33ce1d08cf18d2a1a5c3264cef82ce062a2e6c1ff050e09aa1dbc19b0076136c15f81b4876b0edc19783b48b9700242e685ca99db1234675c5b719d31b7c3474cb1850e32c2673c3950b813396269850899c706740e34cdf833a337a670c19d09fe071a66fc2ef039133761c885ba99b7067427a81c684bb021c12e80d899b30a7c17c4cd786aa0e822e0c5a10b81070e0ce81c287bb0f041ee4cd58782066c02480248d8b13541ea46b78d9a1ada2eac5d50d89185e26e804907b1175e346865884a7175c30b408982d60222128c25304a20d32666c415082609aa306cccd0c19334e296826a99a31a3c24641cb8b42072c27c84fd0b81333e27e81c8999b1b843474ccb83fe09aa0c6c48502ce035c0c64cc98b42120c29e85be998f067427f81ca998b0d9c1d945e78caa1b1c2f34cbd82ca32f232bc1230cae17de35e85f68d631b1c35846538d9e194a661c4ff039119fe370867e9983180c34846238daa188a65fcc970d211a1633f86e10da11a0e34b86848bb7176c3414cbd86ce05f22ddc5a10b7532ee32986cf0d4d32e631886cb0dad32de0ff82668bbf177c36d4cb58116145c6564cb38dbe1b42658c3650759323618c8c8c995f067c0d0834c995b07fc11c4cab83a62f0a654cc9f073d17762ee85f301e5329e32386038daa180a652cc9f0739113621b844c99470a7c650c1ff06d20d320b8c16102e1327e64b8646993b0dac096817a99370a5411c469b82ce051c0c5464f8dd20e742f0c5e10c9d17262e4869b093d18ae361862a8c531b843144c9982ce063264bc6d50da532563228c938dc21832648c6e70c2b1a5c30a46df8dc21b7a647c08b047132361b183ac99170da411a4c898dbe1b8432245f186e60d4c0b082750742023c32681730bbf177c30443a581e60e8e30186d50be105ee0b2817a86430e9419083a2990f05841a98170990b058c23d83750301145628a834708e1) (ReplayFast.packedGroup 6 0x142c0b288170a421ab435986b50d6e175c129853307a6064c26f84e90242196451382f1145d273e1a3833d135e273c0768ccd13a52b0e5618049007a26f2561c9cb007629fa4f7cae3082a2b9a398c73113de2b0c4de8e2b03e2338c27a8a84958727bc3988e2b03c6079467184f513ad2ad623d832293df27bc4f54a8782d6059c71349ef84260cd41a382390e62083c01e89ef140a29fa4f7c03d03ca073446b840b15d6336c54c473182d605a466a821300760cd41a382390e6226bc0eb89ef19c613d40f88a008e6308443988a058816235a398c9cb03ae2a6467184f503e22baa109c335068e08e47168335068e08e4109820f0e61071e0ce81c68e6305a40b58e2e841f1cc41078a048e6308341088a8684270cd41a38239158627cc53d821302d205ac398840b156a0f0401284a907b938be39e873b004938b60b4816b0366066c25380248e670dd41cf473182d205ac398873300492b9e5738409080a27e2573c9ff08162b9a715ce2b039a078c4df4e2b94f2075c4de4e299c5207940ec8a789c532a140e68aa09c4f03f406c4e2583ca2802107c20f13d9362e27f806f1b15388e15f81b0813302640b94e2186e20b7c1cf86498c6e19224bec47708f225f270fc38f028e061a70ec38f029a061a70dcc791982122a70ccc79198212322fac48f01e617d434c43238306087e306848a8433087c19182189c2f1b7c64983831c02060c29680b5084d31e61ae808f02e52d9663c8b6507da31f270ac5710722384624185bc88a304b4164440186a209d4708426d88a21004220426984da0cec1344dfd86d637f2709cdb519f138460fd821a9c1f1b942da4e0d991216d2705c4fd0389382604581769c0f07ec13b86509be30c7c6f84e0586c637da701c0670385110e22186d69c030e0c24085b69bff0e1c14583ac9bfb04b40bb4dfb89ae06ca6dfc11b1b7d37be1c38dee9bf30d746d085570c161b746f64661895a1982669c0b519a537de18d83b09beb135c0d84cb999720ad26f9c5c3199137c61b383b09bdf0a2c6464ded8a3e16b26f5c29b0aae0ada1cec39d0c8e37a664b8cf8888719f422140c387fe030a6f3c5d30ccd37961bb85b49bc70c2c3694675870a19d26f0c35b0aae16a26efc36d014e05dc092812b1b3a116403b80251a36371c07d80889bb702946ed4ddd83fe0a24066853d072a09aa6edc09f0049030e06180889bb332942d44dd78ac204d417e4dd5873a374e64f85aa9a3f347c2da42b786b60adc2d446118c6e18426e8c1c5198e14e42104dcf89f207126e6c31f0759371e05381771b8e08e26e2cdc50465372e1c585c306ca372618f83b09b8f08cc0958dc589ae06d26e1c3610a2e16aa6e0c12d058d36961b282871b4936fe2a682c69b7b06e41704dbb814e05da6dcc31f076936de03380248c7318ac31c4db58db636ce33884888767170c1d942179a5a085a316c29b037218b4315824c9b630e0c2da8daf9922060a15bccb9056d36b61a082349b5714b447c80b50b9936a633e843e9b4f0a2c6d2c3870765368e2b385b49b430d5c04c8d9f824205d2341c6830dcd103e36c866f081d3676053817c9b3701140d74d99826a365e2b082fa9b2b134c0d84d93870a0c4c1d84d9189a600ec0d9424f86f2093c315862c984f10f4613468b80ce1a2a6c7c041036536361d3834c9b1713740248d728583011426d82c10369362634084488a27144c1034d87857a06d26c2c29f05f5360e03781c89b0335fc0e484a1036a06cc15c822104a20d3417681c29aff089c15d81ae8cb708841a6404d809a34f432d8074845f0aec1174d7d89b606d26bdc29f071a0bea6bcc4a1036532b61b48cac9aef050c68d4d7589a606ca117c22f035d35ce32c8ce3036a328c0d94d7189ba06d26b7c365075a0cec11c4d6d845206ca6b5c03b035d1a2e131868a9ad30e3c17d467586260eb2248c033080e1242339c48b0c7a1a42248c4330cea19cc3298d010921359e14f82c29acb13f46714205840a12f26b1c45f08ce108a6b0c6a70a0d357e232846f083d357616683e09ab712ac2914cbb9976141a2f3c3890765026e264807d0066084404d85e7079d35662028b809aaf30ac5c04d5587220d32697c4c10a0d343e35084071857195433484329853121c64c46a180661a82613c4cb07a11b3636680bc8dc300f43704c1d86ce05ea541c389030d2a0601b807a9307018403d46e189a20f7234ac6951856307c0ec8c268dab10f44c146cd8bd6173a365c2571a1d19de03186768d8f121c0c746c395022a0c23846bd890a0622248c491079d1a8e27b83e68d43101c5c0469f88be119c20f4697813a009234ac69518520754610469583ba07bc60e468d84ae1a2e27c8ce28d1312141cb8c988bef17dc004468789fe0f9a33bc4f307cd19461af8d2e839706740e545158b4a145211ec06704790f8e278850883530eec1f1417f82c605fa0c1c1630305064e0c981a882e705840b9417582c205d20b7c16102dd0f361dc83cc87a70ee41e9418582c606120c0c163030106f60ca81bc8c17194430545f58ca217d2338c6970d29190e34b86708bdf190c2f745e58c861792317c68d0c5d174e34685d28cc71a3433145ff8d1a17fa2f6c68d0bd919be361866e8c371b0c30d45f38d8617ca318c6cb0c6118f636a863c8c3f1b5430f466d8daa)) (q (ReplayFast.packedGroup 6 0x298a502cad703d629f24f6c1f313d927fe4ff8aa103a22a124ffc1df03d629e24fecad703be2a524fcc9bf03a626f24fbc1f303b62a824f7c1e903e626f24f6c9d703ce2a124f5c16b02ce095406c423189ae08c40d949e793d6279c04dc4f50135279e524815d14a207540e789e693d705745288a6303d207bc4f3ca45149a00ec4e5c22b1bf51dbe1f184268e5f0fb41f046ef82062a02361c68d084517de12a80670d1a17da359c16902d6281233bc481030517de237846508ba10722ebc3610b55164e56581d7155d149e64a839e89a32afc1f88ab888bb01bc67042538c8e0e6a109c6250c95083e1078a9103e22a82107c1d703be2afa0c9c1ed1529048e00b801909e2164a086c5f7024503a631d868e81371334284403d804e29344f580df01d2283c02e89b8804f009c526803d03360674714403d8d66026c01d803d0bae293204dc03d149a05ac0b4802503b207bc253851501360d1c19a810d046606d45288193149108361298a56821b12d42538526807b298c013c0270d66026c237834708ca0cf4266850909e213d42798267150e109a013c09b004e00f408689e71605043635984d1007a009c27c8a4d0136196408684d7007606d40f7831115a5043601e8213149900f635984d1033a00f41068677021a0fbc1f98ae2821b19dc10684d1004e13e4671823f149a1174076852d0d66067401e81b7021a2b8c4f784e500ae1cba086c16b02d213440ce820f004a2934013868b08ba03b4203810d0ddd083e526820d01361344359819d007a009c4f3845d01da343c1074677949a083426886b3033a05a40b583c3004a00ec2ebc1e51489083e01d86c2841b026c26886b3033a00f401389e70d16293422e834702d20cd40b58aeb080e357c1e18025007600e41198a8514520834107445d804e026c22e89e71401117652684d1004e1a2c359819d08de05a4232816b08ba00ec01283c3083d11760f289ec804f19dc35984d1033a29340b4816b004e2c0c2eb83c3004a00ec109c1e51779009e35984d1033a11bc0b4846502d6009c01d845c804f293435984d10cee009c0ce803d068e0cd419e82330bae338413589f90d86033410946c395d6079453f445d804a0f0c20e4027841227dc3b7819d007a1b0c01383f3140208345424027833a00f4361816902d6272c22e83c3004a009c4fc80ed041a101c6ab8a8493f338944f6467788de1acc232867708391dbe4ff820d17791b0e50489f889a3293404d876f1c521334268850888bb11bc232845d08d627f410686c2807b05a40b583c1007a0092504c20d14fd1dbe52f816b02d2066c359803b004a28244f5816b02d2066c01d802519aa295c20383e90edd28261e18a5a940b066c01d802493ef00ec71649cb87be175a016c16902d600b466a89ca93df2bc450a868b1531279e2668d4a93c716744e34593899a0d0c2358511097a164c2c4854a93a729340eb81ed0b3a2a524d7c1ed15ad1ace3598a63135e165c4f149cf899a356c28449cb805200bc4fc49af949a07b42ce8a50902f11bc23284268f7f078c0f68a7c8e630cd41a18d951c5a0114163402d805a00a44f6472f80fa351235ac4d70a451ace52681f11371175e2378465083901460298051009e2ae454882ef147114560b4816b1a811346237846509e213cc20e43c989ea142204dc09b1499084e07684070f7d026e04d8a6683270c4432c409b866a0d1c11c8213013626e40c9803d14ae0844502425394b60fac531420f841e00ec714868b00f22d9c3df420f807600e42c88165102e0cd41a182cb115e04844694193935e00f401d8039041e27b40f28a0103261634505419393ce27b44fc8335068628241658252813727ac0c982130792134428a809b03e2106450c409b83e2026c57580490a83078c542409b81d20fb404d4515882607c457b44d1879203a41088071066a0d1c11c84d102221efa268c40903e22c0a1e4c1e3079201c4715821104260cd41a3823902d205ac66a804509a607b42688e2303ae2a645118aa9081610f446944d183ae2a521e4c1ed0b7e0f2204dc40b01350f262ce8a7c8327084c0088013066a0d1c11c846f08ca0cf422e834308d6145439882670326078c0f881ed0a820f245458b0b09a22b722a0c34308d627b450089f709a3134c27a8d390d690f2622e846f042611942358515068e0cf439882670326078c0f881ed079209ac013801100260cd411c80e909a2150420589ee8a83084406687be89a3134457584c91a92102c1f684eb8d66175c1e744d189d60eec108850b09ea134453e8acd09a613246a4840b097a1ab439785410b91134627a834308d6341c69c84d109a61ad625e8e230a95134653f8a35151a102c22388d487930044009834308d6012454284d114f9064e1a3833d0e62099c22e846508de11ac28a82130022004c1a181930d6a0f2456181e503c2275c4e384d189ea134469c84bd0b26152a35ac193135e084419a834704720cf4398826b14d6142c11f89cb1a92102c35686b7019a1efc69f89ce83270d1c19e873104d60334109803d14d6064c56181e102ba2b320c9c347067a1cc4109803b041e117423780390a16099c11f8027066a08e4232846b032627b46a4840b0d5a1efc35b80ed0a662ef42758ccd0d85064e0f08193081605744fb4253887a0acc45841938992) (q (ReplayFast.packedGroup 6 0x2c2a06ac29f071e0b9c0a382fb0ac213f42da8475031e03546714b678a5a108a4dec48113792c2e33b880a95a705146674a7b80ba01ea416c82d14f60a7c543835508e62a2c1d08647192e2b4c323860311ce31e4431482d94f62a1c585829f15160da41aa83a10c8a191c6498c970baa20b4569ca630d8d20b6569882c96170e4414f81470a212c0e44d80b912392bde045851719352ac640580b9105929ee54380db052a10d45588a7a95e30da41a682c30356346a575c1ad0aba0b22573c57113fd17762ee861295c731e44704add81aa34aa56bc30907352b4e40589ef10b92b3614c863a95970dfc0c14ac382d20a8465040d386c22a840b840cf81a6033a55fc1ab025e0b2255ccb851c0630c20d1c1a3058527be05c837f13dd2ac67018dd0955f2dfc7018bc8955306e45e44aa18bbe354a43fc0b910fd2a6641e80e312a12a560d58d1c88e7121c34d447188e611c2094c12902620092548cca70741164e0a38592951f32541d04a8d992a060a545c37306ea21ba0e5c1cb00ce30a2543c27d12392a16045812294ff13e453ec06b19c529ee48e895f03720c246184a799992160c6734a6f86820ccc16240cf819e0092535c127004915662ac868694031e5c3cd84bc93d728044cb89eb11cd298e2a685a885eb0e544ff81ff01ae164c17a826e94bf0a840124a5b861231522bbcc970b5515d62bb857494af27b44d54a4584ce29141354205995e08141a64a5186ea0dc443f4a2986e628a2522c0670cb128f6653832094730a0c4f54a35920209ec5be8901128a380c517c1b904f62f1a514c37111ed289e1ca8cca85470a8c1a649bd8172060a0bfc13b02fd0b2e4de82ca94470d3465782030979288603581ca943332541cd465b86d20ae432d49ed93da25fa50ac1b91875283e5968bc7141701840e149ed8b360a144f64a0985262f82502c087040d280614188e693ff121c1cb85c093f309f467d45758aea12f210dc51f043527de2b88ce693e717841cf49ef88fe060a4f6ccc9052a2f824f5c35519f2194436e83270bc20e824f1c38f0699275e312840093a701046b649c78276270e23f8180937f12f432181c105f126f61a0823a8c8715b42b984bc8437024c10d46278c86189a4d7c29f1ad1258e1b5817a902f15bc6ef449187d2124226cc4ff1b050f5626c83d4889b11dc22647bf89c234ba397c4811b611b1e1b58dc0853b066414e461d833218720fec19703f917460cb85d087fb0ef41fe462f877a18ba04cc35d0131179624085e48b730df42dc41e38906078a361c0630ddd1a1e01a8c268cbf0d7c6f6422f86da36720d4c041045d016602c81a88b2712142c945f780de1a1a2f5c39f194e02621ecc61707b208ca2f4c4810da21b7464986df0bc2060c700824519f517961c185b48bab0d843018c9702e236fc6a945cb86c205c22dcc47d1b45164e1c980d7031d162623c848a8adf029c6fe454b8d1e122a2a0c38f053e051c18785118ae20bea268c4770915043603e803102191266065810a88df1214235c0cb19310f86245834399d216d219ec487072e16f2173c147071e0bda172c26704d6020c6db420f86d236b416241e38a7215bc2dc41938a6a12f2091c36102e5038e048817280a710bc4b14051872e1b1a01ec2e7064a0b92016c0191a2d00a665f85aa804f299c0168123142a083c01e8231004e01bc0918a15007a08c4013820f00ce00a201ec03d157e07ac53d403d83e21502014ca1508de1194213851102460d0c235820f09f2064c66f803d03e2078c57b8a19147a2a141dd805301c6135c118802714020064005802900fa34440da82bd057e28a42a581151a9a08fc05e85e90bd6172c32f84990e5e185c575403d8246064c2688ab9157e01440f584e514f60f841188665007a27cc2f2802900e9064e0c981f303e22ac20c9c9af157d048e2668d4b0baa08c401389e71372048c0c9806700de205a091c589067a279c2ea82311372009c03581930246009c036846f08ca0194213433d867a279c4dc84f513a50cf62ea8231004e002c26681b513ce26e42fb859902460c442c98347067a019c13581c48bef13342ea8231004e002c0da801913ce26e40cd8347067a0d0c23582fb0326019c0e2826b0a2212f42ad854a832717dc0c98a908bef075c0ed8ab08463010411845d593ce17544e189bd13ce07844f145d58baa29ec3df8599151d17560f381e315621664565402d805a299a04dc06713d500b64f38335068600b42ea809b09ae272c115804503620b1c2c887310bee1b0a398c9f713ae26fc0ee89c68d8711bc016809b1396002c23286c2813717544f3873113da271c4f7809b13ad27b64f385d50e6227b404d8a0493db279c2ea8731013627b2398ca0b137a26fc0e789c68bab00b44f387310b3a1752398c22b0945175623784650baa17dc361846508de33f42eac9ff13f2275a016ca23142a283c0828a0909ae272c1158045005a16742c88730805b06c4154816b02d233540168a5714c628840ef81f307ea29245288d391c4629c45378543184e15662ea85589413282450a4a23942a002c4e58a08942b279c4dc4a0f93ce26e450484d7139608ac02281b1052e0c6c19a8343058e16444feca5103e6298a4fbc9f713f92826504859d0136282e50581e703b629e2505ca9503a229f2504ca4503d6) (ReplayFast.packedGroup 6 0xe8258fc293160717145f04af1993e354a570c38919312ae61af865f1a5a086a557c4850d352a8613b88e694af2a8463c4a4d83d230d2078c08f01e128d63008381192626f23a2c745165e2f240ef8be8945f053c0af4a0f994e0e7a4b3c28512fd221e0a286bc8e831ac435445d1992a26f22e7c1d3179115f629d865904c911861c483b0874713e429f407388c20284044405f970a017c039838712fd078e1b080e282a307b40f881d7187d01ce06d805f02a20e2c2d78a57170a017c0a8838b12020e5c44380b90722078c4a28e0b1c06070c5058073164a2c8c03582d9163d078e5c2805f02a20e2c4808391128a06e40398397110e02e406d8b2b0e822dea0a8cb8512fe0c6c02f838503c605441c48a0b07460ed22b9c5d10b9d078e02f838512be0544517891c82a3017c1c48385074e05440e28e03141613d42b9415180be0e144af805f07120e9c19c836917a605440dc891e82a32f4c5f7896703720b540ee81db183621bc0f18c11167615f40a882c6940306e45e9405f970a017c4bf49fd8a7a09ba4b3cbd305ae2fba039c07312cd26e61f58b6280bf0c6c02f482d8706309a3b4c3611059017e658805e81370a7c17b405f970a026c02f831b1372017c3b48311185126e6480888701720c3c51a4769970a1da4480805f01360c4451789448f3b33bc0328c988ed30c6c02f473186d204c405481768d671b4436f85b88317059c0c581868adb13f44e481ef13b11456307818089fb271455981f315810e8e0db81c51c0613d41d185c314010e8e13d8b0316422ae40f98b8680bf2e1404d805f06d20eb4480876904f6293c5ea8a4d07460a7c1a6851505f613f467180671c3a2df405c88868a2b2f541d1806b19c613d45ed81e9176e06ac6bb43a3836e071450784f503e62f6a02fc369075a24041b483ad0ed209ec5178a4f17aa29345e3894503b60a7c17b8b2d00be050c578409b81360c6c5bc425d95c22c4c0f989e481371e745bc83a30e620da41d8829f06d2063c04d82fb09fa15b42c08ce300c200b416289fd1371026e14f819d06d2036c0358cdb19c6026c257829f06d2050c3598c19035608a411080250a2a0972359c36902a20b0c0d5822904421acc012825d869a11b4044409b80d6336c04d825d069a294c53281f302ae26ea3cec3a30e620a7c0a38ca08ae72c0c2b9473187461cc450581c509ea070c0358e031c1606dc4af8b0316ee1e745574a098dc616e23cec2d917051cc661483a28ae72c9c5c681f317110e8e5bc83a306d20ec414f82f905ee0da42c0857b0ae60b1c0a887308e83017403d800d01b110ee2e183b087471d043ce8b7881e3048c1d180f083c712041c18bb303020b5c30a86e70bc9064e24181e3032610ea3cece050b8628044af879d03722922500c8f7122e247c437887f88fe0e0c2dc813b14111e763ce895f03722f245d282d90b062f423cec3690f3a28040938151029e019443f878d04420d344dd81db149528061b482c705861634110834d1496294c0ee8a648f3b0a840a7805f00ca1e7443fcbc910fe2dfa3cec5970e891e363c681e703b62ed23c6cb2b039e2ca23a2c74503ba076c59a4745979a07cc595474182ce1d042b9c369053e0b1417c818f0ae615b4500474196f2257c3c689170e8a1d0470285c3123e159c3ce8bed0af62afc52f479d8e8a1d0452f8abf198e16342bd81dd181d1e361b481670372292c6578e050b86331c52f84b9095e1e743c685790ace2f42663cbc903562afc5da81e90b1a2f325bcc0db05292dde58f8b7703e62de265fc29f195b051c65082e6984b31145a481e71849297e2428cef14be3262650c2fb09fa338c033818699370a7c648c57105f100f631b803c98d70e2c1d84af186d20d34578812f1a35309e0ff8265196e02d42968c270ced083e0d6820e8b77373c70585ba9853070c701806b030d309e6488e00970b0e6406a4af79b9e2bda585c4090b552bde6638e0308412a6614f818f1946168c54c4ae386aa16a2558c33905422b7464c4a99853e328c1c685a5137d297e0a08adc8427084c2004a5b9522038a528c11b02e1072e1cb8487039527ae1a980e281ab0c7406a487f837221fa06ac0d513d52826648818090bb17946cc8180907b180c141842c90172b8c42e442d8c8e0e821eec1a114bd03561ee85af0b8a29d406a842d07ba16bc2e28bef0612257a228ce0119a619da1eec3dd135510b653b8ca287bb0a14228812d01aa16840b28ca306aa063452883a10c8e192c64b85f315d6036c21a83551316257c4cb8a63061201cc2168abf01ea16ac1ee840b18d5114614280d508a227dc1b8895e88a303541ca836906aa0e8432286471926114414f85410baa2174405847f030215c409a82fa905b325c30181230b56022c28b8cac88a30d541d086470c061914649845106aa226c54c89c71349114606a82f58a7a0bd206ac0db105a17145438a09123a20b4543835515620ddc1d08647192e171406a8dfd17c208a4531845081ab2ac41bb882d150e0d541d086470b8a036c06a8af706d2175441e829514b52bde1aa83770742191c64b860306d20d04585812315ee16aa585c3770742191436f883d0b722172558c82d13550b162d282030699063e1b481ad0aba0b1206ac37304fa0da414f8355074219143238c930dbe175443280d51562)))) (q (q (ReplayFast.packedGroup 6 0x36cc37343438686123268fc01b001e02b25b5c40b16d52a560cd8d1e8adb0da411a8a95047113f62b684fc9a33118c236841c96430d8c68c49e382ce278a2b6c56d03da07c456c415182a22c82696c35302e5347e0cf8234964f0d5459342c98592348a664c0990c161b7467c4ca79c0635946c24c9f86fa0ba668f82e898d70ddc5024b4588f20ddc5a1c35519e5010e02480428bd70d742f543e188f20f820a8c151168a07640f78b42968b05445a281d516b529ae1aa873291f704d45a54805812220123e4c8fb104e038c3e445cf8b9e2ee2511c369144500fe01f8a6a807300e45354c3582762d2a5dbc063171300ec03d460d8c1a06025a5c47b043e0602404c093011e20225a0c03b14f50b2e2d0829f1aa9011e097812715b9010e1b48043008e0b2a590cb21186230d40f98b4096432c845a881dd16952c860ef81db189d026e150812702310196032806701351ee60e78bb684e71ee413948a3993e0c82139c27311460a043e447b9850a1ee2502c35516422b8a4f3c47b06ea12ce246860d03050a8e1b581650966281415147158e3e33e438a496786f236f2191c47b06ea0c8a3dcc27904fe1ee22f3c477089109ce13d82730f79114636f8c9303fe0a241c684508ba302646538b7c88d70e3c23742f381961a22126c27303f6093211bc3610c06325c09185ab011608da043c0870bcd0a9e242838908d5088e14d862a805b14ac6cd8176802f005c01684bc82a702a408bc12b02ed021e19e836708c20e5c2438cef05e61a2405981650b42045c1a680870446054c0bb40d9854e259c2e88be0805b00b400f80d88ba3174406d82a719920a52153c5d107160a9c2c58e108a93279c11d42a78ba215241b28c6a822f045c15345499a5a036c14b8b8917c10a9e2a482a6849f07ec1274d2d8ba2036c18f83b519920a42695c3591b3d345e0e18a0b00d6057a15bc1770aae046c15b464f8c9e16e2688c355060a378467ecc9f0da51a7609d82e28ba326ac02f893b19fa34442e8823f12ce25fc3ca879911360ddc1a783a10c8a191c36f8c970bca380427489970b5616a428d85190aa21a722e8c5d112fd344606d896717c2343e0c682949a0f0e246e44cfd96060d9418f8d9317de0c1c4af49bd870226f2554c30715512ece1c68bb2971b06944734a8791de0c1447b45d1950e0ddc02f893b123a226c1a785d0965b0d542d5488795ba221c012454789f6151a315c1fb06ae187a2f3c3670bcd16b61ad85ac8497183c309861f0c560a64596824a9607128c60a8649971a239a170c29b06e2271c32482e095432c0c0b8401d82ae33ba00bc01d002e0362195c32b05322a8412542378a2e08da674c483097a15d429c85c099c7260c3234b9b850e0e1c1b28b9a856b0a6c15a44d588aa1352670c29b060a388266fcc930dbe114252dc35314b5177e52885df1bc127ce13089f299ab0e246e64cd3854a0bea665cc930dbe19dc70080b51995333e105863a934f11fc4d34ccb8a5a09ba663c0b304b61a22279c4f3097932d619882fa96ff06dc05a826484c30d845bf408784c2021a171c37d0ace0b8c2dc4bdb89ae2f6a650c1bf04c930a611a8041184f134c0da4bdb807606d25d9cc930dbe21741a08450973707fc4c186e30c1e11425bfc603192e05c41588d5296070acc6a94a5186b204840b849ed8c8e271e1b8839e93070d843018c97130511461c1845093270dec4e34983824632d42d5494585662e6a491c0491ae12386470892306162512470c307061224aa1d7c387050e0eba428c0411af902ae00e80110155173e2e78be8903b010401f82c29017005400580ac8ef312041c18180806f00dc4c14677870619da02fc779031a017a21dc36b0a7503565bf803b0585017e3bc80d513ee202c1b180d5061a1de41c683b1053e017c29d85c3087514ee0968b7b1bf910ee1b180d5061a1de41c6829f00be226c4d5885d0a76180440e82c681ab036c21d80d513da202e02f80db052e2c0a21dc31b01ab10ec06a897e88771de4405839506c610ea405c80b1bfa04b402f89ab1136036c4288135070612040c0860f0c2a325c37388e10b7222f467c895091c3264c67c88e090a3057c01b8d3100f5202e44d895f1356120440585b91349202e1bd805f0dc61b9c3018615030204ec405481d94a2214440e4a5186c22942581cb89160514ee2a68779071a0a7c02f89ab0a76217440e86d11aa52e9612b8cdc971b147c4cb48518c021b4463c8cf910a12e261428281118d2e1e0cf819d04cd184630882de970b38041c184811b5d2dfe1618b790365298e26b852494af0a7c2ae855b137d21962d28d328a770d7c14f854d14c6295c368885d10c914de29b853b09792cae09382c6829705340a58024965315f40358264959b0dec56642db86fa12042f282db03010a8e2d182a2859300fc02082c88afb15f41354513966a2cac0e98b28810f021c289421384262df61a883a0954306dc17b477980be2474550877903f619444cb477980be239a3bac7750ef200925bdcb791b1e0b0a42ec4810706217210cccf91a5a086242ecc930dbe21725bcc2c309b60b1a558c485156104c61b58131059201040bb49e3853e278a2e8c5d1164d2dde30a832c8433024c28f821896c707ec55c4b2d836e0be2593c37707412c960fd82149647170c7024b21993e) (ReplayFast.packedGroup 6 0x6c0f781f1159e27341db84c30a0d097600183df05822b3c0ee825c8583000c1ef815d139a077c12eca9b0d1634620d7c057198505560018a6081d300cc579400381d205540018a770b062b7c0f981dd03de27845568b89020e293a0aac0030b1629ca07fc4c309ca0b3207ec01b0a0d000626285430a0e1a9c3298d3707a20f3400089da80c313ac501400381fa166c03080fd00060cdc19f85a102aa29b42e283ad01fe06bc54b81df139106be0ee8a4a82ab29b42b0833f068a055c17d8a530036055c0ee815505b228ca0aac949088e07bc51b86cb1475018607e80030ac2018400d833f068a2c342cd8ad902aa055c51f82fb1a9d05564ec815501fe13f20aacaa303b62b6207fc5a50b42095c1d140fd800613b4030801b16262c6c57a84c50a0e1a9468084191986015c50f40598b4a1ad2001c0610006128407480fd09da158400d80590986167c28386a70ca6011458e8af51aaa28c2022c0451b0d01661ef80610006128407480fd0ac214b428084ed00361694160859515ea28c426280350a0e1a9c35286531a020f3c02c8a430a4601ac58c840b141a1bbc12e40fd81d213b4214801b08c616842c785c50b36130c07e85070d4a340402c8d3d131626342d884890d1e324c62c888b15c203fc21a40fd866e0cfc1d640e980c22992001c0030336168c2d284bd00361dc2060ca6314d1000e03084db09ae12fc276801b00062c245778b170a0e1a9c35286531a02355402c8a2d02aa2902001c50b09b612fc276856100c210a41dd801b000626b45878543018216c42d98b130b362b642ac80fd0cba34ec0cb81990f2a169c074848881fb01640aa8a3e818316844c640038a1613b41dd85a10a0e1a9400185c91312158c4c6400389da141c3528d010006330a030c4350692030407f84d307c60cfc67284f504ce01845278c9b03ae292a030c4d300ba018426983df08da118c6c883e300da2d0421340c188c60f7c26983e3035d01b61a48337018101862cb89e480bb1694291401b8c2e006c0368a5d13760fb452c401b80da00ec00d805d184e01841f28af88183040c083823880c30174491803b184e006c03080c107d62992060caed153605740ee8ace80bb006c02e8463003201b42d2846d0b46066c07e841515f2134c06084bc882b006c03683e580c22a740ee815d15a103f600d806101fa0fac20a830303ba0cdc1a28a9b02b60f9220ac337068a05740ad8acf07cb17f416340fd81fa29920d7c46d084d03f600d805d00da11b423184d30edd03062788426803700ec036801b094e06d419b8345093e164453280c107d62972060c3c114b1006e19b834500360f94491401b807601ec20a801b066e0d140cd815b02ba03046ed8b7b035d030601d806d08da0d2403d841501fa05740ab833f011203ec06084df194e13ec52c83e914b913ee55e8ad503aa2a7a07ec6ef01fa022220ac03b068a11a40cd84150049137e1a48337035e06d426b8238882b055c0ad811880db01b430b8a5887cb17f424f41959546075c560406d878616942d1819b00da12f41f2819b0b4616941e1806d097a13dc26f846308b611b41a5854709fe2c441f983f5098a0ee427d89d5138227844ee84151366092430c819514c6276c28585330d7234ec2a189df03ba16544e4461983b2271227dc19b07860d241a2846900762edc0d9815702b604640128ddb0185127e0ad815d058d01b658883f307ea012c4ea815d0bee2b540ee8a9e8097136c26b84c507720cfc1a284151a7e012c036806f00c626dc4e089db13be26cc273841313ba142c124849f13c2162c17b84fa893f06542a182dd093e06f630c81bc962313cc5324a2b869211b41a2846901fa040c04480250072055c08c44f38336134c27944fb8b46168427d85788ab32c3c5768b111456150c2ac4d57805e356227fc5a50b460f0c27f40018a32000469d4d5587d61a1a69bc4c507ea34da279c5a50b460f0c2794d23808208a407c8d229a9b17142cf4af388160f3a531c5a50456298a261c4c509862bca5c4c061171135261b381768ab30ac42ac4c758f8a09fc3f64c41857a14aa5dac51303d6077c5da4c2586ea11ec67a4c238c9a2c8e338848a90a30e5c59142bf857e214259fcc2503b6073c59f44eb881600cc2758d48965f2ee45e481d1165d2e361bb847d1c1a2c9a5aecb8d12752d1e14583b4967b1fcc28f87c483cf079c59e8b5d039e2d1a0f3cc4103ce076c6114c41985a07446204a7b94f6109a1a1c4790685312e63a8c2f039e312a69ac5cb1a6a0602221cde10aae110a64dc06719b531661c1818498af0e041f04b8798b20fd41f88c5688c30c4464d417f86f605fa01bc101006d0d1e1b38460804f0d1c0138517066a08e2316c3790c590b965c382e49a97120470b4a0f86da371a267c353141d083e267820e8bd30dcc2f44ceb88f233ac2454d4586be16a26a0c35d02e5340e1aa8528805300a42454c8f825e06ac161457786aa15da507ca0f02e5226623c847b08ee22621a0c5d502460d046474c6f86ea340a565c0b915953176231846d08451836306848c89ff13fc25e4b5988f618043018c930d22060c073848c96af2d5c1f58b5898b331641f68c5c98db31b41f68c6e8087010c1eb4b5188f233d25a7c35319e92d365a88b4d07d62d3a69fc4a107cd34ce1ae81709a63)) (q (ReplayFast.packedGroup 6 0x41c0f78bd881d312bc253850881cf1dc4073859707860f040748bf107de2fd2074c3e907e62ffa073c3c307822fec1f48c0281cb0fd44dc40c1832e066430f408386c60a7c18685d480db1bcc02f875680d310245fb406386c2180c64b8b0b024501863018c970b9610f46a9405d8d420fcc65d405985da0baa025cb87169900d626480e8803707940f08be880070d8465485d68003185c02584290182016422e806f00da066c060805909fe12fc00184f30002012c00d803515da2b040178405079e03bc61540358336030402c84ff097e351c00184f3000201c4025801b14b2355c32986a703e213f417880351591016600080c109e601640ca81df1495016600180c109e60004025801b00b22bb401784c9080a0f3c32a8669086603042798001009603940758a1b1a46280a02cc00100b2077c54d40598096000c000801b1aae194c35381df03e62a5c69784e30b162ab2001c0c109e6000402c8b090006077c552400380b2030402e8b1500de1a34001405d8006016402580c100ba2a9422e852d085201a202ec059018213cc58481df000101665318002806b138c283400380060304279800103362b0456281df09ae13fc5494003818213cc00081f100b22c22000c04b0852000c0cd800109a613cc572805915f6101468c85a50b4613c43c084bc8003000c52e8001006a017453483c30b4a168c0cd84d714c613fc25e84f700c101760cd805d15de135c53184ff04b62ada02ec01b09c2012c26285070d4e194c350819b14d208c426b8a6309fe0f3201ac0010786012c00d85a50692168c19f819b16122bb411884d714c6280c27f84bd1582101c55184f7161a099c12189048003000402e8a6514b20cfc1a2803500c6351a036c68d00d3095462e406385fe055c0ae82fa806b012c20283c3003616942d1819b006a018427b84bd09b6018c555815b0daa2892031c1d903ba0f42030caa703b22b1a01ac04b080a130452584e70096006c01a8cbb170100d601a803302b62edc08089e880bb00041e1804b003616942d1819b13b227744e684f7080a12f426d89df00ba26c40308d2f0d4e1aa432986690d0e26d403189c103b22714114852b057a07744e4406380de1a3434589c51366039c219406193b2139c27189c113c201bc3468d3909f9017620284c10d42195432986b10d4e141c24a84e70a422704108806f0d1a2712000c04b003601744ec89cd09c200044e28063136201843504063809614b42148d2318b90006025805d139a10141dc89d909c2130429685170786006c1a4833f068a11a4138815509d624344d8808304ce010427e806905de34e41728595023227844ef82bd0002155c49a405d8096006c0cd803b00ba01b407e8062810709c42968349067e09ac22e890d048a0b32031c27100c614b41e18349066e0cfc22d81af010609ac22e825b83b22a6a041c0f701063474012812502f506be138851706920cdc11c89fb0812084446b406d80da128403183e680c3194c030406d80ba00ec025801b036601b41148ab701fb10144c2406d807606cc10484c10096006c03689fb08121efc3a08d2480db00ec0d9820909c21304025801b080a349421280618d4e34ba02ec04b15da1014248404b8006006c530805d0a2e012c0d7806d15f22bb44ec84c904b61b0c03080fc80db134c27989d11b220f8c036825d15f906be0258003035e2be415f859916010afe0018ce515a213d40ed8a9c835f13cc532804b809629840018a5d01fb104c536404b94c2140c0d782bf01fa13f453081af018203f427082bf009607cc529404b80ba130400d8d61139a0174260801b0ca603a44d8804b13a503f606082bf09c2017428584c1003603f435386a50ca61adc527859507ca0f7c4e689df01d21a1c4d883a313690f966a1845c87bf1654329805d0982006c0ef8a9b155603a434389f1144a0e8e1148c4081fb017426080fc857f000c12d8abb020e097601d852d08da118c53d425b81fe293a0d7ca6100ba145c06081af0076018c5db806d1a7e06ca0d7c1af03e227320d7ca610182138402e84c1003613ac0d781f113620afc4ef8cbb00361a1c4da804b008906be138850309f9055611f824308ba2702060c00314b90176001805d00b22bea02ec19b078613cc02e8b0909ae298c27f8ac11546075c4ec803b00c62edc51581b480bb030402e40ff820e2eda02ec349067e0f94666845c8007055412e800307be169423685a308c616840cd83a301fe134c27884bd002635d40da805d0a7e107c345825b01ae06bc5628aa503aa0c7456d41af867e16842028783105a1c7a07fc25d0922101420380ff161208c450140ff882a09742488405080e006c5318b09140e274c69184db143a03fc0d744918036261220ac00307460f7c2368463083e1a2c1f2c3e5152607c40f789c102ba2a5a1f2c1df03b207744e283d182ba2aca1e6c9f503b227c21dbc05701c21242166ca1b14260764508425d8b4a097457684d3059a148c57742cd859a0e8e1ef80031a310b36166851704ba2bb4269800315d216942d1819b09e212f41d189fb08121e021d1c25d15da134c0cd85a30b4a13c425e8013036a06cc3458a9b0692116c4e98ab703ae273407b8c9d0ad90b3600183df058311b4693425d8036139412e8a17035e198c35582c1156e298c6978aee8583) (q (ReplayFast.packedGroup 6 0x221a1e0c01315a50e8e0098ce8866f004c52b4333802614da0c9c01303250c860098a5e861b004c55842e980262b72067c013019d081600982048583004c54c42bd802615d2158c013137d09ae009864284cb004c6ed42638026205a12fc0131a35079e00984bc804b004c012402988f200a20f2c437088505ae0f381e502d607a4529425d860a271a12cc51f1269079e53b859714c907962cd8a7683b312a4291416b8002291a032c37506a605cc3018b590859009e009838d03fe0a7c6518ac302d6009c40e802500ca32820e3c01301461a5a00ec30b04fe0c82009c79b003a004a0c5c30f1af5004e009877082ab0a0c5be407b8192387a019c6450e65008e1428b44803707fc144826a803309c41354017864614a41228cea8027004c2e282bc80271e6c009801d0f41004e00b872707061e6c23d801900f6004c146801b07861234357868f19261b7c0c181810bca02d42e68749048a1e442238bd8803301ec009801b078610a4690822f0065005e153801380661e6c00e807b0036004c0f284b5095e129c1e184b90032005c21a84208033006c1e18019086a348200cc07b0f3605541c4801b0026079400c8c9d197a062c09a81470f221e843a483810ec61d640dc856705360ba200fc38503b1004e03d801b095e004c1c3828703fe0394522401380460064009801f038d07961c38287196d078623c81ae83b30c346c241bd85622f12074c69501d207840f281cd187d03a607481cf149903be2cb8c1a80f70c7c00984a7036603bc25785090032004c03d8c1882ab11e423b879281fb337c66840ef81de06f41d580190046004c00f828b038e055408384a7036612d429280fd03cd06f607780190046004c00f828b038e0c7c25a84a70a4a004c0d980fd1895065659f8bee81df0554214879b054e03bc36d8671091a11ec39340ef81fa129c2578509002606cc077815b032903be257801901dd06562d585d706be1bfa0adc3670ce9055600d83c3078a107424287270786006c21080b5078a107424184750f362ad424583830d22325c0aa40e99862074c62740e5862632c200dc3e30035035e203840516dd016e1b983a080af2fcc5b58c0680370fbc25784b50a7e14b400d85970f36015c1d18c0a80af035c1e183c5019a107c23a80e50b3a2d1a00dc79b095e12d429f83ef01ae14b41e183c500ae0e8c066841f08ea016c07283870516331400d825d070633aa072c3ed0f35016e1f783c5078612d4257853f019a107c23a846508c61e6c253852301ae14b400c80130b8a166c145805b04be056c245405b85160e1c13283331bfd015e07284b5095e14fc1f7823f0786015c2e285830b3606540748c47190231f463884ef00b6345416b81bd0cc9065625784b50a7e1e6c253852307de035c29683c30032004c1e2826304ae097c20f82c108ca11d4244815b832a0d946b9823481d3056c61e84a7002607bc0f48c3301d22ef20adc4a70026074c0ec81dd177a3134074c2870365015e1e183c118f631fc64184c500ae03a4624405789ca098c5c580571ab903a65828b07094e004c0ee81d303b231cc5de8c61036606d412c865a81cb1e6c1f7840b01d2104c2c1859b07de03940ab815b066d104e1e183c118f631fc1f58c82881710ac3c0416f8236022c0b743ed89161a3c36f87a119d638041f643ef87de12bc25a853f031a1e6c214852d091e0654201cda50b3632c21f7c79b085212bc25a853f031a123c34784170a5a1e841e183c50d5e352c1f6c3770e350fa66d3859b1bfd08461ae821102e5065634781950d21035e1e183c5090a035c20f43e586ce0eb21f1c01d0f350f7e064868887a7325467d43d188f602e41bf84b2879f0d4c612434986aa309215ec3c1057a2fea00ec033003a0bcc25a84a70a460f043c887890ee21c9c3c08477086e0f2c0b1842b1c2619cc5fb873d0806029c5b4434587160d1200ec01d086a120c1e18019078a007c684841c8037006c37e401d8d120f3420c83490746120c1cb801d01ca1dc21e6c0b30b0627fa1d1c6f908621dc2072c3c3078203945b283eb07e22d821a4c5970b0e0cf21a2c5c31be103961e183c118ee039463e433787860f045fe8ba717ce30145f98c09172204546a842ff99e20e7a176c2ed18da2d6a178c5c518290b361b182cc85df0a7c1c8851085db2d5c1f883f518d10bae1aa8dd885cb0d6c6528de0859b0a7c18682c6857f0e246fb42bd8786300c07483eb18210ac659d81d117a5097600d871084b71e3459742558d22325c6f04243885e33d2106c39108c106be217848c832b1b7c64b81551c021c520aac78319f21cfa07ec7810a3e1cf2077c65919fd03ae18c8b2081cf1b042f780bc80db11540bd406188f60dec30640338e1a006e3b884af094e0f0c00c80130782039c074820d006629645f88bf317ea0fc4598815d17c607745e5807b1ae6041c5dd801b17ad00ce3b880e701d203ac1f683eb180a2cd40ae8be90066022c081812302b6180c3058b930d221b742478d53056201b2019c77101d60fac07380e907da2cd40ae8be900460064009801f16da00cc077815b02ae2e4c5d4811502aa0184130865701f90556348848f0ee903f664b80611aa6132c1e940ef896a129c2058523181903ae3b883c301ce2ff40748bff18060fd459983c30032004c2cd8be500f6) (ReplayFast.packedGroup 6 0x8c45e1404581de0124607403b81de303c01d8bc303d2130a01dc04d180201145e880ef181e019c5c4803b00562fe401b823d020e2dcc5c183b71811019e0f78bde809b01142fb8bd0808b03bc60781dd098500ae0158b39008a1b84607402b805601341ed8c0e809b07ac02640458056019c5f68045178607ac0ac8b38808b1374022402b81de303c0158bed00cf07a4026c61717850126272806f180100ae2648bdf01de303c5ca8a7114e6132c5e8815d167213340158bc3009213746bf84a708ea274c0d98c0100ce2dcc11083f11706095c06e804c899b057459c80ef03d6303a265c0ef181e185c655406f89ce13845e88c1700de1a32264c0ef181e13240f7c1ef0985132659c80ef03e2303a026c04d182d130e0ae8bec82fb06240c3845502f913061a98cf2866f0c4419b44bf8ade283a253c0011b150afe1b182be875f0d941d742ef86220bba24fc0d1107d0cae0008a88864b0c941954337871a0cda021c6c5008512461a78ce087470e441d1421b86be086a160c311058111d60008d80841f1334107430d83420c3217fcbb30c890bde1ba815485c30bfc24540118e760b84008407f833e06842d0838b0699004639d819f033609c403f8a9519160db4008876c85c309c41b282e085cf19dc1228e0085c312dc25484a685670f9c21041d999562f42070c35306ea11ec1e783a101c22a320e8c37716a1038e1ac80e2839b11d424f874c837710bc3be4191897202e42ee4133865e067c0cd807f0476040408ec19d033607442cc825a80ff12dc0ec404f833a067c0d08a4917a6292c6c6402186160e7a008c4a90976157c38584c10022008438b807f0e960dc41a9804f073e308c23b8750809f008438b807f093d00861a9837508f6308c1cf83a1060609fc184872905ee1d2a008c021002204cc0cd804f172d01fe0ce81a1062e0b9a027c04f061601fc5c7830b03362ee418582b3039a228c571407f833a066c60f89451885013e2ef86eb06a605840ce819103360c0c2cc83170eba0dc44e3829b000612fc26786450c8e192c31d84c70aa2180c64b861b041601fc2868c8715421cd4018811d092209c40dd82e119c207d4610804f09c6379a0ddc1b9037615ca260c4a90976157c010801102661c2c0ce819b0ea61e142ab812117322e745d1830b03a62e7c2cc8ba088db06740cd846d19fe16645f042f786ea0d540ce81a119e6122c5a582710d2204d464b82f7165a0cbc28b8a94897f2bc41cf44bd88f216da202c58b06790b761b98cf285af12f416e82d717590b7616e8405186112f66298405175d12e623d8aca896b18246d044af895e1cea256c73b095a12be28f877c895b12dc25484ad095e14945ee44af896e12a40ce81cd0a4a2f3a256c19b096e12a42928bc0815712dc254819f033602ac291823a83a32ed42898bcd03a22efa253c5231529127e184874a892b1cec67c877c892308dc4f64475860e0c2c3ad42538c3e094a236c46d033a066c5dc8bc9039a2f52236c19d03361ee45e344698a4e060220cc29f061e0b1a20ac091099d0c6e1b982750ba1084e1ba827d151e2b2a068c41511f203444a38279042624941a7830b0da60c6c3234415831a2204068894704262494185834f0e661934338895f031a10644404213842637f21a3c0cb0d79090e1c980c9030d084e1a38881082a03444a3821304fa09d43f380a7117d084e4a980d1128e0dcc04582430fce029c45f851f0425111e29684208487254c068894706e60d1c440808b12be10bc1218689016a03cc2f9864b19ad090e0688243128d0d1e045895f01a2251c23d834708d21f9c13e80b91596184c2f9844701e511a61a380d1128e029c45f895304ea11961ba840b8a3e10f21a3c95f08f6254c20587e7014e0d1a231c5d919f1102e068894706aa257c217840b184a0a0c45f441988f6122a20bc42f1849102e4af842f11f211ec068894706ea0d2424689e704e21a3c05a84170dbe25842db852d083104a613a86d281a3257c4a980d108562532068c95701a2220420581291bfa2494209cdb51bc104a609487e712a60344440840b014e384c45f412992be0344440812912a6104c4ad4129863e04a2223c42f12a50d1e24588bf1bd21a4218dcc971bc2255a094c36707620ed4094828d0fce254c1c5896112ae257c21783468253254c45f84a30a3e3052068c4470ec2257c2318691192e255c1c48de1124a0c6c1f28271090a32643ce80b501a204a44a98d49085e022c2fa446392a60a9c3f3842f091d118623b8d04888f0a9c3f3443d86aa374c1d0443386a6023c41e8d40883f11e420ec5d91bc1039e0738532883323e42e68285128d105e29e8a26882710bc23f848d0d22325c34786df1926170c4b0841319f222fa121c27d12c20ddc1aa895f08f2090a20ac18d11f10d1e4af8479091a1a3c3488c930dbe180c64b81e319f2378441f88bf124a104c4408319068d104e33b89bd1b563802205c47b12bd101e1bb83e083cf14e429a81e6880b0b6416a8c3885af2ebc16b8baa87df139426283eb0a0d0fb664c817d865e05f2158c4ab06220a7c25684a105610f8e1418a3d18f104362e5810d02450f7621b84770895095e27c825700b20712009c01314450f1600983dc808f004c023403f802600fa01cc013007104a600981288297004c0a543c38026))))) (q (q (q (ReplayFast.packedGroup 6 0x1163988c9d1bfa04b422b80a101e6011419c811901fd033e24185bd0ad6033a0f3c31d15d5077e13a8cfa83bb0e0c0b18c930dbe0b6c31d41cf8c021b4410885d6838f00142408383069e0e8432286df0b6e16d42748a05087a15442aa86ce817b02f42f681fc83770cbc42e41b18c1e1b8c2f287790ac204d400f41178266045a002c799037600140d88798837b180434786d102462c2c24641bb88ee1e3a0d8c3bf077a0584339413d86a604ec23f846880d30dcc0d84005800a1e3a026c36d1b75001e67c827519f900161dd8007000a1c1403486fb027a1c3c1168689026a01342e18aff083602ca09ec00700d21bec0ef8aaf0e0501a6003870908ee058c034870f03ba152a034c007000a1c141c581630e1211dc026813502761c0c18980690ac20bec19885c31b250136003870908ee071a002c0070e1211dc11880070e121bec002870f009a19343388588800b001c1cb81bb000e0014384404d800e1bec384870f06ee08940ef85610e06051c18b838f1b0a1c041a78020800f01340de81e7039e1bdc23b83b9077a00143b2842f0912384c348872d0cda0db4704840c800b11dc24e8007000a0efc24b849309360eec1aa823104a6122c10b868f0d221a6433f8c970bc2179c22585ab13f20b6409e85f90bf617fc21286bb0d9214842b4842f0a6633b20e7c6f10f0e073c0f541df88fa0efc1dd81de83cf1e640de86f70efe11dc6a4808b07720ef4217840d0cda1a4424441bd825a06f409583b9077e0ef423b867307ae29520dec1ef0f0d06a60a18149026501360d4804d024a04ac08d83b9077e079c22086790cfe06f409681ef025a0494095811b07760f7409a825702fb02fc0be41e78f0e1c8405f823d0d121d7c3c58567044901361df83bb03ce1e1c390877308ee06f40bb804d06da04d439b844b0d0a33e20f3c2070eee1c8c13280a3013a098c0f3876684cb0ee41df8dfd02ee1d541b685570e7210fc685865e84c70ee41de808b0146027405380f30e72090c28f87430822189c200420788ee0efc1dd81bd1bfa05dc1b682070d02112c09a804d039e1c62103c3b9077e19ec64b843f0aae1d3c67c872a837b022c051809d014e06f40798346837b0ee41de8713037a1c720f3c0f303cd06a623f816307720efc1de81a91bfa15bc045863f0cd608c439c82070eed06a623f816304621e1c0d48754817f031405f423d9c3e08f405fc0bf0025095e1df872108861c62129c3bf077a0a0c339832919e509461c480aa830f0e4c037818683530ee41df83bd0aae06a211ec0c51c3908c61df83bd02c619ca112c477077e0eec2f380690bb60ca4707421786aa0efc1de82e1065219ca103c51f082107c62e280d883df073c3aa41eb80be1d520f4c68f09a1079e1c480451839021e15f808683bf0df42b384490bb6383a0eec3bf077a11f431f4069877e0eec03441c7877e0eec0e341d98aee1b8a0e9c3970155073e1dc83bf1bc2155c686406980d236220e6c135068d072609280fe838f01a4340844a837b33e428f86d90cde10420ddc46f0dd906ce30181e2836309f452d41a99b52114a02ec29f06222de402e8d84815b089405641a186ee07ec1a88252833f324c36f82e6833b0784071ccc101c501a61de83bf0c7900ee034803a833711e423d889482e72a440b9419384fa33d20bcc35103a105765aa81db187505660648268802300440f3414b80220ac2013c011004d04ce00881c6808f0044023403f802200fa01cc01100710476008814a81ff00441e140f380220f02077c01107450376008833681af004419940cf8022064a055c011064101fe00882e880df0044067406d80220b02033c01105790176008826a80b3004413240258022098a009c025002301641048011002611b202cc013095901360bb8179065e011622a8cee80830d3c0e8403b81ae2da2009c045096e12a40ce805900ba004c14683a9074e14942578a67008232ba009c0450076040400980670099004e02c805d00260132034c05701ae01a2026c045007603ec147804d0b8a0162009c5c5008a04cc0d084b1095212ec2d08013008a04cc0ce819b00da07342cb85ce80db06740d08c9080cf067c0cd83350a9101762cd8059833a066c02e80591789017625884a90a11016660881d317a5013e1af8cf90a3e085a026c19d033e0e544fe404986d20b2a022c797008a1db437a81bb095212dc2918271033e066c024816506ce01fc027879f08f212343488693192e17cc24a828704761d1c04580f30702092435740498efa1c2c664873b06ca02aa022c271073201141a48d0f0e4901160dd86f480830cac55281cf15b500ee0ce819b023a06f201acc930dbe1de46eb85e4805f045402a85c68057015403e86cc801700ac5fc80ef181e002c1f583f307ea30046048b3909922f7c2fb80ff03b100360368cee801700ac5fc80ef181e13145388a7300762ce40f881f303be07ac5ef8bed17a22f0c022802f1812002c60985070d4e194c01a8b73008208a4082880b08e9002e26b822b139606c4006800b05760ae40e482510956081c02c81c2805f013460080ef181e07c45ef804500562fe401784c500ba0fbc5b986a70092194c6ac8c12809b03bc60781f317da07c45ef804503d62f0c0ef8bd100562fe42628a7114e613640d4805d16e501260778c0f03d6) (ReplayFast.packedGroup 6 0x16e2044c28903fe032203ac0050402226c48e835504f201d404b4009814e02fc0be81450111001610085af0b8a001458181ff051212fc0048862800b058c10080db0f2a24740fa81f7000a218a0fbc37706da00940a980a702ee04940cc8013018e042413882e483eb192420588e6834f031c009409788d6257c04689a480b311bc1a3833b028205140798059018502361bb864e80eb0c0c184830b12be24ec1c78cbe80670d1c0658141028a0164084400986a60ddc00488e70066257c43f89a480670a241a58033061624ea004c27f0ba1001613c835309020ddc1d083150c8a191c3258d2d190e324c36f861b011a025c3bc81831c02179408a8055000a14c429782470492098c00485e30c3e07742a2826b0c3a069c18581f703ea141403a420192fe0bc44d58ddd0401092e323839284030fd4100895f0496218c48e82c513490806239889b123a0dcc13c89a508fe0b94100886285cb15bc4d0893b06160b92064c07b0191092e1b6856f014e2684125893a85e3128c32482f10c92239c1a8840d07be226c1ba840f12be09fc1848dd4881f27dc206c8e7123a09d432484a3051e2f72205c27506e610f2202c0770025100614f843a87eb0bcc44d43f3872233646c28a7f0b810ee6093812f00250b161a982c4840326842ef893b06d20bbc0fe83b8833308040614197832e066431d43f18c3a00221f6c51f07da33e21f7c6b319f10fb64eb86d887d7338c535403388a200ca1c9c37304f22b5a18ac3770c02180c0cf842c858b0dcc13c89931926191456b427b86161cca126c0b5088d068613a830505360682086c1150219080e1858a6a831f159c13c8b8c81df18e4126405186561f2a024c311053e059c02880490406063c2ad80ee835b0d8c6c9411d871615c46c98315196901460b380490622014453740678b361012028c5a106d2278c1008391053e059c16281ad0356019c08e89ff04f60142064c393019107f618881fc8367122c0d9869087bb14b426a40c981922ca412143db99f220520e7c645039e2df21a5c06d06960f021ecc7f318f2235a1eac42f1c250f0e1c68d1287830c4401343bf865e260a0dec361037909361bc81b904990ef621787d0877705843048c78877304d428a4093812620121dbc47911390ebe67c886c84bf10bc401408984be022209ec37b0279045e0078116839304ac0e4420786c6081a0a5c38d02950ea61ba8468804f0da401343a786e60dd443843a586e60ddc3e943a386a60b821bec47b1a090d76215896881db354c2a181230bae025c04685190a3603b219bc373066d0d3667c88b886932cf421e43419c2633e428f844f081d089e0fd8226866f09d4205433586060ade13881d484970c1414d82b682530d44094400786aa001a113c35d02c20a6c25a41ed99320cec12583ec83af232c703897283ab325c113415d82ba315462281d716bd05760ae81ed03a9089e6e182268667165c0a842358c2e0f6411a4239985208e20eac1d5169108ce11c84d70465022600980a101110cae217890c865332e42d6432196461b9a189c42f10a5016e13e805a8603098434842e9885e0f42160c2c10ff50b6e3d28a510fa90b063d585df0fb90afe23d84b2850309f4438427b8d160a7c180404387aa010a12ec58f0b360b1a12bc57b0b0a0b1a129cde112ed014e2188052849711640444193869e064a054c34f04b9028605080a8847b10bc4c842258aae223210bc42b091105ce1a98172815302a4009418790c229444cf40578ffa015c0c3828111c5061e0c3821700ae1ff413d8918830f015c3fe828512f501ce263823080df078c66081e0801b0e4c0ff836d02a600340c3806f01e601cc64c400d82820494006403d807a1b92038c0110495015e4d2805700e208943fe4057831a015c4d2406986ee094a02bc0710ffa089403887fd00d201c43fe823d00e2095c02b885e84af0e5c055815386da054a118c02f1a4908961aa8231184a225a07accb31bc10246050845701fe03cc08c4071812201c44bd40eb850e03aa038c071134903b6131826a80e3063403887fd042e08c40c68df311321234348860301da217a038c7fd0462085c18f8367068a22643fe848d0d221a4c64b85f300e2089446c8de1116501c60968dfd16f6022c4058d1f053e03d40388a2e842f0c7c1c38365050e0ebc66a83e50b86085c44b42278c060d0202ec36902ce0a7c0a3838f1c3e0b14023805c84430884113834c832328d40f140918ffa26944bd8919132a10bc12b88970972064464980910d1e217c0f083451351095e3fe89a5085e246470388e3057a217c04881e304ae180c05a86910d1207844d442bd871202ac15dc12b0152352215cc5330d760ac2017c6b105610016002802e80570014015410d800a0432004c00500110ac6002864084d700143334265800a1722131c0050ba501a64ca8a3911c5015e3fe899500d2246201dc03b00ad086e13b81fb0435095e1d2812284a70dcc48d424b8af627fa0bcc28302f108f648c827d168a26a2111c29b12cd03b663c81e311a903861c0822281bf0a1420b406580ca038406f80ed13cd08c62178994844b12343488c9719f2265210bc9a91736217a103c38b0b8637da0fec29f0ba907be1c18163137a02e40fd872f0ac2092a043c5c3010d070e70181c300d62a0a0f5c5c31b71)) (q (ReplayFast.packedGroup 6 0x60c64289a90c8e090409a82ef18de18ec168895a82630134478405d84fe1192026c047026206ac02e8363063a248423c804d0ade0a3441781d51a090136438892106c6015c0ee804d03fa06c2026c87f009a1f1a0eec05710fe0e0c5a58ab519d60f8409a80b50a5a158400f8825193a10d426a405d90e201744558cc9121901764178c9d025a35240458921070601742148ab519d602d41ee405d870611ec24683430d1e15846498779121a04d41a0801f00b906ae10381318262240c0d581dd0ade02b441741dd86aa0c7402b81dd09a20a7c05685290d22325c571854d0d8e0a143d1413d861204f20eec05706ea0d542948b4b02760a143e341d786aa0da417f848a826304c40d541a9853e0dac0968dfd01ab06a406a41cd86aa09fc294413192060dd41aa831d123204c4268829f0a521a443018c9715c62cb42a686c71156084441741af88f600a4245868f0d220774301820b024506ae023887082e304ec18483a8828323ec1774051877a0142015c37508f61a3c3488c930c0632140c18c87005634b2098cb4b027623e2086cc9d08b604b40b2831906c60e1414f815b0442359a056c36906aa0dd423d848b0a520e8c19a8690810b0154086817080bb229c4c988a08093207404280ac808f0124023805d054e240a02ec049008e23c4481805710a206bc02e87d1009b11dc195848d0d1e1b7c1864047809a0a9c02380491259013602387db0262011c024804d125a0d942e18d06809b011c02b804d0262012402382bd125904c602387db0262011c02b8477016220dc10d8e19116d02c618f8291016104c60238049115a09dc0fd8651124d013649e804d106d03c66a28d53102102c61c483e4808f02c41cb846f01e2011c05840f181622144058804904e60a4c2a081cb0262150418e8689016a2f1c5ea88470372076c3ef80f1117104c618e83970d1204c415180118aba00441e641179aea096a065c311049102c60248117054e26044be831d05ce00fc0b380cb090a11bc1a381ab06720cbc19f8141039a10a4061881d01620ffc2118661078e11c20e6c97b1a6216e44a34117839a01244c0811700ae01743f68381128e159c0298342822f045c3f684791c36232208bc117039b0e247028319035e09442c78abe835f0e241488c8c828b0e247028319193a011422a82f115c104ce0fd8277157204be2a68130822f045c42484790f4a04bc02e8845107216e43738671035e2102097c8151c0e210208bc045022e075c3f74117825a258c22a869b12fa015c02281170b8a0a4c13984a318ca2cf40298488822f1a3c34886df192e16e4039c34d127d01361c08ceb18ae14bc298856308f2122c34886031c36078c23c848b0d22325c675816106c200a42d480c100e50126026812f0092045c17988f2822f04bc0268049022e03fc411411786ee11e4097804d11da01246648173113e09c4019404d80920bcc024812f009a20dc07fc0cb090a11bc1a3832f02820514099811703da03fa026c93d08d60d4c49c82b712490026026822f02a6049422c8008818711bc19d83470932030c0fa412f825e012401f82e705e6079c4158825105220c42b385b90dca176c0e6844c83cf0c742378339065e079c48c430d924216e447c42e7871e0a7c1878cac825f0124179812e83a70d4413a8b2482f3127c2dc885e825f05e4097804883570da423780590672323a097c36908de016419c812f03560c74161417386a605cc21e840919e905e60248179007f32746fe80a3013a00fa0bcc04908de11ac19c832f02f2074c41088e5063a079e23b85d51a09074e1aa81d310360adc40941d388f2238c45f81d311ad05e6237832f0672077c32686710b1205e419b885482f3077c323831d0ba9033e426885b02f22062038c5670b721a0c22640478d120e5c18e80cf0156011c55f81e70ab601c215bc27906120232098c6c702620c320bcc42f02f10a561bb843284970c4c67a4049809223c43e8824b00ba011441788f906e20a1452d890c84971f444558a391219012602b80490fb60dcc13e8cf7043710bc49a404984360c7402282e70f520adc02487e706aa0da41cc829503aa092a15bc369063a015c40184d10d220adc5a242ff8d220adc67941d38b721b7c0de40cf872e074c06742e785ce015a0e9c1e7025e074a173c37304fa11dc5a1421b84360dcc1cc8273069109663fd85b90fc5086e1b9827d043622dc12c843c84370e641738293063a09f410d8be10d120bc62c782c8843709f41b9835500b6191c30186230436207c52d83d8843731e410d885285930b246fe42e784fa0e6458f42e588f209f41b9835119e50b1636f85b9129d09ae23b8056849315c41f94247890204ec2b38c9e8007073c0018ccf099d08061c88571062e050c66941f7853606e44c9813b0c21013e05a8324800b013c002828d11cd013e002893b051609c40d28997009e07ec48e4189985e0eac616411983721242079c97f04f22472062c0cd01ae09a205fc28d0ce900fe079845708aa33bc0c48339018a02fc01f811883eb01e407940d581aa057a0ecc6e30c1e0b9a08fc0e10dc500ae08a811f005505f624089a68067016403c80328193252c09d8986812f0bfc1cf4005800a265a03dc28903fe12fa03ac30f080100164bf8201000a01d444d807b011226944af864903b2) (q (ReplayFast.packedGroup 6 0x2ee0c68047019e058404a80210f9a1ff407087c0809f033c04a802106a6015c23b811f009e02ec1bb8295114a09f467940bb91be17c448a404f823e011c067835302c2025401087cd074a1f040ef827503f602ec322863b028e0e3c70f83170c52013a08fc0cf012a003c08f8179052a22c40a08593117505e646f843306e2164c4ac411f812a008400787fb0fae05042c987e2819f025442d8479001e20d442b80cf10860e240c68829090a2abc677883b026a0a6c2b381b9193d033e04a8021019e1e9a04ac095031a177c0234095831a011c20f886100d30954268402185e611ac08f818d00420a9c0b0804700d2267c4aa88d9121e06844ba406982c201a404a897880d301a40a088bb11ea0c6c4a741418b723224054411f831a011c010885b08d620ec42b85b90dd21784054817880d3237c4ac899106e20c142f54021831a011c08f8a5106b2180c32386910282134402380690041047e153818d08d6047c422882b10360cdc4274095831a11ac47e8941012a28220bcc2a710850236182808c82830a9c007814112520634237846b06de25b446288ff044e250a0a0c16108ee10dc0a08073024211ac1a3813500e224fc45c8da10c021814301863f0cfa1a4413684888283003c4b988cb1bf224ba08fc07308ee0d1c09a8867023e188434784890852030c04580711026209441c81a503a5047e36f817881670a6c23987e30d1202d42e18db9016609c4663852d049e1f32070caaf01771fec3f1811f04b1025646180e1128100f601e85b880e70634023401f827601c2007c01f0552003c0c08477008e0814245401f8552007c007804d063a0604200837f0351007e00f809502820aa4007804d06fe060423b8b4b091604d409d86910d320bbc64b85e103be01ca04ac1410552003c0268181003e06ec167847709161a4434c8c970bc2077c04a884907b60d7c014c0290a3a020204ac47709161a4464b86030d1e0dfc5a58137156a02ec0fd83610246077404a8d530a9e082a00fc00f03760d8c154804d06fe2d2c09a801f0b06364a0ddc2a9001e060423b848b0d22180c026837f169604ec0a0849f0132254a0a0c2a9001e01341bf81ef028207bc10882a9001e01341bf831d030211dc24581bb06aa09e467941bb8d221a3c14f8815119606ec0fe421185520c74007818109a20e141b1829f0d1e1a4442e81fd104107be154800f009a06041bf8b4b027622fa0eec361010907662fb842682ab09dc0f7411783ba25b2042cc9302c6060c0cb8084813b251c4c9897a810700046b3400f831a003c041809d193a08140aa848f0852033408b41559132122a04ec1d9031a003c041809d10da015c26886990bc205541b8888082ab05543db42058d22325c1d7888e83b306340078083040a222206ec8fb02bd01761bd8c34801f020c0b6800f013a076406e805d132907661ba88e3035330d4068414b91c623ac43f849e81bb0dd45a5813b093d0276096836b02ca0a7c1c680dd0831003e0c68083063a04b41b5814b1bfa06a404e80a30a760a841e28077001e057a0a5c08304220d1402b814b08f6122c34786911926325c4c9807282970e542d0831d025a0dac0b2829f029610645bc81d88423020c0c6831d02da015c102829709a21a3c649899313022ecc24f4205863a04b46a4880b1a3e10045408a2e829f11ec245868f19262d2c3bc837b12b1020e102814f040a207c041823f05520844015c37506c211ec0b1848b06462d2c3488603018200ac0424211840a020c3e28def119108160c68205101a08140c68cc9111d083666487b0841711ec24586910d1e058c5a58ab5018218ec02a83f0840b020c10287a91bde0734423420586be11ec24586910c06325c2d582110a5234cc08d8d41041635142a68cf90d1e08146f78970840b058c3f6831d06c60b342ea8acd0fcd020e106820508f6122c3478c9301b6020c10e882107060f843bc8561026a062c409813b00ad087623d848b0d1e324c06d8057132627dc24f4083841a081423d848b0d221a3c06d831d00ca087402b822f053e020c1c6885d119508be23d848b0d1e324c4c988be843f131c040421d840a0194106847b09161a3c64980db00ae264c6f989f711710836106820508f6122c34c85e105ee386c3478c9301b60c7402b884713260e1c24f829f10ba219a106c395040a11ec24586990bc20bdc70d868f1926036c02b884713260d8c2e183b3093e2e941064205831a21b40c6880d18f2182c36e818d19f2223a0a7c18d10d9045e29e84d48127024c404886a80d704ec1d4400f829e003c0358116801f30643a2806b029e19640078d7883eb055c11641dd92e616e449f408182c6122c3478c930d220e0c67583e10cee1de4060850b09d2158c22282b10ce602041fe41d98ab6081206ec86501b906ae25284a10af1068e13c8d02830304c402381ab112e0dfc23d83630346015c146831903ba02fc64683390716217c4ad89a90baa0c8410f81d90bca060416c8bd4834704c402381ab112e0dfc0b18363132a0c6447181fb1992217c0968dfd011633e41af851f0345079e64b837c83c701e420241a38da21b6431d86250532068c10e41dd8ade015a0eac3a30606075a0d5c131008e015c4bd889706e6058c23d8995063a0d5419b88e306d215bc42f8173037a09c4649819f03aa) (ReplayFast.packedGroup 6 0xa400980c70212042c13884291849002600b80070ade002402e4017908e005c058880d08f602fa073c37508f6058c1a789e7184a123412086910d32187c64b85e115c60ab439940bf883a2162058c2f3002e219c235849f0282217a00bc0b1106e0d5405f8131002e120c040847b019605c424f40bf800e37740038289106e0d2c24f80b110ce21fc42f401786aa005c43340b1800e0084406403d8ace00f201fc03f028900060008220813f0d9405f409588f605f2049c13111dd021e104800681030aa40c0404d85520132014c09f0331005e1b9801680430224023401d826e03b2003c01d000e237200ec0070102047c23d88d71bc21b6c338821711a1001e010800700520074043834503360f544c74021805200843fc40878052008400387f9112611ec70d885880530084043801d068a001c007805700d2226402b887b12620d7c04980291279021e04380210129021e010800f00ae11dc41b8e1b0fb50086040847b08c60082040c007001e01760708896803f127c00f8866804300840738995001e24d44c7801d068a10dc23d8163003a01740ad899b070637840f284130da2046c21486df0c7e30746a484bd07ee115407c8b6680bb01740684021803a0c7c04380f100420e1407a835708f602c42ef848b0d22325c2d485ab134626742aa8080816302c4426402188f6007418f80ff0b860084245830117dd008624f88590042378207fc35708f603fc2ef848b029e255c348813b035e180c0c340ff893e219c42c801f10bd03c6043801d063e003c078838b0b8636e41d8833101fe15c466e811d05f2052434640ff8b8636e4145813106fe0e2c18f85bb17de2d2c5e982d5124903c6043847b001e0d7c2458691192e03c42d58939127a02042a9893681eb15c42e18cdd1b7204746c9814906621a3417c40bd8242079204bc4350565024e2158e12803b00744bd801d001e24b403489768043155c36b863106ae0694049401d803a03d4010835511ae03fc23d8097017903fe007835501be1eea05ec48d085e1f1204bc6990bc209ea010c01d01ea03fc08f847b0042233c215841311b10086010801d01ea03fc08f80db02da025c03488cc812f0d5423d806b06ea058c21589e7184a12345a582e10ce204d409c8303012e051c2b8839100160bec22282990ce60cb41fc83fb048202f20a3c06912ad025e23d848d0d1e0d546128271029623ac04b8bb31155047e00788b681ff003c00e88af11aa01a446940f5800e0074436409988f20262073c007111d02ee3fc8213122500760e68007001e039c43b80bb003a1b72073c007001e0382071c0690f650386449806910f5033e1ba816309a210dc347863f002e0c8c675840716960fe41fd805509d2039a05dccf915c6089443a40b183ce3782057c50f0a6618bc35f409986ee0b82049c3070569023623d82bf091a0dfc34886030262294447e40679bc220ea010c007001e019c049808d013221a43de88c1115a11ec21780208133001c0338093011a222423d87ed00a63862046c08d012702ec00380670132019404980af001e21ec4368d2d0c06191c303862516ea01941a9828308660f8c14a80b1064e08541578b71113a15ec67340bb80ce1f140338c7500ce02ec04c83750ba21fca05dc099000e019c10687ac8133001c04c880d0626207c1a882831849026603387a880070dc4001409793ce30941228cec80e70c5c185809680070d4c001406b860a01aa001c29b000500762f0801c80cf001c00780730176019c23d848b0d22180c04c406790e6019c301869109a2221205dc073011b001c420880708f6023204cc099118629444564099813234cc4b58121124d02362458691192e0f6a039c08700e611ec2458691192e0dd406d808d098202ec13c8130817708fc015408d801e20cc67c8810810f001c04680870167177c44940b183be21c2046c00f10f5021e003880c80e70dd423d834f06160b82033c80714a2220a010c0e30919000e1828002800f0084046847300ce02cc02b8073031a11dc04380b104e6263c00387e31c0e22ea003c379000e10bc7038cf71185001e3e080070fd102c607a87cc800f0c140034067831a011c010808d010e02cc02b847700ce09cc05880bb00a6104a05dc35505b902c6195841280cf008404680b3010e08b42398487072e063451082730526128c59e8c3703ea019c5a981db18a102360c680b3004202c406780b300ae02ec0c680e108f203d40238aaf01fe230c45d835504fa023207fc2e51c0e25aa07ac8a507aa2422070c8df1322381c48a40cf817602cc3fc40bb8176063420f8046817702cc02b8477031a011c05d8047082610bc4cd40bb88ee1fd412f8412816703fc010404f81ea16e2010c02104d6013c05d818d019e02cc46188a508e6170c0e58a01117502ce010804f0176063402380cf0166386c02780bb031a033c421882908e6170c0e58a01107502ce3e087a70fd20d5c0b0847301661f8a067c18d0176008446e87f910b217c448940bb831a011c010809580d2015a027c0cf012a0084027818d008e02ec070811f00ae0e242428cef026a2abc0ce814711760a6c2dc82e304c21b8a0a3cc79058a180208fc99f11be11dc11e8e1881c3011c1ac897911fa230c4be838103f631e41dd860105320a6c36f89410b6a051c1c783171b2d)))) (q (q (ReplayFast.packedGroup 6 0x6c4b0405b80b200ac003836d02ca006c02d893d025a328c187808280b7006c1a780df13350166015801b13020156201800680a30a1c0ad40478012011a026c30b0131011e0158007001a1edc044805d10fe00ac0b28007001a100c023804d08ee014403687e10fc60d54067405186fa325c23b87d706aa16ac2d480cf043d01363ea87af00da21fc3ef40478056001c006804700ba0224071808902820ddc1a7802b047e058c1be80c100d2071c3f1827100e5011e0318088805700ac02682a700ae01f4023404d80fe01f4028805a808f01340158047122602f4417405181b611e4026802b008e014424686910c06016402a405b809a00243e8404d8056013455781c300b6036c02b8047063e01a4554895680b7013401582a7155e015c015804d0386011c18f806915521f8a026c08d01b601f403f838108f200ac023808700ae027413e805b00de31ac21e8b8d0c8a10bc2a885550aca1b7c02685b70a5e3494356870704c9027603e808d0056011c04e807e814325ac0ce8842813b211c0ce8970811b01f404640178bc2005a046c02b008e01fc1c080090fda1ea4058858880fb01f401540818036002402b847713220b040d9885a80ff00ac023801b0012015c03489a280df0dcc0c9402b801200aa026c38108ee09f4260402b809a225c00d889d00fe00ac4388381111e0d0c2b3888103c21a642f0800701c201bc4fc880d021a222202dc34f00b501fe3db804d80fe0134040808d0972324c0f440918036266a046c07f009a020400d880310fe1f9c14f830f09a21a3c34c819f10ba17841c28cfb0fd902161c1847b02c610dc1f08ab519d619cc2b280b7015d01fe23d816300e201fc098805106b612343488c970b5216ac2aa8551010a0e0c1a186af018213a428582b8810b006c490407f803612e417480b90c1e185464b86e700ae266c49a877b0e5e38041ad80870ac6159429785a90b56155411840718ffa1f6c03487f880bb006c4014031893e22043f38065128d006e53c80090036011c018805d0262015c3db828106e600ac67b405d803604c40d180318012006c0238070803701fc02e80850062006c02b806908ee1fe40d9898e810b00c400d800700ae0bd41a78477010a1ea4417837304fa092a03fc00900fd0226004805680e300c40384085801201f403fc05708ee01741a78069112601ac4ab89f701750176004805c80fb005400340718fda2224481805307a1018e03487e880bb0174268805680bb1a4464b803104a5016641789eb1219015641383590f9100d616d87e88063372c0034015806a04940e48031002a028201ac15301560ce41b68177012205ea018c485025604940e4807f03d900ae217888e804303bc00fc30704450076183837f03ed0026003801b051a0c7c004801f004200741be40218036001c14683650042002400f8429063e0eb41b780a5021d008600f847b0036001c146831f001212343488021003b180c1b283ad067208dc09185d517b60072010c01f08f6002400d8007051a1234348860306ca0c7c1d6836f057e02d406e816f0211007e00d8007051a0d940f583e919aa0024063800700360a341b28cd5016636e4004800706ca0c7c1d6833919aa163c2448691003e046c16380ec803f325c30183610bae05d428b801d811635ba00dc007003a0a246ee801f003600244c08007005607fc23d848d0d220efc02e401d803e00ac00d847b003e152c649809d003a006c00f847b130202fc24180cb125900762d7801f003611ec004801d0852152c36f8021022e10ac031846112c9008618b8020803b006c1c1801f08f60024246808d06861abc347869109d2324c3018c970ef201544b8876b003a25ea015c35d12e100861c18c930dbe00d40c18e010bee093200fc021003608fc23d800901b6007c24540218012006c00380210056263c2ef80ad126900ae1ba847b03aa0dd41a9847b02c210ac498890702e6018c0de860f0c8e060c6378241018618ea010c37500120d4c23d816101b6279c1e7848d0d1e1a4434c8c930c06325c2f08c851a5a321c6378055022a00c403e801f0482039c6a98085032e18ec2a7826305a20a7200fc375016200aa00dc01f1112007c003801b051209c40048007004221c467d889301a6191c2ef847700c6020443a4021874e2d3c23b8896803f001c00d828904e2002401082f308de11ac1a3805906de04d4214801f130225ec4a3807112ed007e1ac8b4f03a211dc48d811912b9006e00d80070066222200dc00701e2377401983b7000e03c401980b3001203346ee848d0d22022400f83770d5e14b41df801a81e3001c0198889000e00cc00480d308ee0204076c8930bbe21ea069c35310e2224c1b985df18460e7c18181d710f5031e23b8479033602042ef887c81870aac15680d28167223c215888a811300240038089016502fe2098976814b02d405240b186b21a444f98698814b11ec0c182bf0c1e10a43018a850221016602c80a50185017623c80fc803f1da443e4017869e09e46f14009800e00241468365002e001c004809f093e0d9414681eb063e37fc66a880d003e20dc14d8867060e1a7442f401f8102007c42c4017804a029c0bb82bb002704240928029034d002600380170ade00244bb892d00d225ea004c017000e029c1b68177024a054c012800906aa) (ReplayFast.packedGroup 6 0x12c10783c88053002c034800102a2165c0ae400b800a15bc14480070016171424182f30196009600c804f00b6013409e800e80170a240008069004a002c11480f9020a065422e84f515ee10842848e151a5100966088bef03e62cea005c005000201a44e78bef1676076c5e983690b7e08ec2c88a6e800300a40f1811300f2009403b800700d2000410082a5028617141eb800b008a05ac167836900720b1c1e080650b2215fc5d88c5b18c60bf4633813f08ba317a005c077000a041c07d809b0d3e1a8c6b140018052078c0b4807900ee001c034800b04e20014083810106d200e41e2804305860b1c11580010a9a0dbc502803b00b1002e012802903c601dc00581ff019a15f4197802d02ae026c022402d819a07fc22f8467087200b4250823307ce040c34f402d819a031406b81d8801701e40128077000e01a4014804500ca282c1b48039078a0b1c0ab857f05ae0132003c2a70032027c0268365051a01a41d6838b06720ed46ff809f005201ac00580070092159c0294007805201a404f828d06ca37fc1da8013075a0ce41c5833b046a01ac005809506de00b468b845d1416071408d84f500de01540038d3480df06e403782ec805b0a3403483b506660a341b28069075a0cec19c83b50052078c016858d139e2cac11c402d8052078c03c807700d20a341b28dff076a0eb419c838b067603a4038802d036a03dc08184a11a520aca038c12704b901be169805b048e0102035ce0b035616040a880e900ee01e40da83b904ad01a6034831d008a004e0a98025014e0db4009817680d30c74002406786120132003c0070191019600380f2800b001c0024063800e2d72030c00701b1017e003864880bb001c3ca405b800e269202cc00712dd015e00388e680ab001c4254053800e245a028c007132d013e0038862809b001c4af4049800e247a023c0071315005e09d8c930c66005a022c00710c6001c49d85df1341010600389aa806f0f2c5fb402d9b8a35ba00ac0570013001c0248007127600dc004801506ce0e1c020802d063e0d141f2800d008a001c13884a30c92069410c8189060e2542022c00706b622f446d88e90aae0142020c0090806005201bc009002a0d9c072802d006e00fe00381a50c92128c5e04037800e03944734015802a003c004818d000e226c003835b08fe01ac4af401782fe2dfc16f4015800e002400689f703e1002600380170012024c3e78011800e017a004c007002e00dc0048011007e24ea008c007068a00d402f80070f6a1f9443f8800801300dc0048015063a37f4022808b00220134027812f06aa09f4023804100a31acc2d4404f800e25bc09988c6809b001c3f587f107da1f0a008c31d008a1a241cb82a300220b2200ac0070012005c3ec80151266381c45a4009800e005c01b80090093017c0064009800e1f6443c892b06aa23840044037802e00dc01a810d00e900de5578007002e00dc1b5812d08321534024805f000e1ed43f5880106aa17a42d4404986d604b418b829f1ace059416580491bf900de00387d910f224ac13e83d313dd00d6003893a802f001c01a804d120200dc51482a9150e1f3c1ad8017002a22a4141839d12150136003803512220d1448f8037009e23da023c00713322d8c4744041800e254470388bc806f2abc00b4035800e005c01b8399006a07c43ff4035800e11cc006827d006a34444d04037802e05b401b800d155e127c02085b90dc6325c6f0801a8083001c00a88e91c0e266201bc007068a25bc3f58e07002a231a01ac00712a2381c00a88bc806311f46f24019800e226a00bc0170032001c545889110de1ed42ab827d06160baa00bc0230032005c23f835b0425005e00380190fee005c3e7402b82c60d6c14d8b7702fd005e6f080170db90066003889b0032008e003891c8033001c00680b9001e006c6f086d1192605fc00c895e8037001c4d04019800e0dfc05c847f01b210dc6f086d11926061409a80190236110a00cc15b063e35240af8583006e0bf2007c00712fd003600387fe801309f41b98a1913dd001e015818d0032001c007808908ee0034004837703a900260048007001e00ac0758888801b0024006880c8013001c007802b01d6002400d8019011221fc018401b8056001c00781ff01d60da400d85c514ea29dc1e1401980362274004801b0032016403288028033001c004802b001e03ac006801b0f56203c4248355050a105c42a40078012008c00c802b000e0d94143803519aa01045cd887a8047006401a8071004624b2020c019001a20da01ac019003624f200cc00900ae010400c834f00990066015800d00ae11dc24586910c060104003868f0dbe16e464b803500320d94143898300cd00d602b8041001a00d403480a0808300340348080803300ac0728006801b011c00c8041004600ac003800d00aa2222020c0190056001c006801b11390066023808900b621fc068805100b6001c06d816500560064020806d04350106015838d000e07fc67689e70a5a02d402e826e8033016c028802b071a022400381ff047e00642178085131d00660158ced13ce010429680b500310146044805b10fe034402d8089070611dc015800703fe036c1c6805100a6123415f86af0d1e02d42968ccb00bb06fc0e0809680b7022402d805d02760184217809080bb)) (q (ReplayFast.packedGroup 5 0x16c001803d0013001c02681350276090c00c40038082016c003804d0046000c0c7800e80070c7c000c013001e001c02680030016003400a8023061200241ef801906e2000402b835f04e2005c1cd40158026002c0068003000208fc14740138006002c0068005040e0022005c00900c2170c00840038016000c008c0db000e01340078371002200d400a8305009e10540284003800e0134005800f06e200341aa80030026006456b8017800e01343228c931326016a009c2f30011000e00482f3004a002c0098019009e000c01a800f002e09fc02b836907d5005e0058017001d0096005800f000e019a00bc02304ea00a2009c003006a15bc6fe801b00a2017c25180a3008e0f5c01b40038016003c1aa8007009a0dc4004829b060a000c027801f00ae004c36886dd0bc204a4011839507be00640b1863b03f2005c02d401f800e0134053836d02ee009400d4003801e0584003804d000600a2005c1eb0013001c026804100b600b400685b90dd2178400f802f00160022017c007009a003c00880a900690026020805b005a002400f8023000e013400685b90dc6180c0278b21196200d402b808f1a56006a00fc02d001a016c003804d008216e437286370ace007c0088034805b00a4003804d0082016c1f780508053000402b4007800e2abc00c8029001e00d400d8de10dba17841014029800e00d418b8385005200141f2804f0bbe006a014c029002a013a014c00d00c20e145578019000e00d418b805d0b860104014802300162ecc5cd860118f2015a014c359137a02e40aa81910c1e2e1464b852f0a62175c6a984c71a4a154401740078022003418b8029000e013a014c011001a00a4007829f062e00c400c8375006600b401c804109021de433b85e50b6e04d42b0818b1b0a008c19782450baa191c593403182ce016c018802300da015c6648050806300440068029001e0a7c18b8373005a00ec2b085710062010201dc011001a00a40078373047e0e3c18b89af19b205340328a7d19b6281427c854d15ce3532016c6e30dbe00b201cc011001a00a4007829f062e11cc003801900b6013c1ba82ef026a270c019c60f192600b62ea81cf06d2015a014c0290b8606b2014c04100520a9c00c40298002015c0d88027992e004e67c80508017008c009828700ae004401a800b050e00fa012c11b1bd5004e011828b0019002e145800b07560184006400b850e017c143800b1ad636546fa8b3717d607cc606400b851600440064007853e37f4096856f06d60352000c00b0026011400580130066001c034800102d6009c012400180160004003806900ca011c021802908ba) (q (ReplayFast.packedGroup 3 0xd200bc01b00020c0c00f855706b6001c026829b05520004181806300be0ca2009c007009a000418e80350536004c29e800980020c0c003804d0082016c00482e28027000c0008007009a008c0098015000a0c7c2e280651429005618e80008027004c2b080230a5a0004003804d063a00d4010800a802714b4000859b09060cf400c816300460004003804d0b7a0e2c0078355063a00d4032862d03f6002e03480568007016c00580070002000c0e580190046013418e801d0069002e003804d00060f7c00c837b036e0004181805b00120c7401a8045053601ec16f8057004e18d2001c1b700020c0c003804d0082) (ReplayFast.packedGroup 2 0x1063e000c008800c8007001c0268015006a0a6c00280130006002c0ac82690012006405a839506f6099c0fc802b00b5002e00080230016001c0268379002a00d414d8017009e058400083030c56191c094831f001d005e0008017063a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20017 : (runProg 6 (evenMask 217) (s20017,get4 s20017 0) p20017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h64 h76 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20017 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4897 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z6078,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,(R (R Z7459 u16 16) u80 80),Z1925,Z1925⟩,Z3451⟩,⟨⟨(R u1 Z207 1),(R (R Z5254 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1213 20),Z6366,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2398 45),Z7806,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3718⟩,⟨⟨Z391,(R Z5537 u112 112),Z391,Z391⟩,⟨Z1412,(R Z6600 u64 64),Z1412,Z1412⟩,Z2626,Z4139⟩,⟨⟨(R Z747 u16 16),(R (R Z5749 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z3083 124),(R (R (R Z4608 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5101,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R (R Z6174 u16 16) u80 80),Z1122,Z1122⟩,⟨(R u103 Z2026 103),Z7495,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3527⟩,⟨⟨Z281,Z5419,Z281,Z281⟩,⟨(R u93 Z1286 93),Z6426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2506 113),Z3773⟩,⟨⟨Z478,(R (R Z5583 u56 56) u120 120),Z478,Z478⟩,⟨(R u29 Z1468 29),Z6736,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2757 u56 56),(R Z4227 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z7280,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5139 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1151,Z6276,Z1151,Z1151⟩,⟨(R (R Z2158 u44 44) u46 46),Z7583,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3595⟩,⟨⟨Z329,(R Z5455 u102 102),Z329,Z329⟩,⟨Z1353,Z6472,Z1353,Z1353⟩,(R u49 Z2523 49),Z3825⟩,⟨⟨(R u76 Z539 76),(R Z5656 u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),Z6806,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2893,(R Z4402 u112 112)⟩,⟨⟨Z980,Z5980,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7406 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3263,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5182 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z6320 u16 16) u80 80),Z1190,Z1190⟩,⟨(R u109 Z2319 109),(R Z7666 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3647⟩,⟨⟨Z357,(R (R Z5494 u107 107) u112 112),Z357,Z357⟩,⟨Z1382,(R Z6532 u64 64),Z1382,Z1382⟩,(R u49 Z2576 49),Z3881⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5704 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6840,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2999,(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R u20 Z1000 20),Z6024,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1788 u39 39),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3339,(R Z4840 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5064 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z6090,Z1095,Z1095⟩,⟨Z1940,(R (R Z7466 u16 16) u80 80),Z1940,Z1940⟩,Z3456⟩,⟨⟨Z244,(R (R Z5264 u56 56) u120 120),Z244,Z244⟩,⟨Z1230,Z6384,Z1230,Z1230⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3735⟩,⟨⟨(R Z400 u80 80),(R (R Z5552 u102 102) u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1418 20),Z6656,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z4171 u112 112)⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z7127 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z3087 124),(R (R (R Z4660 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5108 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,Z6210,Z1133,Z1133⟩,⟨Z2030,Z7506,Z2030,Z2030⟩,Z3536⟩,⟨⟨Z290,(R Z5426 u112 112),Z290,Z290⟩,⟨Z1307,Z6438,Z1307,Z1307⟩,(R u113 Z2510 113),Z3795⟩,⟨⟨Z491,(R Z5602 u107 107),Z491,Z491⟩,⟨(R u29 Z1475 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4318⟩,⟨⟨Z908,(R (R (R Z5859 u56 56) u107 107) u120 120),Z908,Z908⟩,⟨Z1647,(R (R Z7301 u16 16) u80 80),Z1647,Z1647⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5147,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z6298 u16 16) u80 80),Z1167,Z1167⟩,⟨(R Z2210 u44 44),(R Z7611 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3616⟩,⟨⟨Z334,(R (R Z5460 u56 56) u120 120),Z334,Z334⟩,⟨Z1357,Z6488,Z1357,Z1357⟩,(R u49 Z2528 49),Z3856⟩,⟨⟨(R u76 Z546 76),(R (R Z5666 u100 100) u107 107),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),(R Z6817 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2934 113),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R Z986 u84 84),Z5988,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R (R Z7412 u16 16) u80 80),Z1712,Z1712⟩,Z3318,Z4815⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1197,(R (R Z6332 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u109 Z2323 109),Z7688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3668⟩,⟨⟨Z365,(R Z5502 u112 112),Z365,Z365⟩,⟨Z1386,Z6540,Z1386,Z1386⟩,(R u49 Z2586 49),Z3886⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z3021 u60 60),(R Z4536 u112 112)⟩,⟨⟨(R u20 Z1004 20),Z6036,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R (R Z7438 u16 16) u80 80),Z1819,Z1819⟩,Z3384,(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5089,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z6120,Z1111,Z1111⟩,⟨(R Z1949 u46 46),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3463⟩,⟨⟨Z262,(R (R Z5293 u106 106) u112 112),Z262,Z262⟩,⟨(R (R Z1250 u84 84) u120 120),Z6402,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨(R Z405 u80 80),(R (R Z5567 u106 106) u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u124 Z1443 124),Z6668,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2708 113),Z4188⟩,⟨⟨Z830,(R (R Z5801 u102 102) u106 106),Z830,Z830⟩,⟨(R u93 Z1592 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 (R u108 Z3092 108) 124),(R (R (R Z4680 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5114,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z6232 u64 64),Z1140,Z1140⟩,⟨Z2048,Z7567,Z2048,Z2048⟩,Z3566⟩,⟨⟨(R Z298 u102 102),(R Z5436 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1323,Z6450,Z1323,Z1323⟩,(R u113 Z2514 113),Z3813⟩,⟨⟨Z502,(R (R (R Z5613 u56 56) u100 100) u120 120),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2805,(R Z4334 u102 102)⟩,⟨⟨(R Z931 u84 84),Z5956,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),(R Z7342 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3228,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5160 u102 102) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,(R (R Z6306 u16 16) u80 80),Z1175,Z1175⟩,⟨(R u45 Z2306 45),Z7638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3620⟩,⟨⟨(R u103 Z341 103),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1363,Z6500,Z1363,Z1363⟩,(R u113 Z2551 113),Z3873⟩,⟨⟨(R u76 Z593 76),(R (R Z5675 u102 102) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),Z6823,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u62 Z2953 62),(R Z4446 u107 107)⟩,⟨⟨(R u20 Z992 20),Z5996,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,(R (R Z7421 u16 16) u80 80),Z1736,Z1736⟩,Z3323,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5231 u56 56) u120 120),Z141,Z141⟩,⟨Z1201,(R (R Z6342 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u109 Z2328 109),Z7706,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3677⟩,⟨⟨(R Z374 u16 16),(R (R Z5517 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1395,Z6554,Z1395,Z1395⟩,(R u113 Z2602 113),(R Z4031 u112 112)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z5721 u56 56) u102 102) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1554 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u124 Z3032 124),(R (R (R Z4576 u56 56) u100 100) u120 120)⟩,⟨⟨(R u20 Z1008 20),Z6052,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,(R (R Z7444 u16 16) u80 80),Z1828,Z1828⟩,Z3393,(R (R Z4871 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5095 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,Z6146,Z1118,Z1118⟩,⟨(R u103 Z2013 103),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3506⟩,⟨⟨Z267,(R Z5302 u107 107),Z267,Z267⟩,⟨Z1254,Z6410,Z1254,Z1254⟩,(R u49 Z2498 49),Z3764⟩,⟨⟨Z455,(R (R (R Z5573 u56 56) u107 107) u120 120),Z455,Z455⟩,⟨(R u76 Z1451 76),(R Z6688 u64 64),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u62 Z2742 62),Z4203⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5810 u102 102) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z7212,Z1606,Z1606⟩,(R u124 Z3096 124),(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5127,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z6246,Z1145,Z1145⟩,⟨(R u109 Z2128 109),Z7576,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3577⟩,⟨⟨Z308,Z5443,Z308,Z308⟩,⟨Z1335,Z6458,Z1335,Z1335⟩,(R u113 Z2518 113),Z3820⟩,⟨⟨Z530,(R (R (R Z5639 u56 56) u107 107) u120 120),Z530,Z530⟩,⟨(R u93 Z1489 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u103 Z2830 103),(R Z4351 u112 112)⟩,⟨⟨(R u20 Z941 20),(R (R Z5970 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7400 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3258,Z4799⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5174 u56 56) u106 106) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1183,(R (R Z6312 u16 16) u80 80),Z1183,Z1183⟩,⟨(R u109 Z2315 109),Z7646,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3639⟩,⟨⟨Z347,(R (R Z5488 u106 106) u107 107),Z347,Z347⟩,⟨Z1370,Z6512,Z1370,Z1370⟩,(R u113 Z2556 113),Z3877⟩,⟨⟨(R u76 Z605 76),(R Z5692 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1506 29),Z6830,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2970 u60 60),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R u20 Z996 20),Z6008,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7425 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3331,(R Z4833 u112 112)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5242 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z1206 20),Z6350,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2385 45),Z7742,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3707⟩,⟨⟨Z382,(R (R Z5528 u56 56) u120 120),Z382,Z382⟩,⟨Z1408,Z6580,Z1408,Z1408⟩,(R u113 Z2614 113),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),(R Z5737 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),Z7062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z3051 u107 107),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z1042,Z6062,Z1042,Z1042⟩,⟨(R u45 Z1879 45),(R (R Z7451 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3424,(R (R (R Z4885 u56 56) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4900 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1077 93),Z6080,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1934,Z1934⟩,Z3452⟩,⟨⟨(R u65 Z221 65),(R Z5261 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,Z6368,Z1215,Z1215⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7807 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3719⟩,⟨⟨Z392,(R (R Z5538 u56 56) u120 120),Z392,Z392⟩,⟨Z1413,Z6606,Z1413,Z1413⟩,Z2628,Z4143⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 (R u108 Z3084 108) 124),(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,Z6182,Z1124,Z1124⟩,⟨(R u103 Z2027 103),Z7496,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3528⟩,⟨⟨Z284,Z5420,Z284,Z284⟩,⟨(R u93 Z1287 93),Z6428,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2507 113),Z3774⟩,⟨⟨(R Z483 u12 12),(R Z5593 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),Z6737,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4235 u112 112)⟩,⟨⟨Z883,(R (R (R Z5849 u56 56) u106 106) u120 120),Z883,Z883⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7291 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u109 (R u93 Z3150 93) 109),Z4754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5141 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R Z6292 u64 64),Z1155,Z1155⟩,⟨(R (R Z2159 u44 44) u46 46),Z7585,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3613⟩,⟨⟨(R u103 Z330 103),(R Z5457 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1354,Z6474,Z1354,Z1354⟩,(R u49 Z2524 49),Z3830⟩,⟨⟨(R u76 Z541 76),(R Z5657 u107 107),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),Z6807,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2895 49),(R Z4403 u112 112)⟩,⟨⟨(R Z983 u84 84),Z5982,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7409 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z3297 124),(R Z4808 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5183 u56 56) u112 112) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z6326 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 Z2320 109),(R Z7677 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3649⟩,⟨⟨Z359,(R (R (R Z5495 u56 56) u107 107) u120 120),Z359,Z359⟩,⟨Z1383,Z6534,Z1383,Z1383⟩,(R u49 Z2577 49),Z3882⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5708 u100 100) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z6848,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z3011,(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R u20 Z1001 20),(R Z6026 u64 64),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1789,(R (R Z7434 u16 16) u80 80),Z1789,Z1789⟩,Z3351,(R Z4842 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5068 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z6098 u64 64),Z1105,Z1105⟩,⟨Z1943,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1943,Z1943⟩,Z3458⟩,⟨⟨Z247,(R (R (R Z5273 u56 56) u100 100) u120 120),Z247,Z247⟩,⟨Z1235,Z6386,Z1235,Z1235⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3737⟩,⟨⟨(R Z401 u80 80),(R (R Z5554 u102 102) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1424 20),Z6658,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u49 Z2682 49),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),(R Z7151 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 (R u108 Z3088 108) 124),(R Z4671 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5109 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1134,Z6212,Z1134,Z1134⟩,⟨Z2041,Z7516,Z2041,Z2041⟩,Z3540⟩,⟨⟨(R Z295 u102 102),(R (R Z5427 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1310,Z6440,Z1310,Z1310⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨(R u76 Z496 76),(R Z5603 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1477 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4319⟩,⟨⟨Z926,(R (R (R Z5865 u56 56) u112 112) u120 120),Z926,Z926⟩,⟨Z1650,Z7320,Z1650,Z1650⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z4767⟩⟩,⟨⟨⟨Z88,(R (R Z5152 u100 100) u112 112),Z88,Z88⟩,⟨Z1169,(R (R Z6300 u16 16) u80 80),Z1169,Z1169⟩,⟨(R Z2211 u44 44),(R Z7626 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3617⟩,⟨⟨(R u103 Z335 103),Z5463,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1358,(R Z6490 u64 64),Z1358,Z1358⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨Z550,(R (R Z5667 u100 100) u112 112),Z550,Z550⟩,⟨(R u93 Z1498 93),Z6818,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2942,Z4422⟩,⟨⟨Z988,Z5990,Z988,Z988⟩,⟨Z1723,(R (R Z7413 u16 16) u80 80),Z1723,Z1723⟩,Z3319,(R Z4817 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5213 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,(R (R Z6334 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u109 Z2324 109),Z7689,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3671⟩,⟨⟨Z366,(R (R Z5505 u56 56) u120 120),Z366,Z366⟩,⟨Z1388,Z6546,Z1388,Z1388⟩,(R u49 Z2587 49),(R Z3947 u106 106)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5718 u102 102) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u124 Z3026 124),(R (R Z4537 u56 56) u120 120)⟩,⟨⟨(R u20 Z1005 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1821,(R (R Z7439 u16 16) u80 80),Z1821,Z1821⟩,Z3385,(R Z4854 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5090,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6124,Z1114,Z1114⟩,⟨(R u103 Z2009 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3464⟩,⟨⟨Z263,(R (R (R Z5294 u56 56) u106 106) u120 120),Z263,Z263⟩,⟨(R Z1251 u120 120),Z6404,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u49 Z2493 49),Z3761⟩,⟨⟨Z406,(R (R (R Z5568 u56 56) u106 106) u120 120),Z406,Z406⟩,⟨(R u76 Z1445 76),(R Z6672 u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2720 113),Z4195⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5802 u102 102) u107 107) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3093 124),(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5118 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R (R Z6236 u16 16) u80 80),Z1142,Z1142⟩,⟨(R (R Z2053 u39 39) u56 56),Z7570,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3572⟩,⟨⟨(R Z299 u102 102),(R Z5437 u107 107),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1327,Z6452,Z1327,Z1327⟩,(R u113 Z2515 113),Z3816⟩,⟨⟨(R Z510 u106 106),(R (R Z5620 u102 102) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2810 u39 39) u56 56),(R Z4336 u102 102)⟩,⟨⟨(R Z932 u84 84),Z5960,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1656 u80 80),(R Z7352 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z3229,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,(R (R Z6308 u16 16) u80 80),Z1179,Z1179⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z7641,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3633⟩,⟨⟨Z343,(R (R Z5474 u102 102) u106 106),Z343,Z343⟩,⟨Z1364,Z6502,Z1364,Z1364⟩,(R u113 Z2552 113),Z3874⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1503 29),Z6824,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u62 Z2963 62),(R Z4450 u112 112)⟩,⟨⟨(R u20 Z993 20),Z5998,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1737,Z1737⟩,Z3325,Z4825⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5236,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1202 20),(R (R Z6344 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R Z7711 u64 64),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126)⟩,Z3689⟩,⟨⟨(R Z377 u16 16),Z5520,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1396,Z6560,Z1396,Z1396⟩,(R u113 Z2604 113),(R Z4032 u112 112)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5724 u102 102),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z3034 124),(R (R Z4595 u102 102) u106 106)⟩,⟨⟨(R u20 Z1009 20),Z6054,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1830,(R (R Z7445 u16 16) u80 80),Z1830,Z1830⟩,Z3395,(R (R (R Z4872 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5096 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z6148,Z1119,Z1119⟩,⟨(R u103 Z2022 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3512⟩,⟨⟨Z270,(R (R (R Z5303 u56 56) u112 112) u120 120),Z270,Z270⟩,⟨(R u29 Z1255 29),Z6412,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2500 49),Z3765⟩,⟨⟨Z459,(R Z5576 u107 107),Z459,Z459⟩,⟨(R u124 Z1452 124),(R Z6700 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u62 Z2751 62),Z4212⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),Z7216,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u124 (R u108 Z3097 108) 124),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5131 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z6248,Z1146,Z1146⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z7577 u64 64),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3589⟩,⟨⟨Z314,(R Z5447 u106 106),Z314,Z314⟩,⟨Z1344,Z6460,Z1344,Z1344⟩,(R u113 Z2519 113),Z3821⟩,⟨⟨Z531,(R (R (R Z5643 u56 56) u112 112) u120 120),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u103 Z2832 103),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u20 Z944 20),(R (R Z5972 u16 16) u80 80),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7401 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3259,Z4800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5177 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,(R (R Z6314 u16 16) u80 80),Z1184,Z1184⟩,⟨(R u109 Z2316 109),(R Z7651 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3642⟩,⟨⟨Z353,(R (R Z5489 u106 106) u112 112),Z353,Z353⟩,⟨Z1376,Z6516,Z1376,Z1376⟩,(R u113 Z2557 113),Z3878⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6833,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u124 Z2976 124),Z4470⟩,⟨⟨(R u20 Z997 20),Z6012,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z7428 u16 16) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3333,(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5243 u56 56) u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1207 20),Z6354,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2386 45),(R Z7747 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩,⟨⟨Z385,(R Z5533 u102 102),Z385,Z385⟩,⟨Z1409,Z6584,Z1409,Z1409⟩,(R u113 Z2615 113),Z4123⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5739 u56 56) u107 107) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z3079 124),(R (R (R Z4605 u56 56) u102 102) u120 120)⟩,⟨⟨(R u29 Z1044 29),Z6064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3425,(R Z4888 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5058,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),Z6082,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R (R Z7462 u16 16) u80 80),Z1936,Z1936⟩,Z3454⟩,⟨⟨(R u65 Z226 65),(R Z5262 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1218 20),Z6378,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 (R u103 Z2423 103) 109),Z3722⟩,⟨⟨Z395,(R (R Z5542 u100 100) u102 102),Z395,Z395⟩,⟨Z1414,(R Z6626 u64 64),Z1414,Z1414⟩,(R u20 Z2644 20),Z4147⟩,⟨⟨Z750,(R (R (R (R Z5757 u56 56) u100 100) u102 102) u120 120),Z750,Z750⟩,⟨(R u93 Z1580 93),Z7107,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z3085 124),(R (R Z4654 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5103,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z6184,Z1127,Z1127⟩,⟨(R u103 Z2028 103),(R Z7500 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3531⟩,⟨⟨Z285,(R Z5424 u106 106),Z285,Z285⟩,⟨(R u93 Z1292 93),Z6432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2508 113),Z3793⟩,⟨⟨(R u76 Z486 76),(R (R Z5594 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1473 29),Z6746,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u109 (R u93 Z3151 93) 109),Z4757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5142 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R (R Z6294 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2205,(R Z7587 u64 64),Z2205,Z2205⟩,Z3614⟩,⟨⟨Z331,(R Z5458 u107 107),Z331,Z331⟩,⟨Z1355,Z6476,Z1355,Z1355⟩,(R u49 Z2525 49),Z3848⟩,⟨⟨(R u76 Z543 76),(R Z5658 u112 112),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),Z6812,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2908 49),(R Z4404 u112 112)⟩,⟨⟨(R Z984 u84 84),Z5984,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5186 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1195,(R (R Z6328 u16 16) u80 80),Z1195,Z1195⟩,⟨(R u109 Z2321 109),(R Z7681 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3651⟩,⟨⟨Z360,(R Z5498 u107 107),Z360,Z360⟩,⟨Z1384,Z6536,Z1384,Z1384⟩,(R u49 Z2578 49),Z3883⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5711 u100 100) u107 107),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z6857,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z3016,(R Z4519 u102 102)⟩,⟨⟨(R u20 Z1002 20),(R Z6028 u64 64),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1810 103),(R (R Z7435 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z3359,(R Z4844 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5069 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R Z6100 u64 64),Z1107,Z1107⟩,⟨(R Z1946 u46 46),(R (R Z7474 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3460⟩,⟨⟨Z256,(R (R Z5278 u102 102) u106 106),Z256,Z256⟩,⟨Z1241,Z6394,Z1241,Z1241⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3756⟩,⟨⟨(R Z403 u80 80),(R (R (R Z5555 u56 56) u102 102) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1440,Z6660,Z1440,Z1440⟩,(R u49 Z2688 49),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5785 u56 56) u100 100) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z7162 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z3089 124),(R (R Z4676 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5110 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1135,Z6216,Z1135,Z1135⟩,⟨Z2043,Z7517,Z2043,Z2043⟩,Z3559⟩,⟨⟨(R Z296 u102 102),Z5432,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1311,Z6444,Z1311,Z1311⟩,(R u113 Z2512 113),Z3810⟩,⟨⟨(R u76 Z497 76),(R (R Z5604 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6781 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2787,Z4327⟩,⟨⟨Z927,Z5930,Z927,Z927⟩,⟨(R Z1653 u80 80),Z7332,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z4769⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5158 u102 102) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1170,(R (R Z6302 u16 16) u80 80),Z1170,Z1170⟩,⟨(R Z2212 u44 44),Z7635,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3618⟩,⟨⟨(R u103 Z336 103),(R (R Z5466 u100 100) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1359,Z6494,Z1359,Z1359⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨Z555,(R (R (R Z5668 u56 56) u100 100) u120 120),Z555,Z555⟩,⟨(R u93 Z1499 93),Z6819,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2946,Z4426⟩,⟨⟨(R u20 Z990 20),Z5992,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1733,(R (R Z7417 u16 16) u80 80),Z1733,Z1733⟩,Z3320,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5218 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R (R Z6336 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u109 Z2325 109),Z7691,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3672⟩,⟨⟨Z369,(R Z5512 u102 102),Z369,Z369⟩,⟨Z1391,Z6548,Z1391,Z1391⟩,(R u49 Z2589 49),Z3979⟩,⟨⟨Z671,(R (R Z5719 u102 102) u107 107),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u124 Z3029 124),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u20 Z1006 20),Z6046,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,(R (R Z7442 u16 16) u80 80),Z1822,Z1822⟩,Z3388,(R (R Z4855 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5091,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,Z6130,Z1116,Z1116⟩,⟨(R u103 Z2010 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3465⟩,⟨⟨Z264,(R Z5297 u106 106),Z264,Z264⟩,⟨(R (R Z1252 u84 84) u120 120),Z6406,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u49 Z2495 49),Z3762⟩,⟨⟨(R u1 Z408 1),(R Z5571 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),Z6676,(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2731,Z4196⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5803 u56 56) u102 102) u107 107) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 (R u108 Z3094 108) 124),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5120 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z6238,Z1143,Z1143⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z7572,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,Z3574⟩,⟨⟨Z300,(R Z5438 u112 112),Z300,Z300⟩,⟨Z1329,Z6454,Z1329,Z1329⟩,(R u113 Z2516 113),Z3817⟩,⟨⟨Z512,(R (R (R Z5621 u56 56) u102 102) u120 120),Z512,Z512⟩,⟨(R u93 Z1487 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u103 Z2827 103),(R Z4342 u106 106)⟩,⟨⟨(R Z933 u84 84),Z5964,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1657 u80 80),(R (R Z7398 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z3234 u61 61) u64 64),(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5164 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R (R Z6309 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u109 Z2313 109),(R Z7642 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3635⟩,⟨⟨(R u103 Z344 103),(R (R Z5475 u102 102) u107 107),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z6504,Z1368,Z1368⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5687 u106 106) u107 107),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6828 u64 64),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u62 Z2964 62),(R Z4451 u112 112)⟩,⟨⟨(R u20 Z994 20),Z6000,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z7423 u16 16) u80 80),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3326,Z4827⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5238 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1203,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1203,Z1203⟩,⟨Z2382,(R Z7726 u64 64),Z2382,Z2382⟩,Z3690⟩,⟨⟨(R Z379 u16 16),(R Z5525 u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1406,(R Z6568 u64 64),Z1406,Z1406⟩,(R u113 Z2605 113),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z696 u46 46),(R (R Z5732 u106 106) u107 107),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1556 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z3038,(R (R Z4602 u102 102) u112 112)⟩,⟨⟨(R u20 Z1010 20),Z6056,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1834,(R (R Z7447 u16 16) u80 80),Z1834,Z1834⟩,Z3399,(R Z4875 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5097 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1120,Z6152,Z1120,Z1120⟩,⟨(R u103 Z2024 103),Z7489,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3521⟩,⟨⟨Z275,(R (R Z5309 u56 56) u120 120),Z275,Z275⟩,⟨Z1278,Z6416,Z1278,Z1278⟩,(R u49 Z2502 49),Z3767⟩,⟨⟨Z465,(R (R (R Z5577 u56 56) u112 112) u120 120),Z465,Z465⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z6708 u64 64),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u62 Z2752 62),(R Z4219 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),Z7224,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u124 (R u108 Z3098 108) 124),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5133 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z6270,Z1147,Z1147⟩,⟨Z2156,Z7580,Z2156,Z2156⟩,Z3591⟩,⟨⟨(R Z323 u39 39),(R Z5449 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1347,Z6464,Z1347,Z1347⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨(R Z533 u12 12),(R (R Z5649 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1491 93),Z6801,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u103 Z2833 103),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z962,Z5974,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7403 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3260,Z4802⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5178 u107 107) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z6316 u16 16) u80 80),Z1186,Z1186⟩,⟨(R u109 Z2317 109),Z7654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3644⟩,⟨⟨Z354,(R (R (R Z5490 u56 56) u106 106) u120 120),Z354,Z354⟩,⟨Z1380,Z6518,Z1380,Z1380⟩,(R u113 Z2558 113),Z3879⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5697 u107 107),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1508 29),Z6834,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u124 Z2987 124),(R Z4486 u106 106)⟩,⟨⟨(R u20 Z998 20),Z6016,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7429 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3335,Z4837⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5246,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1209,Z6358,Z1209,Z1209⟩,⟨(R u45 Z2394 45),Z7770,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3710⟩,⟨⟨Z386,(R Z5535 u106 106),Z386,Z386⟩,⟨Z1410,Z6588,Z1410,Z1410⟩,(R u113 Z2616 113),Z4124⟩,⟨⟨(R Z721 u80 80),(R Z5742 u107 107),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 Z3080 124),(R (R (R Z4606 u56 56) u102 102) u120 120)⟩,⟨⟨Z1065,Z6066,Z1065,Z1065⟩,⟨(R Z1894 u39 39),(R (R Z7453 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3427,(R (R (R Z4890 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1091,Z6084,Z1091,Z1091⟩,⟨Z1937,(R (R Z7463 u16 16) u80 80),Z1937,Z1937⟩,Z3455⟩,⟨⟨(R u65 Z232 65),(R Z5263 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1229,Z6382,Z1229,Z1229⟩,(R u109 Z2424 109),Z3733⟩,⟨⟨Z398,(R (R (R Z5547 u56 56) u100 100) u120 120),Z398,Z398⟩,⟨(R u20 Z1415 20),(R Z6628 u64 64),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R (R Z2649 u56 56) u60 60),(R Z4153 u102 102)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5774 u100 100) u107 107) u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z7112,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨Z35,Z5104,Z35,Z35⟩,⟨Z1132,Z6190,Z1132,Z1132⟩,⟨(R u103 Z2029 103),Z7501,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3533⟩,⟨⟨Z287,(R Z5425 u107 107),Z287,Z287⟩,⟨Z1304,Z6436,Z1304,Z1304⟩,(R u113 Z2509 113),Z3794⟩,⟨⟨(R u76 Z488 76),(R Z5599 u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),(R Z6747 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2783 u102 102) u120 120),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u20 Z898 20),(R (R Z5856 u107 107) u112 112),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1641,(R (R Z7299 u16 16) u80 80),Z1641,Z1641⟩,(R u62 Z3176 62),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5144 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,(R (R Z6296 u16 16) u80 80),Z1164,Z1164⟩,⟨Z2209,Z7606,Z2209,Z2209⟩,Z3615⟩,⟨⟨(R u103 Z333 103),(R Z5459 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1356,Z6480,Z1356,Z1356⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨(R u76 Z544 76),(R (R Z5659 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z6813,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2933 113),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z985 u84 84),Z5986,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7411 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3317,Z4814⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5189 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1196,(R (R Z6330 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u109 Z2322 109),(R Z7687 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3665⟩,⟨⟨Z363,(R (R (R Z5499 u56 56) u112 112) u120 120),Z363,Z363⟩,⟨Z1385,Z6538,Z1385,Z1385⟩,(R u49 Z2579 49),Z3885⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5712 u100 100) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z3018,(R Z4535 u112 112)⟩,⟨⟨(R u20 Z1003 20),Z6034,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7436 u16 16) u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3375,(R (R Z4845 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z6110 u16 16) u80 80),Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R (R Z7477 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3462⟩,⟨⟨Z261,(R (R (R Z5281 u56 56) u102 102) u120 120),Z261,Z261⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z6398 u64 64),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3758⟩,⟨⟨(R Z404 u80 80),(R (R Z5566 u106 106) u107 107),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u76 Z1442 76),Z6664,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2693 49),Z4187⟩,⟨⟨Z776,(R (R (R (R Z5798 u56 56) u102 102) u106 106) u120 120),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u108 Z3090 108) 124),(R (R (R Z4679 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5111 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z6226,Z1138,Z1138⟩,⟨Z2045,(R Z7560 u64 64),Z2045,Z2045⟩,Z3560⟩,⟨⟨(R Z297 u102 102),(R Z5434 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1322,(R Z6446 u64 64),Z1322,Z1322⟩,(R u113 Z2513 113),Z3811⟩,⟨⟨(R u76 Z499 76),Z5607,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2802,(R Z4333 u102 102)⟩,⟨⟨(R Z930 u84 84),Z5954,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1654,Z7341,Z1654,Z1654⟩,Z3211,Z4773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5159 u102 102) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,(R (R Z6304 u16 16) u80 80),Z1172,Z1172⟩,⟨(R u45 Z2303 45),Z7637,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3619⟩,⟨⟨Z340,(R (R Z5467 u100 100) u107 107),Z340,Z340⟩,⟨Z1360,Z6496,Z1360,Z1360⟩,(R u113 Z2550 113),Z3868⟩,⟨⟨(R Z564 u107 107),(R (R Z5673 u102 102) u106 106),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1501 29),Z6820,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u62 Z2952 62),(R Z4435 u102 102)⟩,⟨⟨(R u20 Z991 20),Z5994,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,(R (R Z7418 u16 16) u80 80),Z1735,Z1735⟩,Z3321,(R Z4821 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5230 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z6338 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u109 Z2326 109),Z7699,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3675⟩,⟨⟨Z372,(R Z5516 u112 112),Z372,Z372⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,(R u49 Z2591 49),(R Z4016 u102 102)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5720 u102 102) u112 112),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,(R (R Z6941 u16 16) u80 80),Z1553,Z1553⟩,(R u124 Z3030 124),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R u20 Z1007 20),Z6050,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1824,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1824,Z1824⟩,Z3390,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5093 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1117,Z6132,Z1117,Z1117⟩,⟨(R u103 Z2011 103),(R (R Z7484 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3496⟩,⟨⟨Z265,(R (R (R Z5299 u56 56) u107 107) u120 120),Z265,Z265⟩,⟨(R (R Z1253 u84 84) u120 120),Z6408,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u49 Z2497 49),Z3763⟩,⟨⟨(R u65 Z446 65),(R (R Z5572 u107 107) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6680,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,Z2734,Z4202⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5807 u56 56) u102 102) u112 112) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 (R u108 Z3095 108) 124),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z6244,Z1144,Z1144⟩,⟨(R u45 Z2084 45),Z7573,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3575⟩,⟨⟨Z302,(R (R Z5439 u56 56) u120 120),Z302,Z302⟩,⟨Z1330,Z6456,Z1330,Z1330⟩,(R u113 Z2517 113),Z3818⟩,⟨⟨Z525,(R (R (R Z5634 u56 56) u106 106) u120 120),Z525,Z525⟩,⟨(R u93 Z1488 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u103 Z2829 103),(R Z4343 u106 106)⟩,⟨⟨Z936,Z5968,Z936,Z936⟩,⟨(R Z1658 u80 80),(R (R Z7399 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5172 u106 106) u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z6310 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u109 Z2314 109),Z7643,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3637⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z6510,Z1369,Z1369⟩,(R u113 Z2555 113),Z3876⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1505 29),Z6829,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u62 Z2965 62),(R Z4452 u112 112)⟩,⟨⟨(R u20 Z995 20),Z6006,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z7424 u16 16) u80 80),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3328,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5241 u107 107),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1204,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1204,Z1204⟩,⟨(R u45 Z2383 45),Z7733,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3691⟩,⟨⟨Z380,(R Z5527 u112 112),Z380,Z380⟩,⟨Z1407,Z6578,Z1407,Z1407⟩,(R u113 Z2613 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5734 u56 56) u106 106) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1557 29),Z7057,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z3043,(R (R Z4603 u102 102) u112 112)⟩,⟨⟨(R u20 Z1011 20),Z6058,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1871,(R (R Z7448 u16 16) u80 80),Z1871,Z1871⟩,Z3417,(R (R Z4884 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5098 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z6168 u64 64),Z1121,Z1121⟩,⟨(R u103 Z2025 103),Z7490,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3524⟩,⟨⟨Z276,Z5418,Z276,Z276⟩,⟨(R u93 Z1281 93),Z6420,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2505 49),Z3769⟩,⟨⟨Z477,(R Z5580 u112 112),Z477,Z477⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6732,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u62 Z2754 62),(R Z4220 u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5842 u106 106) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7245,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u124 Z3100 124),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5134 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z6272,Z1148,Z1148⟩,⟨(R (R Z2157 u44 44) u46 46),Z7582,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3594⟩,⟨⟨Z328,(R (R Z5450 u56 56) u120 120),Z328,Z328⟩,⟨Z1348,Z6470,Z1348,Z1348⟩,Z2522,Z3824⟩,⟨⟨(R Z536 u12 12),(R Z5654 u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R Z6805 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2835 u120 120),Z4368⟩,⟨⟨Z979,Z5978,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7405 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3261,(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5179 u56 56) u107 107) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z6318 u16 16) u80 80),Z1187,Z1187⟩,⟨(R u109 Z2318 109),(R Z7659 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3645⟩,⟨⟨Z356,(R Z5493 u106 106),Z356,Z356⟩,⟨Z1381,Z6528,Z1381,Z1381⟩,Z2575,Z3880⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5698 u56 56) u112 112) u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6838 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2997 u106 106) u126 126),(R Z4487 u106 106)⟩,⟨⟨(R u20 Z999 20),Z6020,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,(R (R Z7432 u16 16) u80 80),Z1765,Z1765⟩,Z3337,Z4838⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5253 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1212 20),Z6362,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2395 45),(R Z7775 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3716⟩,⟨⟨Z389,(R Z5536 u107 107),Z389,Z389⟩,⟨Z1411,(R Z6597 u64 64),Z1411,Z1411⟩,(R u113 Z2617 113),Z4132⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5743 u56 56) u112 112) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 (R u108 Z3081 108) 124),(R (R (R Z4607 u56 56) u102 102) u120 120)⟩,⟨⟨(R u93 Z1070 93),Z6070,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3428,(R (R (R Z4894 u56 56) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20017 ok20017)
