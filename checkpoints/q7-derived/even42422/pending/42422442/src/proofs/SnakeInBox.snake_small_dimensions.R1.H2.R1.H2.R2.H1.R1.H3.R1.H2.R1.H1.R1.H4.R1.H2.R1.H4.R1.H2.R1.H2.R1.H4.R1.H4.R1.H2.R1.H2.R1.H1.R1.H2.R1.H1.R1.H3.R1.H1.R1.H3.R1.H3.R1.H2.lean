import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s30545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 57349) (lf 57349)) (node (lf 417827) (lf 11543642156) (lf 417827) (lf 417827)) (node (lf 14295801989) (lf 738675561106538518) (lf 14295801989) (lf 14295801989)) (node (lf 139104127639757) (lf 1107975676205760544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745036271623) (lf 107215269986368) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 7527055295275178770462) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 101165472088112) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 140753326932016) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 7896071250339426730030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 138004682965102) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 10268893319) (lf 6420241640352802766872) (lf 10268893319) (lf 10268893319)) (node (lf 1400987) (lf 698139315498287116) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 118756651302924) (lf 1990851) (lf 1990851)) (lf 3539279))) (node (node (node (lf 1597579) (lf 1134996726496591896) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 123157382692916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630345) (lf 108862053597216) (lf 1630345) (lf 1630345)) (node (lf 7584210991) (lf 1107986671322202144) (lf 7584210991) (lf 7584210991))) (node (node (lf 92919001325701) (lf 810743601377476654) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060967) (lf 1008893184392675358) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307415701) (lf 138005219033136) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 1044953874094161990) (lf 2056435) (lf 2056435))) (node (node (lf 18143082815497) (lf 9297933711458680799248) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416508055) (lf 918833287546896436) (lf 12416508055) (lf 12416508055)) (node (lf 8389369933) (lf 1071986464089030764) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 31338296188949) (lf 864774696573861912) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091053) (lf 1062934733606715404) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1062968268711362572) (lf 15638241445) (lf 15638241445)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 13691543628) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 14227767374) (lf 11745419399) (lf 11745419399)) (node (lf 15772246155) (lf 882795697320525860) (lf 15772246155) (lf 15772246155)) (node (lf 62129856913457) (lf 1108013059601661984) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 112163273179212) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 95668786823214) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 891820488761327684) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652350) (lf 140753462034542) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 9298077826646756917264) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1135023662652096590) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 140754334695542) (lf 6375989279) (lf 6375989279)) (lf 3178801)) (node (node (lf 972878684850667656) (lf 1008889886931681304) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356228129) (lf 882790748645785614) (lf 35738356228129) (lf 35738356228129)) (node (lf 7986798631) (lf 118756785651726) (lf 7986798631) (lf 7986798631)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 1597552) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 810740302507048990) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 882796796832153638) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566517) (lf 9003074047650059616292) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401546) (lf 7084234350616960499728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1990835) (lf 783720898397323308) (lf 1990835) (lf 1990835)) (node (lf 123709622509721) (lf 138003206422598) (lf 123709622509721) (lf 123709622509721)) (lf 3326211)) (node (node (lf 810731505810817156) (lf 123155503644696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 17248821465) (lf 140746615422984) (lf 17248821465) (lf 17248821465)) (lf 3260741)) (node (node (lf 999903581552459918) (lf 12886278208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 85222083657748) (lf 565315) (lf 565315)) (node (lf 128108541542568) (lf 9076626827968315326484) (lf 128108541542568) (lf 128108541542568)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841536031588368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 112161863598126) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 882790749182656534) (lf 47834057990151) (lf 47834057990151)) (node (lf 130307497500845) (lf 1071947978161569824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1188959098322862084) (lf 783720904101576748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307602444) (lf 7527082316872943042590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 108862053597232) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 972886383511781432) (lf 16577880279) (lf 16577880279))) (node (node (lf 711647915559436422) (lf 711647911196475408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 7822338317239982850094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 138005219836022) (lf 1728715) (lf 1728715)) (lf 3490065)) (node (node (lf 14429642899) (lf 8264916047727113371672) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 747682759690207244) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 140746883858444) (lf 7315726437) (lf 7315726437)) (lf 3359063))) (node (node (node (lf 1089541) (lf 1376291) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 12885540928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908933) (lf 127553751547936) (lf 1908933) (lf 1908933)) (node (lf 7449927759) (lf 140750642249760) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268844169) (lf 954870335466537012) (lf 10268844169) (lf 10268844169)) (node (lf 91277957943850287122137102) (lf 1134993975838375966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037500) (lf 9076861042636729712710) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10035244966473436872716) (lf 783705505234534416) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16577355927) (lf 1135006070466281524) (lf 16577355927) (lf 16577355927)) (node (lf 14832804045) (lf 1108015258624950299) (lf 14832804045) (lf 14832804045)) (lf 3326245)) (node (node (lf 10330428900450345598996) (lf 9298023787849274884120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 1130537656284774412) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 9076861010750892507148) (lf 16443547845) (lf 16443547845)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 1597518) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 16912449614) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 138003206144036) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662138928) (lf 1108015258624950304) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 42334217707533) (lf 7516831779) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 918839888374759488) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068487) (lf 1044942876092203076) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249042656) (lf 9076861061328427384936) (lf 17249042656) (lf 17249042656))) (node (node (lf 1220629) (lf 1008885488885170192) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 138546787516494) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 8781280757807751200776) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568160) (lf 1044920335231418382) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1153052356020912142) (lf 15638257863) (lf 15638257863)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 9597689991) (lf 9597689991)) (node (lf 3020251147) (lf 92369580851230) (lf 3020251147) (lf 3020251147)) (node (lf 12322920488879339946054) (lf 118758397141030) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664576213) (lf 972886382303821862) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204107) (lf 86871082516496) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864341) (lf 810742498443296812) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368537) (lf 1130533262130511942) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 6346391613663047041048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 138003205914632) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 140746615554056) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 53328528793625) (lf 14362673238) (lf 53328528793625) (lf 53328528793625)) (node (lf 1614019) (lf 891797948303196180) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 9003074038853966594068) (lf 15906726059) (lf 15906726059)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1134996725959720976) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 123156980039726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 1130531059885998102) (lf 15503909063) (lf 15503909063)) (node (lf 1067481769849749676) (lf 108856349163552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 92918464454791) (lf 864785697394393132) (lf 92918464454791) (lf 92918464454791)) (node (lf 846771849111306380) (lf 9297969747952281223198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995510293) (lf 127553751547952) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913337) (lf 1098997068683182136) (lf 7986913337) (lf 7986913337))) (node (node (lf 783713206178758790) (lf 963862688898400272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 95665028448302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (lf 3211543)) (node (node (lf 7895918115861830975622) (lf 783709903281045528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 882790748511567884) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 118756651433996) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 12885819456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908953) (lf 130852286480416) (lf 1908953) (lf 1908953)) (node (lf 16040935654) (lf 140750776483872) (lf 16040935654) (lf 16040935654))) (node (node (lf 1138699) (lf 105564055650368) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 918828893258481708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719037) (lf 1108013066178445416) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956877) (lf 7822230214356251344912) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974287270054) (lf 918839884616663104) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510338135) (lf 1108016360619688046) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 119309428007063) (lf 963853888912998424) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581247) (lf 698139315632504846) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 78068547059726) (lf 1892455) (lf 1892455)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 14362632278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 123159664394326) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 1071946881670430756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 1108019656671526944) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 138549404860528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 1135012670488936512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 1071964473856475204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248813248) (lf 1153055660864077932) (lf 17248813248) (lf 17248813248))) (node (node (lf 83418980840614172431630340) (lf 94568200896536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 698136016694919176) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348640) (lf 8781289765007005958152) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375425)) (node (node (lf 18144022421519) (lf 116558836432926) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197744825) (lf 1130534357884059662) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 1107966880112705556) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 10134610055) (lf 107212987547678) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 7084324430306089467934) (lf 11745452171) (lf 11745452171)) (node (lf 1843405) (lf 1062940781927301158) (lf 1843405) (lf 1843405)) (node (lf 139104664461493) (lf 1153052357631524902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603750411) (lf 98965710602256) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 918828889500385324) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 1130537660177088582) (lf 761939) (lf 761939)) (lf 3178761)) (node (node (lf 47830836387863) (lf 711652309242986520) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056381) (lf 1130533257969762312) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 1153051256106614792) (lf 1876131) (lf 1876131)) (lf 3375437)) (node (node (lf 35736342700049) (lf 95669054717996) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 1044920335634071572) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 118757322391574) (lf 1941613) (lf 1941613)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 92369916723224) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 112162266251316) (lf 125905692598437) (lf 125905692598437)) (node (lf 15637995717) (lf 137999849668640) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 135247849455648) (lf 1957999) (lf 1957999))) (node (node (lf 11342520455) (lf 107213927071788) (lf 11342520455) (lf 11342520455)) (node (lf 8707709974640019669132) (lf 864777997390446622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308438262509764628) (lf 130852286480432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818168) (lf 1153052358839484472) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 26939175854093) (lf 7527046280379342618640) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577405107) (lf 7527136372163099492404) (lf 16577405107) (lf 16577405107)) (node (lf 6510321741) (lf 1130537662458789992) (lf 6510321741) (lf 6510321741)) (lf 3473695)) (node (node (lf 31337759301653) (lf 7527082313574408159256) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 118757658820620) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 972878683977482252) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 117661435084876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 17181925408) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 134154915053600) (lf 16040902830) (lf 16040902830))) (node (node (lf 11476787339) (lf 107215269527616) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 864786797241565230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 1108015265201700972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1204243) (lf 864770300809052176) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 8265105220901695832128) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6376054863) (lf 1130538762775740532) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564831) (lf 747682759824424974) (lf 1564831) (lf 1564831)) (node (lf 7047274535) (lf 1098956382188863502) (lf 7047274535) (lf 7047274535)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 138553498501216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 140754334023716) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 1098968476816900132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835717) (lf 756688309945827344) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482931) (lf 123156577517664) (lf 1482931) (lf 1482931)) (node (lf 123709622509781) (lf 1130538759554515012) (lf 123709622509781) (lf 123709622509781)) (lf 3195139)) (node (node (lf 99516071190661) (lf 112160387203096) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288604825) (lf 738675560167014408) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321433) (lf 118756382867464) (lf 15101321433) (lf 15101321433)) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 138549069316126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 698140415546802196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 140747420860436) (lf 1908841) (lf 1908841)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 94569275613228) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 15034056848) (lf 1107976778201088038) (lf 15034056848) (lf 15034056848)) (node (lf 1135041812513980596) (lf 130856380121136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87420906365067) (lf 116557896908816) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 1008900882047959084) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 138004280311912) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 87421443301523) (lf 810740302104395800) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 1107970729612066824) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 8781289767206029213708) (lf 1892515) (lf 1892515)) (lf 3359055)) (node (node (lf 10625612834976808763408) (lf 11543363628) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953940561512599404548) (lf 1130538756333289492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930605) (lf 1044953870872936470) (lf 68727060930605) (lf 68727060930605)) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 810737552788455440) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 747682760361295894) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639725) (lf 140748494503968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13745036271621) (lf 112163273637964) (lf 13745036271621) (lf 13745036271621)) (node (lf 90673421238059478307651620) (lf 783713201815928862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309199059) (lf 138001057775664) (lf 16309199059) (lf 16309199059)) (node (lf 974963) (lf 1108016358136594480) (lf 974963) (lf 974963))) (node (node (lf 96217938911371) (lf 756691608480759824) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 8265006131814288850990) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 134154915373172) (lf 1827019) (lf 1827019)) (lf 3293453)) (node (node (lf 14429659287) (lf 7084324427007554584600) (lf 14429659287) (lf 14429659287)) (node (lf 2056363) (lf 698140415009931276) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1062926485121400844) (lf 1990819) (lf 1990819)) (lf 3375445))) (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 12080513076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638143175) (lf 138001997414432) (lf 15638143175) (lf 15638143175)) (node (lf 62129856700463) (lf 140749836845088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268778629) (lf 95668451278894) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060943) (lf 86868935426078) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771093) (lf 17181138992) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 1062968272603676742) (lf 2056427) (lf 2056427))) (node (node (lf 26939175837705) (lf 6641611572038928285712) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577405095) (lf 9298077846437966217268) (lf 16577405095) (lf 16577405095)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 31337759285257) (lf 7896071238244798824472) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1071941932861472780) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1098997065730392076) (lf 16443613413) (lf 16443613413)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 14362001486) (lf 15503581351) (lf 15503581351)) (node (lf 1053954476615417994) (lf 891802896575283236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722695729) (lf 140753058463776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 24740152582155) (lf 1135019267223158860) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737416622097) (lf 864790095776448564) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441649815) (lf 1130512371275055172) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 1108019663248212084) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013723795) (lf 79172354031632) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1008923970718318670) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 630578716770140168) (lf 778271) (lf 778271)) (lf 3211569)) (node (node (lf 972878684850651272) (lf 11275583518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953509409) (lf 891797947900542990) (lf 35737953509409) (lf 35737953509409)) (node (lf 6912794663) (lf 1071934784022118414) (lf 6912794663) (lf 6912794663)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 864783498035593246) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61029271330887) (lf 1130511269750145062) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852564533) (lf 9076861023945032040484) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891447050372) (lf 7526956208386795044880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 1044943975603830854) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 954846693886673028) (lf 10201464856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516139) (lf 891797947497889800) (lf 516139) (lf 516139)) (node (lf 1153045214564942040) (lf 1153011673687425032) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 13691584588) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 137998641790996) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1062968269248233492) (lf 7449976939) (lf 7449976939)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 107212048023568) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 11677581358) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 1130511268676403222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127393965) (lf 1107976775717404704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1188963496369373188) (lf 878297596391964716) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739125925) (lf 810734799580200990) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929188018558074372242) (lf 138001997414448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 1044953873154637880) (lf 16577781975) (lf 16577781975))) (node (node (lf 783705509597364358) (lf 774711504548495376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 918829989012013102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 17181638811) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 10671546503) (lf 9297933715856727310360) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 1130494775330652172) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 972867688861040652) (lf 7852597349) (lf 7852597349)) (lf 3408215))) (node (node (node (lf 872488965) (lf 1376419) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 138004279394336) (lf 1613961) (lf 1613961)) (node (lf 7449927727) (lf 118760543928352) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342585993) (lf 963877534721294388) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 783720904437121068) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 891813891691561016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585662906428) (lf 1062977069904658536) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10035244966473436872712) (lf 783705507516235792) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16577454247) (lf 918839882334961728) (lf 16577454247) (lf 16577454247)) (node (lf 16980353237) (lf 140753327317100) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 10330428900450345582600) (lf 918817892102406168) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228243487) (lf 1107970729880502284) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1153052355886694412) (lf 16443547813) (lf 16443547813)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 14227767331) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 117661971955796) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 1044925283906158628) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792527921200) (lf 140753326932000) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 42334217674757) (lf 13087146062) (lf 42334217674757) (lf 42334217674757)) (node (lf 62126769446957) (lf 105564391194688) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 1130531062973005892) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249042624) (lf 9076870070726705397868) (lf 17249042624) (lf 17249042624))) (node (node (lf 29138736029715) (lf 1134986279256981520) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622745) (lf 1008923971792142422) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 639585916024897544) (lf 1843297) (lf 1843297)) (lf 3277113)) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779502624) (lf 1130531059349127182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638257831) (lf 972859992816402452) (lf 15638257831) (lf 15638257831)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 864780749256523806) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 1134999475678314526) (lf 11745468587) (lf 11745468587)) (node (lf 12322848423038629232654) (lf 138003206160422) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664576181) (lf 8560181054193896308774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603766799) (lf 11275468816) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272217) (lf 1071965573368102982) (lf 15101272217) (lf 15101272217)) (lf 3514795)) (node (node (lf 954862087250813060) (lf 6420178589958019465240) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548467) (lf 1044920334828765192) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 972878683709046792) (lf 1925349) (lf 1925349)) (lf 3227975)) (node (node (lf 35736342749201) (lf 15033761888) (lf 35736342749201) (lf 35736342749201)) (node (lf 1630403) (lf 1130512368053829652) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1135014318145765392) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 11677859886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 1062934734277804054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930401964) (lf 14495907872) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731907719) (lf 918828892922937388) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674276) (lf 7527136360068471586846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 138004279394352) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 1108004267937939512) (lf 7986815033) (lf 7986815033))) (node (node (lf 1187857) (lf 92368641327120) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8265105211006091182126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 1071984265065775208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537)) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1130511268005314572) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1062926485121531916) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 11678277678) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368157466630) (lf 138551351017536) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1777801) (lf 138004682096672) (lf 1777801) (lf 1777801)) (node (lf 131407344877742) (lf 127557845188640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 107215269249088) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 94569274916908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 1130531062167699512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224653533) (lf 140753059381352) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956873) (lf 9297969740255699828752) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974287270038) (lf 963875879145553984) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510338127) (lf 1130538762373087342) (lf 6510338127) (lf 6510338127)) (lf 3326247)) (node (node (lf 101715094446217) (lf 1008889885857792024) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 118756785520654) (lf 7449944167) (lf 7449944167)) (lf 3309929))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 14362214486) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 1098968479434702884) (lf 15906480325) (lf 15906480325)) (node (lf 16443662515) (lf 140753863868448) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 138551552344176) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914795126800) (lf 1135019267558703180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 1098986071620747332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157438144) (lf 1153056760375722092) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 99516071190675) (lf 95667712540696) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 698139315229851656) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348640) (lf 972858892499451912) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408193)) (node (node (lf 86441664234464075638292494) (lf 117658348077086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 141300197728441) (lf 1098963530759962638) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 140747420729364) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 954870333990141982) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 7527046288075924013086) (lf 15772016811) (lf 15772016811)) (node (lf 1679505) (lf 1071947981182058534) (lf 1679505) (lf 1679505)) (node (lf 139104664330421) (lf 118759604289584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603750407) (lf 105562780467216) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573477) (lf 963864884029276204) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1130538759688732742) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 47830836371475) (lf 7895918115857467949080) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 1071941932593037320) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1153052355618258952) (lf 1925351) (lf 1925351)) (lf 3391821)) (node (node (lf 53328528744465) (lf 98967589650476) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042086981) (lf 1130531059751780372) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129722712109) (lf 140747554947094) (lf 62129722712109) (lf 62129722712109)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 107213659242520) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 12080234548) (lf 99517145063557) (lf 99517145063557)) (node (lf 13356277897) (lf 10402267168) (lf 13356277897) (lf 13356277897)) (node (lf 7584211051) (lf 17180262432) (lf 7584211051) (lf 7584211051))) (node (node (lf 84122371432581) (lf 94568939651116) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 7822338308443889827870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 134150821412912) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716105719864) (lf 1153055657374416952) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 18143082831881) (lf 774698305979777040) (lf 18143082831881) (lf 18143082831881)) (node (lf 12819308711) (lf 864790089736650804) (lf 12819308711) (lf 12819308711)) (node (lf 8389402717) (lf 1108013062084804712) (lf 8389402717) (lf 8389402717)) (lf 3490079)) (node (node (lf 18143619768329) (lf 810731501045317656) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980123837) (lf 138003205947404) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 972885281047347212) (lf 15906709733) (lf 15906709733)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 12885426211) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 123158993305676) (lf 11342766215) (lf 11342766215)) (node (lf 5302231115) (lf 747687708499165220) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 135254426697760) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624270987) (lf 1135014321366990912) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 918829992770109486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 1130537659237564472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513899808129212) (lf 140753327816812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1543675923) (lf 918813494055895056) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1008911877164236864) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 140753864188020) (lf 778327) (lf 778327)) (lf 3457327)) (node (node (lf 972861642219094152) (lf 8265105198911463276568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1107963581577822222) (lf 7449927751) (lf 7449927751)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 917539) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 16912449648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886822541) (lf 91269867372582) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 6346364587667236257808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 138549740404848) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 140750642962500) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 117108257235077) (lf 10201186328) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845361676440) (lf 747682759421771784) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17248821471) (lf 1062924286098145288) (lf 17248821471) (lf 17248821471)) (lf 3178821)) (node (node (lf 855771350710796430) (lf 11544100908) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 1130485979774369812) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621357445551800420) (lf 972878684514353172) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375485))) (node (node (node (lf 13356032135) (lf 107213927809068) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 774706004842872862) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 135254426697776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96216999387275) (lf 117657408552976) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 129756868862060) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 10268893331) (lf 864783497632940056) (lf 10268893331) (lf 10268893331)) (node (lf 1466539) (lf 140747891343368) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 666609712812425228) (lf 1990891) (lf 1990891)) (lf 3408207)) (node (node (lf 303139) (lf 116559775957036) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 140747891441684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722466349) (lf 9076861016248450646038) (lf 62129722466349) (lf 62129722466349)) (lf 13087408144))))) (node (node (node (node (node (lf 90119) (lf 864780748316999696) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 98967723868206) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1130494776001740822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900154029) (lf 91262686642208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9739988966106397196292) (lf 138549740724348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421184014633310388236) (lf 8264925058224903012382) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14295916691) (lf 107762541953072) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 140753461166128) (lf 974951) (lf 974951))) (node (node (lf 96217938911367) (lf 6420178585559972954128) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 864786793483468846) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 138005085618292) (lf 2056415) (lf 2056415)) (lf 3244303)) (node (node (lf 10671546515) (lf 7527046284777389129752) (lf 10671546515) (lf 10671546515)) (node (lf 2056347) (lf 85221546655756) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1071933684510359564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829))) (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564253833) (lf 14496784416) (lf 14564253833) (lf 14564253833)) (node (lf 7449960527) (lf 1071964470836232224) (lf 7449960527) (lf 7449960527))) (node (node (lf 11342520453) (lf 107214061568046) (lf 11342520453) (lf 11342520453)) (node (lf 61026049777679) (lf 9298113863140357341214) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 17181925424) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 1071975471858434118) (lf 2072701) (lf 2072701))) (node (node (lf 26940249612301) (lf 7084333429808762830864) (lf 26940249612301) (lf 26940249612301)) (node (lf 16577405079) (lf 98963563331636) (lf 16577405079) (lf 16577405079)) (node (lf 15101305037) (lf 1099008061853302892) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 31338296188937) (lf 8265006119719660945432) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592303) (lf 1130534357749841932) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 140751985016844) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1335374) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 15033172046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 1071986461069115424) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217674763) (lf 1135019269370642508) (lf 42334217674763) (lf 42334217674763)) (node (lf 62126769446959) (lf 954862088324022324) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415255) (lf 118760410406980) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014103650366) (lf 140753864687732) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161207443) (lf 1134986279256702992) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937314840) (lf 117655261069390) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101321431) (lf 972854494452875272) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 96716463925156082222497824) (lf 1130512367651176462) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040927463) (lf 140747018207246) (lf 16040927463) (lf 16040927463)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 92369580572702) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 891803996086911014) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852433461) (lf 1153055656032239652) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891648401540) (lf 684626313432203280) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 1130531063107223622) (lf 15101272277) (lf 15101272277)) (lf 3416479)) (node (node (lf 954862087250813074) (lf 138548666662936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516123) (lf 1130512367248523272) (lf 516123) (lf 516123)) (node (lf 843877) (lf 118756382998536) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 18144022437905) (lf 1376334) (lf 18144022437905) (lf 18144022437905)) (node (lf 614467) (lf 882790749048438804) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1098997066267262996) (lf 16040960235) (lf 16040960235)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 89619862257680) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 116559910174766) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 891797948437413910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930598604) (lf 140748628738080) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1188963496839159814) (lf 810742501865848876) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130304812884133) (lf 7822230222052832739358) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 14496784432) (lf 1744981) (lf 1744981)) (node (lf 135805928259798) (lf 1062968271664152632) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783713206245908618) (lf 783718703803252752) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 963865983540903982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 17181925592) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 14429708439) (lf 7084333434206809341976) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 85221546786828) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 9002749775282748817420) (lf 7047258181) (lf 7047258181)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 1597608) (lf 1409359877) (lf 1409359877)) (node (lf 1324083581831888902) (lf 117660629778496) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15638143173) (lf 129752774836256) (lf 15638143173) (lf 15638143173)) (node (lf 7449731119) (lf 1071965570347876384) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342651529) (lf 98966986162228) (lf 11342651529) (lf 11342651529)) (node (lf 131403384971407) (lf 810742502201393196) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406036) (lf 1130512370469748792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585126035516) (lf 1071984269159415912) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10035244966473436856328) (lf 9297942718657935556624) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16577257623) (lf 7896125303430559924288) (lf 16577257623) (lf 16577257623)) (node (lf 16980353229) (lf 1099009161364930670) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 84122774184073) (lf 7896125281440327368728) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 1130538755796418572) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1153055654421626892) (lf 15369543845) (lf 15369543845)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 14228414548) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 14227996756) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601153036) (lf 1062939682415673380) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 1108016358136594464) (lf 1990771) (lf 1990771))) (node (node (lf 9887652990688889487364) (lf 138551552344142) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1008911880922333248) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 1062957274601717828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304157438144) (lf 1153052362329145452) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 46732801122323) (lf 86871619387416) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526441) (lf 698134917183275016) (lf 12953526441) (lf 12953526441)) (node (lf 193520556818524) (lf 972855593964519432) (lf 193520556818524) (lf 193520556818524)) (lf 3359035)) (node (node (lf 1269899) (lf 112160789856286) (lf 1269899) (lf 1269899)) (node (lf 11806208975238511067168) (lf 1062934733740933134) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577847527) (lf 118757188173844) (lf 16577847527) (lf 16577847527)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 6420241643651337650206) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 1044926383417786406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 134706483601589) (lf 1044953871946678310) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43432789811215) (lf 94567664025616) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 8265006130714777223212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905638552) (lf 1130534361642156102) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3547567)) (node (node (lf 1237015) (lf 7084261376612771282968) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1130531058946473992) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 1044953869933412360) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 53328528793617) (lf 1376368) (lf 53328528793617) (lf 53328528793617)) (node (lf 1663171) (lf 118757658886164) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1153055654958497812) (lf 15772246187) (lf 15772246187)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 138550143057966) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630405) (lf 1071941933532561430) (lf 1630405) (lf 1630405)) (node (lf 9298226494919463764140) (lf 129749620228128) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92919001325703) (lf 918841537910636588) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062944631225090188) (lf 864777995108745246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 129752774836272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852597305) (lf 9003074058645175894072) (lf 7852597305) (lf 7852597305))) (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416606375) (lf 963865985285799982) (lf 12416606375) (lf 12416606375)) (node (lf 1810525) (lf 1130534363923857512) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 18143619768341) (lf 8264925054926368129048) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107757) (lf 891797947766325260) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1071933684510490636) (lf 7852564549) (lf 7852564549)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 13087653934) (lf 4630618117) (lf 4630618117)) (node (lf 11745435815) (lf 13690847308) (lf 11745435815) (lf 11745435815)) (node (lf 1908873) (lf 135247849324571) (lf 1908873) (lf 1908873)) (node (lf 131407344877742) (lf 129756868476960) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 94569275195436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 1071986468182671468) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731940489) (lf 864770298527350800) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 1008911876090347584) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 794719) (lf 140753461534830) (lf 794719) (lf 794719)) (lf 3375405)) (node (node (lf 119309428007061) (lf 83570400542744) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 85221680873486) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1062927584633028622) (lf 7986815079) (lf 7986815079)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 138552827412566) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931085) (lf 1107975678689460260) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 140753998102560) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333678096) (lf 11275206734) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061472918) (lf 1130537660042870852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 1153056760509939822) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 698140414741495816) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556818464) (lf 972859992011096072) (lf 193520556818464) (lf 193520556818464)) (lf 3506497)) (node (node (lf 86441664369572614550798358) (lf 123155906297886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 1107970730014720014) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 8707601874500905631764) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 13355835527) (lf 107212987826206) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 7822194193255813709854) (lf 15771984011) (lf 15771984011)) (node (lf 15101173905) (lf 1130534359494672422) (lf 15101173905) (lf 15101173905)) (node (lf 134705544077493) (lf 127557845188656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43433863667727) (lf 112159850332176) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 94565516820524) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 140754334302278) (lf 778315) (lf 778315)) (lf 3227913)) (node (node (lf 10256524826167014998022) (lf 8264852997332330070040) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564843) (lf 1130534357481406472) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 639588115048153100) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 53330676293657) (lf 105564659515436) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128261) (lf 1062934734143586324) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722662957) (lf 118757322522646) (lf 62129722662957) (lf 62129722662957)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 783709901133471768) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777863) (lf 16844718112) (lf 1777863) (lf 1777863)) (node (lf 7584211047) (lf 118759604289568) (lf 7584211047) (lf 7584211047))) (node (node (lf 92918464454789) (lf 107213927350316) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 918821192918990878) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 138005084799024) (lf 134704470319253) (lf 134704470319253)) (node (lf 206715971502136) (lf 1044953873959944260) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 26939175854089) (lf 8264916043329066860560) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819308695) (lf 8265006135112823734324) (lf 12819308695) (lf 12819308695)) (node (lf 6241820749) (lf 1130538761970434152) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 31337759301641) (lf 8264952076524132401176) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 972886380558991372) (lf 16443580645) (lf 16443580645)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 13691125836) (lf 15503532199) (lf 15503532199)) (node (lf 15772262603) (lf 90170355744804) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 17181638688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 112163272900684) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 95668786544686) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1130538758749208632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9335178535360133824700) (lf 1099009165458571374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10134659219) (lf 8265060158517142978576) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 1135019264605536332) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 140754334679156) (lf 6376054815) (lf 6376054815)) (lf 3506479)) (node (node (lf 972878684850667668) (lf 963853890657894424) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 85221681004558) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 140747018076174) (lf 7449927719) (lf 7449927719)) (lf 3244399))) (node (node (node (lf 1543626759) (lf 1335408) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 774711505488019486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 137999849750566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679221) (lf 1044953871812460580) (lf 7852679221) (lf 7852679221))) (node (node (lf 918813498284261508) (lf 6420151563962208682000) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308936883) (lf 6641611587432091074604) (lf 16308936883) (lf 16308936883)) (node (lf 119311441764505) (lf 140754334285892) (lf 119311441764505) (lf 119311441764505)) (lf 3227907)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 516157) (lf 85221278351368) (lf 516157) (lf 516157)) (node (lf 15101305049) (lf 1071931485487104008) (lf 15101305049) (lf 15101305049)) (lf 3195205)) (node (node (lf 999886538786652302) (lf 11678318638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 738675560972320788) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257833) (lf 8707691946493453205524) (lf 15638257833) (lf 15638257833)) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 107214062026798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 9297933719155262193694) (lf 59926672416805) (lf 59926672416805)) (node (lf 7718215763) (lf 140748629696550) (lf 7718215763) (lf 7718215763)) (node (lf 1103514964915290292) (lf 1099008059235991600) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87420906365063) (lf 123154966773776) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025317) (lf 7527136368864564609070) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 138004548747372) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 10671562903) (lf 92369177919512) (lf 10671562903) (lf 10671562903)) (node (lf 1466523) (lf 140754333794312) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 972858892767887372) (lf 1925315) (lf 1925315)) (lf 3457359)) (node (node (lf 319523) (lf 117659287601196) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 140754333892628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792233005) (lf 90163174998048) (lf 68726792233005) (lf 68726792233005)) (lf 774708755769425936))))) (node (node (node (node (node (lf 548871) (lf 878307490117713936) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 85222217875478) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 1062940778772611104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9739988966106397196292) (lf 138551552704636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 783713204097630238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 138001863180336) (lf 16309215443) (lf 16309215443)) (node (lf 974935) (lf 140753863868464) (lf 974935) (lf 974935))) (node (node (lf 6420178585566483398790) (lf 7084261372214724771856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 918829986730311726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 135254427000950) (lf 1826971) (lf 1826971)) (lf 3457297)) (node (node (lf 118208171532435) (lf 774702704026288152) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 738675560435449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1107962482066194444) (lf 1876069) (lf 1876069)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 112163071557696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777861) (lf 16846094368) (lf 1777861) (lf 1777861)) (node (lf 7449960495) (lf 1107993268392067104) (lf 7449960495) (lf 7449960495))) (node (node (lf 92919001391241) (lf 1135014320159031342) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169870) (lf 1008893185466564638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 882806692436803640) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585663037532) (lf 1098997069622706246) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 26940249612297) (lf 7527055287578597376016) (lf 26940249612297) (lf 26940249612297)) (node (lf 16577355943) (lf 8265105214304626065460) (lf 16577355943) (lf 16577355943)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 10330320810210796666888) (lf 864774698855563288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362592287) (lf 1098963530625744908) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 9003074034455920082956) (lf 15906676901) (lf 15906676901)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 639043) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 917582) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 118758262923300) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171696) (lf 1099008059235991584) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 24740152582149) (lf 117660831105102) (lf 24740152582149) (lf 24740152582149)) (node (lf 62125695688721) (lf 1135006073419169844) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 138003206406212) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224555201) (lf 140753998905462) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7748434236364146507923) (lf 9298113855443775946768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 123152819290190) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 8707493781512778776584) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 11806208975238779568176) (lf 118757658837006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 774708756708950046) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 954855490583167006) (lf 3154485291) (lf 3154485291)) (node (lf 61028197523471) (lf 1130512369261789222) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 140748628820006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 684626315713904656) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622493337) (lf 1062958374113345606) (lf 123709622493337) (lf 123709622493337)) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 756691609017630744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584834534455200006170) (lf 118757658787848) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 106994141370981130044981282) (lf 1062924286098276360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 35736342749209) (lf 14228455508) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 1130511268542185492) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1153049057888632852) (lf 15906726091) (lf 15906726091)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 107212048302096) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 117659421818926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504384708614) (lf 1044920335768289302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 101158828245024) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1188963496839159812) (lf 810742495423397932) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130303739076749) (lf 8264952079822667284510) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 16846094384) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913385) (lf 1071975470918910008) (lf 7986913385) (lf 7986913385))) (node (node (lf 783713206245908614) (lf 864783497096069136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 1008901980485697582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 1062977065811017832) (lf 2056395) (lf 2056395)) (lf 3162391)) (node (node (lf 14429642887) (lf 7527055291976643887128) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 828747552983023628) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 972868788372684812) (lf 7047258149) (lf 7047258149)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 11544059948) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269666) (lf 123158187999296) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14564237449) (lf 138004547862560) (lf 14564237449) (lf 14564237449)) (node (lf 110620845065368920025317422) (lf 1107994367903711264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6198790635083801870468) (lf 918841539252813888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384938639) (lf 864785697729937452) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 138003206307896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 1099005866923688040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 79724190736521) (lf 810727102998806544) (lf 79724190736521) (lf 79724190736521)) (node (lf 855785096216887446) (lf 8265060184905422045248) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 101715094462601) (lf 9298077831044803428376) (lf 101715094462601) (lf 101715094462601)) (node (lf 516127) (lf 140747891376140) (lf 516127) (lf 516127)) (node (lf 9003074085041038983332) (lf 747675606019473422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480331) (lf 1130533259848810532) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 140753461166112) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797105876965343236) (lf 123156241973344) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446929) (lf 105564391473216) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 1130533261996294212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304157438144) (lf 9076897092324469669996) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 46732801155093) (lf 11275534360) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 1130480481410842632) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348640) (lf 8707502788712033533960) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 1302559) (lf 10603839518) (lf 1302559) (lf 1302559)) (node (lf 11806208974138999439392) (lf 1071941932995690510) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16040911047) (lf 1098959680723746836) (lf 16040911047) (lf 16040911047)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 918841536971112478) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 6641602572536254922782) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339913230) (lf 1130531060959739942) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 9076861025044543668262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863553039) (lf 95667175669776) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 918828887218683948) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778333) (lf 1098987171132375110) (lf 778333) (lf 778333)) (lf 3383707)) (node (node (lf 17044108140563) (lf 7526983234382605828120) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548443) (lf 1062934733338279944) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 9076861008551869251592) (lf 1876163) (lf 1876163)) (lf 3342663)) (node (node (lf 53330676293663) (lf 16912810108) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 138003206012948) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1153056754470141972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 105565196386356) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564253893) (lf 90170355646496) (lf 14564253893) (lf 14564253893)) (node (lf 1135037413527748780) (lf 130849266073632) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268778631) (lf 94568939372588) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674252) (lf 8265006123018195828766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308434414017740820) (lf 138004547862576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105818216) (lf 9076861034940148318264) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 18143082831885) (lf 7084324422609508073488) (lf 18143082831885) (lf 18143082831885)) (node (lf 12416606359) (lf 1008901981559586862) (lf 12416606359) (lf 12416606359)) (node (lf 6510321749) (lf 1099005862830047336) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 13745439023113) (lf 783709905562746904) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 1130512367516958732) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1098955282677366796) (lf 7852564517) (lf 7852564517)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 116561923440716) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874094915720) (lf 17181138976) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040935598) (lf 130856380121120) (lf 16040935598) (lf 16040935598))) (node (node (lf 13624254603) (lf 105564055928896) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1135001675372658732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 1071957876786708536) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131228) (lf 1099008065946943596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 79724123619464) (lf 7896071233846752313360) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287171734) (lf 105560633098304) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338079) (lf 140754334629998) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 119309428007049) (lf 1134990677303214104) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 738675560569667598) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1071934784021987342) (lf 7047274567) (lf 7047274567)) (lf 3195245))) (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 15033303136) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 140748495478820) (lf 15906480269) (lf 15906480269)) (node (lf 16309182643) (lf 118758262046756) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552868493) (lf 5829855753602429288464) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333661712) (lf 1135023665605214292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798001593970114710) (lf 1107993270875504708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973658265) (lf 85221278220296) (lf 101716973658265) (lf 101716973658265)) (node (lf 193520556802080) (lf 74770012176392) (lf 193520556802080) (lf 193520556802080)) (lf 3522881)) (node (node (lf 86441664369572614550798350) (lf 10604118046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1153027620231151800) (lf 140747891392526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1153011674492731412) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1135014319085289502) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 7895981169550786134046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843345) (lf 1130537658029604902) (lf 1843345) (lf 1843345)) (node (lf 1135041812513980628) (lf 129756868476976) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 81605370723237347941498886) (lf 9664315408) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 1135001672419491884) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765570287955020955674) (lf 127557845606504) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260681)) (node (node (lf 10256777027746147745798) (lf 711652311524687896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564827) (lf 1098963530357309448) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 8707502790911056789516) (lf 1892547) (lf 1892547)) (lf 3490125)) (node (node (lf 53330676293649) (lf 112161729380396) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953868503918561476612) (lf 1071941933398343700) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68727060930637) (lf 972886381230080022) (lf 68727060930637) (lf 68727060930637)) (lf 9663963152)))) (node (node (node (node (lf 1335435) (lf 810737553325326360) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 117659824472116) (lf 125905692565637) (lf 125905692565637)) (node (lf 1908935) (lf 107762541953056) (lf 1908935) (lf 1908935)) (node (lf 7584211023) (lf 1062950674377408544) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731907717) (lf 1135001675037114412) (lf 9731907717) (lf 9731907717)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771141) (lf 135250333057072) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 9076861041537218084932) (lf 2072827) (lf 2072827))) (node (node (lf 26940249612303) (lf 774698308261478416) (lf 26940249612303) (lf 26940249612303)) (node (lf 16577454265) (lf 9298023803242437673012) (lf 16577454265) (lf 16577454265)) (node (lf 8389369941) (lf 140754334580840) (lf 8389369941) (lf 8389369941)) (lf 3244321)) (node (node (lf 18143619751945) (lf 7527136356769936703512) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 1044953870201847820) (lf 15638241477) (lf 15638241477)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 138552156323916) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 828752501791981604) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 1071984262045827104) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7453250302387237781643) (lf 112161125695564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1008901985317683246) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441748119) (lf 140754334187576) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652382) (lf 1108016364713328750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 918813496337596432) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 116555749425230) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 140753998405750) (lf 778319) (lf 778319)) (lf 3522863)) (node (node (lf 7969822186296669536392) (lf 9298122867041077215256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 828747553117241358) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986798663) (lf 1153012773601722382) (lf 7986798663) (lf 7986798663)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 917571) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 783718704742776862) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197556295) (lf 1130504672680280102) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 1062968270321975332) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046280383705464964) (lf 6641512492847125954576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 7527055302971760164908) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 118760544624710) (lf 15101272279) (lf 15101272279)) (lf 3293443)) (node (node (lf 117110136283269) (lf 117657945423896) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 828747552714588168) (lf 499755) (lf 499755)) (node (lf 17248821469) (lf 1107960283042938888) (lf 17248821469) (lf 17248821469)) (lf 3227973)) (node (node (lf 999903581552459926) (lf 12080971828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906360) (lf 1130494775867523092) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241449) (lf 9002839851673342902292) (lf 15638241449) (lf 15638241449)) (lf 3416479))) (node (node (node (lf 1122313) (lf 98967322124340) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 7084333437505344225310) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 140754334040102) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 1108015258624950320) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96216999387271) (lf 9664593936) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025301) (lf 864786791201767470) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 130856380489838) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 118208171548823) (lf 963862689435271192) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 698136016963354636) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 76969035431948) (lf 1925283) (lf 1925283)) (lf 3490127)) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 14295867589) (lf 137998775877654) (lf 14295867589) (lf 14295867589)) (node (lf 110016382146554406048989228) (lf 1062939679260966944) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878296495001272336))))))
set_option maxRecDepth 524288 in
private def p30545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc225fc4c1097e144a81cc2a1046140de30784d58af619da269c4d30a02135281ac4dd2067120426850318c9e16a42c2502f8b7e12e420746f981160cde3cc86f8866b0cd41b983369f5307ec7d4406383fa018a382c7cb0e0940b60058190862707f411889470115018e2dc806304650c3e189836b061d40ae2a484d095cb40ac58f839515c940ae1c7838b071a2baa814ce1d204f068c6e650259ca6380c1758dd28cff0e9c29b8f988cf704f40b046178cfe15b433d46138c2e15ac30950238866158a810c267054d407e196832504b5407624d8512a037179431946e58c3e1b9280cc0b501b5405e327867883c30dbc1b4854703c1405618f8319070d404e1db832ea023160c013500f827a06426d1cda31b311ed63a787b4a01b0bd40b04da39b461a546cf420f83f600cc140820e81bf02d406f500b8d3e1b32804c64f0cf9401e1d98f72a00b188c7ca500387b60ed4800c6db12c23ffe0f289d49ffb3ff47ff81f703da25b27ffcffd12ea07ac4d24ffd83ca07cc0f88a969ff71a3419684ce9ff30c9426746bb8d7607dc0f989569fef3fdc0f881eb12993fde4ab81e513953fd605a80dc9fe7073406e4ff1816a04227f7c20704da009a7e5c05b1f953fb6771835902c13fae1d983d49fd300642c24fe78b863f961f1840c9d873b0c34a8e929fc7173c3184fe187c6019c2074fdf85b20e1a7eec1b103213f6e3488e8a9fb306d40b14fd786de0e041484fd5840a17442c24e6b80b2016c7354fd38466251e78a86f092670a7431b4931928e24cc32f8930928f198433289469fa30224391c7231f9f1f6437947458f961d127e6c5db04623c543d747418fae1d027e5c3e3081a3f260448fc78ece1f5c37847e98fd21fac3c14fc5802e00740844fc384d60ac23c3c7d30f0d3f062c286a10caa144a7dfcf9111fd3ef62e285e09f7707ec7ad82129f730e941e347d18fc21a64373c6e70fa13ede1f083f888170f8c2054fb58fae1d9a7d9c1fb041d3ec646c8343121d3ebe15886349f5b08dc31a4fab8d4219442894fa985ca163c01b82109f4f09ac05c81069f4b19cc35c4fa3827a058a7d0c1df077618da072c17f0a92078a070c0e1001a039278bc3b91e2d3e7e0e383ab01ea075a3dfc3a50f7d19be33786690b093e7634386be9f370e542fe86ac9f33154c1e58f978f461e943aa41df8392077a7cac5210bee3bea7c9c4bd1eba1c5a7c8c96303ca275a36dc1f303da253235dc96103e228ba1efc52d0d7505ae34f86b90d76193c2d1858482cb0594007816a87bb0f7c1b483dc8db3002436d86d8882701e42094f898aa61b14389ceeb0f35132e3e9871288270fac26585d30825384602d812102463e247084f8f8b1e083a7c4c12302423e227c6c2e1070d3e2e16c83308f7f0e3c1e5474b8f7e1d2a7c4c41d1c253e1e1f48203009e009a7c2c4810a253e0e135829097a32f445e785129f033dfc3d847638f321d8a7bfc7d90e453df609e872980960c1c0b346e38dc61ca205fc1cd017d3dde05d81088e3b085c01346ed8e3a154c37687a68e2b3ddc38a4f7b8c320ada787c6e90e311df6787877c9ef317943184f778fd61e6a0adc15502b6009a7bac57b0cf13dce13582b69ee314a42554f6f87d6104a7b6cf610aa53dae1f585d708253da63af87018f961c023bcc7eb0ef11c363df870c8f731f2c3dc4f678c9e19da7b2c69f0d753d8e3ec875c800f001c00085910bfe0fe43dc87cb0ebd1e263f587888dd31ba43be47378fbe1cda7b0cef70f393d7e3c487eb0fb51e3e3d2878e9ebb1b9c3c64f5b8ec61e643934f598a5a11727abc3991e553d563ae87d90f613d4e0e481cd02113d4633083930d553cfe79f86469e9f17343184f4d84d60aca707c34d1c1d3d2e71986951c393d262ba8f478af618c27a2c5690ad618c27a1c53f1e0d3d063248f3f8fd21fac3e047c58dd21f1279eceeb0fb53cee29f8f398c3e1afa79bc39907a93cd61ac83d49e670d547704f31867e0f1a797c33906f60aea796c20704120e1a794cf2907913cae13582969e533b6c3624edf8c3e3b7a793c43f0a253c9634f83a10c161af2791c68f1c651c2637783c882531ba438381288dd71bac3844f21842a0e741484f1f820a07823a4c7df0e913c761f683ef0a253be623d84bc8c973be432546a9871e0e9c16585f90d511f7616c875384d60e741c346a9867e19841e386a90ddf3bdc3a946e5872a17e432387c10f861bbc37287790fba1ab42778ee49e370d440e04f1982ba070a78bc1c902fa077a78ac7d70e553c4e07a8f128c733b6c1e646378c6e15cc31c4f138c4636da087c0ed1ddd04360868015021d3c463fa83c70eaf1bb43ab473f8dda1cfa3d4c53f0d891b5e36b87a90acd3c3e3e387f09e1b1b1415387f10e771f1c39d4f0b8c423c262a186c49e0f187c3624f05854e1f0439cc7eb0e713c0e09e80269e0307240f04eff890212b277ec21b04bd3bee32386ad1df31f0c77bc7df0fb93bd60e382cf074e0f2c0eb8ef38ea23bc63f587149ddf15040e3861f075e1b140eb8eed8fe61c6e3d2871a9dd71fac3f44ee987aa3b9e1b583309dcb13cc2364ee386a63b861cb83d49dbf0ea429f86c51dbb0f2c76dc7e90fd61d421e7c5330aa50f361e7835d07993b660e38537074e07522abc0ad038515562ab84ef0aa93b5e2f783810a25) (ReplayFast.packedGroup 6 0x35bc02d876f0df6443c0449111824e39fa887d0df1ade44360188e9f084e3ae2885d0df1ade39fc88581271c91442e88584291d3d442e765841f1d5216ec86f8d6f00b639fc69480311f96022422f84630de61bc47b18f7f1e2a3ed43ca840f1cde4414731859921b6442683b8fb70a3a11ec883c44d0eea13da882c5cb0496440e2d085e08f2b16f43ca510184aa168487fc2fb044d43f62de87caa1f30b9c87c50fb8b323eda879c5bd0056045487950f98b2e084287bc2d9066543d60d28e48a1e70a94878c089128e08c2877c19f1c9143b60908e48a1d7175c12250e982363922870c05521c1439e86f8d6f21cb066c72450e38b961782870c4b31f8e021a86fc4331d71437605980cca0a701a409780b520a5436e019827b1f65436601c82e50421435e2d58226a1ab0b641db8332a1a713e426850d1873a3caa867c15d1dfd43361d98ee2a1973dfc864c7b10bb5431e3928701019943163b286e30421430e2cc8fb31eb641da860c1d111d142fe12282270ece089285ec5ad044d42ee1ba8296a17316b411250b78082088285acf7f042142ce2b08ed2a1631a5476750af9e2a411a829c5c300ce3c5482982309f3b0abc7ce50ad827606640ba50ab869e0f52854c3b107ad429e25b85510dba1e723b5c06109660a8c3b550a585b20c22851c5d5048942861398584a13f1a1c4d8509d8d62185a253c4a70809426e2b9860ca133171480d4f698b2202cc01a827f01a23da47db50979e8a3ef284ac5c52127166c2f0509185fe12a2847c3b307b1423629184aa82e705cc36c47c78bca1f1a845c157028d42262ca907688b308cc22c840e81ef16342474009801203da843c3b503b542162e39048a1070b7c0a347058aca3eda004c7050011420681d840ea0ff0b2c76f507b8a8e0772839c43f017d31166218c450a253cbe1db8f2ea0833d548065031a01a163401c87b11ec641da817c5b71fc9017e02f9072a04f16e4118500d8b1a176a7ffc459208d3e967d28fe689233d242484ffb87723f6e2a38f009f5717147bc4fa58ede1cce39982309f3b17441224f8f9e3a3eaa7a5c5d51ff50c4e02c83129e3f07bc33f4ef583d63bd2247c5b9091d13262c484c887f30f841fc4ed7839241ea3f5c5bb20811f7e3518ed68fb33d2c71c47d780aa41ca2ffc63f0bfd1f2e02c90448f8f0fa481844c180ce13023d6c3e3205d04fe09f900c8f4b1a3c7ed47a383f63e3a3ccc1f31ffd1e5e0d290268f271a7c7d243fd8a763e720ebc1c703ad084e0fd8212842307ec10843f787c20fda116c3e107f907660e381d883ab071c0ea41d3838e074a0fec1fd0459103e1f1840e846307f4118422f83fa08ba3acc3bb1e3d1c2e3ac870a8eff1e943d147778f4a1dfa3a7c7a50eed1b863a786e08df71d3c37d46df8f321b7a3b6c7990ed91c0e3cc87028eeb1f1c3ba47078f8e1c1a36ec7df0db91dce3ef87728f231fac3c8471f8f961c7a37fc7d90dfd1b563eb86d48acf1eb42b344f78f2e13da3c8c79109ed1b763c984f680131b7400446d58daa002236fc6df00111b863708008a06f1abc2d1903689670184259504780ce411a107c593041d3f9e0338fe681cb072407243df8d3e0f7a7cfc5411f3d3cde1d98f36828f072c0a346598d42196213bc20704ed0916102824488870fb42214ed983de3b62114c2030451089e10182268447080c111422584060892202c3e9080917be35185ee8d731a7c35c46b78d3e1ada245c3ef09150886101822083bb07240ee41e38392078a0edc1c903b51af634f86bc9e4b14b47924fcd86f60dd41984f898902133214dc2f5070d0a5614a836d05351f760b0801d01b51e362f2860c8ecf0edc3ee475d84f20332399c74f0e650c5618a838687f300d406483f889231734346448f83fa0a843208fcc881b14d47c443fb80720f8c3d887af0fb21f5c3ae876707f20fec207840d0922123c29c843b09ee1e3425e507d815e0034085507b8772076a83cc79d0f0b1f7c3c24fab9f56144c0a2848a9ed701ec7b5501d8282144a252c4a5203941de1f083fa846707f4119507583fa16e4119504d873e0e1a820c1fd09660a948205039822a02223e9c5a320991e560fe90388f1b1e343e98794a0e716e482250718b1a16cc32085daa0df048c04445c18c9e16a42e0506d8baa1a32835c5e70a2541a62f290678d5e18323dac6fb0f6a176a832c7b50df5132632185da898f132426350638a5212b23dbc7d90f6d1ef63e587bc8bff09fc2c8844b0bfd418639582d28e9b09fc22580d086cf1fac3a68366a08b07f482244b38b76119c7f244af895e13ec259505f87320a4282ec59d1f791dae07b87050ed51d062e385e08e571d04395505b83061a3282cc3b1065e0dac1ea470f8fae1c3a047c1fd011d17fe2f185fea0af15dc2bc8026a0ab0c5c1c35053853a042a260c3e3205e411c22cc4c10ed9114622c84510a25131e26385128ca7194c1c350518d5e1b2a193c32706560e1a3d5c7d90f56159a2e0c4a705fe19f2047c5c1046502362f2861080030234000808ea09f0f8401883fa89ab1354306504d8c9e1abc33b504b84e60e1a7e7cfcf0eb94126327868ca08f07f42e182329fa707f40ce8fd30119411614f8230a0870a7408850418eda1304118503f808a3e8a81ec767033a1f5c378808aa0773d8c3b444c18f32)) (q (ReplayFast.packedGroup 6 0x451624084cea287199434c51418a8a13842b1513d887611b2890c15d061944460398026a21f188479f481d8ada2072886c7e50efe153287ac0d7052d43be28f8f509e7f3cfc36247738ee61132873cf0f08d943962a38f16a1bf0e6c7544e9787763a5a859c3af0d8642c677681d6a15b14fc844c43b1da5413631686c4a01f1fb4781cef71ea13b267648a469dc32b543168ac09da71b143be846c9d9f147c32f86aa9d9318b45094eb98dce1fba3a7c74f0fe53aa61d983da9cdf15147374e9782023f6a73fc35907b939be26c85629cc7040415b473f8e7e1e02724c6e70fc137ee2fe8a5a9bd7029c09b478f8f1e1fca6d4c74f0fc935be22185129a53168c33c881d8af618323aec3b10e970d1c770472982da1a04199471f846a0ac2387c3b1069e0f62383c7070e311bde2cc90da87f706b4807434580aa04740424301834643643918000844301c478141f98b8608c20bac67d0cee05ce16c904c8273436c0918fd081633ae421883fb21be35bc058805300ae016402d8dfb1cde3aa42e891208163444486f8d6f221a437c6b78ec90b6e0f8c8448e63044234a41fd90b30de61bc437a8f151f6a1c3c3a2840f060207e40b68eb9068a409c7378073055e091c73f8e970d2a3b3c2d580b1037239240258307024e0f0c114827905a102c669480b1039e42b40ba8deb02721bda058c81d022225ac05881728def128c3944345853a42247318ec921661bc40fc8eb91e2a0c0437b874b0e1e08846948e490e3e39bc03982471cfe3a5c34a83c31d9e0d142d582e31da61d740e78111001a02d405c8229052e158435883990da51d7685681751bd604e402584a302d11c7e87290b283f342cc3788dfb1e2a439c69490891cc642cc3788f1506021bdc3a586f50e3e1bcc37f822107f60abc1238e7f1d2e422473190df1ade3b2434a8ecf0b5634a40388e4907860d14171812703f242c46d441f9878607e40e78111001a02c43ae822886034224731822121be35bc87382470601439e8238e6ea167437c6b790b3011142261108d2921be082c844807304b9422676490e71d5242246d490df1ade016c73f90e9805e048c7e89124a113437c10582211a520fec05a825d055e4222873c20b044234a41fd90df0b9e01d47b790e71b5202d4131825d055e43a418d81110a92077a874c2af031a0442873cec921be35bc017820b044239fc091912504c6097439383370642022402b8dfa9c23022c7088000a16302d4844c131021508868878ea92162437c6b782211cc600bc87387211f661ebc8748eb907f634a47ce8e6f0b8610c48448ec8a1cf3aa41fd8d291f3a39bc2e190df1ade016487350e99d520fec6948f9d1cde437c6b782211cc600bc02c808921cb42bc3785089a112176a858c2211cc6163c76483fb0b0e3ef2844c2cd1cfd088688883fb044244a47644e9f8926422222cc4b508b1088686f8d6f07f634a47ce8e6f00b2088485890e51bd6012c6e382fb1d9e089c2c585ad1d3e00c404586f31ec63ae483b81b50cca25e2872c22107f634a47ce8e6f0b86437c8728d6ea1cf3c544998230a1630fec6948f9d1cde170c74b90df1ade08848588deb21cb00b44998312a163371c8584221a1be35bc1108301a1ea3a5a110d0df1ade088417d90ef1bd508860c990e71bf608848748dea844343941018d29009604f41808227044215bc0138fef016a0a5a872d0df1ade34a40388dfb21ca437c6b78d2900ea3aa41fd8f9d1cde016489e8731208d44fe28e84f788da1ba427b513da1be35bc19b910d01153e760398f9ca27715ec33e51398b72015489bc6f1226b3c54119513385c644c60da8164a25f1f2c896d12d0e6144060259100a25b0cdc044512b8a923c02894c5a11f7934a675c8d2908623b2288cc56108f10c0602583010cf5371e02585ab060e089a694d1111d72446475c85b721be35bc73f8dc7023a015469480310b1a02247e586f30de211842328f631f6a3edc20784452236030476991278ac204dc23c51258b1e436a202c5ad009e1012891c3b11e6544867b784c31d71447e2db802f223b163c88b51158062022a885c141091543b62bd856b0cf940e62c785b30c82432c86d4ecb8056015481c43fb9d96442c76491151d720fec19b87b322390fee86f8d6f07f6016c88843fba1be35bc1fd8da9005643b4044511d9d96442c76485b3201a446288bc7b50111444e2228fb687f70fec888cea9221f107475c50e9a1be43bc6b750b3a22239221fdcecb22163b242d990df1ade0fec08990b3221e3f2a859c4670262371a1fdd0df1ade016c765910b1d9216cc69490b3005201240228e9f1bd6163487485db0f660cdc1fd8197011543a68858ec9222a3b2a859d0df1ade3b2c8858ec90b6642cc6e38467221e43a47e550b3a1be35bc8598031222d42ce76590df1ade016c8858ec90b6639248898fe508c6117c20780c11a5242cc6f5819f01161bcc7b1911b222f3a7c22a8ff4a1673b2c8858ec90b66437c6b7805b1c92444c20784b51fca118c22f80c11a52445c75c84a3084e3a7c88d87650df6022c0c990b309d9446e2c69108a22f3b2c86f8d6f00b6442c76485b31c92444c7f2846308be103c75c910b1d923b3c2c580c11a52445c3d88f63221244662138e9ea22f442c7648ecf0b163b2c2d985db222b190473f5113a1be) (ReplayFast.packedGroup 6 0x178c02081cd03963e1c5c88b4d0b2210645c4824b173a16cc1114419839a072415085bd00b208c439787bd0c5e2e640888b7f08ce10745ca425186de0e0414b81cb06ee073420c82510406082c7c391f72412009c8fe841b04fe222c5d18b89056618fc15088a488370fac1c08377174234846668ce708360acc63882a11069106e2dd80350492092c5b78d0f0246016c044864120ca4032128c41906de0e0414b81cb06ee073420d920104a20acc1028027113220c2128c899039607340e48889241621a46908c4d05420a8c0198c71179a0814083802702261ffc1288d0e90d322240e681c90222072c0e68897040a009c1f48868a41722240e681c9174647b6151811116fd226644c91ed1741480620d841906de0e0414b851103960ddc27f81cd08ba0fa401382050566219c44b8889113248045d0489984f609fc6264897912e0a8c14f8c72912f144428384ff0a1a2ee41508bd090cf07340e48110883710641b78381052e14440e5837709fe07340e48c95171a326461e8899050211741f48027040a0acc62d8889054a04445de441986de0e0414b8511039613fc0e681c9083632545c69209187a0a0444c845d07d2009c102886718b621e420c820f19121c842e180671e2a08c414e8111112e03d45de4899987a0a040e581cd1132112c64283e9004e0814215842904ba21e2904cb8d192a14440e584ff039a080c7c3802708ba3214902c44b108548065c48b7f170e0a7c13e8888a3ef072c0e692008837106c8fb81cb039a47f413e827f170e080c013827f07d62e540e681cb04fa2e1c7c38b9117124814903c0670b8647e45a68031240548162be857707020ddc7d75203839a07240888f53053a044c8785201844a080c2b78026a3fb0dbc1c0829723f947fe1d383c89133072c0e68893112a009a434c1c91132225443480f51782112c5bf51fd839607344178831004d47e60998f528837072c0e68ba123f2009c1018c4d04f60dbc1c08297105d106620d841904b947e61b78381052e47dc6388ba10c3207340e483e907d6333467380350b86019c8fc8c4d04f616647d991fd0e4147e663883eb19ce019c2e183e9199a00d42b781cd0392089411491f91a1e095c5b7812301121bc48fecf15208a410e1189043179947e663883eb19ce019c2e183e9199a00d41c081c506ee16348fc91fd0ec61db483b8fb71fca103c28e844708f614e436e877b08da039c14f82b1106947f603385c3039a0724398805f04622f3414e91fb8266041a8fcc3e9199a0fac67385d918e2019c01a8b6f04c2048c17d82fd01122fd469286f31ec63a7a8fbc1cb039a08142e8802723eb15f4318425187d233342cc827b006a0fac673887b04a247bc5b747ff8ffe0fac67387a310f61c9c055833716de47ce02d8088a3e3432c3d151ef80b604e2445c56f07d60fa4445827f1061222e0e58b91172a2e1c2c88225048e09241258b8f169a2e74018805b0c8616dc2ed87b10f663d8c19b9077011612340c981a302c62e02444c1cb039a222c4448026a3db09f45c351eb839a072c7c38b910b660814111802707d615bc5ca8225096609242ed8b7f169a1ecc018805b066e02248f4c1131ea5088e0e681cb1f0e2e44014804100962d345c090310bb6124c3d98ba7066e16ac8f381a3171e091c11151e7839a07240008345022604245bf41d382e2074a3c9c52b073e1e4a8e1c1f72385088e17e8222a3cb08d41a88260a3c716942d184a8a3c31a8c2f58512a3bf081c10282b0a3bb07d446a51db8902136c25551d984e20ada8ebc5190899475633586710b09472e13380ef2395474e1dc8549031a077a8e8c5750ad219f28e7c3b902fa076a0eec54902fe07728e6c54902fe077a8e5c2bf075a18b478651c98772062c0ed51c783da03b40eb91c58e2a1552385c70b0f4d0a2637681d6850b0a241af8284a38707b44e551c188f612520ecc3af03b146fe2d5822885730d4411d8258856b0ae41ba82b49f3714648868f9aa37b17c47b251bb83a212f28b2c53d22c946e611a8334a36f0edc8dac23523673f3415951b18b4208a28a1c6c31d720cfc8a151af8be245e28d6c6871df146ae2fc91a9859645e28d3c62d054d469676d86c2a327149c8c951a38a363d428d0c489028d467e1d98f348e1f0e6c363870ea33b0e6c7b2519b87361b1c1ed5199a2ea1f82784c3af1e11465e36483dc9e170eac785473f854e1cfc236519587663cca89dc6c70d723d942d1913b0c21464e3638f64a3231484356518f8caa122a8c6c2c1221d462e1cb83d8a3130e5c75451878d323ae436141d99dda07627bdc0e71ef51cf6153871b0e7939be2918e6ea30b173431951838a2e15328c0c5211f3545fe1b082ec889b10ec226517d859645ee2fd9179875245de30f853f1e7d45d63c38494a2e705b425e51718482404a8b7c3a9078d45b61d491538a76454a8b5c68721570ea436147c3876242aa3b9c78f097913d679f864709ea1dcc3e15169869a0f523f4c47b0d0e12543f486c2a2cf14f47759165875e454a069c0d501a5458e7758f078a820ebc78351618c421b12069c0d3004d457e10a8258a2bb0b64186515b8dde1ab28acc61f1e7d455e30f846ca2ab12140a351538d0e1b0a8a8c54101ea07628a7c7e10d55453610a914922971abc1495149842a0c2a8a3c3991d51))) (q (q (ReplayFast.packedGroup 6 0x9441b78381052e144427f800704460d14021845d0e5e106c21a8421199233042c9820e868b094400382230a2213fc20c83f1089611741a2441988362d842c98429082a2dac5b1820f8c8616dc865820e868b001c1b78381052e1064111cb4d01a310cc5cc400781a2167c068800704a2088c5bf8029023a0d145ce843117310b4e02d81cd03920444157862f1711088e8f4805b0052219c14e82af17122e142e18231240e1cc45c88337009a02140cf8b8081a3001c128802906de0e0414b812301a2088c02d82d3068a2f2443382af18da18be2e19202868b016c32185890b6e445a169c12304fe00a405982d3068a33240278c4b218e083a1a2c1230e490b4e32185890b6e1ed476542238052088c091827f19c6190c31786f30e5a1d0c169829d0e8e01345f488671786017c1a28c65032e068c606874d864232aa3a3c51109fe1174660844b15e118be2c485110396141c27f850d039a3d8c7bf820f188a3e1c66082d188963eda111c27f0a2213fc0e681c9082a107422e82d10e8e0444157862f1992088c630474784fe2f045e4844b0c862bc2168c1230e4a3312111c0590b72480a068c0d10b26436c3938337000e094401481cd0392107c09c8ecb00b601645e1874718c90346091827f04a200a41b78381052e14440e584ff0a1a0734068822305a23e1c02585a10436095422e874d13ee112c6538c6117ca068c02c80850de23c540478cd70c9e19f421884aa8e9b13fc288845d06de1af44fb844b194e334c5f282e915d217dc57542d1805230ec02c81230e9a10a462085911f6e3f3c0444223824609fc003836f07020a5c485905d06de13fc35e8ab7156a17dc2398ab081a3001c128836f07020a5c11180d122521714122829d0676048c13f836f06fa222c37a905d0e8a0c2c168833f15590346003824b01a21ede0e681c90e8f0abc08840d1824609fc1288029176e02cc3a386f30dfe03443a6c44b085231023a3c05500520222111c2230496093c61f4223800e171488182228e4b112c7b442238862311a04ec7bb0ec63eda003c38106ee088c15b829d04a20dbc14b81cd0392001c2f18029013a18fc3928b4d008601045c88899170e16441698fb31efe1d0a392c63f04fe0b4c3a187b71efe17fc107841b8836013c0218b5888372d840208c40813b144427f8ba316e609fc021845d19a2112c558809d1231001e1c0837704460acc14e82510052001c44c841b0b263ecc39287450e8e0b4c321863f1a262e8c20f91ef19d51d1e1c0837723d20ada003c38106ee088c15982b704a20dbc14b8511039613fc0e681c91f0e117400385e382260422003c04b039a072c7c3829d0052001c2f1863f039a072c7c380890de21bd47da874505a609fc5c88591173247ac2188b9c8bc72e8c668827f089608d45584007839a072c7c38005000e000437986f50dfe1d142f18ba30e9a33422f1c05b0c7e0b4c13f859f972a10745cc400780ae016c0e681cb1f0e07240c9859f000e06442f1872b86422fa40d18caa8bc7015c00383210e56130c0d18bec800f18fc2f18b83000e3022395c63f0bc62e3c653800784fe112c003459f80ae2fdc60a81a3064232da20dc02911322e1c62881230c7e0b4c3a187470f6e0cdc2ff8c41009a2f7470882d78346065c61f83211801088e128836f07020a5c1118899083618fc3dc859f0f7a2d6409182d70e5630ea16bc2230f721ef42cf8b5902460dbc1c0829704a2106c31f88990fbe22241278c3f11161bd43a282d70786305a447c5370511222e09180290a22141c27f850d0112016c6228423188d22260148b590246098c62583211802015c04485b30b1218fc3da4869a0ca02223efc1cd03922aac1518111176d1ef62cf87b906de0e0414b82510446106c31f8899039a072410787250e8a21a43de811116a11ef62cf82230f72048c44c81cd039204441b78381052e04dc476459f8f720dbc1c0829704a2088c20d889909fe141c288850d0fbe00a45c38b4d0b263ecc3908f150f7a167c5c4864d80b21e522cfc5e30c7e2e1c2c980291f663dfc3d8872103f60044009836f06fa22245ce85cb049e2e3c2cf8b9107c2222c36b864d0b0a16745d3830b05ce2ba2445c5bb083e2e522cfcb8f170e07ec008801306de0df4026859f17020c242c282e50c9a223c56e862b0dad22262d985da8f7b0dbc1c08297039a07248f68aaa8f730dbc1c0829704a2088c20d88990f721ef45bf82a313e11ef60e681c923f51ee627f851104a2010c22e836f07020a5c111841b0c7e22640e681c90f7a083c39287b90e8a17fc43491fb178121a6151811905a51ef602181cd039231042258adf15620a8c04e8107176d106e44c8c51174600a41078727066e106c021804d16e62fdc288850709fe14340e681c90f7a0d143ffc11117a11ef60cf8c3088372e8c28884ff08ba18bc668422386de0e0414b8511039613fc0e68f8708ba088c668872f1745106613f89f6844713fc28881cd03963e1c22e825100820dbc1c082970bc618fc20d87bd17222d342c88419171209142d885cb04462e723dec27f0c7e2ad220dc63f009601040e681cb1f0e00a420d827f0e5e2d845f281230f7a3184395c2a10b7a0164169872b04611ef60e681cb1f0e091c1258ca71992068c2d984c920ca3842397c27f0c5f112c4fb441b8c7e) (ReplayFast.packedGroup 6 0x16c3ddcfc90c5d1ee604380050c8221a43dc42d38062107443482d317291b8e04380cd000a17c41c0836f0522222432086e317322e1c5d1802f083a2e542db805b10d202243788fb50c5e0b4c2298b9085a7016c2db81c51f96022429c86f305a63d8c5bf846122351b8e04388890c820dbc1c08291019a001401581230f761f7c2db805b21d202246238c5118ae1bcc3788f631f6a18bc25a84271882163483b848d206e1244629868f0dc51eee3dd80869113021c06688890056048c44587df0f7710743dd8c46911716dc02d85a50112311c19b87b3201a109c6204889810e2e6420e875f10d3044c7a9840a8fbf1764288850709fe143462290e92072016402a805719d631945e18c0d1f3a0c8413147bd9982169462047bba1d240e402c805519fe31a43db8bc68f731ee41f581cb039a080c2d38f87004e2e44014804b17021eec8f380850326052c5c147bb8de60cdc7b187b31d3e41c48068ba7174616d42dc85e517562e243278fd48f73072c0e68b950ebe16dc02d8f87172200c4434900c8f6b049c0918b848ebf2e1c5ca85a580b6447a224c7b3066e38440cf8c24881704740918b7e819b033420e8b66819b2dec04385a516c203345b98b630c82102c0438b4d0e8e2d445b381c50392118c22f8f530ac22d5c2398a3d0892275c52b81e90a9a258c3cd84e309d21e44529847b1499102e0438b4d019a2dcc5b1874716a216945b08b7308161d7a3b5c067091d102e2d985d9039607340e490710f5e3ed47f2840b00ca12d45aa819123ca04423afcb730c822b523a3c0b302321d0e233876a8363174431840cd800a2dec2d28b6116ce2d3404385e50bb207340e4841d16c616dc3978b790e8606c4088901b16a2174403087ad081e2d5425a80cc836306c4033806116b60abc5a841b183960dbc1bb81c90f5a103c5aa84b5032206c48f28b5f16ae0f541e189e08e8700d42c687691ec63dfc7db91250d1e11145ac8b770b4e419a397c5cd1ef116965a68087000a0e040e5836f039a3e1c1488b5920722dcc229c5e50b4a114c3084703800a10dc380c5cf1ef11bf6026867a8dc72eac62a90e92072016402a8d3118f21edc5ea46d58daa17442e68c788dab34c42ea8c728c5f016c20745e38396012c0b1459f8b3e3de4696459f8b46167c69890691a7d167e2d1864f0fa634d463e84178bca3f521fcc1cb09fe14340b1909102c10d1620e8c8c84a315cc308414b839607242618190810f323421980cf19220d14250814b005232345c6800516ba0fe4043841704a23202043c087011112862c6858f190a013c61e42518de63dfc7b180290942327c128859f190a178c0258be11d3e326c32782fd0cf9178e0148c3d00a244cc108459f8052013c0268c3d17c2084417182eb2012326a128cf7f1ec600a42469077190a013c61e8251042112863798f6300521a3c64d8ca30942123424f907719091286357838106de40dc30b842d843a0a4220bc6f31efe3d8c0148417190a163483b848d085a1a4c64f442d8d2a326c3e98ca2882f013c0268c3d1f522f821fcc05900ae316c603832d0642327c3498c8082970d140148c8d019e2e34002838106de161c2d285a70b4632141488c3d1936105c5ae805107f2123483b87650df61b8c87c8c81010e022402c805702950fe65ae8c3d085a0fe4393821121f20b8c8988c8087f30cdc3b183f90112016c20e8c8887f30fe44ed442d96ba30f4131825d036a0c840b28c0705c6084439383371c22066c60d4417993630f4642836f09fe0df4286803f17c212c4188849305d628721a2cc8d0396073421680270ade07340e58c8d085a009c1f58c89019e32442138c8508662d7402d858d171a00d41a2848d20ee1d9437d81cd03923b2c04485e317790d1664680cf192200142138c85039a072c2168027068a2e3420b8c9b07d63224646843316ba016c01a81cb1836048404486f31ec63a7c34a8be11fb23202216c0cf04060814219825d1055105e33b86af19450d160e581cd0b024042128c4a1093e2f841758c9a84470bac41b420f8396073482b414b980e0c8462d40cf88623232066c1cb06ee0df40e4819103620cc2002c007000a32142138c8c800b001c5c68c9504a2164422580cd050230f40208b5d00523edc3af87650e021bec0a58005010f048460d4005810e0014067414b80962f840208b5d033e306a066c4ff0a220fc422e8007171a3254225836f07020a5c4fb400784a20dbc1c08297000e2e841078ccd04462dbc0208899082e0d146738041189a16640fd803f17ea0f8401480b30232018447680cd01361bf438189510daa1c9c0a58212882f001c111842116dd0d168fc8bcc8447001c128820f199a2e8401481230446343c1a284170847339c20cc41d19f5105e0e681c900b616dc04483370222480c3d98c7120e20abc6904345800e094410784ff0a22117403f8cfb224e34aa111cccd044631342d083450de23c5420b841f19ce1064638841b8496438a20cc1cd0392170c3e59042868b048c1a2441799f6016c2118ce68447048c37b8727066e088c6878345883e47cc67342238dee1c9c19b81231d96022481c8bcd00b2348443382af18e1083e1078ba0810b015c0cb8084841f010c5b78123009e3134014820f0de63dfc8928d0f085a33ea107c08900b633ec20b8ce6800f)) (q (ReplayFast.packedGroup 6 0x33ea5eecf1504612f564a381fc88ab012422a8ff297a70e041b781cd01ba03840238292970f04846164b7983960734102807b004d2d762cc803b1fa23eca5adc54303ad2d562c485da95833bcc1e4475f907a20540fa88568bc701ec87543f98ebe2e72126ca5d01ea2aca068c5e301a1083e15090610f29034602880d116a201cc5ad8b5d169a083c1508b73053a2dac0388b5500ea0e041b7824d052e2dbc13f8643140109365b185e5098218d42e68b78841f2d440398b5b16ba2dac03a8b630b8601c402982310e623c543b687af041e103c5b384b5084e2d84838849116e5083e1bb837d0671034602880d100ee2d540738087039204dc8608b5681a3039c5ae838106ee2d6c158829f010e04dc4774087810e01440688b8d0242045c5ae8069177903460938125023e2d340348b7e810f014460d8b850232048c5da806916ad01461b783770392021c02880d1015a2f4c10782530499083e5e9805101a202b4043836f06ee0724107824d87aa3fdc5c28119170d083e5e980510866034405681c9041e3fdc612420f80a20014068824d17a6029410780ad086a021c1c0837703920fe43ef84710562400480d8ac087f300141b7837700a210ac0688ee30a1a13fc21980ad014a0fe4255838105222f4c1078435010e0724309913b20023de45604bd380a2034405580a5039607345e987f9004d2f4e02880d101561fea48bc03b0b32245c37b4b87a3f22ed2560cc29170a305c81c8c3081a320ac028808717a601045ea80d1170e049404f88ea81a30dbc1c0805117a601041488087158203425eac051086630925e9c1cb039a20b40134af18afa15bc2398610958309ec4ed49179eb63eda434c5110a0e13fc2868b9504f63112433cc3b053e2eda400c38106ee219a3ffc4b10e8b124c42746f596f61abc5bb42d58a220e04283837709fe14340e681c905661ffa066d12d0f29014616a80cd00a2102a224c1371219102e20e8cf685ab03340288087173a11241c0837719c6102c14e82b71a26338c2dd8b6b00b6048c0158c291f963d4c23b80890dea1d1430f82d48817033402884491a26021c5ce81cd03921d1c0888bc880a3178c043891708160e042248377056e07340e5836f00a20a447c38aad0a22141c27f850d15e216c42e585c9112e2b7c400886915822af45afc61f17a12bc60438917070211241bb82b71002091444b89dc95bf2e246398c650e8e2ee2400c449122e021c205838106ee0adc0e681cb06de01441488203042e092c0138897026e2002433c2b310cd2ab601580311721245e1b7838100a20a44002859b089207341c083770392044420d82b280a311242f1891700a12aae1b7837707a9245e043838106ee11cc3ef82b708162aac44cc899122a245c1608938922b0af4162891e9133245444c892a9557021c205838106ee0adc1b788ef112e172c122824f07a9222e7ba860e8f6b0f3c8b1879a80a3001421485e30b361124043838103960ddc27f850d039a18442be857f0ae6009c44587b508621784254824f04aa0acc02888670816225c555835306b20592555c867010e284c09b891511330b2c49247b5800a222c0e681cb0b3618442be857f004e00a421485e30892021c1c083770f6a106c02582b30862107c433840b155a1bcc3788f631f6a2aac44c8cc4955733bc69684b317a5226674f8bec8f6b001444581cd0396166c308857d0afe009c01484290bc6021c2188c470f6a10c420f8899155a1bcc7bf90f919a61bdc5d3488b839a072c002859b0c2215f42bf80270052184c21485e30892021c1c0837703921abc218841f1116219c159841b1556042256acb8718a2310c09185bb1f952aae0898aad1556315a556c08900b6337a555cbaf0de63dfc37b8cda91332e3c6558ca7187e016c2cc8138911704dc2188507000a184c35784ff0ac611e2434c055225d1f7e2398f528bc710c45b344498892178a371c02f00562e1a2f1c005019a021c5ce8b6b0056048c5b58f790b62173c2e88e6b18da0224378920309ef3c543e58bc888933eac00242d384961782066c0870396073406686e31f0e0b4c015812309ee11242f185b700b63f2c04486f30de21bd419b8f631f6a1d143d9862f0e561f7c444813710d1222683884b3178121a6668858d1f6e111488c8d348fbf14e40e281cd0392039c7a98111053a1f7c23b82d50c8233442c690771f6e111e23d8447227d0b560e482d513ae07bc52b47df986241c460f444989ee033404386e305a600ac0e681cb1f0e080c1f58027009610745f684490e551ee608881368e5733fc8388cc48e07015420e8bc68bc7048c01581cd03963e1c6758cc120e216343d887b31ec60cdc83b8e11011212340c9805900ae178c632872b181913de37184f7019a021c169812300560014381841d1ef216c42e88c6500b2480c0448bc30de23c543eb47038dc607340e58f870bb21c0a37fccc5083a330227bc0cd010e1b8c1698123005607340e58f870b6e016c04486f11f6a18bc25a84f7198a072c0e4849119ae1a4c3d68ca71fba302227bc0cd010e1b8c1698123005616dc7e5805b01121bc47da862f0a721bcc37f8f63000a179430c85a70b1a41dc7db851d08f61114223861104f243740e284f685a707340e58f87010e00142f88b99172200c43dc8ba3083a21a41698b950b6e) (ReplayFast.packedGroup 6 0x12402387bc8b83115c0e685c102620372001c205000a072c0e68029000600c401787470c8213043a185c100e6009c1f487bd00fb0a3c03e44c18a22141c27f850d039a31142608cc08e8f073466884c118a117060e68bc109822eda1bec20f00f200140e6837d187e167e014859e86fb01cc126c1311ea5083e03c838106ee0acc1268059041e322464c87eb06fa2ef22cfc031005e321461e84c188b60a3c071437d839204c408642d580b2002c0149202841f093402c8079041e0df40058029011244e416a437d841e016400281cd08ae0f840718131051e2f3c628802f22720222107c059000a07343208795041e1cc413c8337011200a403e424d80f200140e68c5b18ca31cc32085a518760336147804700fb115c071407980a2021c029807d00e60df403c8c5b171200ac04483370f6630b42138c6880f3014403e807306fa01e4066807100a6021c2dc84c1155a00ac0168b8d172a2e0c1268ba317021dac7e9858b171e17045d344c180a2014c2dc8087226e0222066c05100a6021c6488b9d18da344c01580cc86fb01f400285e500a201c4039807900a6021c1be84c1172a3194606802b01121bc478a80628983021c028805300f201f40398071000a17941be84c10e5e0932260c02b01121bc478a8fb50982300c499902689831eb48238619000a1b547bc437d99c62e746368c0f0056170c26080891a361bc45ee9184849b2e0c5c484c1175501f603c807d19c62f0c6448b95000a3b2c3788f1500be31945fa8b95178633ac76583370f6641c4660842719bd01f6126807900a2014c043807d0b6e1d1c03b87c7005602247e586f30de20cdc7b18fb50f66167c5de8bc706fa2f3c213888886fb01dc5d9861906f9167e0288077000a119c1be8bf518290df6029822b000a1eb436a837d0b3e3de467f459f84561b5400284271ef233421bec22b0daa00142d3800b00360df4286858d1f6e41dc222848d0b3e21a4123822705fa0c8c32c84171a61167e36a80050d2a167a434cf79196d1f1e2db81c516fe2e1c37986f11ec63ed47f2840f08c211945cc8427155a446c5c847478e8e2ab4015842717311d1e0288053010e02243788f150e8e411c5dc474780a2014c04380890de23c541bb838105621d1c8238c5a8e8f017c31b8ade8dc716347db407d80a2014c0438c91173a2f2401580890de23c5403e8c0f00ee31b42e187ca80fb32445e48b9d00a201e403f816d00fa1d1c68985d108933de4002424d80f20144029808707020ddc37180890de63dfc224824d08a70904158444999c6322443487a318850936028824d00fe097411f808700a61b8c03c80890de23ed42248453189a169461f90e90c822e8a229d01b00091126028807f04ba08fc03b808700a61b8c00280890de23ed43798f7f003232446258b9d1792303c37b81390e8e1eb466485971a26346c1fcc7c71a2d093604380790dc6114c61f85110a0e01fc7eb805100a613fc28680890de23ed456a8449049a3134622424d810e014402986e301121bcc7bf8c3f049a188c16087a31a2509367eb805100a6021c0e483f921d209ec1268bc8989b2edc2598c5095ab1b8c5598abd15aa09ec16083f8987f32245de8c91193216cc3ebc4671f95114e3718fd700a2014c04380050bca114c3eb8c91190a02242c686f31ec63edc31a84450ad202323ebc07f010e11247eb808700fe04dc48582c1122503de2de879504620a945de407986ee014403a838100f60ac403c8053010e0014600841501ee326462d8bbd21e62e3207bc7d7179e2f245dc80f717811f5e5c386f1066e3c543d98c2d0fae43f46894c2d98da31cc8388c60970f00047658b8698273db43564c018bca173c31a4bf58ba23de25e6cadf18b52d5e36484710c191e0e0238782969b2d3408b8b569743138c7b74b87970a066c5c14b6f823604845bf47df835a02ba3ccc3e1010d1e0e2d3828f0449108e41f81ef10b110660e4882703d620fa1f0c4571fe507ee005803d00a103167fb88d4800f0dbc27f86130c22168c35c400588462fd46668005189a166401d81fb07c2071420c8ce700b6001c08987990de61bc47b18f7f1f6a41dc7db851d19f610c468785b71f96103c5ae82110a7210ec23d86650f2244243c180c5092a053436c4799800e044c20c8ce700b62fd46668005189a00ec04440078832339c02d8bf5199a0014626803b039233ec003808b01121f7c3cc8c2c8fbf15846954007800a313467d8bf5199a166401d836f09fe1bcc7b18f7f20ee3edc108848d088a0b8c3328d2508f2185c2b08f64800b001c00580470009001e0038d0f086233ea003c00708472dbc2198cfa800f108c02d85b717ea3334018858d038a1f7c0608b87022a3b2c7e586f30de20cdc232846108ce3d8c78a8fb50f66348483b8fb70c5e176c28e84b508f61e443e08ba118e2191c0038077182612443d680b097431f2c3234b8781822fd402d85b7199a00c45e68b870226022402886f100e201cc78a8c1300c631c25c3c05b17ea33340188ba10de22e1c0444ba180b6072478a8f53021a01cc14e823118e11f7e02d8bf5199a00c40e681c9174230045e6813101ba1f7c22280731f6e0434638875b17bb0a745ee4c0197ea33340e28c01023a3252600c05b006202247e586f30de211942308f631f6a44243174bf5884e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a066c0790016000c002822b00b203347d58801112e052c3788f150f2a08c42e18cea829700a4044811d178d03362188002810b170c7d24079883e000a02bc59921b1001e478814f11a9000e03c80031922001c6648031010a31b40668ce300ae052c2e1805901120b5427b86f080af000c0428c6d00b201e46488007199200c403f80050942015c0448c4b0de6169c3c1828f04523d8c13082fb05fa2fc474f8d16819b000c0428c6d00b201e46488007199200c400281cd019a002c03a84a100ae2f240448c4b0de61bc41478f631e2a038c82284450e0903361f5800300f2072c0e680cd18960b5e1018047004d033603c8085000631b46488059000e332401880cd01121bc478a87951a26173c3798f7f1ec601fc105859900ae097483b8211008a2fc40a78cf71742253a066c113023a3d4c5e44085800601e4648840b000a07346718085019a312a042c05b000e332402b804517e202140a5c127185102162cc805b0062001404483010de61bc46588f631efe3ed483b8e9f0422123468b82e30b4619f43278d1b0f5a0c846074057800e33242cc8031000a0734250808916ba1bcc13c8f632226038a003c005039607341f4804908b6038c7f98279051e044c625802f000e31b41028b79004e338c029807300ee02245e48c0f0de61bc47bf8fb51f6612cc3d685971a26346c36a83f8800f00bc089805901121bcc3788f7f1e2a3ecc2b287cb02622f22001c07900fe001400183eb00ae00a4018802f005a2de420a800680af000c03c800500ae052c042834507d6101c5bc80490dfd021603c800300ae052c1f582d716f201240228047190a33443208085022604747a98bc085af01e4001805702961054630824d00b232145e0811d0112321444b82d68297001422b800b00a601ec03a8ff3022610540448c6122722f0202bc00300f200141c08377039a0fc402b814b0016014c03a82b108ae30041f080e3022609e4147808916ba30f443382d68297015c0018079000a052c1a2c38106ee300412682b08297015c2c683f1000601e41a2824d112e052c02a82d706fb047404442d78de20cdc78a87b3204e30b20a5cbb902960164247405780060fac03c807b16f2011402b811306fa047416b8f5317610df6089807b1ea62ef408d8c1a85af0df408983eb16f2011c03d858d023a052c22a85b30c821ec43d990311efe0cdc16b808b1ea61c0a1bec07b0f6e10745e3811d191902365f0811d1761015e03c800307d62de402380450bae16340028057011a2f848388f7917ed023600183eb16f201e402280470b1a015c002837d0de63d8c7bf84571d3e1304002841d188e340c3d185a304f20232260c34507e210743954455849a052c8388bbc86fb0fac5bc8045008e163402b807b0112000402a819f0e061edc0a590711835052e288850709fe14341268bd080af002c3d887b31ec63dfc19b90770112000402b819305ae2f640a58bec85af0df416b408598822f942c78cd10b66176c3d887b31efe0cdc7d48085194e0c84604437d829e0842003cc4117ca169c3c1828f04520bec130400380f2001400185e5000e0df40148031005e00140e6845701c60a3c260437d800a11541be84a182260f821bec455000a128422b805b01121bcc7bf8f63000a03040e680e304f20a3c3d1837d098331042138c46894300140e6845707c204c40718bc304f20a3c02a8c4301121c8c3d14455800a1794250845708a9128602380450092002c06085110a0e13fc286827901aa12847b18f7f0f463114620837d024e305a250c4a10396072437987690112022c08e8127032630842db840f096a3d4c0c88bb1032e2eca250c1cd0392016c02c805518ca2f0c157810688ab011c02280490182038408984550de6022402d805900ae33045f48c4318ca30342c683010e9911560028f7f08aa2f94620858f0422184417585a319a511567b1800506fa2fa474f8cef0b4618421bec1c500b616dc0448fcb0de23ed4107c5c1081d001e00281cd1912016c107837d01121bcc7b18f7f08aa115c0718049008a12846428be120ee3a7c2468c9b206e001a22ac00504f20a3c3d18c3c86fb07342cf420f80b600140e68113041e00a401880dd08b63212107c113000a0f8408985b70182071402480470942321461e820f01c209e43d187210e4e3ed43b18fe5081e3edc21d85392235083e22b8004800701e400280030226083c6448c9900b60f8401485b7018200140e28049008e321461e845701c209e43d187210e4e3ed43b1837c841f044c00285110a0e13fc286811d041e11545e883e100163d4a22ac5b7000a190422a84571fe603840148049008e09e4620858f23e111562db805b0182071401890710f621ebc7b18fb506fb3f94207846308be446a107c00519d6115c1f0845501c200a40238cc104f2310c8388f810f45000e03c820f040a0df400185a519d616cc32084c120e216343d887b31ec60cdc83b80890002123402b8193181a0c8465581a3207e2fa2260c0050396073466083e90092009c2608053223916960608005038a073402d85b71f96022437986f1066e3d8c7bf8fb50f66103c2d287430b8233443a3845b0f461ef613c80e28b8314e42c685c11f6d1d0e29c80c1038a01240238cd118a2163487d85c1887644222d2c0050c82119c83885a50b82) (ReplayFast.packedGroup 6 0x2dec08a8bae982b17540398244981f0eb48a94c0d8d920f62604ce351c6e18f47194c078c5a2d1a601c06920f92f861d58be097ef01c47d34bdd84d60ac47a680e70c322f745ad4bf5876a0f525f8c06d21452fb61da8ee297d339e473a863d1ced2f9600a80dc97c3188438c8bdd9dda3c225c7c3bd171d2f0e29d8758855318b407782a8971f2f0c5c749c193823b7c4d94bd9a3a626ea5e8c38f0d552f3e8058c38979b0e344ff4bc993fe1d345224bc7977e2f0e1678a5697833d0c5224bbf8da2386a5dec215052904a656a80ed02512ee61cf914c976f1a048b94bb38da2388a5d8c11308f12eae11a83f0974f13ec2674ba38a7e41325d0c3a715a92e761c78b87874e0f2c3a88ef1170d200640087f49733169477681d48e53169439481d4972b13ec284845c97233c247bd8b5a971f1b3c70d4b598d4609bc1c347198a862d62375c6eb025504a60948718971b04346d8475383960b6c3a94b79820a2de2433d1811b52219a56fcf01016a2b7a5c4c67706192e1e56a8a4490cf14842fe8866970700840844b81887e2b7a5bfc37b06da0c2a5bcc103004d2dde7118e430d2639525b7c2db004d1cf67cf83ab0e792dae0ae88968dd71bac3aa4b6784e20aea5b1cf2d21420e1a571c2c305922b8a5b0c04720312d7616e838696b303ac0eb4b55870e3cb4137858496a72d4c58780ed15092d4e07580ef15412b7e0ef8f0100e2042a32ac6550b0909de05c827695ab03b42a081d6955b0b3c1648af89223087414a489787fe13a42574889986e1d9a178c2f1070d21a616187be90cf032422648018eae0f223f5c75707951f5e1dc83868c9717dc32587cb8bee46423e3c27108311ef613582928f6f0eb48c647ad8b722d523d1c533238d1e6628b84948ee700ec8614759875a4582046c1e501190ae602d8fe4812b025415c474d8a7e472a3a3c1f723b9074e29e81d28e4b046439247438a8642ca395c02b1c211c8e1ce91488b4b150c2d2471f807643ea0fcc06703f11c1e01c8e9e87f701ac1fd470580ca1eb2381c3b51fb51bfe761868f0d263a4237cc1c90eb108a62d38228849f16a412746f7809e42e237ac39b23251b561da91cc8b9714642a945c18a6a45622d2c3af0d85167e1cf815d0ce60c322b2c2352025141e29d83a90d0e469427b43c5871a0b241e244ff8a6a154227bc343079913565cd8b990a2513067c981d4894f0dd41b482928943075c383812a88b714f40b881d488ab0b147dc44498a6e154c206879b0c323bc480380e703ad106e2a887130d8510661db871e88170ea431082c51e7d0fe627884ef07521a1c3b986c287e305f41dc832e87c30acc15b80b522210c061c78ece85af182c1ef4229808e0a3c11442d58b46105a169c059204d093e02684a6841f00ec2cc907683f7072c0e682d6838b168c26a414b8d5e024e2b086c8811b07a447e405396de2e1408a8bb480070234001805316cd01f61ac825880a7014c0fd8005012601f2029c1fb000a014c03ec07d00a1014e0fd808d000a141c286806f00da026404b806900d6133c029837707020ac40e4890d11b2240c4888171180e300c14f8bb281ef10643fd40cd8b3200ec06640d181ae1832046c41d08660232042c0670109033e03387ea811b10c40018b6316d616dc00180d1018200140e281cd084e115c5b0808d02622d4403080cf01c609e41478b59007601e439087271f6a1d8c1078fe4819f000c068858d000a115c0148045008e03545a98b590c261bd4066ce9f05d64312046c00508ae0f840708029008a011c13c8b5316b201e4861872709261d8c5bb85a316f61abc01d859921f641dc222848d09a901f609a83e080f300ec2cc8fb280a7044c3cc40038006107c002800300f201f421480cf019a33040468051010e014c04486f11e2a03dc0398c650f2a3eac67540f78a0e033c27f85110a1a00140018079085233040468b95019a01f4043805100a602243798f7f0dee31143788f150b36052c67580f708363192046c005039a115c1f0813101c6044c5e1828f00aa310c01780890de63d8c0e68b5d011a43ea067c005000601e4067807d805e00c40e68429155a01f462040cf80b601e40018005039a033c127842908ae0f8409880e3022609e414780890de23ed46268b5d178212cc668424f80061714224424d80363fa2067c00500063eac067414b8b8a17941c083771f5e42542e285e51f5a0142067c05b010e02243788fb51e2a033400280030b36093406785cb029615942dd8ba302720b4c626414b9f96052c2338431178d093602d808701121bc478a805100e6052c3ca843118d1052e2188cfe819f101c5e6889703f103360678002811b11143de4079811a033403c8c88819b002c0288045011a2f840238c3d0092321401480050006016c1f88c81019a3eac62d8c9910021fac5de40cd8b96093c849408d801601440238045009200a4001838106ee01e406685cb05aa093415b8245049e0c0402d814b011a068c1fc808b07e21bc47da8c4c87f333445e0811d21c102360058051008a00a45fb808d176216ec3eb414b996e2efc2dd814a87e3015c0d186f90e4d0c066608be918862f0c6558599023a0c02126c00b049a01421a2c1ef12990b5600180cd0b961122066c0cd00f200140018fab001631940148c73100216ec5dc814b823a)) (q (ReplayFast.packedGroup 6 0x17e48bb4e6787ba036473390392001399e7488e669d733ae434d4e679cce40fe1ee903986b227aa813c34f07b9399e06c900113d60ed47338a2106a6462a733c2e314ae29644ff85f9059a198473344a181d6128238cc3ad0e313c3e787913c9fb315248194d17876e345a733ce8711163a02152c2a51ccd09a61de8fd8818709a40618286a03318dc6038e84a0230e3c3564fc18ba63f025c0c503170140260a791c09fd718b489e4fe9a2ee2a82636c3af18da454a7eecef70f952d4e0738b5297330edc11a83af0a8615945cc83308f1b3d143c642d787420b5a7ecc9a5068626727ebc6191e51155e27485569fa70e841c34fd18a520ffc22e4fc98b4e18327dcc01f0032041a7d7c56b0cf1311e022816081b303644f54ae38742182c6778f2481b32b8c62380d91f5627527d6c2e106613eae11a83b717b93ea621982609e5308d41db8f4c916b0ea479440d995c622d41b58c47077609ac7c280d9042e3ea41238f4d0562040c42c818b0672474c24840d9988e2b8c7c288b506d60eec7d3810301b20a547d58f4d0bca310431885c50b9a097419c80a503153eae11a8c469f530eec11a856506623d340c684909f4f09ac20c40d995c622d4623836b02063e141dd8113046a3d3462091d309220ce40c580d908f13e161dd85790afe18c465148b595c6311c7c286d104d622d4148821704063e9a45acae3116a3e1436882d7176122d67c286cd188e0eec0e48ae3116a0eec11a8f4d1e8a3e9c10b80d90f1a1ef27d3c26b1f4e0eec135823508320b7c7a68c4116f1233e1678ede916b3cb445a88cf059e32927d3c3bb039230e41c34fa58af215fc3184f9d803a003c06e4f93803a03727c3cef11dd62e427c2cae3188e0e646324f818c321afa7bdc6c9228d3dc61c58e109b8718dc6e14e9f876245a2623cc4714220eb44ea87190e361fcc7b84c4794223a7c1d68a2f13822884161838b07961d447758c0f188d3dd61618e1a9ee32e8c5224f6987261f2a12dc203040a096a79ac6371d313a7e74f89ea980f301c58b8ee98c3e2c3a603c621180d3b2e01e80dc9d870ed479a4e9f95c60ed41cc91689d230ed41cc83da9a37346c3a84e1187523812695c751170f3bac8a94ae393fe27045718a21145e0e441648d2b170e2752695cae3145e0b244e08a21072228bc1d483cb0ea23bac7084b9d84b634ac13049a5867e0d044d24b5382da1a0430c8f2e95c72b8c5a98b9d13d531a61cd83d498cb0ecc8b44b9d87660e6c8b44ae395c627fa57cc3b1069a0f5a571cae318d20b3457c8b168b9317242c24ae393fe2e745718a11145e2704510833f074a099c1e28c650ea134c61b5833297eb0ee48954b9d96a627ac1a6839b17e9097e11e825e96a72d4c52c4b8d846a3cba5a9cd3113d62d4c51789ff13aa0b245ce4b5393fe2d4c73a89d496a7044c5088b53057e2e3273ac3b7046a0d3473a871b0fe6169478486810c3246ca73ac34d075e150c5ad81d501ce05b4735ce6b083131a64ea8a1116a6099c6348a569cd70dec2b24d319a62270451089ff145e0b2419f83cd0ea23bac51783a91c23454c6234e05867e0f223eec0450fb934fe16f85649a6327ac364834d07b934b611a83b51dd134ae02091be9117168c4454c15a39e05f460a83f0844f0a442d382269a4b0b7c1c34d218c320ff268dcef116b5089e02082269a2f3bc4775872906f62e42689cf3d22a52e461d78b909a1f00fc0b04d038ad219e2027c04f217933fe2ce867899f7003c00b80ae99df0a5c1498bc7808e435a5d9c421099d2e3e00f801101b927065c789c1068e33ba4e0cb8f0eba28bc5e68aad178e2ecc1a189c099ef011c022830899df2ab45df4ceb87760f52673c61f0a7e1a1c77586be99c70ea47a14cdf871a0a0a5d5c3571755335e186804b0615334e15b82b300e63fc2668c0210026036a666c543075e0752664c39f0ce614ac35e4b5b875e2d6a662cc9b00820c225e4c3971fd52f1e5e38f3317920ecc5e34cc189e212f2556caad15da0b3459d4cb78c32039c15a4cb189b61204655c3ff1ee1329e2d1860e9947081c10282b2993f3c241d785432161326e1848c7d044932662d3860e992b1a8c8254c918902136c29483ff0951062e0c58185004d2eae16c8baa96bb1a845ae4c8d8a523e12644c00b021532163c784ba99030e341e547178e2e132c0d447298a860ebc7788eeb0e5131f618485ab061931c616c87d695c72b8c6388b028e7b099c39e4c79875e2b52639c03f02c5319639c8c6498e30b0c15f8aec98db1fcc38d845a98d31cf45224bc994222e3c5e44c6598ae2912630c3a90795316e03480ae98af0eb407791a6854f0eb431082a6834f01fc0d3473d8c461cf257cc2c7057e2be262ac3b51e65305660a833298a7142c27e84aa98a30b3c1e64c4d8da21e4a260c47b0a7a130227ac2c7075a188427a4c4b8da23d92623d1d314a12f9660d803d17c9311629f8ed2971f2e3c5e3cbc7145d310e0c0917085e70dec1798292971f0e745c789eb06a60f541a9839d06e60dd48a683dc988315dc8fa4b998d0205b45cc4c298d0e1d0a5c7cb8f076230a261fc61f1c9d2f761d78bdc987b0b641974c2998522e3e5c78a2e9877077c0388f00985b38146d882a51c2d30a61ce8c218d920f6a60dc03d015d305e33b830a97af3bac3604b7b97ae) (ReplayFast.packedGroup 6 0x2c46848d41029634e25abd18b0d461a7c654900d0c863d1465f8b571969462e2db85b918cd45ce35186a104060fa42d685850b9a45828b8cc5f22c71a4c63d5161a2c210bc6575161885e45663498d08a29b45346769071198610bc670514d8b6e453465c84c90d2a348c6978d01029634da8a6c5b70c8241c42ed8589085645262c58ccf198e052c66e408585420212259cfb51e2a017c63a84b318cd162e2c6858b19a910162388404a2530e6c8944c1384fa362a4a5c5f7182524fe8a4894b0bfa24fa8a4c5fb0bf2250288fc3a90a36447a8a1c51709fd44fe310840c8e7b03d439e513b872a17e460942898a6e146c144513981da399a89bc547076a077a899c0310b2241da4b3c59912cd44c62468164978f0bf45e3506f805641ba897c02f01113f8602c80888bff170c7f0409d889600d404e85fe842700ec1094fbb8a5211724bec5370aa61c4c2d249679f7608b246cc96712fa043c46c512d81ae0a5255bc5fb156d44a636386b89dff148c26c8efea0d7478c30686a320d5346e68d83cca24f0b2c640512186aa465a88fc38f09fe106c3ce87a71dee1d5c5e886910791447616c834b2241446e3e88bd0a2330e643e15095871e0b2c2fc915b1901424e30f83cf0f43191c3e287a08a2b145447983a9212a424c88c85f10c1623fc47682cb0b8223da88cc51511e6145c47c90952126152c66488f107160cfc47b88ff11e60ea47a186d10fea0b5c3ab88ed21f30b2c1e3502b87923ce67cb85548a2b145c47c8f390902145434084db21f223a40c6902aa1f3425428b88f91e72136c47f88f70c3e1454340839b09de13cc78383af0fe2311437480f508d223bc20390f909a5145647f85151e7623da28ac7f10dd21fbc373851711f23ce42409095212623fc28a84ef09e623dc30f846907fe136c20384a90cb619cc47886970d3217641a0843711d602b446a4f3991fe13c427784f311f61a1c47b861f1e721fbc3f887f31eba1ba43bf84bd08da15540b680e703a2421c47451178a961b42889d1d311f544463898554a2130cfc6604e0587163812881ce7511d543f62a590fb8da20b5a87cc7f30e360ebc0e7853502da075479e808d233e23aa879c5310aa143ae8778667233143a61d6841a9a5b0d346964d4b83ce352a69fc3511a7d2e8e1d68ba299470e0400185f106de0a5a224c3af08910f8665183e08fd314ec3f44c138a36304a870c3a9228543762009057004d436e41381e9102d43660f4894ea1970e5435550c7a30227d281cd039107905ee0bd8146866b1a3419a44238846209a861c51913c535d6427865f10c9241e07589069a970e9c22d4bab8bae161208ccbab0232352c0918d74a18309d42f750bd873e1af285cc535215542ce1b98369061542c629a83a91f31428e2aa8f97079905060a08162a123080c84850a18752103284ac51b120102362a5808ca0af121482b50938a3223d2638c1c918e1424610382929613146428b8b089e233c44531508b871e3182788cf11120542262f880029eab40347aa86e2a0fb41f44fa82c313e141f616482bf140d417682e88eaa0d3060c61e50678b3a168418550658a32145c51b408da00202342a5900111d1023604688d4a0c3145c4f342f3873a0bca82ec1ed1385106e29a841a8aaf0d5c0ae8556a007080c801505785b6422a826c3a70795412e28d8519147d410e0ae815f015d2d561ce8b54a07f27840f789c2a07307bc41150198a36145c5275003840a09626a1ca2703de27321a2c3451a86272c1a2c1f50689350e0f489568233047408c8d429ffb0e341c78a029fd714dc37681d49fd303244e642f185ee0bc27dcc54b0e8e1aec4794f5b898a077a039c07100e630f279ed1c311e607bc4744f11859229725b7cf2d16de0e1a704c2a3053e3822769c5750ad219da60bc2030412305a72bc90314c60b0c52f4c178b0615c460b470986020e3c3844d919b220a0472b49078756223a46bc54b1ffa235c0f481f5120d235e46b81ef11c1399e29b83a705112e2663e8b889aaf1dfc2aa46eb8dd60f325c8ceeb1de209ac1db8b9099830ea47889152991333047a84bc18eb23cf43e54bb19e7a1ab202bcf5b00ad2c762d58678820f3ee40838584934b01c40c84269934a09a458e4bab9afe355c08a8db0973b00f47fa4aad801a322253cc00d0016042235bc041015d195678e86550a25041e1268021020d0aa61ab821b01420962115c53f01de3faa06cc22b01b20b5c5d840d9955a036452b82cf14f22bb45d583a9045627fc15483bb239a29148bb85f10bf628ec29686b7173a27aa154caad0552295a5d5c0d914f21aea5cec17d06a22eac11a91b9210a2e72556ca2f14f340fc06c822b0736400a115ca5904560cec52b8a7907520e3c16783c70ea23bac5e046e581ce473a115c22b14b10aa616790188457399c06c8aed0dca410c11589eb077647340be8f29046a124419a422ba086295c0be83b9239e3c5c073852f180e29e41d486c50fe21cec3f68ef7059e0e3c5088a4505523b4c11584f3187a1aac3308a2094f3399c51746e581b2399c52b86e5155a40e40f583a914f217e47f44d3f82f634fa81ccaad152e0ebc81c4aed945e07ac4ea46e59cce2ab48218a57239e039c37289ff23562912372caed0dca2cd2822c53f0c3e4222821c0d91cce1aea81ccaed166a))) (q (q (ReplayFast.packedGroup 6 0x95466a40858d1e34ba030c2030b421722000c42503620214125808f099233946458247195a01840498ced000241c2212c4c9011e322c21280608993080c04282290b56091c26480850496135620e8cf88993132420e8cae89931a5420e8d04894733e424fcb8b195d06c624f808f010a091c1258203198632a466582290b5606c224fc08f010a091c12582030b5a32d411485d5195a31746724425824e308a000c7b3066e00040d28c2284531a8c35083eb175506c634a8cd483471a8c34f8c990c1a0a3c2228b4f006a1b8a047c08f00c3018404282470d4e2df20cec37106f215841ea900a81271a8c0d8408f810a092c04786a3012616c42dd8d15046a18ea049c0850496091c0478cb300b606742d585ad1a32332c34880311a3a33e404984b5098a18bc81e8c10833b02141258247011e32cc02d84070d4214142858229199600c40d18d190d22347404984b50c5e1dbc37d808b1e9613140ce8c10834700c4042824b048e32cc35186a10d3e2c7433b8215060e12345f981a301161bcc7b1913307ee3444222861484530214125824719661a8434f8cb50baa24e468e408f810a023c65a85d504521a543498d09093e34e2114c085011e32d42ea8247084a32f2047c085048e2bb40478085048e08a425186a71a79128e02d80850d421a7c2d584a3060e132488a86f31ec619dc2468c668993068c0ce8bdb065a1a4c5fc44a38d421a7c58e4229811e33541148193034606746638be71816128c7be4229811e335464385b700b608a426a862e84531dbc3b686fb0f66022c39584c9005a2e4c6678be7060e08a226ac08509aa302c196900c89ab12d4350870520da3362047c085048e023a049c6a120d9023e34a8aec810b0214635869f012631fa042c061010a023c5be869f069a1b2a047c08504aa023c60c8f150f5e13543d681fd0e620cdc02c906f0d461a7c2c587010d1e2ea462f8d268e03023c60c8f150f5e1c0402c808509aa1eb424781fd0e620cdc8378c2b175a17341a48c7704522e925d6c6a30d3e02c45d68c5f851e3262615c6a30c62116469944d58f5a023c60c8731066e3c543d7805920de07f4287850509fa142c615842719fa08a426a4c2b86920212380cc191e2a1ebc0478c2b18be323c663907103fa3404670870119f9319e2c6904e98bf10546704c2b884e306478a87af0e620cdc3968f6300b2023c351869f083a322c661906f03fa00c43718b9719d211142d3828f0c293066047805920e90956350869f04a91eb634f8c8f0126329212ac2fd163907f632187ac811f021412a8c2b010a09540308b6d199600c462f8c6f1926023c39883371831023e02c81fd011e34720fec6a30b9a18ec14e81fc98bf021412a806116da31bc02c8c931a2a1e5439883371856332c0188c189857109c67c4c199fc2049c6154085810a018413040858bba0212204c6871a81021610185a10b921a8c3508585010a10220ecc54303b110262188ce0810b10240428c190d4e31fa60cc687183102161c18379194231ec62082b3010a34ca204c6a106e20de434f868d096a30642048c7e98333ffc2ff44598b86019c35084590d19172635186a107d617225f1c1a322292f2e351850f070a141427e8cd919860fac7e04b8b8d2a341249bc1a317dd127e2d686a10d3e24da212c69f0d1e109465d849f1da52bb63538cbe914b1a7c0498424810b0a84042861f11492b7e85787ae92731a4468c8cf9126f127c33b46a786e212ce1bc869f08130f5436542579e7a2bb447e4233868a25844ea81e7145d07e665f86931a81033e8ac8cae80c3095c03080cf08423392067c06104ae033c78a8249208e31ba030c25304920de41bf832f04920184210918a80c3033c78a8061046601841248253019e07e47da842118ce103c25a84b317961022259cc5f07060dc42828379056612cc63a8bbb0c820f5460c81330786043456f8b8b024a24e2204c24904a645c2030cc830826320c12480cf03f23c54351806100ce102411782a1230a33b2204c29d045d018612482531906033c0fc86a307060de40308f4f0565018663386a706e20de41ea8be300c22eec055810d0786474c282837915be2e2c0928937081224d2641c24904a61084353916300ce31763498cf297c7308c0338c188d4f32b40338c5e885f196c2f886a6884b1a4c65741f99e2a31746478425208e322a067c25304ae1a7c3ad80cf1926320c34a8c9d0b561a4c6508c8f085e321c7b3858d091a41dc251803917c5033e129824906f20dfc06786810661033e12b824904a61ebc0fc8c6f084233942e180671a3a32e411887310eda17fc25a80cf179717348b040cf98de0e0c1bc82b31a2a033c5e580690266042c05a8b9f19660dc41bc83d5185604941e18924a2c31a84346514d8ad21a3265cc2571a3a092463786a3053a0a848c28d14996b1a8c350820307d216b42c241f98d46143c1c2850509fa080c0fc83eb16ae16b47e0916096af1a8c5ab8ca920e23f8c65c4b5787d61a8c28786a1070a141427e820316ae3f042c285cf196a40363498cd8996b41c43498d3298ef348c8388cce96af169c2d58b570b721a5463b4b5789921a5469341f98d4645348b9918b0c6e0a745ab81f91e9e458a0fcc695099207e46748cf119c2052c67a41f983f21cc43b685ff096a1a5426486930922) (ReplayFast.packedGroup 6 0xe0c30f8d2305261eb2233c545099903de23b872b0afa15bc23880f70c1a218423388af117617dc00288b30afa15dc318861f1d9a348c202446788e2119c16783a90b9e2314466843b0c3e45e4622876f01ce03bc7ed83bb114d173e424838f059e187c7ca884288cf201c404881310160e3c3e587db1dd6338a07bc4770e560fb41f7869f0a4e03dc45c880f1196119c43a81c90b9d119e00d8021039e07ac0768109176a119a07bc8490c3e15f42bb86310a4e1a7c23b872b00360fb41f780210e6203dc28984050a8e04246e485d7100e22cc076886c8e63393c61884048e571cac39883dc8edf234c46284770ede1c023d6c7ad118217f444e47ad8bee17e444a47838042006c08483ed07de1c043b7886f117a03b45af476f8bee233443b87338876187c1d780ed18891cc6395872d07aa0ddc1bc84048e5b0dbc1b884048e570fac00d801307d210dc23b834f069a02ba383c545099d1c161da912a8df70ecc7e1461580362e0a2f1c013004203722ebc7fb03d6209a2eac27d00f1173e2a385128b930eec8e645ada1b621622d0c27b1b41162e01d89668b13124c17588a88a1f14cc42444d587763c02262c687016111662be857708b1112e238844b10851166318861f1865112e352844b08e215f42b7860d08b217dc43044678afa15dc318847707d6006c1f683ef004210142898e311c9e151c23381091b7911667258c2f0809112e2be856f00260fa40108c1f08ee11c406e88430c1a2e142258004880b0fb41f7855b0abe144a1e1c34b20d10c6e16287be862b02b421b422d8ac230dc2b085590aba30e478e40858b1a0214827405783d2258a01cc0390b32015c11642fb86360c52168c5e50bd20ada128c56904a109560a789e6823f095408f8d59023a36ca08fc127023e353212acdc11aca046c70942298ce644720fcc3950bf2146c356419d8b461abc80b408b8b2207e203dd03f13d501861ee83d5009f0e6c3644035807641da016c527225100060ce8471000201ec6e3806117de00d402782fd195e32d42d8842b085210545b48cf919c20b4449b802d00b633f40458589066e1ecc06785db0b9a18f4680419d80c21a7c0ce407b80c2000401a85ad09fa1a7c285807b0f5a12b4202819d8d92343204ec6c91a7901ee0308caf006a10a40308b8b19f201862138035806a06742e48ce0806b00d403084d4806b00d403d809c834701ac3ef409d8d4602742108fe316e902760ce81a316c901ee03d819d00fe17642e4843680f7107401a86a31fc6340201ac03500f61074647407b833a322a01ac229084208a401a841d198d00d601a8589013a08a403d841d173501ee114807b083a2da203dc001006a18f483880310c3208a43d9833704aa0e0c1bc82fb0bc6175c03d8cd323a63dba17dc61907060de41598ee084ab0e0c1bc811302623f8404482b700aa178c5dd4229806a16240ce8cc3013a2e5c83887b10f663d8c19b822916ca00c489982fb04aa044c098808900aa2f1217dc001178e33c43838ce117d606d417d913084ab00041b88379195a308c1ea83c3024e243a114c19d034710cc6704035833a00d4674869f05a211c43648cf4810b3f3c7f0403580021a8c350820307d601840428ccb1a221e0c2d38b9f04521614649803518de16c42e78d150542023c2108b6c811f048c02c90f0810b1a8c7f18085033a080c66785a7011e2f2a042c3eb0d46143c1c2850509fa080c0d1845918ee41c42d382291f822d5c6998255010911661f586a30a1e0e1428284fd0406325c2d38fc119421c143988ca483471ec47b1858d083a108467e85a705a2068c22280311f6d0b46351869f1f9107e601a82d0833b07e422c872b033a1a54657419d8e5611640fc819d0989132622f8790833b07e40ce44c58d2a32fa22cc72b08b216342c4914888b318540fc80010d421a7c22c85ab1b8e132433b848d19ba32fc5fe803920ee1d9437d84c508662df2262c05b17c507e658e825503f211662648d3c83f32c740fc84590992350222ccb1d0b421a8c35084c908b22bb42db85d50d1a12d426283230e5a019c2c585ff0c661dbc14e87328e5b318c5ef8c050e0e019484045d5963a13242ea8c7f0b9a2c742d084c908b22bb42c5cb1d04aa132439680670b1640bc45287688e5b2294396458b80ce2c7412a858b0b6e13241188b4f0bb61ec4452cf6311492d3e3118d3695db332c5f987070eb63c547da8b4f0b6217542e68c6f1a2a019c5768fe6969f1a8434684b5064617fc637445980021eb42b4832308b231fa58ec1f90b42101c00086a10a0a142c67c8cc71a1216dc12a8d05163a2fbc3d685691ff21a3258ec4070d42142c2828f4b18d6019c383875b1e2a3ed47f385ff096a12446808aed8c5a08c249cccfb02cd185668285ab0c2907e639581f912721cc634784c90e6124e6382872a83f3168468f86810d4e09540fc48a59a7a33743838bfc8f5b012c87f473184aa3412395c5a119f2132468f47058d0222940fc46a79a3e1a3c69e45a188621a9c2d087050c2a331c682872b17de44043488cae8e5716fc02d87070eb63ed4343840e8e0b168400087410862342230ac0010d421a7c6e386148e03204c2fb88088d4f10d42188b688c2b314c33b45c999ea13262b0869f0d911096800808d11f906c635d8fb911f9023e349868f1952)) (q (ReplayFast.packedGroup 6 0x216408983e901121bcc3788f631f6a103c25a84ed07da009471443ed891a319c0128e42806b00d423b8858806b004c88b402580261dbc41f4013802600d442c853507dd004e2c08025002600d4620900702020fb42d643ef87de00d442c81211171006e073801a8b030fbc01a88590b021cc42a9879b1dd6218400988270eb2112441a43ef804a004c01a88590a36146442183ef10c916061da801307320f541a68025002600d442c85350c960fbc39685530f363bac2c088bb10f916063ac85808c9700d400986158d923a422c0cba3119515de16383ad221d11761d88580804b0fb401a8859004a11742bb457d868e3e2a2bbc03510b221842aa879b1dd620d4287c5350eb111760098399006a31041d9826b004211740e483db07aa1b2434f82fa88bb31040098615200d10161d6913e87db446400942a59b8a0a94742402187663d3200dce091859004e01a88590036004c01287fb080a00d442c801b00261fec4188861059a00940108cd107da0fa423c88490a5a11742f890928043004c00d803510b20084012c807102d008601a88590026334429a883110ca146c1ca85530f3a3bdc45791810d5617c4421886f1ae9004e00d803510b2004c86d850f106222ec43088350f6e11cc438401380422184418801b006a2164012801307d22bc44248533227621942958cc902c215548ed879b19ce21522b7c61f07f9008623980350aee004c01080e30afa15bc308801b0c961c4c424861f10c11c4e62083e91b0a4814712464b9c6a474c2764577806a21643e485770f363bac41388611e0e21222c0c34721ed15de2a991430a6e21ca22dc3af08b512863438ebe880b00d442c851b02260fb41f48cd10e5a20c443288611eb20b342f8864b0f41041e3899182803720b43dc801b080a0ed401a88591012041a202c35907aa0e6c01a885910ca1014287851b057f44347a841078ff633442be85770ade16040838827023214dc03f883510620afc25047b98f720e6c8cf401b803621b43dcc8ab1cfd006e43680a70036004c010839b233e3b0c23987b890db21b445ec39b0f8521b623988bd006a21b442c48bd806a216429985310e621b5446347b981c61ee245dc3b51882040415b9087056a0db419083d4917321245d18834916734c43e148af9dee21943568395106122ae01a86c890730eb431680ef188900d607b8561006915761c18838806b03dc2ae803491530ec48cd4035806a1bd42f8869f01ee15640018f1c914f03b4614403581ee15bc2c08559006a139433b48a58a3e11ec0a790ea8bc70ee40ef4035806a178a44ec34f1e6d22561b98f328b2b0e5c2ca48878a6a1afa441c3991d85135608084d490f72ec4784487786da0c841584875874e449a438c8610bf6210a437c3ed07d23eea436c87b11063e6c44347a18f421552427c2cd0c8d20e6000829290270ebc206480f86ba1f2a405c00107060dc414948098ff607b4413480783e61fea3ffc38f0f9519fe28d838f0cfd1f7e16c8c9a8f93145c42747ad867e1984340911a8f073e5c1e4476f83ea205a3b4cf030f391d163cd85548e6314cc29b88708e5b146442144a187561282395c001217d1bbe37791fe8e030d4c1ee44238752108a2cac34721510dde1cb83768b13029c0dc430d873e0c32211c38b1a563842204c6d101b10fbe1f683e90c16035c7ac437785b20d1c186436f85b20d1c175c3b1065d059e1d6840c806b00d478e8d0b02ce30dc0e485ad09ca0fa466d80250026058c3a28bfa82cf00d478e836f06ee07240b381b507b230dc275842282cf0fa466d83ef0ffe2fea01ac37f06e20004686803502ce0bac0008c5907d233741f78bfd09621622175c00118b206d465f82e709c60baa0b3c311036a0c2a01ac035091a009400983e919ba124c0b18bfc806b00041b8837f004a004c01a81671152058c188403587d233740008c59007616541f784b108120b8c862803488130094009816085d715dc2c0868d081222aa0b3c00118b2009400982e305d6059c5fe45e387da0fbc69d8d3d0a2510161cb883884271e7477b90ee82431c4c2a640f788ee1fec07b843510c2084c34f8471080a149c00980210bc6158c2a380dd0042006c084857d0aee18c4325811b8242352408d8d788243048408b8d508bc7084c34f8471080a006c2f187011ea62dea380c57d0aee18c434f852700360fb41f780210a26151c084864b1aba361408a8db68c97187c42444058036004c2028ff300a5175e2eb8121024e364a2ebcd67024a351a2e7c1170236351a22ccd4f024235da029cf5300a62d345a8421384262182225c0c91b05084e2be85770c6203dc2ec847104262334462843508ee14fc30f88130b9e175c22584590e61175e5b98b750809173e7278d730897049c08d8649227a1ddc3e442138afa15bc238860d0aee18c407b85d90896173c45e843508ee17dc4058005042610146b881271d01084e2fb83eb07d200045b88d2319d2333c627812700b618747f285990c961da41c983951efe084a2e7c02101ee15f42bb863108e215bc306844b0e56175c00d8477021210d430f87010ab61cb43c185cf000a3c72380cecd1ae6372408d87008e57004c010855f0c3e3b3421a84771ae61c0406e81211b55175e2a381c90afa15bc238860d0aee18c41f683ef0ac6144c39685cf8002) (q (ReplayFast.packedGroup 6 0x81c00c8209070e014409a8b4484fb15e42b885e084f709ec46885fb118509ee2fe85f9117d01f603e828104fe396203ecd8d04fa365a011c22304f620641ee839700462b9c2b88583040619e443c8e8704fa3992011c5710022008c2c1820300fa3fb433c82eb15d2208440f8dd704fa376240fc81f04fa380c0cf8d62903f386c0cf8d6885d7080c74382eb1cc920661ed827b905609ec8b442eb84fa20ba13dc3d3200620aa111c0031e5a0e5c111827b07a6400c40c900310fe15e4102858304120baa174c101056109ee1cb85710b0619e441b8b4f0afe15c43078ed08447000c796839712f6209c11183d30ff220dc2b885830cf220bc13d8b4f0406399213dcb4f0ae2160c33c857f04f6183c73e427b8ae2160c33c827b026a36b2111c7f90afe15c400880230b06080c174881904b6029c3078cff02c23a5472d82231bb920662bf85710b0621fc44286790cc2183c74a42e98af208142c1820905d2096c43f82eb86822064175905b06610ba62bf85710b06183c67f80a90022008c101816105d2223441b42e98406068440f82e505d23982413cb4d104e20aa446cddd1bd20b9c6ea4827872e15c400880230b062b042bf82050022081c2c18203003e096c4468cff104e036c0978e151c3e37fc7038e47056236d4173829f11412d361cb8571040a00440118583040620ac12c8ac187a63fb433c8203158125ee5a6897a80fb0814101807c911b15fc413888c92f7004400f811301b62d545a8488d8b06080c6c18e1f1bfe25ec67f888d05ce391a5a8c2031b0625ec4174b4d80063cb41cb8011003e044c06d85710b0619e45a68b5516a204944088da696ab15fc2b8860e96a32d342b885830cf2204473e4b4d8ae2160c33c8011003e044c06d857f0c1e2d3473e8837169f19844314b4d8afe15c430785830cf204941668ae91b4d2d160088019003e036c02848ad840e08241cc909121120e1a408c8ad0cc22342401c8110cc2200a594c60b07424242590c3b507363cb258ed03910ad1e5e3cb8d6b0342354a3cbc797033e376a0cac1950336067c6e541959aa606546aa460d8afe15c41038203171e183414c4b1583e220f2586c11315d6208a2e7c2c9059e226a22cc5cf08b12bc6053900285d7081410482ea8e2f14f40b8871695db20bc064884095d720f40f587f8866b15e41028583066922be45783cc95d32234330889e9043207c330882095cf21fc33088849587108c41b4ac1a04a20da4bdc97b1bfe09ec70a497b850209fc6fe4979904603b4422493f876e0aea050c0a1042e0962490c673219d247e11a8f8a8d233a343488eb6923324fc48c891f0bee24824b3c2b7082e0ac2095c12b0e16154a16ac2d900e61a84000855d05aa0c2a00ac0150016037249bc3b52335234e56081d4919b0eec7ed48cb82e23faa463c3bb0202076a462cef31f3d23061c59108917716747b3471598f21c541e748b98a6221ba457cf970aa122ae1c7915b0795220629a85171eda43ba2a7c47b0a9e41e424a47e984d61fa243ec26b1ee61fa61588f2b0fd20a4237ec4ad0dfa12a2439c62d21591c5e0f383a70e2e0752438cef11f3d13061d4841a851b05c4260428b85160a341c345cd8b8618bc7e38fe0812f028c04b802686fb17347b285e502d500de01b85db20621ec40a790b480ab01541be486f8a2e1542110c5451f11037e09880de8027004c110486d80264372432c01316a921860098b6e8317004c0c5485980262de242ac01316c50f8600983e0882f004c20b42d580260b520adc01302b5212600991d481a7004c069484380263fba41fc0131fa919be009866e82d7004c0b5458580261612013c013004d20d628f90ea90631a84282850b1e96033a2d4c6a109fa1a7c28586790c2e16a4255482d905a20c457385f715d120c62fe85f9164120b65918aeb0bf62ca22cdc6a30d3e166c30648278b36183a40dc059225d16463218591007609f48f84817902e18b430f8b14902f2c343108b4490131a842e3868c8e3b120426c84a888a7004c14b8293016a1c72039c013076e09ac16c87670ea607346518cf7004e01cc229480786f60db418447a18f4227fa3fdc7fb12f60cfc4bc47fb86820d0c561425584aa277a3f4c0130b4e105a0fdc01303f60142007c00f20591f266a18a3a8f7327fc2fd8a568f4327140f789f48edf2e8c7768f9e8e630d2c86a44b9897238aa396c2c919011c4e27f879b1dd645aa116c3b902fa0d2c87b40f785963302012c68721c1004e07b8859045a14d4424802510c2338c30f87f30efe1c4c274801318821b44760471381ee21643e4854c81ef03dc012464b8202473a2ddc2d90e5103de27580f689931a1c1e2c53b08f6145c2a6879b1dd61e2436186bf09760d94264422d802620fa01ac65f0a3e1fa2012c02510b203dc0098035045a20fc0f88816804b004c41f8025006a205c1a183c48b5b0b3c85143c598820ea42aa87a70eae0f341e282c3106216b441a4035806a1fea2d6cf291059160608083bb1ee5103e1c5833d07910fbe1d6862d08190fb61dd8e6287d704843ac43e98a92135201ac47700261b4442c803501560fa42198e3c87d3004c40d81f5110100d623b8859004a00d41f583e907de0fb421b43ef886238f21f6c01308ee31041f583e908621b447278e291c623584018805b0b76) (ReplayFast.packedGroup 6 0x103216ac26b08320dac4e1809f076e477c13582b104820b8404987e119460e1c1c48f7305aa10644ef833f0c1e47fa1b5c3b723be09ac158824105c2024c3f08ca3070e0e6420c89e0813f0edc8ef826b0562090417080930fc2328c1c383991ee6090c20c8137013e3a5c1b5809b0fd60a5416886308fd73d14395409f84d610641db82b1048204dc8ef807b09aa3b5c2818185017e027c01347e1876e3dcc13591df05620904170809301a6072c1c3839901ae0b5430c87d7083227bc4f089e313be27941d485210a7e403c362436b929e270c0f389e081270edc13582b101263dca170c3b706d60b7c17080d310f91f5e1db826b0562090434f83a10fae034c0e58d248faf0e8434f83b704d6328c7c6887c85ab0e7416a42e985d2430a3d6c5551f2e449a174c3bd05d10a2e000828a8f07137449047818a6a45aa39ec2c10e79068e01f81a284431364110457d876215f238ec5230e3908a61cf82288ebf0004624413983de399a019c03302710bc600082f085d3445c14f82d703de27b417487511dd63c1c4f2465985c2196239fc1ed13da1c3e08789e48ddf371c14a460f9a2e1d422bbc55522ce1e6a2b8c3a70e590ba64ed89ed10ea278214fc51b13dd096e1d284ef09e611b439f878106be1faa104c7830aa10816438879a80a30e8430590f4803320bc00f8051003220bc10280d1041215dc4194209841220ca102c205040e0da4174883284133e141044051905e014412d883c803f0e84307801e84b70b1442e420995d6096c435401f840e082400f860c80a30e6402886ee803320bc2b883db00321c3a03ec07d1b920a7c738470f873220cc377c0d10ff20b1c42e461184b620f2306c69f1fa515de1028fa5004115c6417857f0af208141ed863100410f6e1ed883c8023004412d43db8032096a151cb5b05463c220f0c62d1c9d04467d28e4f0406007c1b482070222008c14880d12122115c3064111803e1b2a068c57f0ae2081c101829101a2424200fc3db00330064028883d0afe15e400882230c6620cc384885d058a385a00cc57f0af208143188019056a039c42e88451dde208a00dc01b03c1006600c801f022215fc2bc86310ddd0f6e1dc80510022036e23b8b1c80a3036c00883db07a2014441543db8d3e04a6456802281b70e6c1d883da802300443fc4053858a18e4785401181b6014c089869f040e08242bb80110e1e04a40e483bb070e0e2441e885d1dbe2112094c75f0c222174411853702521f5c3d689791de91f5e060820704061f5c57647ad8ebe0e34594882e8253044c06d80530aee00443af8823074e04a4422475f81b620f2387c05301b615dc2bf85790c661c243688e4e8c23014c42b457790ae07dc41e42a1876622b20f0cdaf1b6e0a846d840ab8a6a15da008c011003e1f843af80aa82133b6c27b40db81b61eb2029c1e101b6044c34f8011040e006410481090d8e0ec41cd870f070e2be405780528213006400f811302123e943088205040e24fa3f0c20704061eb405587d787420a423d6c20704060e6c14880228c232c3437741e183c2072434f8b2083c307843088b1509d62052308cfa503c2158430888b7187e22c2308cfa503c215841028e0d1c9e184415082cf1f0a228a308c1e10ac2386a0f0c0db0226149c2a385630f5a15fc2b882070032080c00f8f850216078435e829108e218423d6c1c90d3e081c10486b10fad036e0898011003e036c3afcb2901b91c26419862110b91bbe42e883310463c4c4224677831a3f62307d0892121173e1a4891e85d33e94159425b877a0824431838f05d220541a185cf0752096c428915319821a1c3f787f30fea1b9c38d87570d32352c1e4865b169e208c58a88370ff23a5c41982bd105e20ac1a4872284b70ef42e7825b0d9639ba12dc3a905d220541a1825b03ce474c41145cf90c60ba41de875f223e215a29ecef11dd609f20ddc0a903750ba6174835110550ba61748851030614f441b8b4f067e15c42c18679077a1b2c74d453d840a0824101834b187a0da4184815d182d0fc628d81ef071e0cfc3778f5085d3218c102820905d2208c1f890e502fa0ee41a58857067220dc28d87ac85d3218c1c783bd074e0ba41a58837169e14f442b85cf15d6183c68986aa8c1f218c29084751081173e174834b158514f60f7851b05020cd67b090f285d312d419a816d0a7a0e9c431838f077a0ba441b833f11a62bac578882a85d312d443185710b06080c174884d0cee147c23d83010cbe0c3c3f0814922e90ba62bc82050b060824101815d06120da434683308503146c5e8427d96b632dc784427b8a36154212dc84d0e12218a111c205040e0eec17440e38a6a1b12055c0ab0b9e1ff4165880c8157201445b82cd1121008e1d88022813b146c865407d8c320a9415182a11b7d008e011869f06e2308404e807d0ae2008c34f857f0c1e02ac238827a815715c42c1869f0cf2349c64b8811059a11dc401409d80fa15c42c180230d3e19e42bf889f15d20274307889b1a4e17dc2388892813b01f42b8858300461a7c33c8ae9013901f6771827d10560d4c12d40518156400a011c0230022007c00c820704120e6c1c3805101c611cc5a240238ae2160c1118023105e0a041cb86790022080c00f807d10c617e440842eb885610cc257407d80fa04d406d42818046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29542bc88fb0d761efc3c547b38a361eca3dfc51b145a1efc50790a10c323ca44f447bf871e146c16190b08f671d543bf83cf14851e2e28d8a2d13fa0a9e16482a68af31e2c528422b8af208aa3cac53313611e2e3c5895e84330e5410c478b8f16295447d81f30a6a163c3ca4241868209023c5ca5511f61e2c4af47958a363db43be478b941e146c0f983ef14851df67a88a1e8ed7345c3cd47698a36160a3b1c0e702da421a395c2d9182905e61dd88cd03be05e410345418a82188c07a8f0f1f3d1c7e29a843b1f3e03d431690e68e1313b471e46f387520b1476e87588de309ac79484190c32039c89e466f8686428a32ac3430411194e1d4838d17460af476e45ff8a3617fa13dc27b063519367678f6110dd18ee16283a51f3118d631690a08c23187c850460f8f4e1d5c7b841fd858a07f2144c3ab01ea0a222ffcf6d2301175616c83491731173636391468b6709ec84542ef84160bba2ccc3b1068e16ea0dfc4e9037d164e138818a8b1f0d1c5e4458582d632422c1c7690aa115fe8888f068af31ba43f88ba2892f14cc7cd43db908e0f6c429885f092e0ebc8e98824893314cc23544578776081c0ed43e381fa47221edc3e307b6107c7ae87ef08ad0cd628d83351ea10f9634383e488af217c3438f3b108d0f9e0a7845687b70f6c1b2849887cb0d0434c43db87ce0f8c1f2853b07b514e629386c70ac5115e332845681671514059440382b6009c20184aa8a3b19cc79244d1858a0e3c80244bb8802476a24cc3e707c61a1c8a9853b1909125e7a1877d0a7e0f8c1f2861f08d1124e2728562891f187c6224465871e47fa231c2cf0a4217dc45541bf815206fa1edc6dd0f160f6a230c5492289117e1cb8fde88af125c278849888a7114c07780eb1545114e58880ed150d078e10381e285473bc477582a2861b0b64186444787de13cc41c441f89e213bc1edc68709750df63168c4486f7149c35e436b808a3e4c0b140d1871a43e201dc03b01a10b861db834d23690b561d88565237208d41bd86811f020aca15cc17d239e06e407c80fd02b50abe28c84fe854f0e34858427b8eaa1dfc29a827a8543040415a429f9e823d0a09ac135173904be0978c1a8517168c2f38110802300443eb409f8022027a04bc011012d096e008837c80e7004403942258022114a009c0110025088e008886c841f004432a418b8022062a103c01110b1056e008815a8407004442440d38022034a0b5c0110cdd04a6008816a822300442c240278022009a06dc28b0449034610785992189008e32986b8803f0b0c4a94019875a3c32008c011003e008c13c8019183a04a415087090221007e1ed80118022034400f80231079034600880d1107a008c1cc8203040e0a4c12d8457171d0346008883d00460e640684011877a184400883bd01b6007c4178011044620cc15e8011044620cc2bf85790b06474c422863b0d1a214431686871d05096e103820320be008a118c8c50f7d08662fc81c483fb188c07a825b0271071628d8efa836b099c153414b8a360f3a09bc687006504c6775916c81bf1b4c72540b389021364268408b87761832042c2190f7901e63438eb922a5019e03680410b561caa004c05d01660022019c0331c3101562db82b8806707146af80671c4e00c406f87b3066e01546dd80791c821ec47b186e3088a3dfc019808b0baa361c700813100bf011c7fa4033816200cc70581c51abe019c713803101be1ecc19b80551b7601e472087b11ec61b8c63387af1f6a30d402f8e4d0b66021428e803100b60ae4317808908c6117c23d8123220d017e2e8805e81bf00cc70580791c82019c71390711c9a174406f80b10bca04dc1578634826f01e47208e3b083a38bc2db8e550ac2037c0338e27038a357c0188c351b76015408e86f30de23f2c7b18fb508ca118463386e30c5e111428e847b08f2441c060813681bf38ec03c8e4100ce389c2c686430bb616dc20e8e2e806700cc042ce2f083a38ea019cadf006638040e28d5f00f239040fe80b1010a048c08e8d871b76011c147845701bd021603c8e41038a357c0338e270062101c21b81fd016239540a58e510d2a38842b080850b9a123424984b51ba206d427641c5886638ea047c6af038901e62188e3a80cf109c71d405f855e406a019c05f1abe00cc2108e2e80bf017c03c8e270b3201640198e2f0b721644033848f01620a746008e4c80f300cc20a8e2e80bf017c720406780b216e41698f1505c1017e019841f1c5d00ce02f8033086a357a019c05f0b86019c01780791b0e00cc091808f0b260b5414e80b12132393203cc02f00be10a4713859900f21bc4390875b00aa3ecc38f8dbb04f2111414f40798b86019c78a8795046224cc726405f80ce39042c7805f1abe00cc03c405f9c82163c3b58c3506d6449439087271e2a3ed43b1805f1fce17fc21585391c4e245c223820e86d7390403ccd870b86019c03c8d5f226a0b86017858f0de21c843d780891f660b342ed40798b1e170c17087210eb61ebc2ed8643016239542158e27007601e4107821104f2123433290371ca10b8678a905300be36ea16ac81b128e193214fc13101c1090628d86610fa23d4204fc1cb01a6328a049c3b723be09ac158824101263dcc17086190fae10643f08ca3070e0e6404f82d51d2e27844f583a9053e) (ReplayFast.packedGroup 6 0x3ff41838ae48297052c0c391470296061c2c7814b030e09ac2a587fd0d91181626d90328007000c43c8ca287a318b4497424d87320b6422f8b591086063c12690f685271bfc7574187830e0a4c475406f80de218c05742a58a3210120c3c14b07322be4408814b030e0e644294187909a052c40883d1021a052c1a983590a92077c0c38aad10160a9430586170c0921f61cc8e9e90a70f541da810c9023052c14988110e0a145429a88528c0b0a4c4088c91000e05944988dce8527052c43e914705250bee13582430c0a0bea152cc9119620bfc0b0407d80fa0a9243fc53322791fe61d887f890fb052c149826b0a96213479b875d069a2b8c364405f84d60e6402f46b38d66180c6b740878006021c43cc5f117a521c63328aa490db03bc53242938526474c08642f185e20a42149c14b0e0a0a4c39f486b8c3e2642434c6810c32221a377c60b0dde3c9239fc73f13850a4e0a5839905260ec41ea4863808600fc255406f80d601bc8a24689942a3d445024659890e1a2432c480b873215243828c3b03be061c556884304490a4e1a6814a80bf3d5c02f82928c0b1a84302880a90bf070c127843690bb085c7c14859a05235622b4c5692135118628d8519135d0c1e1c98a328297445c0a584610f260c1c426446188c2445c0a588110a96215e5e7888888c3445c2308811109a0b5c80c8a31080a281a102c205079d1e0e2958782907b215c41e8a9490af03b40778a7e90a715443cd8ef111ee23bc7cf88e890a3055c655446188c2052c426851d060f1114240848d02960b8c40882790a961b4c64883ff1c52162c26d8cab060e380a230c84d08c220442a586d105ae406488f861114b5118642684610f3a3bdc2a58a41060243ec524484d8a9611e2307c2c31425118640891431481052e0a5846111e511ae299843b08d51186230884d0296204430785330a2a154a426c14b11ed1c561d4820888c323c40a5c811109a118451489cb02961c5424cc54b0a3243ec513446190a214cc2a481c90932136c240884d1022152c0a5869f0a56144c21c90fb144e14642a9879b0ef21182428c84d14511266426881123a628a451589cb0a2e1c52230cbf5031a039c24c8460909b20448e98851071621347b887511de22e8446789d6909b0e2c19f854b139e14dc1f891ff14921d543bf884d0aa521462a58a1b139244e428d8519144a43ec50c4499880e1262426c51921f628d20a5ca171466052c51448499de638120a5d1a31ec2052a423ce051435211628d8a329083145c515483d81d62bfa41bc2c313b9022e135808a906719944784007800e23e2417c9251f3e24d2415c3a71c0906260c78189004d209e30f913c8c1313ec869433985b20ce2302c6090c0a0442126c68b0d120932385c3a9081d125632f849483c70eec0f1412d8aaa1c2c096482583061cc2411c7a70eae3812410c2df0c19207e1ba8c3b1085206e2a483bb1e02077c0c382069033145c28c8a9a902b44642124811a3a6152c212911904ad203e1d580f510e5041e083850e901b041c5d148078d0234b2402c10908960e6c1d8916913d11ff679b834d0fc72b8c23c47e1900e452c18747d7842a3c8414a86af16fd113e22784788f5300fc49c42858e521e6a084c8fb02120a143f08a2c850b0a1408488fb21ca28b40f8895e8beb08d41a88fac8213294c51688fb02120ea4521861f0f51042651688fb050a0b3c08485f48f67199434e410982121ff22fad0e512bd0a1647d828516721f5c47d828516962ce416789c1164e0e2c3d9428591f60a140fb8a2c850b294c22588fb145a0b3c142880513f90a1687d87e30c22290a106c5f5041a0a12402c38d1dbe290a401c665029e1e62143c0c90bf60a1a3f5c62320411f8e28c8a388f673b7c5a1477d8c0e180c088457988623ea2225c8fb0efa15e422587b307321f8c8cf89e88fc71df447d8a53058e283a3f0c1eb13a515e62bc8a528faf07dc52847b38efa23ec3f08a2c8efb1df452a4015802a3fc23bec7b308961f5c47d87e321ca274c52983af148603b4783848f0fda13cc77b91950ef91f8e3d9844b11f6439450789d301d604345078a430c5a370a3ebca2d08961ecc47d90e50752290c4e9853f01da07ac0eb8ef321151ece52887b3077a1f5c1d9844b0a3614d4799910d0ef91ece5288a2d11f607dc84581f70f651f5e51688fb141e1f5c88c844a8dbf1b7c2b347d793fa1d34521464d872a1932225ca5512be1f5c22588fb13fa1fac3a88eeb0fc51fae16481f109ed1ea63f58eed0f52290a3f1c7fd14a51f5e22587d711f607c43f147fd99c6290a3fcc6a11f191fae4e98ad514851f8e1c78a4313d214fc1a18fd711691f861678a528faf112c50788fb03e221a43a88eeb07b72e8c521400987b60022370c3db0dc1159e1ed85668f570f6c3d546d787b61b5a36fc3db0dbd1b661ed86d88897257c2258a2c8fa30ecc1cc826b20aa3cda2bcc2cd13f9112e2bc844b08e215e2225ca5311f628e42fb87d113a607943eb8a3911f627f430980e108951f5e5f08a0f076609ac7c387db0f960e4c50f8bc906a627a23e8c70301ce290c3dfc61f0a7e10ec89e848f0ef60d747ee478b8c42191e2fb82c71f2a191c1af835d1e091dd621484a88ee317dc290844d0ee21dd477587e3101e3d0a2bcc57914a11aee16785b28af3)) (q (ReplayFast.packedGroup 6 0xed429881c90a32228c2a6879b0f3a3bac3bc8ef70a1e0d9450584d5118e14143e889f92302250a1b2c43b0c3e3cec7a18469096e0d9436e48a3876a14c40e48519148e218c2a68a130f3613544638eeb0a0a1f444518a5b07360f5419083fd0c320a824a1ca4907360f541a689e4915b0c9409b479180b628b4362805b14a6290c29a8519115a15343cd8eeb1e761a0469689e88d8b14d428c89430d8a15343cd8eeb0ef2275c4e78f3b1e86187c21d8790928f14d428c86c50a9a1e6c3bc8eeb139e275c21d8f3b1e86187c1b290a708d1250e02d894314a6274c28c87b51485250e0f489d284831a1c12048c38242303a456c519141e14d409083da8f2311a41b284b70f211b161d788c289af1a1c874440f8756230a1fac8cf1355016e02d894682e707d4456405b82e6016c13e88f5029627dc164866e82e70fd413e8a2680b7016c1f4827d139a25ec1fa854b0da2016c13e8943179e262c0b987510f3625e48328a270f26103a0b9c05b07ea152c13e8943179e1b444bd83b7075e14d47788eeb03ae07542d286c501ce05b43408619171a3cbc4348173048609cc4438e3d09f613e426b498b876e09ac7d5817292f70fd42a5805b04fa250c42c8a2692f314dc2a8494387d21f221fac947128609f402d83f51135251e13e89589287016c4a1827d0a6a15543cd8eeb127e278a4a1c27d139a15543cd8eeb146a3c1c51e43f587d20fd213ec27d109924fe0c682d4927703243b68d8285ab0d3416a427d84fa152426a805a927314d41d48654922f152c7bd427d84fa245c4a649358876187c622893381ce004248bc917068a016c48b83b30a9601841a690d8924b254443a8956922f09f448b879b1dd6258c783895a90ff39d44a7482786a6423a3fdca7b0bfa2aa23b5c3a9224d18ae1db8fde82e730dc0b9886889af107426b40cb8c5623b2004c0cb001114f61c789d884fb14f4413827d1265103e1d3840f13e621d4511427d80b614f441383450a961b44492879b1de23bac13e87a70eae1dac19d834913c247fc1c689da84fb09f4434453d80b6209c1a2854b179e1b4429e8c370ece21a47948fa70c32039c29a85cb0f361de443f89ce8a7b152c368854b179e30dc3b3853d1c463eac3fd453d86b608d429e8916926724cc1a189ca92670d1429a85190aa21e9c3ab89cb07520f24497c38d138909f611a827c8a7b14f43cd486986b61fec711482780b624bc4eb85190a6a15343cd8eeb0ef2209c4e18235069a106415a88691f99209e0738827139d24be02d81e91cea27b40f485190f6a2792494ce7513dd24960f489178a6e172a469c6230582086244dc89b12b1125e4768901092e23da451ca47092e28021fac1f311e9016e8e9805b07ea256202dc3f500b6226e0f489cc87eb0fd4451474f9e0e1d3c8eb470583d2271a1fac05b1136234c1fa870501ce14642d3853507d626d244dc89b11a707a48e985191193275c28785350241228e02d895303d2474c4e3489b929a203c4ad46bf8a66214a2e1c53502421afa1f9c3f30fb500de6ce8d7d1b16363c6cf8d9b0b8600da3b6c5fb1bf5159e3b685668c9b14cc32648438c6e1b24727405b80b6228c5838b0b0aaa1e6c7758f0723a62a02315cf9b1201189e06489c487e73bac5d189ce8547234c22142978bee17ec4c5426f8bee17ec53e421f81a61df414b829504de210c10f811081e71e6c77580f1938e3c1c505405b909a044c1fa91d31136245c31b84b500b61d7450985550f3a1e143cd8eeb0a320eb45d190e90c4e18ac55188c9164a1a0c151888f1fd6384c07980f102de136c1f98b3e922f18dc0898519096a016c20287bb8c3e282a02dce370866107421384311aba38b47128e3f00b616dc01887ba91a717b41c344bb8a5612ea44dc51911a6245c44d879b124314cc2e5491f8762152c030491b8c3e2a0a48bceeb11a62e8c44d48d392d626443da899690e73d6c71e4859a23e28fa2d3c3ad10e50a1e166828683fb07bc0fe40db8b4e036a2a7c5310a9d1e5e3cb88588beb0edc2fa41b5858206d2468c533227519be0fa866e88bf0ec422f48cb871a41fa033c24900cd1c2e0fa870a918b07ac5d0412f82962012034c069025d173e1db85ce810f044c04342f19e6e09ac1d98ca307320bc201bc58d006d153e28b854e918707a44654073873a01ca33fc1ef0cfd22fe07380189113146c444489381ea223a444c38f0ca9221e1cf82030d711b7e28c8a0887eb221c1fa86df1412224c50546df87ea281a31ac7b515fd0fd631a91d3110e0fd436f8889116f14644e648898cde0a8c3a246df910e0fd431a85350aa61e9c3ab879b214218b436f91d3139d1b7e15184f687eb474c44383f50a322a4c3b78b2a87eb221c44485350aa61e6c7788f9f14510fce1f383f507e61b7a444c88723a614d42a9879b1dd62e8c54a46359112474c4438635116e14643b789aa916f221c44491d30c6a04e407a895a8c6b25bc28c863512e122c6136826f088522b61a1902a913f0e9444f48a3946a22868888ba2913f0af4640489b880a26d2449c5190a66154c3cd8eeb111a22466718a12911b146431a4889934226344cf88870a320fba443c54b23a608ca442c75708a921e629988638a32214e1d6862d02421b12408c9430c4224a2405c621166d1ff649d85fd12350c1e22090c0830f) (ReplayFast.packedGroup 6 0x11521b3c15302b2009a100c3511cd507fe1628abe827f0dd41b983571771045e0ff820106cd005600a8961027e180c08b91d312b2181c08b865712ca23544a685f7075e256c8bb81250ee10f2629d86871df23d7c767411792b2258c454896508961efc4a688d5022e45944a987ed1dee0f2232bc54509be14e227ac39512a1125623d8494843b087401344a78fb63bac455426584ce0af40a1c54309e904fe4ac8961002a04fc132860311c2269c0a189a10456187c29f898d119a039c89e86e90fe2474c1fe810884cb00544b0813f12c6050c25382650776254a132c3a904ca191e30f895a894f050c1d28621077209964578fda828703144b18957028625641c787cb0fb63bac671895a8287255c4b289590286254c4a6895b074e24d20a1c3a50c422534132895a827f2584253896312b211dc4ab813f119a039c1d4904512b504fe0a188db027e26020a1c1430bf618dc3f380e10c8e18846ca44a792b2005430184a70c0f3e4447344a7894e260c4b688e1059a17ec1d791771341129e0a184a7028607ac46d85fb22f22392301c47712c1167631082658876099227ac62d01ea0062125c38b067e092a253c97712da25a48bd8970885f08541a98ee3094e10bc85941178a4217dc3c5811709e9099607a8c44849722143fa42398d0e257a112c2650c5504fe1158986812720048554023919626ca00ac961012600544b180230d8e04fa011c6c721bd005600a89630046255a10bc2cb12a1008e011895a82870b2c16788da8047232c4a8401592b2005423b895312b608ac46a401592c6024c01184770a4e00542ce814321c63ef47a683bb11b1050e2ee81430c0618c4794414387420edc12540158ac211dc293801504d60e8434f800310d6181c34f83a104d6000c35e862b19dd00562ad847704d60e8434f8003002a233437c83bb020618340ef8143044a081c35980a5042e195c12e82390ef900562b08477074200543578f290e5e00cc719868f1c7100561358f2b002a1062303c6af0fb1092e13587bd1e56011c125860690ff0bcc67746079fea0ac22cec3a10c0e167435e486b8c560d6a410c26b076e2082011c023027f18dc4358e4e8047024c23b8023084e38f2011c527004609ac61b83a10d721a7c09f862b23a104fe29380230aea09ac61b83a11eca1ae42d184e50ac60edc28085470c1a259c2558a79027d008e1358c3707423d9434f877d076e008a3f3c98d22f226421fac6370c423a1200fc98d003e2372049c96112b2024c4b1896507ea184c43f85f70fcd21fe4a891810fb63bac43f895311572e8c4ad487f9d2e21fc4a647e781c2360c323c8d5019225421fac95912c625943f388ab07ea254c31088d50c8e2534073870291570fd43f388aa90d7188443548ab92a62f8446a43f592ca0fd44a687bf8e06039c3df895a87eb0fd44b247e792b2258c4b287e71156254c4a683ad0c421c0c457c95b01ce42b2455c9650fce254c2a0895a8fcf3a5c4a683f584d60ecc7c387db07933da42c789548127258c4b2809312ae0e3c45783f48127255c4ac838f075214842fb87cb212a22ac3ed87e7058a3bac3ab8ce307920cec049894d124a254c7d5894e8127264474b8101012626221fac3f511c522be1d4846311a9228e28d90108ff30d0c457479180aa1e4445181f5144d1e463fc80550f220ed429a8a3d0d0e28d430f8f3b0b861fbc3f884f309e23d7437484bd08da05b407381da91471e4402a8a3d146a226e34391111e75226630f883d8d0e170a417c7ef1eba3be23fcc79100aa226c63689cc8f23016c02a8a3883a7074c41743d786da0f5a384d07d11311c061a48c3c8d8b2a1c1658a6c8d130d248ae4593858a280225bc3472149074e41e81d2892f152c38441b1a18e28ca065c2710c55015602a81f50a3206c406544698b2631c2065c4970196015402d846903ea14642608681141e173c4f4446983ea1464446846903ea227c579449780aa07d428c805b036214641d481f509fe10343cd86191dd6125c4f48f29141d125e2878a5288d31d543bf84fe819701540fa851900b606c406542878c22286a065c0cb143d06c634384c0819707d428c838b1271017e36887930e11015602d846900be042428c85350a9606c42a8879b1dd61e743bc86d11c7a13b424680cb06ca10c420e84270866390c7188e291ac201542c6903b209d032e71e84ed083a109c2198431091a38c47148d611c8616dc8208c6680bf11a436280cb0d121b1402f84b7092e146429a855107360ed4380879d0e6e1e6c775915306c60d74143916913d91c0628c85350aa21e6c3bc8eeb0ff21e7224bc5190a6a1c042a840cb88d2017c06581f3092d032e23486c50a3214d42a8879b1dd61e743bc805f01c2032c30987910bfe1fe6500836513f11e4649d8a0280bf1b1402f868983e61e4202fc6c50a6a14642a6879b1dd61a2425b81c9114609ac1cc87f91a42401c010805f04861df2451c6c50a6a14642a6879b0ef23bac3ce88a3080a0d9450548a38a6a15343cd8eeb181e284a3c8c5350a321534380c79b0ef23bac3ce88ff06ca23da344c9170d8a14d428c854d0f3a3bdc3cd8eeb0a961b2460786890e022772362c05b100912de02d808d128e2012234c7910a621b1428c8469146215343cd879d1dd61de425b46dd946212de1b28a2888d3))) (q (q (ReplayFast.packedGroup 6 0xb0a2e0c79b2186153210cc21905db0ee416c91cf069605f460a83e30f7908661de854b04321b443c982ed00b61e44832823912c60f7e31085c285db08641de854b0da21e4c1cf83a505ae0f7c2f8859305da1702300c9590ba314642a642ed8a6a07d4176851713f6194c52042ed83ea0e9432a840d071a18b44fc421984321e4429a8965071e180210cc21901ae0bb44b289630a6a1d643f68ef7114617c45de894e85db0e940fa85351112174452d42198b2608647fe859303ea14d41d283cb0ea23bac5d182ec8c4b0f3c524421992ca25444ad821912c5164e15e85928c0714c43ca42dd85ba1d522e0c95b0b82258a2cec535074a180c16286f30b821672301ca010ca6291a300c96317822562161c2c30c02248c0fb83a90c061cb456e8625025d180e1618601124607dc79c4601858623bc16186010c0604bc0fb862589fe1552301c60313e207dc153851704522832301c3bd0c05180616186008c0741f433789528c0307dc20bd11f14290b0e161841711e11746162866e882f0b0c20b4589888e266a20bc1f7088e286a201c51b14490b0e1618403077a052c2c481088807100c47b841711d9100e1de8fb90806052c1de81090a6214543894403877a3ee41d28515122a14d420144ff8f363bac3c044039f321fe41c688da858707dc161812f074a100c2aa43ed8a5a182c11242c387da13fc11482c28b3b0e344fc42c383ee0b0c28b844714810b0e16181f7074a14d47cc838d088e27e227fc3ed077a152c62682c303ee167427f87a70eae227c1e6834312a1167628b866f12b913fe0fb84fe88ab43cc201cb870f350fb61f6840308aa23b40a5844b0b1323dc28a862d1079115647b83bd1f72105e13382bd0a6618b437280188807447c48043ed877a152c36681f71ee90bb64ad888914910866311821885bb1dfc45c42378cc21a643e687cf0f123bdc644421f87564542105c5290805078e1198e0282c3189431487aa81ff0d0417640d381ea1faa045c3b70e5101de028837507420f52011c47300460e8434f816101fe0724105826b07da04041dd808b16ba1fa4158875301aa034c2e8823700ee1df40f1887f09f242f2105c023043e03fc0b084550326082c748423f8d0e3a4a11dc0d51221087e3688a110c6e28bc10f8a56841727ac048c3a1042a0d4c3eb87e101aa058c16d809082c70d4c5dc83751dc502460b18cc90ce61f5c39180d305ba02443be823f22bd03fe0b08023013e1d74105409f8d3e00443b380ff013d07fe56681ff15b1082e22a81930466105c4ea41618046082c1d0823a8017002c0b0420b8416008c22a81930742004408080fb01fe1b44119809f10d22084069885d004d09a64588512841711540c982690da2082c2c48b3b16062cbc54b83ad0c422cd431b90451d32039c03e83211dad16263688a570f162842105c455145e150c0e7819304d2079c35e820b00a622d41c58afa88ab008c1d084550f86180a2bec3af0b39115601190fb0df1105e508876f14890f060dc80a719890a361d78687051909b62f5883e82ab0b7c0aa915484cb0d1c16c90670bc2438c2e3857c84bf029c78d402380460e6c11dce9f13d5082e3108ee8804728bc52b802313fd03de3398c908047008c1658bcd148a0ea47a187f50eae0d0c8b74023859603dc1058022844b0e7c625420b918e05b426a852f07d204041de8bcd239e26ec4d983a91e861fbc3fa8f5d0eae0f1c11d8101239e2002011c265075203dc1de86f90a5a0b2c5e683b715423d0c3fa8757078e0cec32b8a8f00463d247a286d1073e096c7b284171f15008e132802301ee25d41d483bd0df22a8430f8f430fe21f143fa87570cae2a3c3f68737073e0ef434f86d1041634d411240f780462f344b0825f239e0ee41f1817d01f203dc1a583670b121caa07bcf170a5e473c07391d301ee0f0422a826d0eb22c4a22ac7f10fea1cec3ab8657036a2bea136c33f0d7103de165916f0ea21ce407b81b51625097e4b0802304ca0ef437c8a850c42099c1368a8f0e5e1cd43e0820b86960e7c29682cb077a1b447b285f10c0201ec3228cdf110e029c2ec820b04bd09b65428bcd0e5e1d4422a423b8da21e4c8d689b88047099411d826d0202473c01147718d02209211dc265047609b235ccbc315f508ee5e686b91e2e14bc379823a8d7322a44ba853b17b109961de86f9039e099445582330d721dc43fa87570fce0e9c32b8a208d730ef40e7823305962f3452888af073e14b41de86d11eca1ae4660860104060cec4f582430b9e029c44248af94a20b2c4608a2091572f3483f8a4484cb099450848a98de62652442c5c704c107560ea8ef10ea2449a400c33f133909b64658aa0812b025413683668fcf0d2c16c81830aca27aa3dfc02702b612ea3dec0f9014e0d9c0dc426584ca29121fac2c50d9e0fd23dccf17239e14bc45f46f9947628bc37c89ea8ee3338c52246f9802a1be405087708df31be452b477194ae1dc41d486d10f162a14587861f0dca42b23c5c637043d1dc61d48a110b3a2912397ceeb19c62a8211dc8cb161d054e11d823d02a51be63dc89ff2352291235ecaa7162e1dbc5a3421f8c420b14742415386a20e8410a82d90e460c243358153043d028611a8d3f1f4e0d4407f80fb0142009a359c7570caf0cfc068460789c605b40e04455867e) (ReplayFast.packedGroup 6 0x9f43c181c50a6e024408389fa81230eac322407780ee111416e827c80ef111413e8355072e1e0c03b83dd07aa0e8c09f85350ea6038c3f9877f2306299a03bc9c513ae0eb4322405780f60fb42c4805701220d5429b854b00ee28f478587f30efe465c3c19183146d01de16e823b06aa14dc3c180d300ee27ec40689f881a71e0c16187f10fe61cec3bf80d3148e293428b86be81a70eac29b82c101a61b9211dc1ed029623fc47682c104ce050c47b409180f6015c2c483ed05ba024407bc76f148d02463c186230809015e2c483ed012207a402b8f0b0fe6188429b895b01ea1be2048c07b0b1203dc1f680910a3614dc2a885990f3502463bb86c501ea292402d80d719460eac34f82d71e4a1474305805101221bbc33882f30c4644b411d83751fd60bf40b691a104991dde36280f5149214dc3bb8cc90be227e43db8a468eef14dc311877c8d8b14dc1d581d70e361fcc16140f787da08640a580f703d207b447388db0582099c0a188e481ef03dc2a5810d0d92210c3bb8dbc81ef016c07b86230d891dde07a80eb10211b161d58907111e03d440888128b130fb410c85890d8a11cc4e646c582961b144eb877713891df62a8879b1dd60b0a2c4c3ed043216242ce88c88eef276446989ce8b131ddc02d85890a3a27123bbc9d70a6a162466485f10f6d1d4e3168621154508161028a428e8b1e444d646c58f061622311c5170ede2902303c0f513f1167628d89d88b13274429a851710a6273a1f5c92f1f310e9628b89d0843f146c52a41c5947a203c523409b8136009a053c76f145101ee1f682190b120e9405381ef13a6029c0f789d7014e087c0f789d9139e0e3c16281ef0a96134431188d31a8607144e2859d00f5087e05381ef068a1e0c4e8851703de2322053ca31145a0fac4e5854b1466146c29b83451452153403d879b06ae029c7788607043d0fae4e58537068a1e0c42083ea874b1b1452983ed074a1b1451681fd14851ca63c889a28d8b0fb41d286c50e521cd439cd11f14b51cd616281fd0e5f19fc524472987da1c8e519828914511b161d283ed0d8a1c8c394472b8a2e2932394ca470e5203d451e851902711ca65238f9f01ea3bc409c87510a2e227c526851d14011c8e1f681fd058a1c8c52087830cde256a391c51708091b161f683a5145247147cf43a58432274c10c83ed074a272c4eb89cf13b214cc28d863b871e18ea31ac535129516762f880d717790e9610c83ed0b1218d42ce83a503c62a744468aa2874b0e943c186c503c616764eb83a50f061674362c81908091676296854b044a17c42ce463584320fb42c483a50f062a644208404874b016c1d280d70c162ef453189d7058a19bc4a643a58c6a272c79c83a48c6b18d416282bd14f518d654c82c114e10e961d28c81079a0d0c4b4458984323cf4084814b0e12152c5df43ed803e2812079c0a722bd007e00f912301e50b762a5912081e7086416e80f3223e281a079c3ed01e5105e4e381ed11dd0fb61cb8e9f13b90f0616c8183078103ce10c80f305bb271c0f78a0683a7145c50640f3843203cc4e38a15003e281c29b81d30dbe15443cd8eeb0f02283a0e9c1d303c7152c1f641d3941e08a40e982dd141903ce10c89c7142a284c00f81e30f062c2410c853701e615420f1c54b003e1e0c1f68a130b1214dc0f184168b13210431a401f803e2812142c12122c9007e10c801f12a61c144e383b105b20d1c394874480bf0a142a8401f8432007c2a5805f0da608cc50389530b1214dc1d38889142916261a18e230692297a02fc05f00b616243c8899312d6263c0f783a70a32115202fc54b0466017c06b860b177a27722c5c9f10596284a0f1c7a70eae074a02fc5550f4e1d5c503805f03a727c443a8a1280bf25ac362866e803f152c10c88d70e4604bc0a5827900be1b4c70d8497003e12343c8844507fe38a42c581e3042a395c2aa879b1de2352c0e9405f8a96235c0a5805e8e47152c10c88d70e122efa176c7bb0b8508661768219140a281c1da8ee313b91ae65c08c8c8b13263402a8afc87a315d468142ed85da16241e886d50d720e6c76189de87a30bb429a83d10f222664431899a87a311cc1e846b99436287c512862d0d0e146c2e1458985da086450b43d18b120f441768219142e220c4ef45898b120bb4478458985da27cc3a68a1a888f28944f9913b14450f46176864d088e14541d683d10819111e3268589088e286a326c95503e623c22c4c58911bd11b65198a2913ea193451540ef81de11b232acaaf159e44ec56842ed8caa0bb435c47138c5a202a322c2c10c891ae632a821918aa1ae237cc77f0eee3b942a646bd981e1fcc3bf85310d791b968c18a408d7b1534279851710722902161cba305851ae629a854b0d72052c5168c0f0fe61dfc35e8c4d230628aa35eca2d181e1fcc3bf85351466146c2a646b991e627d4339c74d1451195610c875d0ca9195e4d59181130d19564ab87910a6a152c32a852d044a0fb451885f10f6e27d232ac5351466146c1f58a30888f07cc22342c38a1e291a10cc219140a086432b82c31436195450c851914460f7c50f42c388e60b0a1efc68707bd195e10c8a1b12aa07d4450465583ba286407385a68c8b14d431085fb1e7d0866161821905da11cc3c88952882f0ef42a5841710de313450642198432)) (q (ReplayFast.packedGroup 6 0x16943b88a4a838b07140968a2a83b71ed451441c58a2e004c1d7841b1fd61a040b6873081170b641a5808a8373145c1d3838d0a6e3c7c09c82091fd60b2c073833b02da39ac4f6418b8a6a0ea41f5417b8f6a2922020c235078500a60098041073e00a434f82d9069605ea08ec51b1405010608e8041028e04b40c541998f4629220c5c01302ba21144e58537146615443ce8ef713ea17fc8658a270cb6225a096d19500250476020812d14660ecc0098355072e152c08e83d882f700c4662412d825a14dc80c85510f3a3bdc020817b0766004c1aa8537203215442dd879a82f727d4865865f145504b60148041028e004c4e58397025a0d5416c8cc5184e00c2096c013036e2f22020c8eb025a14d4020412d874e1e8c397812b8592276a020c3bd0052051c788859d0aa21e743d38ef70eae0f3419d89d911460a042f8865b00260b64621807f028e04b409580c101ce059c1028367061e010437b8027172a05ea0b3c6271fd229ca014c0290696004a08ecbc90d9900c616c8c4301960d9a014c013076e0b6462180310d3e0e7c0658367061a19ac79982d90026310c0658367193600a463e90a5076e0a740c9854b03f621542d882430da235841898e0c80630edc0a3854b00620e5c60640318a961b4c6b08e231c363c4429b80310caa15441df81390f4e04743ab8913224e242a065c1cd0195051e1dd801301bf0b640be822d0696310c8098243239a3c5c8e7850102060d9c0dc814708ae0104824830e81230c1414d40778596243a009c01305c6024403b854b013e163c366858f10ad01de17180910026152c03b858f179e000c3b340778026052c17180910a96059c5e78767186e004c2a58c250da614742764057881a106c4478b531fd5004e00980570f22184c2a5896312b20a5c3ae80de80af004c02d875d00ad00e6242885080630ba44f0401388e600e40188e3d09b6004c1718091031608d41db870100ee3f144d2418b802600c401c84db0f26112c70d82e3012246242bb8f108073152c018875d007100c62a581670da2125c25a84451c7a10742188427086638c47218e291ac216dc01881c482cf0b8c04890cd00261cfc47541518bee11320a2c05b12bd04ee1648ab4819b09cc15b40af84920c2a01dc06d015d00e662686cc80270b8c048854b019a040423c8345007203340098167096a0b8c048849707fe123482b8e29040e00ec10d8e0280270b8c0488345007203340818167096a125c61c83ff091a14a4714803b1c7a380c10d820700260514258830305fa08ea066c2e3012200e40b384b500ef173c11a84910569011e2ee85df022100e61a28167096a0b8c04883bb0a96011c0808103020a125c246803903be37cc11190570a0213e471482070052057c6e984b1027601dc711819902a21c3423c8761088a0fda03bc2e305fa00ec7014039868a059c25a828905c602440238101092e123470d80571872040c29881c90ece076c22283ff1c5201dc0c5815f1ba600e471182f905ee394c0668e02807300e47018b61008236246b081231f6101de61c848d02060a74638818b055a0aac0148e4f1c1a0fdc2de875b1e2a08ba023c04700ee0a241a281670a620b8c04881c9187211cc3b381db8f2209344b184f503b509363c884610aa61e7477b896303b6195c3e588d11309076e3c88461136e18444d4404780ee0d140b384b505c602441dd81c9187236f470d8f01092e076c28084f90ece0dcc1b682710316057c20084b1095638a412680471c9603843928d8886e70ac415b832d0642425c5bb404787fe38a416c81c918721d9c1dd8f010a0613e428081db1c3618ac64a82710316057c258824d0cea19b47e88e4b022210c402385b11c8616447014077851201dc0b343458a960a24368431b97d20bce179863f0c823aaa179ceb50c863ab2168c9ef13da279446889da85130d1c1718091072e33aa0b3c75d02cd098e52d82cd140508ee2188433020a040c1dd81c904c60984155821b10c1087e1cb882682cf059c10f823b05121e44394911f137d0a26239816684fb04041dd81c904d60e742c080d716ba1fa2126c2d1194d08ee17183e901210896135839d0859087e0b382e301220fa402b420584e241ca0b3c2e3012204242a5805b103600a422283bb02ce1b4c2a481df10e638f401984c31c6216fc0e2c431084e10cc7218e291ac21b8c81d862e82cf152417180910776152c02d81df03921a7c29682250a961b4471e844f097d058e10c80910eba0d12048c75d0121050e28d8964827f152c62640e38a322562069c51709ad024602a83ed0432024406980e3129a258c162867f12c9038e4b689a905122682069c0d301c6103c28d8a5b020f07f452440e38b3a43cc3d3875713ae0c6c4ec40d3908a103c4e5409180aa01de25a80578a961b4403b405580ae01ec1f6821913a601540f4809112be294c28787ed1dee034c10f8a55085e27a2069cf3306e60d541ee816313d102464e989fd14a6099c1608143148501561f6821900f6015c048912300aa274c10f820480ab274c069844500aa26f42a089b081a71d1428e88170c46059a048c21907da015c4e98a5313fa1cf452140778f26125a02bc07b07da086402b844504fa0d542a5919700ee111413e83550a6e0e5c04883dd07aa04fc0e2850f1dd61702048c077088a) (ReplayFast.packedGroup 6 0x55403a80bb0f7d05660ac8b191636219c58f415983ee0b2415385b30a322c8a09fca33037e0a9a04ec09d01362132082c8ff11da23dc46588f2813b056404e80410a961b442748e3c813b056404e40f98a2a23fc44c88f6813b010404d8019038a05f478b91cf02aa027408280f908ad03f60ad8caa81f3003428084e90415027638488c10435026e239804101f20274325809b03690276239804101fa03e41de91cf0c96039c4fe8a43013a283a07cc0f908e6010432591cf013628a407389f5013a281a07cc473075214c407c8219027e14640909152827f27dc09f8a0881f30ea429888c702da454c1fc81208137473c1f1817d069e03e40aa809b057103f60ee80fd01f2056c0bf84dd0375062e4a2892d0b4e25020a3c8110c5a187c49540418316051c02089fb11f206c436a8a2b07523ce439641b1831607ec51580410aaa29041da879b1dd605f40d886811e7629320fdc18b1496006450e80410845062e104818b0432145c0a380410a6a088c10285510f3a3bdc87788bd03f6280a111c51711ee0fbc477420983160ea410441f986a246e20c5c1470b92201428b8041031607e428b8535077615440be879b1dd60b540d88681078a27920d8c34f1165062e0a380410032108c4f982a711e1051e0a3864b141a27ec0208a410ca6062c51541478362192c28b818b028d06c63258517008214d48e981b10445082610c8041071614d428b833f0411088e5168a0f13fa194c521421b91e608164fa8673140d07ee4808a150e9a29220fcc4c9145106d68e791d301ce2cb458085a716650276133862d0b4e1ee415e8a268083010428b9019036a145404e86d50736292c0fc86bd03a507e68cf89e6836b145c5209019036a22f442041b5875213cc8e7864b01ce0df40e940ab8c3e170a020c0ab008223e404e8a4d0daa292c29a854d0f363bac2b78a40808301040acc3b50a960562020c0ab036a04242e48040838b23c40fb8a16837f28cc0fb8900836b14d40d8c54d0f363bac34390b9078a28a20acc34f00c102ae05581590317192c45e82c30fda3bdc0c58a4d13f607e4527418b85861fc439d87ed1dee08648e780e721de280c0da8a5a82b3192c0a3c6d5141e284c34382ec827f0af446040ab8c96010629a80411452214c503404184320ea401487f50eae010403dc5930b1501061c58f3080530b0c4488a0a80331d7401480190082146c03d814303ea28ca03dc13f003200a4020851712ba07d43ae88408033010428b851b00520b8c00c851503da01ec00f821913b2274466485f10156275a03dc0290082006428a81ed0a2e146c03d89d90452274200cc2e30316086401480410a2e146c0a3801902b20b741aa88950b3d05662a5815880330b8c02a8219003e00a4020851709e213bc1d289fb04ce303c39586870fde0b043108f5d237600620a3c54b077a07bc0a3418b805201048ca864b0a2e146c2a5814703de21040accc4d1089051e4ec8c4d13a101063ae814700823ee4014414788e601043c8875d12ae016c3c8860312be13fc30040d38f22016c301879b0f3a3bac3bc80d30e52269c4cf83651341034e4ad8ce312c501061718041043201ee325807a8083010417180d31192007a08ec38d198103ee1d480df9e86273a069c02900f61d7407d903e813b07dc515408b82b2028c0e1407b80520b8c3ae8f3d04320eec06f4041808214dc171807b003e230c02a407b8a96073c01487a103de01ec51983950466022c3f68ef703623b3c04e8d431456196c5b5408ba2ca16943b88a2c80f701040148537050a07bc0e78f3d0a9608cc171807b145a0e7c34f834b00620f02020c02900820b8c0b190cd21b10106020805f8a6e0a12020c35505c62f2402a402985c600a410c805f01161674020408b81a6146c045805f05c600a400f8845023a227c3a88ef11f3e2922069c2e30052015429885510f4e1d5c00f83ab111e03d4045805f13f2227c391405f802608a402f901901160b8c014801f00be015429885510f3a1e9c77b875701a6227c23640d3940627ec18089f48117448c009405f85c600a402a821900be007c06989d080bf0b8c014801f00be022c28b884113f6227c3a88ef11f3e2902045c2e30052015402f801f075614c4447855101ea1e9c3ab808b113e28a2045c2e30052007c1d58607111d017e014839f1d3e4184171805507620b6400983550a62017a020c2e30052015426b801e805300a402081470116062c88f89d8831708a4009408b8052004c0a39195139500a60098041005205740c5808b074e0d2c4ed81b90ea23bc476c816d037d06e689389ec811706e40098041232a08a4422808b21e628b2045c08b002506e60c58013008205743c181b9074e276c0e2851b212a27b20e2c3a7038a1d543bf86251962412a0dcc013008246543c18845090213740ae89f5146607ec3f2877f002646540dc41fba19646040fc865b20c62cc20e2d12714b503ee1ab82d9046a34fc62182a9004e03ec3e341b98a6e21142a940298052062e02085570025022e045879a825b0b642b240418a6a051c096818b14ea004c437879b1dd6010453b8781232a29c2020c3b7008229720c5c12d13f6145c00983af08361154340882513f904b60a381b9074a275c09689cb0596051c0c541b9838a0e9c00981b9149a449c3a88eeb0f02)))) (q (q (q (ReplayFast.packedGroup 6 0x3aa204fc01103ba016c1cd8e9f12fe231c00880e30766152c03083210542186441e409b80aa00442a5823309aa14bc00880e301a61532039c2bf12c9015600881dd12a6038c1d6805b03ba180c2a6879b1dd6214c84f86c2805300a44b240518ea603a454340298a620afa00fc34b00e5004602091190022007c4e58a3100520154053804104d601440818a2680ab21140ed401f8022192c5038a3100520a942878a270fe607143bf8a29108a0f3a008c011003e01544eb817d003e01544eb8011005201041d080fd0a3228f406b860b1e56284c1d38a4710923e7a02ac055003e192c50980290a961b3c523863703c1015600f8029038a28f43258a13111a291a00fc0110052007c07e851b00aa026c0838a14813701040148011003e03f47d582e880ab00a4008801f01fa0e2c020809b0a3214dc2a590fb00a9026e020826b00a2146451a89331ddd01563798a08803f00a400f80550a36071c02a85190052004400f81c5139a078c36f40558052007c02a86110242282a02ac0550052007c29a81bf0b9501560148611038a28d200fc04104d6192c00f88b700a2167200fc64b01350046008802900aa0e9c39c8a230082007c51e809f07da1c7c523401f873a035c305851d1e56007c3958893148d00460148055002203cc29b85cb0f3a3bdc3ff851902f503ce008802900aa01040798a2502720fb40fe8a1a827314dc1d3851b0dda075c073826b0832277a079c01100520154079873507d9048613d8a4881e700a4020826b073a216406b8ca3052200043154011805201540798011054a0fb2008c02900aa03cc28c813901ce004402040f3808203cc50c809f07da07f451a409f813e0102079c3a101ae182c79583ed03fa286c5de89e480ab06e44eb89c90242015400f853101e6167431d89d881e701044e1815301e50486020812113b20e3c0fd8635139907ee13580d71e42270a090c04104d6014445b809b8c22273a014c029013611cc6a1851900e9026e01481ef08e6350c4eb85350a32273c0908ce2805311cc0148a270c96281c43c8a28805311cc32585350052291c5098863147900a63258473013607ec01487fe83f7192c0fd81b88137192c04d81bf0a6a17420dfc535037d00c61a5803081df14cc0774223832a373210dc3410f65084e1cb8264841b147c24a40f386ae03ca105c53b235908260f58570840b07dc2d640d581aa0892071c1dd01c508060e5882082c70b8c0b1405585c6015200fc2e3003d07760c987908377187c14f40298fb63bac014409b8a9606ec04d81dd0f92289c51e864b03f728240f1c50f0c96092c50441dd838a28cc0f789d90c96071e50a8a5b1466152c1fa41c5a1fa01020dfc79b1dd600a43ac8a06813706e404d41bb80820b8c0dc8d4303c628cc0f789d88373192c10c4105820a291a0bbc6910161045e17382e50a9d03a63a9891a818f187c47b405d9dd63bc40f681c7059a0e441d7897d102633345ad9165022e1a0c342861b00ba03a40bb87110db21eac063820c836b27640f689008363275c0f688fe8317062c6c8827f1825062e72f85a11ced01060208187869e247a0a6c66508fe05343cc415983063c6a09fc5350e2904161d787a281bf459c3a840b5842622e2020c0df008202d479e8104816b02d406f8041139611cc5188a2701ce0ebc8228a2881bf04fc05a80df03de14dc07383a703ae3bc43cd875100320564490884682b300647028a18827f02d40738041003211cc79e81590a6e0e9c0eb8ef10ea204fc1c6857123fe0cfc4784159808211cc79e8158827f38144f940b5808202d479e813f020b04140bfc9cb1462056e0878a28827f010405a8f3d020a056409f81051e7215c20acc9d7139e232c4e2413f9402043c4fc40a7814e281a07ec537027e154a072c15b07d902d607280fd016a28c40818473144d040e28c81da81cb152c02087a1016a03f451884731a8628a42fd874f0182039207ec0fd016b11cc05a80df02b2280451e81031242291a0bec3f114b502d606f815908e614dc00c817d13ee27cc05a85ca82fb14dc43a87550efe172c4658a3481bf01044eb8159075201044e282cb003227241c583cb0ea23bac06f415b8846283a05ac38b074e1e6c3d38ef10eae3b6405a83ca82b307bc02089d70032026c2a587a1139e05561d48f430d661fd207ec041139501d603a8a290fe61dfc07e413f874e208a081c3a70f361e9c77887571db2320405ac16d016903f6299854c81cb37ac81f40b5874e01ec10081b913b5026e04d8a16813b05a40e5901c813707bc4e44075945228c478389ca8083026c04e80b50082027404d81090a9205fc81a807501ca03f4081904b0d0214d400c855309821e7477b89f502b2468c09f410381fa027404d810903ee172410d40fd80ea010404e809b021203948258019030e15240bf90350d02137424084cf080e14d40ee80e7239a17241d1818b0d861fb43f88ef70dd21ab43fe846f0c5a11ac49340e58082027404d8155021101d603a809b013a02d636a880480eb010404d809d003204240ee80e502b61374240854902fe133c03a810b192210fc05a888b1fa1039626e84810a9205fc26783bb01ca01d408180fc82b71374240854902fe133c81a85d303921a7c646843d0b0905562a4817f206a137424084cf03921a7c29584c717ea) (ReplayFast.packedGroup 6 0x11244e481c9004102060c3807580ca015c4788a230d76285a032c057144a015c032839b00be31944ef406580ae23c45118a17059e05ec02b8a171446010487e8a190a320a1a010c083004218642e1880713bd015e07481b90102015c032805f00ea0214225809b0a6a017c0c685550f3627bc77582d4813724a44ec408592ca0484480407592ca077429a805f025e01d40e480830df60084073861903c22922041c39905f63cda040c1a700c901d648089d9075e0662032c06500ae01d404d81431e721c2a03ac53500ae1da4519406580ae078c21183351465015e02b80650a6a14ac34f805f0102020c03a808514a606342aa879b1dd60b544f640858aaa1e6c3bc8eeb039214d402f8805090215245fa818d0a26039c16a843922ae279203ac06500ea0e6c02f8c65010a04144eb40858e1e270a041c08310b60d043438555148e1e6c3cf80f11dd61b9c32e866307fa1a6c0b086292191020e2aa879f0dce1e6c775805f06821a1c1fe869b1e76190408189e48103015c04080750a6a14ac34f89630aaa1e6c7758779010a257c24080b5039215245fa85130106256a05ac94d021e256a042c6871e76256a03ac0570a6a14ac34f85150aa21e6c47f877901f223ec240807511d207242a48bf50a2623dc041c0e70872455a03ac05f220601960408083010a01d4032810923a602d41d480c3067a051410287a3148d030e4a887ad12c502d68e9817e80cb01941d485550f4e1d5c385872d12a1019629a81391076019451840758102026c05a8a2d23a601d205ac5350aa21e6c7758a310ade28a2042c08121fa0774071809b12ad020e28a809b11e5020602f8041113a010487e81e30846078c29a8a270a320abc3cd879d1dd61de436e40578a6a015c0408769149d020602b8085025e4064041809b0a6a15443cf86e709961e743c287370f363bac42684451102259448080811465021602b90190106026c042895d0482293a042c083203214d42a8879b0f123bac778805f110211ec4b28a3308b6276405a82d5176e34b2041d01900be01040f180830752103430c8f290169020e020805f0106227451540838082017c440889d146501767758f431481015e04281e300ae0ef41d4809b0212145c28a91d3074a1e8c5204057810a078c02b8517108214544ae85550f361e743cf8eeb0e6e1e1426586e70105015e04285350aa21e6c3ce879f1dd61cdc3c284cb0dce045c02b805d010714d4426844500be020c52589e71cea0b540c689d0810704bc040c14f0a6a017c1a0821b0cca200c1f3814d035206ac34c85b50b1a11f40b6808101063d5416a86e31052276c3ad87650dc20e4416686d70be6030a02ec12f03c625744a8895f12c614d42a8879d0f0a1cdc3cd8eeb00be053402e894d127e253a02bc05f0212474c4e583af00ae08d44f04117810a04bc0f1853500be23cc46a800711da0e4447c879d0e9223ac419834105de05ca042c4230109026e1d4838b00be130409f840d0d020cec19e894f0c3246da042c0850a6a026c08b85170e56257442580658aaa1e6c3cf8eeb0f121b9c27883e507fa1a1c20f865d0cc6187430d861f097a01942b38fe4822f21340df81650a6a15443ce8785038a12d402f854b09da045c4ae89fb149a0d04166810313cd045e08b814f1b99045e29a85510f3e1b9c3ce87370f363bac25a89630472254422a83fd0cca1a6434b8391059a0d8c31e81170505071646a88f9106640220dfc39b00be09ac74f8ae28137255c04d8a2a810b017c42684b5038a0e6c020826b1e4a182c8e88cef010a41242fa867c816b279c05a89ee834f017c44e804082e71e7c265879b1dd60d3416a823502da069c12c40f18d0e1a646ab87d480bf017c0df80f1043206e450a405f83f6044c0eb81d301e206fc02f817303ba1a7c1da81c9141e152435c41d7837e282c44d8a1283a703c410c81bf00be14d450581fb0226074c0eb8553025e1e6c3ce8a13141a27c47758749068219940a7839122fe3d0a0fdc1bf01d223ba0f0c6f90fe60ff20b9c05f01e208640f083a9071605ca02fc1bf00be254c0f1c041002204ba02fc1bf12a6061c02f41e1837e281a02fc4b5037e017a0edcb050c3e2bfa0ebc1bf01e2086404d8a0c838f146c1c98661094e1aaa078c1bf1426444407841bfa2220b0a0dcc51b0a6a160a07fc66501fd032e1ce834b019600c416c90a5188608720bec9f311a2286a0bdc66f12a9054e1628230828b23a410289d6827301044ab4121866a098c1a08e0f05a1040e1a682350205041e7918032820715e473940f591ee03d447740fd80d60642079c14f145503a6239805480530044014821912aa02ae02a827d003100a600880ab0d4a146c01440d381ae182c1d08f2a8157034c29884b50022258c4ab823912b602ac30f8f3b01cb13c43f787f31eba1be43b184bc81a701540088965077a258c2a586d111820b5c10b409f8022152c119875d1391026e298886f0a2e199483c900880bf0394503405b82c6255202ac01100b607744af801100aa038c02f40558022077402a896f0136016c4b9853112ee172c3ce879b0ef23bac28c80d280ab03a404f805481d3004404d801303ba255400881dd12ae00440ee84230289034e1b289708137004402a809b013e07744a6409f8a96027c46381010766029e364806110ee)) (q (ReplayFast.packedGroup 6 0x2fb40814121820a0484212814c824304840f7c0210209048662a8105029a095c090835503de1d3407c41f38a761a1c8c341ef979202aa02fc3410d0e14ec02f41ed9f3a311a0f4c6870211079e7628eb30d1e3b1a0f1cded1bde1a3c6f341e18bf6213a0eec8f1019228620edc0c9146d024e29d86870686024a0ecc1e711d1033622185eb0199048608988150241075e1cb84b682a314840a88da90ffd074e05e8386809f0d341ee804f1d3d071e1dc8c7103be061440f40bf84e2476405f82b11e8a3d24136417b8eda05ea0e2c6610cca293a0dfc56d229906e61e89048836307647834197832e06c455b8ad2836317e42fb8ab0832f28f455a85fd15b503ce0798a1682ff1c740268efe825f0d4c18440e58c2e059407240c98192004a053c63702fd018603080a701f2338c3f68ef70ffe06c2030c061013d029e01180b480c3029c31b8011032e0ed401186c900c23a141a682c1025d06c62398116832f004c0118614832b06541118d59032e37c20ccc199159106a61c0826883332b2c5678a630afa2ae20bec17d22a5024e1d48092831b1b1c016866909021514293919d0d3e144c145868b08220882080c54509c214e2053c8c702020ed401180a6830f187c07c417f8d9e058474241638752123a012c68704161e3c79d401382c60484009817f138a151c01289f50a72280c89b816d0332061c8e989fc830f14ec3438236804b00944a8816302fe271409083a907160cf450081871d2e01ec1e387511dd63d0c4fc41879402058c0128951071623b40f888cf13f100960bf89c521ca0482009c12109ca05fc4e291d313f6058c0c38951029e27f429d816302fe27140908025002627d449b8a02830f13ac09041638352063436589f9035227d41d4812102fe2714500861f02c6233407390ad030d058e4f9812102fe27142a3869f073e0ee48e98c7102c609dc780418d93f206c4501812102fe27140c688ed08ea27dc74b89f1035227d42688a00836305fc4e28121031a23b474b81a913ea27cc293839f1eca280403d91af13f106360d489f5024205fc4e281b103e206320dac4d90ced06c609081a913ea27e450088cf059e0e247fe91790a4e46f20d5c53b105e42aa0d4c75d13e5069e2918492833305fc4e2812106820636872895082ff04840bf88ed140227e4399818788e227da0bfc477024105f63c7820a825b0d24096411588b2356c6c181151b6905ee4fb85f9147d05e61378a730bf22a7a0a5c7fb15390516500876d147904e648c86f5028a04e42fd814a82e70dfc000830882c71a7c1cf8c710772151c0e4852705b215ec2b985e90bda1a3485e8cc90a263e3c24583330672005c1a48244802300446034161802207fa011c01100450056008801481b3004406c414d802227020a5c01112910516008893c828700444ea413f8022258209cc011123904be0088abe824300444ff4117802228ea082c01111f9040e00889ea81f3004452240f1872623c2077c4e5095d03a627581c081cb24c40038dec81c73b042488ec681a71a8435181108197276c06489e2812b08541ce8f21012a4292061c369217502d60088a5881570044508409f802228ba04dc4b9006502360088a56810b0044510408397221d42012c02513f9006600c820881030204546865f15210206330887080eb0a4c039c65b0f4a1bfc758405b80b62b5c3308ac480b7197c3328ac680af07ac0768db880832a445378a8b10ce2a22014c54702f10086008840880331d4477888c4802711ec41a4011802600640fa801103de253401091d312bd00860108011002600640fa83bd0a9600a411940218022004c3a380188023004c00c81f7002201040a580568033008403a801901d2016c00980730b1e1932039c013011a020429a851b0d4a01ca02dc01300b607a404180850432027a042c08500b6090404d91d3141d026e8d187db1dd6474c1ed40858026016c382801303d20fcc8d140838026016c0b1864d011a020635291d30101016e4a981c700b5006603a80210026152c7dc823312ae006450b8083140e0fa41208a2c8107008403a80130a9608cc7dc8019142e14d428d8a31201e1d62040c241089501d60c3801100421a94020814b0896146c03a8a30804300840408a330226004c0f98965036a010444189ee8103004c01081f30102020c36d896312b6187c8e9853512be08e441e80e507f9020e089854b0082020c441808504d646543f140858082220c089814b100a27b44ee850f0c420f7c3f884f30dd203bc4f240838226010400981b10106227420b4083802607b408980410296274c16386210a1e1fc43e286490bb21fbc7ae8013107a22dc1d2841f20ba101c27483ff062902060108113002628c47dc80410296042424c8075913228a2032c71303b5017e1f287cd0f9e3bac3a4917f0d85008601080e90026061c04691d300af03e447d402181d223ca00cc0110156058a009c0210032004c02f91950a962f3c00f40558d3e0804065402180ae0154512802100be288c03a8a1700ca27240e484d502fa14143e888c680eb015c02a8403050d015602b8a2300ae008402f8055142e0ecc1cd807507d2287c46388ad07a901d602b89c900cb015c2bf8a1a80ab015c02f802100aa034c4f988cb1435008629a808100ea019428d86a500ae017c223895503ba) (ReplayFast.packedGroup 6 0x8202bc527004100f62928020805f119c01040018042141428584fd0276158c23880010d460e0c350869f005e1b2c02b8435008e166c09081c1038604f4109818319fe00f4404817702d2011414c819680af008434f850509fa158c238813f019e01fc02b885f0945033e010813f0a0a13f42b1812116d233e41bc869f06fe127c0678831065e060c0d68173037104fe010850509fa158c21081210382104c0678cf882431a7c02b403d99fe1dd2017c13b005e008428284fd0966158a017c0210a0a142c27e813b0ac600bc215803d08e211dc000869f06fe048467d813f0622314c0478cfd0aba020a09fc2ff095231ca090c3530d9500be09d8b69004204ec2388015007a309c0908bef05c61d7c0d2802f195e0bfc6828597027e33e410887210e4e3dfc78a83370f62050c63583230d1e34220a1c0590b720b4c04485db058e323a09fc0210a1611dc23880010d460e0c35084fd0d3e011c214859b095233f41b58291032d00f601083850a16141427e813b08e2005423b800107061a7c01e812117de07b40b2906b05321a7c0a14121984e067c5b4403d804204fc09d847100020e0c0a2855d0522008434f850b0a0a11c43c684350842005423b800107060de47ce81f7007a2f941f08fdb02a220140c8812100a234020a8c4cd203e133a0a2c69f0c26050e0418cfc827f008409d847708e213f4285813f0b522fbc2568006827f00041c183850a0a13f434f850b03da05948358299123233f209dc13b00421584275843309ca11c400a816516fa2ff40cf8c38827700842b084eb086610c423b84710b2a0054282837918722df405a81a5033e077c65f8bfd05fe1a9c1928d40824305c40f28bfe81d30ec477387c281b306b4093407d84b2098402591b080bf298453583930cc2017a014c4890e0d0046008802900ae1b2c271818301d2085c0568bf120b1015e1a786ca80531b24008c4e3005211dc813818304be058431b80108053138c0c180d900520d3c10c80e8805318dc06c90e5021a138c2a284710306069c10c802903820564191834b00fa185c0cc805b121a2af402b8a5e822f07340e580268207044c47f40778276004c03b88fe81f3138401040d7987a0dbc1ba86cb0bde080a06ac3a703a903060648a34816b076400a40ab893a442a042c08503e9029e671861f1e8102862b08020813f062c009401180223a1204ac095167a17ec57b40958bf217dc577408d947a2d242fe8af4810b074c2894083828a05ec0094061871a004a027c14f1391008e6f181a11d1900860278061004600840098083073a048405a809f011a03040c38085012a08541198f8302a5021601180d5014d020e027809f010a0cfc046804f00c2008c0c386cf01060084009810301420d4479a408382420214027809f027e08cc19e8121028603e40308023016a0084009804f013e1dbc23280830155030607c8061004602d40108013009e027c06080d702a2045a090c12100c3013c0f7402181f2013c04f8061010a008405a91ab01190186046804f03de013c04f802300c202d43548142809f013c081414d829a04fa0dbc2d90b9e08d42348cd7014a421477e412788662eca019c0331c3a1a4c7194113946207ac4eb40db8226036c5134125939e07ac5144123824a35640918d80824b049c0928d44836728c41638a06835f044c41b8204827704ec16682cf155d04ee09d8ace833b278416789ec82f302b400d414d88e20052099c10d021601c489b40db939a07ac47a40d585b20e74651826b01aa43441db80db0521030e1ca8012817b15142ad80e28177069c21585012119006e1a7801a80cb0dd411380c2805318248a0401b8152028c0998103035e06dc19d801b0a8a11c405d81df00523e841d180bd040a019470b40bda0f6039c03f80bd106e1baa05ed07b01ce23fc0a6820c817708744e1401b815204cc00d81e90065006e08190e5003502e60e681cb012d006e10e8133020606dc1a580bb0036069c2b185270179006e18f81af026602a4191821d036614048418491012e006c08680b9056502ee1a581b7026610d410e81030366156c2af849101760bac0ce8c0914d1006e5b3801a81770d2c10e8133036e02ec05ec0810c2e38e205dc31f06320c8c054821d026602ec8c78fc5056a006e72b801b1b6102ee34f80a9026606bc0db81b32106025c0e68513017602f415d860d03fa006e00d817912190876054813311d627b40ad81b7026602a447589ed059e384a10dca35148e118c52442198a8a408c2108ba6826704cc054820b8416270a10bc42109a5083e51589d103d623e2105c8eb03d62782099c1af020604cc2a381df077611c410588ea841b151c0ef83bb1f42051c73c420b93c6277411589e4840b2b3c48782c7157104ce099907a83530e0c0d441398be204e204ac357012903ce0798956825f0e5c097417d875205f20b9c37102e508060698864802f034c107400b802e002a0ffc00f0cf507f63848dc082a702ac0a1815301f10416794890481b30364082409b813637c20fdc60f146107de238813483eb0a8c289417982f221b452f417981d603b455e4035806a083432f851f06ba1e1c8a7414b82f2052a0eccff703b223ca0c8c06b1ff6064207bca1301ee275a0a6c2c51576411455e402180460082090c0610119008608281210042))) (q (q (ReplayFast.packedGroup 6 0x61c34380e2804305ec03f8e3c803f04fc05f8145003e061c0a8810913ae273c343861f0179007e09f801f0c6e05140868021028e03d403f8dc8804304fc00f8637028a0434010806301d618846db813f00c600843108145011605d2031c01f03b2008400f810f1415008609f801f030e04240a2810300c62d6c38d87f3004245b45824021827e061c0a28103003e018c5ad871b0fe6303c084401f827e008400f88f311fe030c3a8876b00263eac47540c3827e061c8b38108803f04fc06180c5059e00840878187021202fc06f8505209a01841c5801f14350316010815b0187291c09f8021030e229c0844017802e0702010c13f028a05d410b8021011707ac07683af215a04ec5134021827e02fc0a2810302a20084014816d002e07041a8820a804304fc0e880e7030e02fc0a28175020623cc0848021011623c40aa820b1f4e004a05fc17b027e01fc0a280c51c7902e6241849b0d1a171c21b40b782861e4a058c4a901de1214012c0251a1d01d603a89c8815b04fc67d80fc81573ddc289406f827e054c240806e815304fc05a40a3835e04fc47f821d0409009e0528099004d027607381ee812f0894109409180220532047c6470c3e091203ec485042101de084802d089501d60a7894c80cb19847a88e4907c9008609f801100410136241868c807b020c05840339bea066c70940318d0e39ea012c1ad002d0086081820f004a05d200bc13b00ca04fc00880ad002e01dc03e4017802e019409f804d015a028c21a8179037a1f646e38033017200f4010801120a20a52010c64f0156004406e80b70d961a7c02b807f0a25005e032804d015a028c21a8179037a1f641278033007a000400b80d9080e02440478213004214240b482f500621a2c03a407d81c208dc6bf4075a02618dc06b40658022064409f80ad04150136050803d827e064405681511c7a0044105403581423b52008c1510021006e40e8d290ad2006a008c03d013a04ec008401b8d1a01d2008c011007a02a488c80e0802300f4051804d007a02a400d80ad0022022c21a8035046e0e6403283d4806b0044045803d015a00f4054801b07ba050c6d190d71a520a5404b4011807a02b403e8011007a006c1ee81430eba185c6d1874121c603a2008c011007a02a400d83dd100a050c88c823903b6030c01a83c9029205b4113407d807a006c1ee80ad02861f0c3ae83990c2e42dc30984350b5d0136215803d869e0f7403f807d069e070c3ae804d038204f40b4849b02a6060401387c307320dc4555813f117a06441d8803d094a41ac0708f77017e18dc04f8139019501f603e843700223dac1a79059082603a204ac57b1f5d01f603e834f117a04fc3e180e90732441409d8094817702fc066409f821a18dc05d8118812b184c070809e80fb171c008834f0f86070c0e08399065a01f407c408d812a023207cc1bf0bc102ee05d811a8197032c75a407d8eba01f2065c115028d025e0708613032e23ac0658da0802303e408080110306025a00dc359003503e61a780f90306070205dcec90c3e1884505408b82e205742ab80bb06aa022c88c8355072e1f7a100c5690402184a05dc15d02e208a41a586cb01763c62124c6cb024109164e781e511ed090e514824183e223da11dc37507ad08e648080c9147d00061b88000846f032c475404b827a012c0134233828a178a118ca25029e293a0e2c1c5143a197c512422f83ca274a044cbd5011108b609f8fbe844f05440de422589020502111c6cb19920d6a110c659022104a602b812880f30ea403c421d858a24320ecc1eb140d01961b48064818b0764062421782ea187c08140cf859e0b14482409d815202b44754097885603640bc80b90146005c20380f9030e085c0108213037a033c04b85090a1609c422f809c82eb049447b4017815a005a031c45311fd00c607c801b037a00c45f84017830603e400b8421003605d40318e8881230c1484e406381f210840318e6901f2085c2108021012e084c28584d3003606f421580b901b22fc41958271043a024419340638b0e03e410b842109a610ac06c85b91bee018c7a2821d1e2a3a943e987af1d4618f42ed4175884210d407c8ea08123024484e401781f2108421a8ea1044203e410b84210042025c10984870a16142427d84d3030e10ac05c80d900361a2c00b82751d1208743e981750cfa035c1db8636844303e42108021012e084c243850b09a610ac05c80d900362fc4195827102ea087474440d9830e03e424080d90421087634a8ea6813f0a5404f4219a3c20c1a030c06118c100f601e81cd1e4d06c62d18f66805306c447b4021805200820dac1b50041085e10c8020817b02f401040bb81760082109c707004108468468020826704cc010417f82fe0082106c937004106360c680208203040401041a7834e0082077c0ef0041080e2e6802083fb14e401041f786f60082059c0b3004107d6110802083df233401041e98e3a00820eaceff0041074e89b8020805b00b401041a5a33600820d0c7030041067e37a8020833339bc0104191a1ca00820c5d0230041061e2a2802082f71564010417789b200820b8c4e700410586272802082b3137c01041538a4600820a8c4eb004105162a3802082871b1c010413f88ee008209dc471004104862b18020819f157c010407f8ab6) (ReplayFast.packedGroup 6 0x2d6c02c90ab1e1205b40738a0b0d0218645c689e4802b004413c8015011a050c520895b009a0a34521813b02b2011c0608da4811b00445a08b49136e00a4026828d1c26056406840158276004413c8015009a02340a18047018231b45d7818d1485023613c8b49011a184c0148e1481f308540974035810e00d204ec103002e03e204bc4410069000e04e800280df025c001401f803e01ba03bc13f00ed023e09f808e813f000c09f809e8233314400140c18182000a08ac21b0005036e06d8002822704fc0f6410f8246000a086c01f024d042e09f820a821304ac0014107833a000a082c13f0265040e0d98002820304fc3ee40ff824a000a07cc1fb0005021600f808481eb044c00140c98192000a079c13f03b9006600c800281e3007c0d340418082000a01dc13f007503b60b3800281d7082400140e9827e316a072c13f1805021e043800281c7007c40f40e1827e2ab206fc13f0f51037609f880481ab04fc08440d1827e112a067c22b0005031e00f81fc818b04fc0d140bf8bae000a05acc79000502ae08f8002815304fc82140a7827e33ea051c13f0d6d022e09f8eca8113007c61d407f827e2fda03cc10f000501ce62b800280cb2f8400140598e32000a029c01f031501360f28002809703b40014047827e0382022c13f021500d600f8512806307ac001402b83e2000a014c2cd0005005e167800280130b1c0014007803e0482002c13f003e3d4c0554003827e000c00281431202000c3ae813f000604ec47f88f70c3e23d429085f70022005407888f110f6019488988e8800b000c1d881a500061d7400f813f034e0014001c13f000623ca002c01101c9000e09f800702c204fc09d8009002a001447d834311fe000c165811c8007005c0018e13027e04ec00480150be20ef447f91790485005e09f800511f6000c47f80290636124401840038052000c01a813f0052001447d88ff05e6190c24884c4800704fc47f813b0026000c014801700120054002834300561904022804700961244680804d003e054c09d81a920d61ad480a404b8d02038a023c04703ce3b047a385a30bca0442023c3bd1ef23afc34790511d7901167bc8e8e805704fc09d8013000600a4004801506860ef47458cf900560d6c3b380a2805704fc09d8009002a23fc01483431d160b140098045051e091c1298d9f1cda35b401580590111011609d848d002a39743b98e9d085638cc6b6825d03360c846fc4029827e04ec0048015000a23ec2ec834300f1005e09f8009000a23ec1de85750ae600a42e385c5008a012c023835b0446332475d80171d81012e09d8009002a0d0c11f4045827e00a42e3813b0012005400288fb068608fc00f8153024204fc00f813b04a215a41d080290b36002400a800511f60d0c1de86af0bba10a41ad80bf01de14340a4815f0ece1c5c0e380a9019d00d609f813b11ea23fc0048015000a23ec75585fb00263acc1a183bd0d960e840fb865b0d3a04c43e64029803e054c1de8249003e04fc09d8009002a001447d834311fe23d40148491075207cc29d91530cb61fcc3fa871b0eae352c0688013074207dc2f8840b006a0ee478088f701ce10ec0b14035827e04144814029827e001447d813f0d3e04ec0048015068623fc1de88f5075207cc343853b22a601cc01a8d070fe21fd43748757020e034400983a104d621ac3788240800b007c240800508221a2c2664005800a066200bc13f027623d447f85f70c7e18f40538944800b0ef436591d3003e1a7c240815300120ef40cc80170a2607340149051000900a60ea817f03d2062403f4005827e04ec47a88ff000a17ec0018012802f007c09f8153077a002409d80b503321a7c2408015068623fc47a8511002e332404586b102d617b48f082190052063c0c484bb008a012c14c80130bf6031c7224029803e181480a8e1c802f12042f380c520a20882003c8f9001212340034009832204fc47f813b11ea002406e8012801304fc474800911fe23ac1a88fa7002e039c0b68028801304fc47f813b11ea23a4477857d11ed001e09f80df027600541a188ff077a02d43fb88e900a623bc475813f027600541a188ff00a6150c47a8fab0baa004c0708165000e0b2c8be80d51af6346c0b7800881bf007c09f83b903be474c0b6817d11f500d609f81470c6e00d475f40dda2fa23da067c13f11fe2424067863919c5036605083dc8093007c09f804908a2037206bc349036d03360a986fc8073058401c40cb80ae096a062c15323c5030e0088a26802f054400b40bf82a612a205ec16d0465027629f861f0e6608ac89e89cb013a281a04bca290ef61ba477b87f10c3e3d0c04b835d0f9628ca04bc69f027e1de43e081e100261ba43f8877b0e92111479d8f431e0e08ac1fe868106ba0d844e58a07021206440da81c9002a28ac3b38a1701e603fa045c1d503d205dc20084150cf6025a03fc415012d018e00f8153012a12746b7402185c600440b2861700c608c40e2802080c7018c4f38a3705c6071452685f70682185c1a6887d0c263a52031c667029e0b8c30b801102ca00866f280a11bd9007e09f808b00c623fc010801f00220514047807e80c704fc0108145003e024400882451f22187c031407f8d0e05ec05e406382f601fc031808b827e00840c3801f0122051411788fa80c7)) (q (ReplayFast.packedGroup 6 0x14007800d0005002e0018005001e002c006c0d90f2d002e001800b041a008430b81d3000a0d34192800d04aa016c6f2843103c500461c387d101c2038a006c617000a095402d80a11bc9002e001875d0016000c006834d0012270a006c00913a200140068ddb02b2000c4e489d30cca377c01186871bc10036004804e8017000c3ae800906822722002c0030eba064c0b28011027600042408153006a00440c98165000212040a9800b001a000c007813b0226001404f83b301750046004801101ba000c00681430292006c43e805e8037007400781930202006c0878033001e359200ec00d032607fa006c0030022050c0078193039206840e980710042059433d8161027600340008063008a05fc06680dd0fa20094343801c804b104c05c40218eba000a00fc613001e020c05f401d8c2600f200dc0a1002300440c980f102c900462ca8002801f00740078011003602940c98fa302820432007c01102b2006c00e8003001e008401240118012004400d89d1003a000c007802d00ee007c01089c9114a2762010c3970d11007e0018011003a006c007819307f600840b28397003d008600d801d0006064c1a98164803f0b64057836e803700240b08435001e00740018011085607a41a6813b005a21f43ae801b029601041a08e8c803b000c00780110326029c00e8161003e02b40108d0f003a003c175402186ee0dbc03680a8803b00240018011001e00b400e802100ee095402f40258012000c00889d1001e00b40c98024803b0024001801d00222744007802d032605640108025810201d46f24021800600740078376803b064c00180df018a00fc01d836e801f064c0078159003a029c00f8c730326003c0ac801d003e0094015800300423d9c2d581d68043003c0ac802e803b0024015800f02b200943278011000600c40108675004e00740ab82db0072022c07c86130051009e24081530132029408b80270d1604440698096804300940188f67001e06c445d856b1da618c40ac831b004100c6004800300560e5c0078159004a00440a180cb043e0144760402b8326003c0ac8003004a008c00f8481014a10ac108867b0219003e012802b0372003c0b0802f818e000a015c009001e058400180250762193c0088193016e0b6433a834720da0dbc07e80ad07f600740e5848500fa00e407c817304020124014c0ed02963682007c003004a193c011800f20da0dba007c003004a008c1cb83b10c9e00440c980fd001e01ac19483fb064a00740e5817310c22e240a1823a8047474401140258022000c0c98025076200a401580fd015a0fec0e582df069a0cc411e806703ae31a430b402b8052000c22e861700ae050c029402980220094014816102a61084029800308ba064c0a180dd07a2025404d8631045a023c250402982c200440c980fd07f610ac03e4025804a10840fa402580060ec4012874b0c2d00960ac8003033e050c2d18421005e19442ca867c8047185c876839b028604a2010c00913ae004609d802b0006074c01482e303260094052867b034208340108161085610d4175801100fa34a41e882070c66302443e834d004500ae0018029004a0d040d0820d027604d40108a3d02c221f41a680c91b31009609d8003041a00a40c981a100d203a4021802501ca0ed404480a303a603141a081c9004228f40b0842118a610d43e880c9006e0c846cc40258326000c0d080e90086029c0e980c500520b8c106813b004200940b080ef1e8a10d4694831a8047020c01140298276000c1da80291dc600aa014c9df0052000c0d0813503a608340c98161014a10ac33d80ef1a5221f441680f31b4100a60148003076a3b8c0148003034204d443e8003041a185c30980308053000c0d08135041a064c07480290c2600ac30b8031905a03cc0e28da68057000c0c981d3018a0ed404480a303ad00a600680030342277c1788104804b05840a980b1004a19e42418210802319ec04a80ee800700c4026813b00521a7c02e80d5000600ac02580930846141c1c48a23013a0044083404b8276017406a804b000501768e98029801200a44e540598902054c02c80b3063a0c5c0424059863e0c64042404b8056012a026c6cb01e1012e00b8506806304ec0188003944e28c4514806f000500c61a1802b006229341d4811900ba1d42018c02923a6035434380bd035500a600483430056275c08c80198ea23bac00ac00901f6275a008c0d70259002600c8011002a002402583af208a053409d80c280330044004803100f1004600a8009039e258c0088a3101ea006400989ed1f5603da00ac029002a016451840158012013401480b51de21d440258c9f0c32073c07b80151e5227b202cc04d0012073c01480f700961d0c3408c9f0c320b844f64029809a01e4004401589ee01ec41581090baa288a004c065002a002452340158022256a004c06500b2002402c8015009a1a9400985f91c2a04ec3094009809a00a40048ae11cea2aca02cc05912b60044032c08d145200541d386a500c9016600a86a5009a016451483a700cb04ec08a4059809a291c02c83b3009a2f7411a89e4802b292400a80c10022256c5238013009a01941018a0a81830234523801300b202347d589e480b301945054015802a0164046c1cf01fd016651480eb0ea23bac7788543199a) (q (ReplayFast.packedGroup 3 0x462000c001029900160048003000a001c09d80f5139a00544e787f1019e45f429f86e9138e004c378810a800f000c00489ca800b002400189cb00120014003861f139d001e00489d6800b002400283a90d821fc439d89d7000200244a680090752005c1e5835f1ee2018429e89c900aa271c03989ce800b0ea45eb875080070244000c005001e000c1d8800b000e0e640b08797032a000418b800d039206840c28010801b04ec00780050016001c00181610f2e065418b800107320ec4043838700fe02aa003c00b02a6000c1d88005001e06940068161000e06541e98001064a04ec043804700b2007c09b80dc801b) (ReplayFast.packedGroup 1 0x81910006002400080050d0204ec34380d5000e03fc06d80cf1386271c0c181f8800f000c00489cb001200641d4800513ae273c00b81bb0d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30545 : (runProg 6 (evenMask 217) (s30545,get4 s30545 0) p30545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3996,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1753 100),Z6238,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2768,(R Z7409 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z146,(R Z4272 u20 20),Z146,Z146⟩,⟨Z1114,Z5226,Z1114,Z1114⟩,⟨(R u109 Z2110 109),(R Z6450 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R Z7681 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z334,(R (R Z4766 u14 14) u78 78),Z334,Z334⟩,⟨Z1350,Z5536,Z1350,Z1350⟩,⟨(R u109 Z2318 109),(R Z6640 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨(R u91 Z546 91),Z4952,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1496 93),Z6034,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R (R Z6939 u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R (R Z5122 u14 14) u78 78),Z930,Z930⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6314 u80 80),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2796 63),(R Z7442 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z181,Z4370,Z181,Z181⟩,⟨Z1155,(R Z5287 u103 103),Z1155,Z1155⟩,⟨Z2177,(R Z6488 u88 88),Z2177,Z2177⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7776 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z364,Z4811,Z364,Z364⟩,⟨(R u91 Z1394 91),(R Z5621 u120 120),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3488⟩,⟨⟨Z577,(R Z5004 u103 103),Z577,Z577⟩,⟨(R u93 Z1535 93),Z6082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R Z7017 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u109 Z1917 109),Z6362,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2847,(R Z7477 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z247,(R Z4608 u120 120),Z247,Z247⟩,⟨Z1205,(R (R Z5336 u20 20) u120 120),Z1205,Z1205⟩,⟨Z2222,Z6534,Z2222,Z2222⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7829 u44 44) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),(R Z5821 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2397 45),(R Z6712 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3545⟩,⟨⟨(R Z616 u80 80),(R Z5047 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1612,Z6130,Z1612,Z1612⟩,⟨(R u49 Z2590 49),(R (R Z7111 u44 44) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R Z5195 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨(R u60 Z2959 60),Z7558,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4740,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5423 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2275,(R Z6576 u44 44),Z2275,Z2275⟩,Z3327⟩,⟨⟨(R Z506 u78 78),(R (R Z4916 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2478 104),(R (R Z6792 u64 64) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3637⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5077 u14 14) u20 20) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6186 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7246,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5106 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1783,Z6254,Z1783,Z1783⟩,⟨Z2779,(R Z7419 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4314,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1121,Z5238,Z1121,Z1121⟩,⟨(R u109 Z2122 109),(R Z6458 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u91 Z3041 91),(R Z7698 u44 44),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4776 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,Z5552,Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R Z6648 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3397⟩,⟨⟨(R u91 Z554 91),Z4961,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R (R (R Z4125 u14 14) u20 20) u78 78),Z35,Z35⟩,⟨Z934,(R (R (R Z5140 u14 14) u78 78) u103 103),Z934,Z934⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6326 u80 80),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2804 63),(R (R Z7452 u64 64) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u100 Z185 100),Z4444,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1173,(R Z5308 u120 120),Z1173,Z1173⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,⟨(R (R Z3180 u61 61) u64 64),Z7789,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4818 u103 103),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u91 Z1402 91),(R Z5648 u120 120),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2360 109),Z6681,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496⟩,⟨⟨(R Z588 u44 44),Z5010,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6092,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2556 113),Z7029,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1018,Z1018⟩,⟨Z1942,(R Z6376 u44 44),Z1942,Z1942⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7481 u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z263,(R (R Z4633 u103 103) u120 120),Z263,Z263⟩,⟨Z1215,(R Z5364 u20 20),Z1215,Z1215⟩,⟨Z2232,Z6546,Z2232,Z2232⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7835,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z459,(R Z4894 u120 120),Z459,Z459⟩,⟨(R u91 Z1441 91),(R (R Z5833 u103 103) u120 120),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2421 109),Z6727,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5060 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u64 64),Z6146,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2604 113),(R Z7169 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1050 29),(R (R Z5204 u20 20) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1998 u40 40),(R Z6422 u44 44),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2978,(R Z7598 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z302,(R (R Z4751 u14 14) u78 78),Z302,Z302⟩,⟨Z1323,(R Z5439 u120 120),Z1323,Z1323⟩,⟨(R u100 Z2283 100),Z6584,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3335⟩,⟨⟨(R Z510 u78 78),Z4922,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),(R Z6004 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩,⟨⟨Z784,(R (R (R Z5082 u14 14) u20 20) u78 78),Z784,Z784⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6198,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),Z7284,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),(R (R Z5110 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1799 100),Z6272,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2783 u120 120),(R (R Z7425 u80 80) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z173,Z4326,Z173,Z173⟩,⟨(R Z1142 u88 88),Z5245,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2154,(R Z6470 u88 88),Z2154,Z2154⟩,⟨(R u60 Z3056 60),(R Z7715 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4793 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R Z5562 u103 103) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3424⟩,⟨⟨Z560,(R Z4971 u103 103),Z560,Z560⟩,⟨(R u29 Z1505 29),Z6062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R (R Z6975 u44 44) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R (R (R Z5144 u14 14) u78 78) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6334 u80 80),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7460 u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z194,(R Z4522 u103 103),Z194,Z194⟩,⟨(R Z1195 u88 88),(R Z5318 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,Z6510,Z2187,Z2187⟩,⟨Z3197,(R Z7821 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u104 Z383 104),Z4831,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1408 91),(R Z5721 u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2383 45),Z6694,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨Z601,(R Z5030 u103 103),Z601,Z601⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6102,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2575,(R (R Z7070 u80 80) u88 88),Z2575,Z2575⟩,Z3794⟩⟩,⟨⟨⟨Z87,(R (R Z4166 u14 14) u78 78),Z87,Z87⟩,⟨Z1025,(R (R Z5178 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,⟨(R u113 Z2927 113),(R Z7486 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z270,(R Z4714 u120 120),Z270,Z270⟩,⟨(R Z1222 u20 20),(R Z5371 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7847 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z483,(R (R Z4906 u14 14) u78 78),Z483,Z483⟩,⟨(R u91 Z1447 91),Z5958,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6744,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3614⟩,⟨⟨Z729,(R (R Z5066 u14 14) u78 78),Z729,Z729⟩,⟨Z1639,Z6156,Z1639,Z1639⟩,⟨(R u113 Z2614 113),(R Z7200 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4224 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5211,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6430,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2990,(R Z7629 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z314,(R (R Z4755 u14 14) u78 78),Z314,Z314⟩,⟨Z1335,(R Z5477 u120 120),Z1335,Z1335⟩,⟨(R u45 Z2298 45),Z6592,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩,⟨⟨Z519,(R Z4929 u103 103),Z519,Z519⟩,⟨(R u93 Z1488 93),Z6012,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩,⟨⟨Z794,(R (R Z5088 u14 14) u78 78),Z794,Z794⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨Z2734,(R (R Z7300 u44 44) u80 80),Z2734,Z2734⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5118 u14 14) u78 78),Z922,Z922⟩,⟨(R u100 Z1847 100),(R Z6300 u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2787,(R (R Z7432 u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u100 Z177 100),(R Z4340 u103 103),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1146,(R Z5264 u120 120),Z1146,Z1146⟩,⟨(R Z2162 u44 44),(R Z6478 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7729 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z356,Z4804,Z356,Z356⟩,⟨(R u91 Z1390 91),Z5599,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩,⟨⟨Z568,Z4982,Z568,Z568⟩,⟨(R u93 Z1528 93),(R Z6074 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),(R Z6985 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4140 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5159 u14 14) u78 78),Z969,Z969⟩,⟨Z1871,(R (R Z6348 u64 64) u80 80),Z1871,Z1871⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7471 u44 44) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4540 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z5329 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨Z3207,(R Z7825 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z406,(R Z4855 u120 120),Z406,Z406⟩,⟨(R u91 Z1412 91),Z5738,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2393 45),Z6704,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3536⟩,⟨⟨(R Z612 u80 80),Z5037,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6118,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2579 49),(R Z7079 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4172 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1968,(R Z6400 u64 64),Z1968,Z1968⟩,⟨Z2942,(R Z7509 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z292,(R Z4735 u20 20),Z292,Z292⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5408 u20 20) u120 120),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2269,Z6564,Z2269,Z2269⟩,Z3319⟩,⟨⟨Z499,(R (R Z4912 u14 14) u78 78),Z499,Z499⟩,⟨Z1456,Z5974,Z1456,Z1456⟩,⟨(R u104 Z2466 104),(R (R Z6786 u44 44) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3620⟩,⟨⟨Z750,(R (R Z5071 u14 14) u78 78),Z750,Z750⟩,⟨(R Z1655 u80 80),Z6170,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R (R Z7237 u64 64) u88 88),Z2628,Z2628⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4254 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6442,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7669 u44 44) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z328,(R (R Z4761 u14 14) u78 78),Z328,Z328⟩,⟨Z1346,(R Z5499 u120 120),Z1346,Z1346⟩,⟨(R u109 Z2313 109),(R Z6632 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨Z539,(R Z4939 u20 20),Z539,Z539⟩,⟨(R u93 Z1492 93),Z6022,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6897,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3680⟩,⟨⟨(R Z798 u14 14),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R Z1735 u36 36),Z6228,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2749,(R Z7377 u44 44),Z2749,Z2749⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6242,Z1756,Z1756⟩,⟨Z2769,(R (R Z7410 u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z152,(R Z4280 u20 20),Z152,Z152⟩,⟨Z1117,(R Z5227 u103 103),Z1117,Z1117⟩,⟨(R u109 Z2115 109),(R Z6452 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7683 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z340,(R Z4768 u20 20),Z340,Z340⟩,⟨Z1351,Z5537,Z1351,Z1351⟩,⟨(R u109 Z2319 109),(R Z6642 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3378⟩,⟨⟨(R u91 Z548 91),Z4955,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1497 93),Z6038,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z6941 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4122 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R (R (R Z5123 u14 14) u78 78) u120 120),Z931,Z931⟩,⟨(R u100 Z1852 100),(R Z6316 u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2797,(R (R Z7443 u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u100 Z182 100),(R Z4406 u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1158,(R (R Z5288 u103 103) u120 120),Z1158,Z1158⟩,⟨Z2178,(R (R Z6490 u64 64) u88 88),Z2178,Z2178⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7777 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z365,Z4813,Z365,Z365⟩,⟨(R u91 Z1395 91),Z5623,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨Z579,Z5006,Z579,Z579⟩,⟨Z1553,Z6086,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z7019 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4156 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1920 u103 103),Z6366,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2853,(R (R Z7478 u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z250,Z4614,Z250,Z250⟩,⟨Z1209,(R Z5341 u20 20),Z1209,Z1209⟩,⟨Z2224,Z6536,Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7830 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4879 u103 103) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),(R Z5823 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6716 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3546⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5057 u14 14) u20 20) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1623,Z6134,Z1623,Z1623⟩,⟨(R u49 Z2591 49),(R Z7114 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4182 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R Z5197 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1994,Z6412,Z1994,Z1994⟩,⟨(R u60 Z2961 60),Z7559,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4742,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R u100 Z2277 100),Z6578,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3328⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4917 u14 14) u78 78) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1474 29),Z5994,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2484 u80 80),(R Z6805 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3639⟩,⟨⟨Z776,(R (R (R Z5079 u14 14) u20 20) u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6188 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7273 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R (R (R Z5107 u14 14) u78 78) u103 103),Z883,Z883⟩,⟨(R Z1786 u36 36),Z6256,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2780,(R Z7421 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4316,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1128,(R Z5239 u103 103),Z1128,Z1128⟩,⟨Z2133,(R Z6460 u88 88),Z2133,Z2133⟩,⟨(R u91 Z3045 91),(R Z7712 u44 44),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4784 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,(R Z5555 u120 120),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R (R Z6650 u44 44) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨(R u91 Z555 91),Z4964,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1501 29),Z6052,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R Z6952 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4126 u14 14) u20 20) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z5141 u14 14) u78 78),Z936,Z936⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6328 u80 80),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2805 63),(R (R Z7454 u44 44) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u100 Z186 100),Z4448,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1186,(R Z5313 u20 20),Z1186,Z1186⟩,⟨Z2184,Z6498,Z2184,Z2184⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7818 u44 44),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4822 u120 120),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u91 Z1404 91),(R Z5717 u103 103),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2361 109),(R Z6686 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨(R Z591 u44 44),(R Z5021 u103 103),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1567 29),Z6094,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R Z7033 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4161 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z5172 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1943,Z6378,Z1943,Z1943⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7482 u64 64) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z266,(R (R Z4636 u103 103) u120 120),Z266,Z266⟩,⟨Z1216,(R (R Z5365 u20 20) u103 103),Z1216,Z1216⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7844,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z462,(R Z4899 u120 120),Z462,Z462⟩,⟨(R u91 Z1442 91),(R Z5853 u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2435,(R Z6733 u80 80),Z2435,Z2435⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5062 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u64 64),Z6148,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2605 113),(R Z7181 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R Z5206 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1999 u40 40),(R Z6424 u44 44),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2979,Z7599,Z2979,Z2979⟩⟩,⟨⟨Z308,(R (R (R Z4752 u14 14) u20 20) u78 78),Z308,Z308⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R u100 Z2286 100),Z6586,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3337⟩,⟨⟨(R Z511 u78 78),Z4923,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1485 93),Z6006,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z6832 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3645⟩,⟨⟨Z785,(R (R (R Z5083 u14 14) u20 20) u78 78),Z785,Z785⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6200,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R (R Z5111 u14 14) u78 78) u120 120),Z908,Z908⟩,⟨(R Z1817 u103 103),Z6274,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2784 u120 120),(R (R (R Z7427 u44 44) u80 80) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u100 Z174 100),Z4334,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1143 u88 88),Z5259,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R Z6472 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3061 60),(R Z7716 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z353,(R (R Z4795 u20 20) u120 120),Z353,Z353⟩,⟨Z1359,Z5572,Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434⟩,⟨⟨Z565,Z4973,Z565,Z565⟩,⟨(R u29 Z1507 29),Z6064,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z6977 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4134 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z5146 u14 14) u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6336 u80 80),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7468 u44 44) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4524 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R (R Z5319 u20 20) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,⟨Z3198,(R (R Z7822 u44 44) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u104 Z386 104),Z4836,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1409 91),(R Z5726 u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2384 45),Z6696,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3506⟩,⟨⟨Z605,(R Z5031 u103 103),Z605,Z605⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R (R Z7075 u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4167 u14 14) u78 78),Z88,Z88⟩,⟨Z1029,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1029,Z1029⟩,⟨(R u104 Z1962 104),Z6390,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2928 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z276,(R Z4716 u120 120),Z276,Z276⟩,⟨(R Z1224 u20 20),(R Z5388 u20 20),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2239,Z6558,Z2239,Z2239⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7848 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z488,(R (R Z4907 u14 14) u78 78),Z488,Z488⟩,⟨Z1450,Z5962,Z1450,Z1450⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6757 u44 44),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3615⟩,⟨⟨Z746,(R (R Z5067 u14 14) u78 78),Z746,Z746⟩,⟨Z1645,Z6158,Z1645,Z1645⟩,⟨(R u113 Z2615 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4228,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5213,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6434,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2991,(R (R Z7636 u44 44) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z317,(R (R Z4757 u14 14) u78 78),Z317,Z317⟩,⟨Z1342,(R Z5482 u103 103),Z1342,Z1342⟩,⟨(R u45 Z2299 45),Z6596,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨Z525,Z4931,Z525,Z525⟩,⟨(R u93 Z1489 93),Z6014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩,⟨⟨Z795,(R (R Z5089 u14 14) u78 78),Z795,Z795⟩,⟨Z1729,Z6212,Z1729,Z1729⟩,⟨Z2738,(R (R Z7306 u64 64) u80 80),Z2738,Z2738⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,(R (R (R Z5119 u14 14) u78 78) u103 103),Z923,Z923⟩,⟨(R u100 Z1848 100),(R (R Z6302 u80 80) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2789 63),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z178,(R Z4354 u120 120),Z178,Z178⟩,⟨(R Z1147 u88 88),Z5278,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2171,(R Z6482 u88 88),Z2171,Z2171⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7731 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z358,(R Z4805 u103 103),Z358,Z358⟩,⟨(R u91 Z1391 91),(R Z5600 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2332 45),Z6666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩,⟨⟨Z570,(R Z4983 u103 103),Z570,Z570⟩,⟨(R u93 Z1530 93),(R Z6076 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z6994 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4145 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),(R (R Z5160 u14 14) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 Z1873 45),Z6350,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7472 u44 44) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4548,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R Z5331 u20 20),Z1200,Z1200⟩,⟨(R Z2210 u44 44),Z6524,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3208,(R (R Z7826 u44 44) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z408 1),(R Z4868 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R Z5743 u120 120),Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6706 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3540⟩,⟨⟨(R Z613 u80 80),Z5042,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z7080 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4173 u14 14) u78 78) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5188 u14 14) u78 78) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1969,(R Z6402 u88 88),Z1969,Z1969⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩,⟨⟨(R Z294 u78 78),Z4736,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z5413 u20 20) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2270 100),(R Z6566 u64 64),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3320⟩,⟨⟨Z500,(R (R (R Z4913 u14 14) u78 78) u103 103),Z500,Z500⟩,⟨(R Z1465 u124 124),Z5978,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u104 Z2469 104),(R Z6788 u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3632⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5073 u14 14) u20 20) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6172,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7241 u44 44),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4256 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z5218 u120 120),Z1107,Z1107⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),(R (R Z7671 u44 44) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z329,(R (R Z4762 u14 14) u78 78),Z329,Z329⟩,⟨Z1347,Z5516,Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z6634 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R u91 Z541 91),(R Z4941 u20 20),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1493 93),(R Z6026 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z6902 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5095 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1736 u36 36),(R Z6230 u64 64),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2750,Z7390,Z2750,Z2750⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5102 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,⟨Z2770,(R (R Z7411 u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z162 u20 20),(R Z4306 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,Z5230,Z1118,Z1118⟩,⟨(R u109 Z2116 109),(R Z6454 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7684 u64 64) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z343,Z4770,Z343,Z343⟩,⟨Z1352,(R Z5538 u120 120),Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R Z6644 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3385⟩,⟨⟨(R u91 Z550 91),Z4957,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1498 93),(R Z6042 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R Z6942 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4123 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R Z5125 u14 14) u78 78),Z932,Z932⟩,⟨(R u100 Z1853 100),(R (R Z6322 u44 44) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2801 63),(R Z7449 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4408 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨Z2180,(R (R Z6492 u64 64) u88 88),Z2180,Z2180⟩,⟨Z3158,(R Z7778 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z367,Z4815,Z367,Z367⟩,⟨(R u91 Z1396 91),(R (R Z5628 u103 103) u120 120),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨Z582,Z5007,Z582,Z582⟩,⟨(R u29 Z1555 29),Z6088,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R (R (R Z5167 u14 14) u78 78) u103 103),Z985,Z985⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R Z2862 u64 64),(R Z7479 u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z257,Z4616,Z257,Z257⟩,⟨Z1210,(R Z5345 u20 20),Z1210,Z1210⟩,⟨Z2225,(R Z6542 u44 44),Z2225,Z2225⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7831 u44 44) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4881 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1434 u20 20) u27 27),(R (R Z5824 u103 103) u120 120),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u109 Z2409 109),(R Z6724 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3547⟩,⟨⟨Z618,(R (R Z5058 u14 14) u78 78),Z618,Z618⟩,⟨Z1627,Z6136,Z1627,Z1627⟩,⟨(R u113 Z2602 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4184 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5200 u20 20) u103 103),Z1042,Z1042⟩,⟨Z1995,Z6414,Z1995,Z1995⟩,⟨(R u60 Z2962 60),(R Z7565 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4743 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨(R u100 Z2279 100),Z6580,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3331⟩,⟨⟨(R Z508 u78 78),(R (R Z4919 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1475 29),Z5996,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2490 49),(R (R Z6822 u44 44) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨Z782,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z782,Z782⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7275 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R (R Z5108 u14 14) u78 78),Z901,Z901⟩,⟨(R Z1788 u36 36),Z6258,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2781 u120 120),(R (R Z7422 u64 64) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4318,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1139,Z5240,Z1139,Z1139⟩,⟨Z2136,(R (R Z6466 u44 44) u88 88),Z2136,Z2136⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7713 u44 44),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4785 u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R Z5560 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R (R Z6652 u44 44) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨(R u91 Z557 91),Z4968,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1502 29),(R Z6054 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6956,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4128 u14 14) u20 20) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R Z5142 u14 14) u78 78),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u100 Z1858 100),(R Z6330 u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2807 63),(R Z7457 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4454 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1190,(R Z5314 u20 20),Z1190,Z1190⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7819 u44 44),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z379 u40 40),Z4824,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u91 Z1406 91),Z5719,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2363 109),Z6690,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3500⟩,⟨⟨Z593,Z5023,Z593,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6096,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),(R Z7035 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1023,Z1023⟩,⟨(R Z1948 u40 40),Z6382,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2893,(R Z7484 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z268 u14 14),(R Z4644 u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1217,(R Z5368 u20 20),Z1217,Z1217⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7845 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z469,(R (R Z4904 u14 14) u78 78),Z469,Z469⟩,⟨(R u91 Z1444 91),Z5954,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6741 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5064 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u64 64),Z6150,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7195 u44 44) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4212,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5208,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2001 u40 40),Z6426,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2982,(R Z7612 u44 44),Z2982,Z2982⟩⟩,⟨⟨Z309,(R (R Z4753 u14 14) u78 78),Z309,Z309⟩,⟨Z1330,Z5459,Z1330,Z1330⟩,⟨(R Z2291 u124 124),Z6588,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3339⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨(R u93 Z1486 93),Z6008,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R Z6863 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨Z786,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),Z786,Z786⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6206 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7291 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4050 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,(R (R Z5113 u14 14) u78 78),Z920,Z920⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6278,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2785,(R (R Z7429 u80 80) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z175,Z4336,Z175,Z175⟩,⟨(R Z1144 u88 88),(R Z5260 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6474 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3067 60),Z7724,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z354,Z4799,Z354,Z354⟩,⟨(R u91 Z1388 91),(R Z5573 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,Z3460⟩,⟨⟨Z566,Z4974,Z566,Z566⟩,⟨(R u29 Z1509 29),Z6066,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z6978 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4136 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6341 u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7469 u44 44) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z5323 u20 20) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨Z3199,(R Z7823 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u104 Z392 104),(R Z4851 u103 103),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1410 91),(R Z5727 u103 103),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6698 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3527⟩,⟨⟨Z607,(R (R Z5032 u103 103) u120 120),Z607,Z607⟩,⟨(R u93 Z1582 93),(R Z6110 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z7077 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4168 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1030,(R (R Z5181 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u104 Z1963 104),Z6394,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2933 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z285,(R (R Z4733 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1226 u20 20),(R (R (R Z5393 u20 20) u103 103) u120 120),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2240,Z6560,Z2240,Z2240⟩,⟨Z3317,(R Z7851 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z489,(R (R Z4908 u14 14) u78 78),Z489,Z489⟩,⟨Z1451,Z5966,Z1451,Z1451⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6772 u44 44),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3618⟩,⟨⟨Z747,(R (R Z5068 u14 14) u78 78),Z747,Z747⟩,⟨(R (R Z1653 u80 80) u88 88),Z6162,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z7210,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4240 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),Z5215,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z2071 104),Z6436,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2992,(R (R Z7667 u44 44) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z320,(R (R Z4759 u14 14) u78 78),Z320,Z320⟩,⟨Z1343,(R (R Z5484 u103 103) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2303 45),(R Z6600 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3353⟩,⟨⟨(R Z533 u27 27),Z4932,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1490 93),Z6016,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z6886 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨Z796,(R (R Z5091 u14 14) u78 78),Z796,Z796⟩,⟨Z1730,Z6214,Z1730,Z1730⟩,⟨Z2747,(R (R Z7336 u44 44) u88 88),Z2747,Z2747⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5120 u14 14) u78 78),Z926,Z926⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6304 u80 80) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2792 63),(R (R Z7437 u44 44) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z179,(R Z4356 u120 120),Z179,Z179⟩,⟨Z1148,(R Z5281 u120 120),Z1148,Z1148⟩,⟨Z2172,(R Z6484 u88 88),Z2172,Z2172⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7748 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z359,Z4808,Z359,Z359⟩,⟨(R u91 Z1392 91),Z5603,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2334 45),Z6668,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨Z573,Z4986,Z573,Z573⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z7002 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4146 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u109 Z1905 109),(R Z6354 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2841,(R (R (R Z7473 u44 44) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z239 65),(R Z4592 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,(R (R Z5332 u20 20) u103 103),Z1203,Z1203⟩,⟨(R Z2212 u44 44),Z6528,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3209,(R Z7827 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),Z4871,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5794 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R Z6708 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3542⟩,⟨⟨(R Z614 u80 80),(R Z5043 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,(R Z6122 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R Z5193 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R Z6404 u88 88),Z1975,Z1975⟩,⟨(R u60 Z2950 60),(R Z7546 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4737,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1287 93),Z5418,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2272,(R Z6568 u64 64),Z2272,Z2272⟩,Z3321⟩,⟨⟨Z501,(R (R Z4914 u14 14) u78 78),Z501,Z501⟩,⟨(R u29 Z1468 29),(R Z5982 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2472 104),(R Z6789 u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3633⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5074 u14 14) u20 20) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6178,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u100 Z2664 100),Z7243,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3874⟩⟩,⟨⟨⟨Z139,(R Z4260 u20 20),Z139,Z139⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u45 Z2089 45),(R Z6446 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2996 u124 124),(R Z7679 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z331,(R (R Z4763 u14 14) u78 78),Z331,Z331⟩,⟨Z1348,Z5533,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R Z6636 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R u91 Z544 91),(R (R Z4944 u20 20) u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1494 93),(R Z6028 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z6910 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5096 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z6232 u64 64),Z1737,Z1737⟩,⟨Z2754,(R (R Z7399 u80 80) u88 88),Z2754,Z2754⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4008,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5104 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z6246 u88 88),Z1765,Z1765⟩,⟨Z2778,(R Z7418 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z163 u36 36),(R Z4308 u20 20),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1119,(R Z5231 u120 120),Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z6456 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7686 u64 64) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z347,Z4773,Z347,Z347⟩,⟨Z1353,(R Z5551 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z6646 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩,⟨⟨Z551,(R Z4958 u103 103),Z551,Z551⟩,⟨(R u93 Z1499 93),Z6046,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6944 u80 80),Z2522,Z2522⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4124 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R (R Z5139 u14 14) u78 78),Z933,Z933⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z6324 u44 44) u80 80),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2802 63),(R Z7451 u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z184,Z4416,Z184,Z184⟩,⟨Z1172,(R Z5303 u120 120),Z1172,Z1172⟩,⟨Z2182,Z6494,Z2182,Z2182⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7779 u44 44),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z370,Z4817,Z370,Z370⟩,⟨(R u91 Z1401 91),Z5638,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨(R Z587 u44 44),(R Z5008 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1556 29),Z6090,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),Z7028,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1017,Z1017⟩,⟨Z1931,(R Z6374 u44 44),Z1931,Z1931⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7480 u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z259,(R Z4628 u103 103),Z259,Z259⟩,⟨Z1211,(R Z5350 u20 20),Z1211,Z1211⟩,⟨Z2229,(R Z6544 u44 44),Z2229,Z2229⟩,⟨Z3306,(R (R Z7832 u44 44) u64 64),Z3306,Z3306⟩⟩,⟨⟨Z455,Z4887,Z455,Z455⟩,⟨(R u91 Z1440 91),(R (R Z5828 u103 103) u120 120),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2412 109),Z6726,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3550⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5059 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1628 u64 64),(R Z6142 u44 44),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4194,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z5201 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1996,Z6416,Z1996,Z1996⟩,⟨Z2965,(R (R Z7577 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4747 u120 120),Z300,Z300⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2281,Z6582,Z2281,Z2281⟩,Z3333⟩,⟨⟨Z509,(R Z4921 u20 20),Z509,Z509⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6002 u44 44),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2505 49),(R Z6824 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩,⟨⟨Z783,(R (R (R Z5081 u14 14) u20 20) u78 78),Z783,Z783⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7282 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R (R Z5109 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1789 u36 36),Z6270,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2782 u120 120),(R (R Z7423 u80 80) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4319,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨Z2145,(R (R Z6468 u44 44) u88 88),Z2145,Z2145⟩,⟨(R u60 Z3054 60),(R Z7714 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4788 u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,(R Z5561 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3422⟩,⟨⟨(R u91 Z558 91),Z4970,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1504 29),Z6058,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R Z6964 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4130 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z958 u20 20) u27 27),(R (R Z5143 u14 14) u78 78),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u100 Z1859 100),(R Z6332 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2810,(R Z7459 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z188,Z4520,Z188,Z188⟩,⟨Z1193,(R Z5316 u20 20),Z1193,Z1193⟩,⟨Z2186,(R Z6508 u44 44),Z2186,Z2186⟩,⟨Z3195,(R Z7820 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z380,(R Z4830 u103 103),Z380,Z380⟩,⟨(R u91 Z1407 91),Z5720,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2382,Z6692,Z2382,Z2382⟩,Z3501⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6098 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2574,(R Z7069 u80 80),Z2574,Z2574⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4164 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R (R Z5176 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u104 Z1953 104),Z6384,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2921 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4694 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1221,(R (R Z5369 u20 20) u120 120),Z1221,Z1221⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨(R (R Z3314 u120 120) u127 127),Z7846,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z475,(R (R (R Z4905 u14 14) u20 20) u78 78),Z475,Z475⟩,⟨(R u91 Z1445 91),Z5956,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6743,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3613⟩,⟨⟨Z724,(R (R (R Z5065 u14 14) u78 78) u103 103),Z724,Z724⟩,⟨(R Z1632 u64 64),Z6154,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2613 113),(R Z7199 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5209,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2002 u40 40),Z6428,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2989,Z7625,Z2989,Z2989⟩⟩,⟨⟨Z310,(R (R Z4754 u14 14) u78 78),Z310,Z310⟩,⟨Z1333,(R Z5473 u103 103),Z1333,Z1333⟩,⟨(R u45 Z2297 45),Z6590,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3341⟩,⟨⟨Z513,Z4928,Z513,Z513⟩,⟨(R u93 Z1487 93),Z6010,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩,⟨⟨Z787,(R (R (R Z5086 u14 14) u20 20) u78 78),Z787,Z787⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6208 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R Z7292 u64 64),Z2731,Z2731⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4052 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R (R Z5116 u14 14) u78 78),Z921,Z921⟩,⟨(R u100 Z1846 100),(R Z6294 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2786 u120 120),(R (R Z7430 u80 80) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4338 u103 103),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1145 u88 88),Z5263,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2160 u44 44),(R Z6476 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7725,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z355,Z4802,Z355,Z355⟩,⟨(R u91 Z1389 91),(R Z5577 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2330 45),Z6662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨Z567,(R Z4975 u120 120),Z567,Z567⟩,⟨(R u93 Z1527 93),Z6068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R Z6979 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4138 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,(R (R Z5158 u14 14) u78 78),Z968,Z968⟩,⟨(R u100 Z1868 100),(R (R Z6346 u64 64) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7470 u44 44) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4538 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z5325 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2203,Z6518,Z2203,Z2203⟩,⟨Z3205,(R Z7824 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4853,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1411 91),(R (R Z5728 u103 103) u120 120),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2386 45),(R Z6700 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨Z611,(R Z5034 u103 103),Z611,Z611⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6114,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2578 49),(R Z7078 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4170 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1031,Z1031⟩,⟨(R u104 Z1966 104),(R Z6398 u64 64),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2939 113),(R (R Z7505 u44 44) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z289,Z4734,Z289,Z289⟩,⟨(R Z1227 u20 20),(R Z5401 u20 20),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z495,(R (R Z4910 u14 14) u78 78),Z495,Z495⟩,⟨Z1453,(R Z5970 u80 80),Z1453,Z1453⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z6781 u80 80) u88 88),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z748,(R (R (R Z5069 u14 14) u78 78) u120 120),Z748,Z748⟩,⟨(R Z1654 u88 88),(R Z6166 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),(R Z7214 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z5216,Z1091,Z1091⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6440,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2993 u124 124),(R (R Z7668 u44 44) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z323,(R (R (R Z4760 u14 14) u78 78) u103 103),Z323,Z323⟩,⟨Z1344,(R Z5486 u103 103),Z1344,Z1344⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6630 u44 44),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3355⟩,⟨⟨(R Z536 u27 27),(R Z4933 u120 120),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1491 93),Z6018,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6896,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3677⟩,⟨⟨Z797,(R (R Z5093 u14 14) u78 78),Z797,Z797⟩,⟨(R Z1734 u36 36),Z6218,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2748,(R Z7363 u44 44),Z2748,Z2748⟩,(R (R Z3977 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R Z5121 u14 14) u78 78),Z928,Z928⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6310 u80 80),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2795 63),(R Z7439 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u100 Z180 100),Z4362,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1154,Z5283,Z1154,Z1154⟩,⟨Z2176,(R Z6486 u88 88),Z2176,Z2176⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7761,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z361,(R Z4809 u120 120),Z361,Z361⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2335 45),(R Z6672 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3471⟩,⟨⟨Z576,Z5003,Z576,Z576⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),(R Z7016 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4148 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R (R Z5163 u14 14) u78 78),Z972,Z972⟩,⟨(R u109 Z1906 109),Z6358,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2844,(R Z7475 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z244,(R Z4606 u120 120),Z244,Z244⟩,⟨Z1204,(R Z5335 u20 20),Z1204,Z1204⟩,⟨Z2219,(R Z6532 u64 64),Z2219,Z2219⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7828 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4872 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R (R Z5819 u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6710 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3543⟩,⟨⟨Z615,Z5045,Z615,Z615⟩,⟨Z1611,Z6126,Z1611,Z1611⟩,⟨(R u49 Z2589 49),(R Z7106 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,(R Z5194 u20 20),Z1039,Z1039⟩,⟨Z1989,Z6408,Z1989,Z1989⟩,⟨(R u60 Z2958 60),(R Z7547 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z296,Z4738,Z296,Z296⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5422,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u100 Z2273 100),(R Z6574 u44 44),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3325⟩,⟨⟨Z505,(R (R Z4915 u14 14) u78 78),Z505,Z505⟩,⟨(R u29 Z1470 29),Z5986,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u104 Z2475 104),(R Z6791 u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3635⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5075 u14 14) u20 20) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6184,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u100 Z2670 100),Z7245,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4262 u20 20),Z141,Z141⟩,⟨Z1111,Z5224,Z1111,Z1111⟩,⟨(R u45 Z2090 45),(R Z6448 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),(R Z7680 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z332,(R (R (R Z4764 u14 14) u78 78) u120 120),Z332,Z332⟩,⟨Z1349,(R Z5534 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R Z6638 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨Z545,(R Z4946 u20 20),Z545,Z545⟩,⟨(R u93 Z1495 93),Z6030,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5097 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1749 100),(R Z6236 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2757,(R Z7406 u80 80),Z2757,Z2757⟩,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30545 ok30545)
