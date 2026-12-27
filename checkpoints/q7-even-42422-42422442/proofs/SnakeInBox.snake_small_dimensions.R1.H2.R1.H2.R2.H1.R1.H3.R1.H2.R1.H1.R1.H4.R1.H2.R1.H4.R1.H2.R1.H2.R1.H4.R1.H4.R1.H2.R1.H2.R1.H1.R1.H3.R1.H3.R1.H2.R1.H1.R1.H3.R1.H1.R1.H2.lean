import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 90169349013516) (lf 57349)) (node (lf 10268893333) (lf 918834384642424867) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 7822194193255813709854) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 16845471756) (lf 17248821457) (lf 17248821457))) (node (node (lf 7305658333200028598407) (lf 3440987) (lf 13153894448) (lf 7305658333200028598407)) (node (lf 12282355879) (lf 7822122127965194256400) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 864790096044884012) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266056) (lf 10403102742) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7527046280383705464964) (lf 711647910458277904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 7895909108658213191704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256791060552) (lf 7896125293534955274286) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1103514964915290292) (lf 91269867372582) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 918841536971112478) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 9371954879332323426328) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430150809) (lf 109964048269376) (lf 14430150809) (lf 14430150809)) (node (lf 2105537) (lf 1062958374113345606) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597575) (lf 3211577) (lf 101164599672846) (lf 1597575)) (node (lf 1279038238836817932) (lf 13423108168) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047702584) (lf 900818892124389406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1130533258238197772) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3211625) (lf 13154189380) (lf 110510650499205)) (node (lf 101166211170440) (lf 7527046280379342618640) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399365) (lf 8265006130714777223212) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1071941933532561430) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 954870333050617872) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 7084324427007554584600) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 963870387895713846) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 1107976778201088038) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822122132367603810436) (lf 900814494413422636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515701) (lf 7895981168451274506268) (lf 1515701) (lf 1515701)) (node (lf 1558297153620230170) (lf 9371909865326282195008) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3358983) (lf 129752774836328) (lf 3358983) (lf 3358983)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 135249863294996) (lf 9463472261)) (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 7527136360068471586846) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1130504671069667342) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3178869) (lf 17181573200) (lf 1155085)) (node (lf 59926403964941) (lf 954862086713409552) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9371900847131911159852) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 16845930564) (lf 17114718383) (lf 17114718383))) (node (node (lf 26939175837705) (lf 13087473688) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 819754098428919832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804037) (lf 1008918478797406284) (lf 14832804037) (lf 14832804037)) (node (lf 17249001657) (lf 138005084799024) (lf 17249001657) (lf 17249001657))) (node (node (lf 87421443301523) (lf 900815587817930787) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 918833290499686428) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 81372987424776) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 11006246948) (lf 2617368583)) (node (lf 12148121765) (lf 5829855753602429288464) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 117658348077086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 10403086356) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 3416479) (lf 1153035864956862502) (lf 112709673787531)) (node (lf 26941189349415) (lf 7822320286348798918672) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301325) (lf 7822239238048180518958) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662547) (lf 2097403) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 7822284261949826400280) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 8265006136212335362102) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563640414) (lf 1130517868833275972) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7895918115861830975622) (lf 112162266251331) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 738675560167014408) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 140746615554056) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 108861046964236) (lf 548871)) (node (lf 12416393365) (lf 1008913531129298998) (lf 12416393365) (lf 12416393365)) (node (lf 12953575607) (lf 810743601041883166) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 85221546786828) (lf 876647) (lf 876647))) (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 16375513136) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 810734804009205776) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 963869287847215148) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 1130494776001740822) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 878296495001272336) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 6420178589958019465240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206733) (lf 117659421818926) (lf 15101206733) (lf 15101206733)) (node (lf 69826975162455) (lf 1130511269750145062) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99516339626131) (lf 963877533244899358) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 6715326497336932417564) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761433) (lf 7822338327135587500096) (lf 1761433) (lf 1761433)) (node (lf 3187075) (lf 1098987171132375110) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 135249460641806) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 1144024269602144328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 963869286907691038) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1130537656284774412) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3342697) (lf 135253084520516) (lf 110511187435657)) (node (lf 3154485291) (lf 810743600102359056) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 7822320301741961707564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676941) (lf 11006148635) (lf 15906676941) (lf 15906676941))) (node (node (lf 711647915559436422) (lf 711652308504789016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 7895981166252251250712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 918839889180065856) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 107762541953072) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 918841537910636588) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 6715398554930970476572) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 7896125307828606435400) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 134150821412968) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 107762206408726) (lf 10000375941)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 8265006123018195828766) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130512367651176462) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3162487) (lf 2097256) (lf 42333143932939)) (node (lf 59926403915789) (lf 7527091316375616405520) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 819754099905314862) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960209) (lf 13959913552) (lf 16040960209) (lf 16040960209))) (node (node (lf 10035389073414974177288) (lf 1143997876692082712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 12080840728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 15033860192) (lf 16443416725) (lf 16443416725)) (node (lf 2007225) (lf 1130511270958104632) (lf 2007225) (lf 2007225))) (node (node (lf 100615985504407) (lf 11678277678) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 7084369465202851627036) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 123159530176596) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 675614717875765256) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 114360215797796) (lf 4765048839)) (node (lf 15369412773) (lf 6715299469142098378768) (lf 15369412773) (lf 15369412773)) (node (lf 47833655336967) (lf 9371909846634584522782) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 1130494775867523092) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3539325) (lf 140751447654448) (lf 86321394720901)) (node (lf 61026184060967) (lf 117657408552976) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 7527136368864564609070) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 828752501791981604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 109961363914776) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 112162400469046) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099734106334) (lf 1130533261996294212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026205551422750854) (lf 1474627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 117658213859356) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 891797947497889800) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 9076680864566774104072) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 130851279847436) (lf 1106053)) (node (lf 253979) (lf 918841539252813888) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 882790748511567884) (lf 876611) (lf 876611))) (node (node (lf 9740205143287027277828) (lf 3539297) (lf 108863999754296) (lf 9740205143287027277828)) (node (lf 8486322024707295297670) (lf 7526983229984559317008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 7527091331768779194412) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 882790749182656534) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 107214464483344) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622097) (lf 7526983234382605828120) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027399313) (lf 8265096203806836424750) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086116386390070) (lf 1130517866820010022) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99516339658901) (lf 1144021518340046878) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 8264852999531353325596) (lf 12953526455) (lf 12953526455)) (node (lf 1745049) (lf 116561118134336) (lf 1745049) (lf 1745049)) (node (lf 3260675) (lf 140754334302278) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 140747018207246) (lf 2483101701)) (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 7379517371482252951582) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 698140415144149006) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3244397) (lf 130855172161606) (lf 1138699)) (node (lf 15772000427) (lf 7527055287578597376016) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 7896125292435443646508) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 16845684774) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 107214464548888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 6715398552731947221016) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1144019870549000256) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323415) (lf 114359611818032) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (node (lf 499739) (lf 95667980976156) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 139651399532616) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 1099008061853302892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 135249997512726) (lf 13221666949)) (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7822320294045380313118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1062934733740933134) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3277175) (lf 17181868148) (lf 42334217707533)) (node (lf 130303739076749) (lf 7379562399781945344016) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 12081020974) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17181819116) (lf 15838961772) (lf 17181819116) (lf 17181819116))) (node (node (lf 114908697059465) (lf 774704902311346204) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796951) (lf 7084369463003828371480) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1144030865665278036) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 138001058168888) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 1008913530592428078) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 8264961085922410414108) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 139653010145376) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 108860778528776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 101166210285606) (lf 11208302727)) (node (lf 125906229436549) (lf 5829873768000938803216) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 7084333445201925619756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1130512368053829652) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3441023) (lf 9076734940747651481668) (lf 112710479126669)) (node (lf 61026049777679) (lf 5829873772398985314328) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 8265006131814288850990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675403390463279188) (lf 90170356203556) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14161207443) (lf 783713199668355102) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7896125281440327368728) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 9371864823832450269238) (lf 118211661586583) (lf 118211661586583)) (node (lf 9408965512754617893054) (lf 1130537660042870852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759301641) (lf 123157382692931) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 1107970729612066824) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309861) (lf 936823496263729160) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 82472901722126) (lf 1597573)) (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 8264925058224903012382) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 936833944040112140) (lf 1892581) (lf 1892581))) (node (node (lf 10268778631) (lf 3260771) (lf 135252279214136) (lf 10268778631)) (node (lf 12416491657) (lf 810742500590714896) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 9371765739143089799212) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 936833944711200790) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691405331) (lf 9371657641756916432920) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 9371954891426951331886) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 1071947981182058534) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670533) (lf 98967589773356) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 6715389547731715719196) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 7896161332227578953792) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3416479) (lf 1071971070926241872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 107762072190996) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 7896026205547059920926) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 738675560569667598) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3285391) (lf 13959495760) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 9371729694952907980816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 117659287601196) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 12349300792) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361898509) (lf 900803493190197272) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531287650685190164) (lf 1144024268595511368) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249001717) (lf 129752774836272) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371475) (lf 1144008871808172067) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 9371729701549977747484) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 1130538762373087342) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 7674728322658879438870) (lf 1543577607)) (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1107970730014720014) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 828752498369429540) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 8265006115321614434320) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 7084369475098456277038) (lf 130305886871749) (lf 130305886871749)) (node (lf 17181802704) (lf 16846323828) (lf 17181802704) (lf 17181802704))) (node (node (lf 936828446616682632) (lf 107214464581660) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 7527136373262611120182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25502318652) (lf 1130538758749208632) (lf 25502318652) (lf 25502318652))) (node (node (lf 118208171532423) (lf 107215270084672) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 698139315229851656) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 17180983304) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 11140923430) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 6715317483540607893520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 1130533258775068692) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 123158389325859) (lf 1153035867104346182) (lf 112711552835717)) (node (lf 96218744414351) (lf 6715317487938654404632) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7896107279136445759534) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547861) (lf 1130534359360454692) (lf 16443547861) (lf 16443547861))) (node (node (lf 46730922074131) (lf 819741998096760862) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 139648178307096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 139650191573046) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 936857584546742342) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261038683667218440) (lf 864791188308672547) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1130484879725854732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 140746616012808) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 9395634188) (lf 90117)) (node (lf 101715094462601) (lf 13087719478) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 7895981169550786134046) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 738675560435449868) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1122313) (lf 3318163) (lf 13288128560) (lf 1122313)) (node (lf 11745419399) (lf 9371648630159615164432) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 900818893063913516) (lf 40136939708425) (lf 40136939708425)) (node (lf 197919140249672) (lf 16845553686) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7527046286980976582794) (lf 878288798419763216) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 8264843990133075312664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513254010118275088) (lf 8265060175009817395246) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023543) (lf 137999849750566) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 10603749406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 171527639580696) (lf 6346391615862070296604) (lf 171527639580696) (lf 171527639580696)) (node (lf 1843415) (lf 7896107289032050409536) (lf 1843415) (lf 1843415)) (node (lf 17248821441) (lf 1130533262130511942) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3277113) (lf 107761669537806) (lf 1204363)) (node (lf 1279055281468424212) (lf 13423370312) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187619047702576) (lf 918833290633904158) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1071941932861472780) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 3228009) (lf 129755526299716) (lf 10268778629)) (node (lf 12349390984) (lf 94567664025616) (lf 12349390984) (lf 12349390984)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 1130534358420930582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938911371) (lf 1008913528579162128) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 7379472332187444281368) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1008906384169500726) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 1130538757541249062) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957885309074) (lf 900827139401121836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 8264916049926136627228) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 138004547862632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 17181081620) (lf 10000343173)) (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 105563719991326) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3195253) (lf 15838576744) (lf 15944059559947)) (node (lf 26941055082509) (lf 1144013271063314448) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 8265105209906579554348) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 13288128539) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361882121) (lf 963853888912908312) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 864790094702706712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803989) (lf 1144026467618766924) (lf 14832803989) (lf 14832803989)) (node (lf 2023609) (lf 135250333057072) (lf 2023609) (lf 2023609))) (node (node (lf 100615582834835) (lf 918829986595848227) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 12080873500) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 9371909871923351961676) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 82472499068936) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 101166076067876) (lf 4764852231)) (node (lf 11611185285) (lf 6346364587667236257808) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 123155906297886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 16845537300) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 3441021) (lf 891820483057057840) (lf 95118293049483)) (node (lf 26941189349391) (lf 9371846788543219826704) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 747687708499165220) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 10469531676) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 7896071238244798824472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 9371810780636921724982) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884563640382) (lf 107762542248004) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551489900690) (lf 112163273736268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499757) (lf 112160655638556) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 747682759421771784) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 7305793433487435923464) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 114358605185036) (lf 286739)) (node (lf 12416393353) (lf 1144014369366499382) (lf 12416393353) (lf 12416393353)) (node (lf 12953575599) (lf 6715398556030482104350) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 137998104920076) (lf 942183) (lf 942183))) (node (node (lf 9740205138888510980100) (lf 3473761) (lf 16509747248) (lf 9740205138888510980100)) (node (lf 15503515783) (lf 6715326490739862650896) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 1008905284121002028) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535279146) (lf 85222217875478) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 17043571204107) (lf 783705503086960656) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 810734804546076696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 123156980039726) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975162423) (lf 891803996086911014) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117108525670547) (lf 1008893184392585246) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 7084261378811794538524) (lf 12416639157) (lf 12416639157)) (node (lf 15101239497) (lf 7896125303430559924288) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 1130537660177088582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3522875) (lf 17181032462) (lf 1089541)) (node (lf 990895282651873428) (lf 13691543628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 1008905283181477918) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1107970729880502284) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 3506539) (lf 17181474884) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 7896107278036934131756) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 11007123492) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 878296495538143256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 12886376512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 138001863180336) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 11543085091) (lf 1237015) (lf 1237015)) (node (lf 1515673) (lf 7084333436405832597532) (lf 1515673) (lf 1515673)) (node (lf 1810587) (lf 9371864833728054919240) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 135250333057128) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 108861718052886) (lf 11074117765)) (node (lf 319523) (lf 17046683715) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 9371810767442782191646) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 936833944174329870) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582149) (lf 3211639) (lf 135255768875116) (lf 24740152582149)) (node (lf 90671650296583557193433100) (lf 100065222246416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386436) (lf 864790096179101742) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248936145) (lf 16846028880) (lf 17248936145) (lf 17248936145))) (node (node (lf 10035389090457605734408) (lf 1144021517937393688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424645268) (lf 963869286505037848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 17047126142) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105529) (lf 891813891691561016) (lf 2105529) (lf 2105529))) (node (node (lf 118208171548823) (lf 13087653934) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 7527091322972686172188) (lf 2056383) (lf 2056383)) (node (lf 1008927826794610844) (lf 139652204838996) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408153) (lf 9127198728) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79187223900077411688054791) (lf 3244369) (lf 11006705700) (lf 79187223900077411688054791)) (node (lf 15369281669) (lf 7526956208386795044880) (lf 15369281669) (lf 15369281669)) (node (lf 56630687883271) (lf 9371954882630858309662) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 882790749048438804) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3359103) (lf 7674737355146901635140) (lf 95117487743109)) (node (lf 61026184060943) (lf 123154966773776) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 105564793733166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 882795697320525860) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7896107267041817853976) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 7822338321638029361206) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099734106302) (lf 1071964473856475204) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1253401) (lf 116560312827939) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 936833943771676680) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195173) (lf 7674737322161552801800) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 135249326424076) (lf 1138821)) (node (lf 221203) (lf 12885426211) (lf 221203) (lf 221203)) (node (lf 12819292319) (lf 95668115193886) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1130511268005314572) (lf 942147) (lf 942147))) (node (node (lf 84122371432583) (lf 3162467) (lf 114361557975096) (lf 84122371432583)) (node (lf 12416508069) (lf 86871082516496) (lf 12416508069) (lf 12416508069)) (node (lf 12101424440460528091144) (lf 100067101294636) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943787) (lf 1130511268676403222) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 819734301515366416) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416605713) (lf 86871619387416) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 9371900848231422787630) (lf 15101206673) (lf 15101206673)) (node (lf 13798732086116386258998) (lf 91269867831334) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117108525703317) (lf 783720896249823267) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 9371657643955939688476) (lf 12416639129) (lf 12416639129)) (node (lf 1843401) (lf 117660629778496) (lf 1843401) (lf 1843401)) (node (lf 3293443) (lf 114359612014672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1153035863346249742) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 963882476215304227) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 7527091324072197799966) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130485979371716622) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3211631) (lf 134153707094086) (lf 1006739467)) (node (lf 11745452171) (lf 95667175669776) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 1269808) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 819738698689306648) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 7379481339386699038744) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 918844287226576968) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204310323383) (lf 138002668585008) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836387863) (lf 1008900885470511148) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 7822203199355556839452) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 7896161336625625464904) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 1130537662727225452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 17181098006) (lf 13221798021)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7896107270340352737310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1071941932995690510) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888517) (lf 3309943) (lf 140748494602276) (lf 24740957888517)) (node (lf 846771849111306380) (lf 7527136352371890192400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531337228) (lf 954862088726675502) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15973843152) (lf 16846258284) (lf 15973843152) (lf 15973843152))) (node (node (lf 114908697043081) (lf 878296495806578716) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508531) (lf 100065759117336) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003847) (lf 1008923976355545174) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056427) (lf 1130533261190987832) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 1144021519413788718) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 9371765730346996776988) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 9371954913417183887446) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 114358336749576) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 107763280150566) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 6346382602065745772560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 7527055302971760164908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 936833944576983060) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 3506559) (lf 1153035866970128452) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 6346382606463792283672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 9371810776238875213870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662549) (lf 1062939682415673380) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9371864807339775852568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 116560447045686) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105599) (lf 1130538759554515012) (lf 2105599) (lf 2105599))) (node (node (lf 31337759285257) (lf 123158390014048) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 9371954881531346681884) (lf 1564735) (lf 1564735)) (node (lf 23623114832) (lf 698136016963354636) (lf 23623114832) (lf 23623114832)) (node (lf 3326245) (lf 9076734907762302648328) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 6051207674188580175886) (lf 1138823)) (node (lf 1269899) (lf 1008911876090257472) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 9371729702649489375262) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130517865075179532) (lf 1925349) (lf 1925349))) (node (node (lf 13490004103) (lf 3309923) (lf 17181376568) (lf 13490004103)) (node (lf 101166211170440) (lf 6715389541134645952528) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399367) (lf 105564659515436) (lf 14027399367) (lf 14027399367)) (node (lf 7315742765) (lf 85222218334230) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387275) (lf 9664225296) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289920813158002606098) (lf 6420241640352802766872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704933395) (lf 864791196093382710) (lf 5704933395) (lf 5704933395)) (node (lf 16577880279) (lf 1130534359494672422) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 107214464712748) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 7084324429206577840156) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 8265096213702441074752) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 1130534362313244752) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 108861583835156) (lf 2483200005)) (node (lf 105014031999119) (lf 1144026468625399884) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 747682759824424974) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3309935) (lf 129756331606096) (lf 13624254603)) (node (lf 1417261) (lf 819754097892048912) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 123156845821996) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 16845832248) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 918817891968114712) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 7895990173451506008088) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 13691682892) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 138004547862576) (lf 2023669) (lf 2023669))) (node (node (lf 47832447049751) (lf 1144021519279570988) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 819754098697355292) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 139651667968076) (lf 2056395) (lf 2056395)) (node (lf 3391763) (lf 76974940848136) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 882787997316579350) (lf 2617319431)) (node (lf 1315106069726666786) (lf 1144031966183538774) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 117111747289221) (lf 8265060166213724373022) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1130538755930636302) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7305793448880598712356) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 9371810759746200797200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7379517380278345973806) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986913395) (lf 16510050422) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237388) (lf 878301993364799516) (lf 114358941237388) (lf 114358941237388)) (node (lf 30239992635415) (lf 9371765728147973521432) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996332616565440534) (lf 105565330604086) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 25502253116) (lf 891820488761327684) (lf 25502253116) (lf 25502253116))) (node (node (lf 118209782210711) (lf 109963242963011) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 7896071240443822080028) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 698140414741495816) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 882780298319101960) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 135251071254566) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 7084252365015470014480) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140266084) (lf 1071941933398343700) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552966797) (lf 139651063988259) (lf 140750776762438) (lf 112711552966797)) (node (lf 131403384971407) (lf 7084252369413516525592) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 8265042160611307880494) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443547829) (lf 1098968479434702884) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 878301993499017246) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 7896161310237346398232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8265105215404137693238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 1130517868967493702) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261038683667202056) (lf 864791188510081078) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 698140415009931276) (lf 15101305041) (lf 15101305041)) (node (lf 3260711) (lf 78074720927756) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 101164465455116) (lf 548869)) (node (lf 10268893321) (lf 954863182198366262) (lf 10268893321) (lf 10268893321)) (node (lf 8523341871) (lf 8264916051025648255006) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130493675819008012) (lf 843877) (lf 843877))) (node (node (lf 40133852274697) (lf 3375457) (lf 13959299120) (lf 40133852274697)) (node (lf 15503581351) (lf 6346391609265000529936) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 918833291573428268) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 738675561106538518) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 774708755769425936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 9371648634557661675544) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 9371864819434403758126) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260759) (lf 1130504672680280102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 6420178592157042720796) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255833) (lf 8265042170506912530496) (lf 15101255833) (lf 15101255833)) (node (lf 17248821441) (lf 1071965573368102982) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3359035) (lf 108861181181966) (lf 1597579)) (node (lf 1279055281468424204) (lf 954873077803057219) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047669808) (lf 12080889886) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1130534357749841932) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3260777) (lf 130855037943876) (lf 13490004101)) (node (lf 12349374600) (lf 8264916043329066860560) (lf 12349374600) (lf 12349374600)) (node (lf 13490495625) (lf 7527172396562072010796) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 1130537656955863062) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911367) (lf 1144021517400522768) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 7527046284777389129752) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1144014372990861366) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 140754334040102) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 918828887084204067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 9371720694350722990108) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 112163608428616) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 130852286480488) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 10066722838) (lf 11074084997)) (node (lf 999903581552459918) (lf 15033172003) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 7822284265248361283614) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 3277173) (lf 15972810856) (lf 24740152582155)) (node (lf 59926672416805) (lf 7084369458605781860368) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 9371909854331165917228) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 13288824902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398541) (lf 1008913529116033048) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759956) (lf 900818891721736216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 14228553812) (lf 16443416773) (lf 16443416773)) (node (lf 2105589) (lf 138005219033136) (lf 2105589) (lf 2105589))) (node (node (lf 118207768879251) (lf 918829992434565166) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1008905283047260188) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 9371954907919625748556) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7231799291609604079624) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 107763145932836) (lf 2617434119)) (node (lf 15369347237) (lf 6420151563962208682000) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 139648580960286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 738675560972320788) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3473789) (lf 107759119401008) (lf 112710479093899)) (node (lf 61026184060971) (lf 9371864802941729341456) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 90170355744804) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 13087506460) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 8265006119719660945432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 109963377180726) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563509310) (lf 138001863475268) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026202252887867526) (lf 1474595) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499741) (lf 7896125283639350624284) (lf 499741) (lf 499741)) (node (lf 17114587295) (lf 85221278351368) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 7674728314962298044424) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 9396092940) (lf 548883)) (node (lf 828746454143238280) (lf 1144021519950659638) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 7084333437505344225310) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 828747552983023628) (lf 843843) (lf 843843))) (node (node (lf 9740205143286557491204) (lf 3490145) (lf 2097200) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 7084261372214724771856) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1144013272942362668) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 137998776008726) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 783715955024183312) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622125) (lf 6715326495137909162008) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 139649654702126) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 7526983236581629083676) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 8265060184905422045248) (lf 1843413) (lf 1843413)) (node (lf 3219847) (lf 1107994370387132486) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3350935) (lf 6125057700878335901710) (lf 872488965)) (node (lf 990895282651873420) (lf 13690830915) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 1144013272002838558) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130538755796418572) (lf 1925315) (lf 1925315))) (node (node (lf 13490135177) (lf 3178861) (lf 114362497499206) (lf 13490135177)) (node (lf 11745468587) (lf 7084333429808762830864) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 8265042159511796252716) (lf 5167996939) (lf 5167996939)) (node (lf 15906480301) (lf 16845668388) (lf 15906480301) (lf 15906480301))) (node (node (lf 783713206245908618) (lf 783709901133471768) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740181) (lf 9371720692151699734552) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 963875885453852736) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 108862053597232) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 17044108140563) (lf 11544059948) (lf 17044108140563) (lf 17044108140563)) (node (lf 516157) (lf 7379481341585722294300) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 117661166649416) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 138005219033192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 114359276273686) (lf 13221601413)) (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 7527172388865490616350) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1130517865209397262) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3228023) (lf 135255903092846) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 7822239221555506102288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12248998395249496195084) (lf 900818893198131246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248919761) (lf 1269864) (lf 17248919761) (lf 17248919761))) (node (node (lf 79724190736521) (lf 711654507528044572) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1008905282778824728) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 963886880570130516) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134904) (lf 1130512370469748792) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 100615582834823) (lf 954870335063883822) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 123159664394326) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 101164197019656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 135250937036836) (lf 9597689991)) (node (lf 99517413499013) (lf 83572547584016) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 810743601981407276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1130511268542185492) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 3383707) (lf 891820485338775620) (lf 112709673787525)) (node (lf 61026049810471) (lf 139647641436176) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 7822284274044454305838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679253) (lf 891802896575283236) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161191059) (lf 1144021518205829148) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 7896125297933001785398) (lf 16577650839) (lf 16577650839)) (node (lf 9445881521099733975230) (lf 1130534361507938372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 13745439023113) (lf 117660831875158) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 139648446742556) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818512) (lf 1062934733338279944) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 891787499989942280) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 17181016076) (lf 1204357)) (node (lf 1286299) (lf 12885450816) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 7822203200455068467230) (lf 17114325175) (lf 17114325175)) (node (lf 942115) (lf 891797947766325260) (lf 942115) (lf 942115))) (node (node (lf 9731907719) (lf 3195235) (lf 12348883000) (lf 9731907719)) (node (lf 11208532105) (lf 9371657637358869921808) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 7896026213243641315372) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 891797948437413910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81604190059559036492267526) (lf 864770297587589136) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369121227842879504) (lf 7895918115857467949080) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229187940496) (lf 8265105211006091182126) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13798700558169410289718) (lf 137999850209318) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190661) (lf 783720904101576748) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515703) (lf 6420241642551826022428) (lf 1515703) (lf 1515703)) (node (lf 1843353) (lf 123158187999296) (lf 1843353) (lf 1843353)) (node (lf 3326211) (lf 138002668781648) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 82473304375316) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 1008918477656555596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 100066161770526) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 10403037198) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3244399) (lf 135253218738246) (lf 5033287691)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9371864818334892130348) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 2056240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9346855575561) (lf 819738699561877528) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 7527055291976643887128) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 13423247432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310192311) (lf 10402725936) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 47832447000599) (lf 47832447000599)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 116561923440716) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 1130537662861443182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3162443) (lf 7305649325995941199894) (lf 1105927)) (node (lf 1400995) (lf 1144030862041055299) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 1130534357884059662) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42333143932933) (lf 3342711) (lf 7231952429390097743908) (lf 42333143932933)) (node (lf 1062952877763674276) (lf 105562780467216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 963869287981432878) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753462198480) (lf 15973179502) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 79724123619464) (lf 783715955829489692) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 7822239225953552613400) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 1144031965176905814) (lf 65426781003799) (lf 65426781003799)) (node (lf 25502318700) (lf 1071957876786708536) (lf 25502318700) (lf 25502318700))) (node (node (lf 118209782145171) (lf 107214598996022) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 7527136358968959959068) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 698134917183275016) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 9127657480) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 108862791794726) (lf 10134610055)) (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 95669054717996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 85222084116500) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3539327) (lf 1107993268392362052) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 6420169582758764707864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 109962840309806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662517) (lf 1130533259848810532) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 98966650249246) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 117657945423896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 117659958689846) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249067233) (lf 140750642962500) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261021641035644936) (lf 139650057355331) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130481581190922252) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 1153035862943596552) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 90169483231246) (lf 1204359)) (node (lf 1286173) (lf 1144021520621748288) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 819754098831573022) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 85221547245580) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3342691) (lf 108864805060676) (lf 84122371432581)) (node (lf 12349391012) (lf 7084324422609508073488) (lf 12349391012) (lf 12349391012)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 137998776467478) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365063) (lf 13087408144) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 810742501127585816) (lf 12282405043) (lf 12282405043)) (node (lf 7718232147) (lf 918834391621926966) (lf 7718232147) (lf 7718232147)) (node (lf 16577880247) (lf 1098969578946330662) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283269) (lf 864785690750451747) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 7527046286976412385308) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 9371900858127027437632) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 1130537660848177232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 114359142055956) (lf 4630683653)) (node (lf 122606218043535) (lf 14227767363) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 9371765731446508404766) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130494775464869902) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3342703) (lf 134154378182736) (lf 11476787339)) (node (lf 26941055131661) (lf 864790094165835792) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 139649520484396) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718439) (lf 13153894427) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 918841536568459288) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916693) (lf 954875283268862028) (lf 14295916693) (lf 14295916693)) (node (lf 16577896633) (lf 130852286480432) (lf 16577896633) (lf 16577896633))) (node (node (lf 84022336846697872777953286) (lf 107214464729134) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 864790094971142172) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 7896161338824648720460) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 78074452492296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 936831192845123606) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1144037459110920259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 9371864810638310735902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 698140415546802196) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 3375485) (lf 882795693897973796) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 7527172381168909221904) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 7527091332868290822190) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 16846340214) (lf 7852679219) (lf 7852679219))) (node (node (lf 114358941237384) (lf 878307490923020316) (lf 114358941237384) (lf 114358941237384)) (node (lf 65424633258023) (lf 7527136356769936703512) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 7822284278442500816950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994790460) (lf 1130512371275055172) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145159) (lf 109964250480712) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 8265006121918684200988) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 10402988040) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 891787497708060680) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 17181229094) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 7379400270195359711248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 9371729710346070769708) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1130534358286712852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6346382602072256233604) (lf 878285499884830736) (lf 1107999865462128720) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 7526974227183351070744) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 112161863598126) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443416757) (lf 1130537657895387172) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944596496389) (lf 900806791725080606) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 9371900836136794882072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150857) (lf 9371909859828724056118) (lf 14430150857) (lf 14430150857)) (node (lf 141304358772929) (lf 108862053875782) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 84122774184073) (lf 900819985864613942) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 7527046288075924013086) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 1130485979237498892) (lf 17248821469) (lf 17248821469)) (node (lf 3309863) (lf 639588119879991308) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3506477) (lf 107761535320076) (lf 90119)) (node (lf 10268876937) (lf 954870335600754742) (lf 10268876937) (lf 10268876937)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 747682759690207244) (lf 827459) (lf 827459))) (node (node (lf 9739988966106397196292) (lf 3408225) (lf 852016) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 6420178585559972954128) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453641) (lf 12081004588) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 747682760361295894) (lf 7315742795) (lf 7315742795))) (node (node (lf 7527046286980976582788) (lf 774698305241579536) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 6346391613663047041048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724066449) (lf 116559910174766) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826975260727) (lf 882796796832153638) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516071190675) (lf 954849988058832926) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 810734804814512156) (lf 12416639157) (lf 12416639157)) (node (lf 1761481) (lf 112163071557696) (lf 1761481) (lf 1761481)) (node (lf 3162371) (lf 1130534361642156102) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3391803) (lf 9530310670) (lf 1597587)) (node (lf 846763051944411276) (lf 963880284506996808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187618913452080) (lf 954862087652933662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 1098963530625744908) (lf 1892547) (lf 1892547))) (node (node (lf 10268844169) (lf 3309929) (lf 134153572876356) (lf 10268844169)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 109962706092076) (lf 14027399305) (lf 14027399305)) (node (lf 15906726061) (lf 1130538756467507222) (lf 15906726061) (lf 15906726061))) (node (node (lf 6420178585566483398790) (lf 702645109250031640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 94568200896536) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 900825490670551104) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 138001057775664) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957683957892) (lf 918828892922937388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 810743600907665436) (lf 1581241) (lf 1581241)) (node (lf 1810635) (lf 7822338331533634011208) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 138004682096744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 101165136543766) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7896071241543333707806) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 891797947900542990) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3342709) (lf 16509747304) (lf 24740957888523)) (node (lf 59926672416781) (lf 7379517363785671557136) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 9371954890327439704108) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936173) (lf 16845946950) (lf 17248936173) (lf 17248936173))) (node (node (lf 44533509398537) (lf 1143997876691820568) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002839869819446395028) (lf 918833290231250968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 14362771542) (lf 14295802005) (lf 14295802005)) (node (lf 17248985273) (lf 882806692436803640) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301511) (lf 918841538044854318) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 1144013271868620828) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 117661971955796) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7674521149379438624776) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 108862657576996) (lf 4764917767)) (node (lf 12148056197) (lf 810731505474273296) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 8265105202209998159902) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 747682760227078164) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3506557) (lf 108858631045168) (lf 112711552835723)) (node (lf 26941189316623) (lf 116557896908816) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 9371765740242601426990) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 137999715532836) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 963856087936163868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 9371810764144247308312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 7896107283534492270646) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884026638398) (lf 1062957274601717828) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7896026205551489900678) (lf 1474723) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 9371864809538799108124) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 882790748243132424) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522847) (lf 882780300735184904) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 129751768203276) (lf 77978150488493595035746308)) (node (lf 237595) (lf 900827140743299136) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1130504670935449612) (lf 942187) (lf 942187))) (node (node (lf 9740205143287027277830) (lf 3514795) (lf 107764488110136) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 7379409277394614468624) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1130504671606538262) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 98965710725136) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 7084261376612771282968) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 7896161322331974303790) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386390102) (lf 936839992360697894) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86321931657349) (lf 1144001175226966046) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 86871887822876) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 9371864829330008408128) (lf 1745097) (lf 1745097)) (node (lf 3227907) (lf 1130538759688732742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 6789140487533087719438) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 13691805772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 7084369466302363254814) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 698139315632504846) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 13288407110) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 7379481334988652527632) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 112161729380396) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1067481769849749676) (lf 11141341222) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206245908614) (lf 98966247596056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 810743600639229976) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158293) (lf 1008911881727639616) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805995245751) (lf 138001997414448) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (node (lf 499763) (lf 7527055294175667142684) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 123158724870216) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 1130534364192292972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 10067181590) (lf 11074183301)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 85221681463310) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3252619) (lf 135256305746036) (lf 42333143965709)) (node (lf 103915460010125) (lf 9371765723749927010320) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386380) (lf 918833291707645998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140753462198480) (lf 2056296) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114908697059469) (lf 878288799225069596) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 1144013271600185368) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1008922876843917396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 101162049536027) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 1008901980485607470) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466523) (lf 7896026204447548293148) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 139652339056726) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 107761266884616) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 11140464678) (lf 10134560903)) (node (lf 125906229502117) (lf 9371630615761105649680) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 6715398563727063498796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 891797948303196180) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3408255) (lf 936856481612562500) (lf 95118293082253)) (node (lf 61026049810447) (lf 9371900831738748370960) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 7896071250339426730030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 1130512369127571492) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 112160387203096) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 8265060179407863906358) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099197104318) (lf 1098986071620747332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31337759301653) (lf 123157382692899) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 23623114846) (lf 1071941932593037320) (lf 23623114846) (lf 23623114846)) (node (lf 3260709) (lf 1153030365385375752) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 7674584201973245181964) (lf 1335429)) (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 7895990176750040891422) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130512367516958732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499207) (lf 3228003) (lf 130854232637496) (lf 110510650499207)) (node (lf 12416508041) (lf 6420241635954756255760) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 8264961094718503436332) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1130512368188047382) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 918841536031588368) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 13798732086115580952630) (lf 1062940781927301158) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516339626117) (lf 98967590559788) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 810742501396021276) (lf 12416639129) (lf 12416639129)) (node (lf 1646745) (lf 139650862661696) (lf 1646745) (lf 1646745)) (node (lf 3350935) (lf 1062963871671484496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 101165002326036) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 1008918473160097859) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 7822239229252087496734) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 16845488142) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3260783) (lf 17181491270) (lf 9597722763)) (node (lf 15771984011) (lf 8264925050528321617936) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 116559775957036) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1648378493627318318) (lf 12348489755) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 26939175854093) (lf 864774695634100248) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 95667712540696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287650685304852) (lf 954873084245606472) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372058511608756486326) (lf 16845176880) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327059) (lf 1008913530458210348) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 8264925057125391384604) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 117661435084876) (lf 2056403) (lf 2056403)) (node (lf 3326223) (lf 1108016360619688046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 738672809240461334) (lf 1006706695)) (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 7822338308443889827870) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1098963530759962638) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3449251) (lf 7305739405685070168100) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 7822284257551779889168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1144013273076580398) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181819088) (lf 16846274670) (lf 17181819088) (lf 17181819088))) (node (node (lf 936828446616682632) (lf 98966515769372) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 7896026202248525037592) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1144037462735044704) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994790460) (lf 1130534360702631992) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615985488007) (lf 105565196410944) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 135249057988616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 114360350015526) (lf 11208351879)) (node (lf 56628003266567) (lf 810733704497561616) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035937878814244998) (lf 7822203208151649861676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 1062934734143586324) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 107212047671312) (lf 936857581124190278) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 810733705034432536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 7822320302841473335342) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 1071946881670430756) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496403) (lf 819741997224189982) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 123155503644696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 123157516910646) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067201) (lf 140754334285892) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261038683667218452) (lf 139651064430718) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592303) (lf 810742501530239006) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 698139315498287116) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 1107960283043528712) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 9529851918) (lf 1335431)) (node (lf 10478020865789331144716) (lf 918844288233209928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 864790095105359902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163))) (node (node (lf 9731907717) (lf 3178857) (lf 114362363281476) (lf 9731907717)) (node (lf 11141415048) (lf 7379472327789397770256) (lf 11141415048) (lf 11141415048)) (node (lf 13490512009) (lf 7896071249239915102252) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 1130533258909286422) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387271) (lf 954842291477438480) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 6715389545532692463640) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 12215287862) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 1130537658029604902) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 94568469331996) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 8265105220901695832128) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 1130538760359821392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 9932963860) (lf 4630814725)) (node (lf 855771350710796430) (lf 14228676692) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 7379562407478526738462) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 85221681004558) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 135253889826896) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 12080775184) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 7896161321232462676012) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 13154607172) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398543) (lf 10201096216) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322458773) (lf 9371729699350954491928) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 963882482523619404) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105591) (lf 134150821412912) (lf 2105591) (lf 2105591))) (node (node (lf 84023517546404981246148614) (lf 819750793317302307) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 900818891990171676) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 9371900864724097204300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 1152999579059339272) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 91270471270436) (lf 1543626759)) (node (lf 1315106069256880132) (lf 5756068777307456864272) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 116558836432926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 9932333076) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3391869) (lf 891802893152731172) (lf 95117487743115)) (node (lf 1433647) (lf 109960827043856) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 100067235512366) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 2097307) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941221000) (lf 918820090991370268) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424633258007) (lf 105563317338136) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104419007622332438) (lf 7896071254737473241142) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 936856485035114564) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 112162266251299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532541) (lf 9371810766343270563868) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 16845438984) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 74773770403848) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 12348489776) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 85771570872336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 819754099771097132) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1130538756333289492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7526974222789667537028) (lf 878287698908119056) (lf 140751447851088) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 85772107743256) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 7822338317239982850094) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705544077493) (lf 1107975678689460260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 918821190502998046) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 1761493) (lf 9371954895824997842998) (lf 1761493) (lf 1761493)) (node (lf 2105569) (lf 138001997692998) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462613) (lf 900827140072210486) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 10403020812) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326247) (lf 81373255860236) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p36746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c3fe526b8c6a19fa934c7ab105a213c23652678cda1cdc2b3c62b0d89158e2b385630b7d49968ef889ea4c70ba413e51e7888212648f3526180fe45fa92fc6df0c9e18c292ec64f0a8a47a2892c43f2249496e1b0924a915320b4454867aa02f00c40169016a4b3199c2ab846ea4af48e402e88a7011a1ea644187a886f719cc039847886f30de41e2837aa4ab01040a69224a3a309248e8524b8496492a929c24b06ae09fc8f98680a4a31fe43dac8cf0f69493e00a801103bd493600881e0a497197c032827e88e7110423947fb849605840f7835504fe06fc3fd87c591721f12924c07908ed491e390872303c50d2e133819d068f0d2c1de8346a48b15a423952438c2e1c3c44a88db1195079e1ef83e31901078e0f3801d03c54906391854aa47f0fe42e991c0a47b008c0729128a47703448e386a1059a2394402c8bf100948e632e867ea46f194c1395235816e03f2148c413082e0a42919c41106e548c60b481e0a45f20b4454522d8cfe211e44f88d9108e11b212ec249006e0b2412e522b82d20692914c19b0689489e05b812aa44b02dc0805139842e44e42df521f8316487a911c2530cea0a42910c40b22f5235e1d3843090570ee441d882a903b235c40e521f8b8e109a90ec2d505ba0abc07f422d842a08b290dc0b701fd486610d821501fd148629086e8a42f2284461c8db1185485605b8128a42709541578028a3e301748f8521186ae09fa907c40b0851483600f8630a41719ac236c43908d9482621c806908dd231645c88c4a40f0c741ec520584a619c4318520384fe480609787a2a3ff05c42b1852aa3fb14ec8f451fb81161fae3f591f991b61e92451c8a31023233c40851f78cfa47d613e91f3825e227a406c8d9101921a68ef8868a3e310e4236808b23df211c46c87a2a3db0ab418051eb8a66238c438c8d710e147a621f84a523cf011c23148df8c621d4437285be8f33237c3cc91e5910e17ba8f1c3dd08411d5e1ef8756889f10dc22751e18fd2477e46c8846a3bb16ac2de84eca3b7092412e51d980de02ba8ebc29d054a0a0c05746e18ea21b828eac4370c72122c22751d38f621fb2370c6e10b7d474631d803b04bd207e1c187f511b2207a8e7c1690341041e2f2841b0edd040e0818013020d449e2099126a38347042f751cd8e9e178439a876ca3971dac1b78308a39308441ff81b1046d469e1fb91a6a38f0f8c350875aa38b0f7c2e791c38be247062118433911a223c41b4243842e090a0d4c79b0fc1068e0d18015035110c621983bb086146fe028845e8f1b003c3c6878aa37b1a4425b447b80fa11ea8ddc74f0e321db42d686e8a37317c48dbc767236b23ac44247cd91ae1f3223dc4410af219cc23d51b388321dc28d8c6590d0146be31d825ca32b11048ca454b882a1daa29fc53f0a9616fa8d6c32507b146ae2e284f0a3530c741ba51a787be108a8d2c16903c91dc63a78770904722e441151a3828201648d291a3208946960a0805d2105468e8d1805b00aa050c83b8475888211d28d1c1410286421433b8055093646428d0c43f04a2014c014519fa33619fa8cece551ca616fa8cdd19711414666329805308c1210e4418842a32f236c3f544758ad6126c23a51958ad6126c23c47f382d2013c19f81a48f2f1e5c3f940bf843602fa8c9c44108e946462208476a31f19bc8c3c677060545fe22091868fcf455471f43318662194437187008f3f1f9c2f8879f11211f768bf87dca31b1ac4183518b910a17c28c4c74f052219c433a8770a30f19dc23b518584a60a428c1c16903bd441e2e19106a3030fc4115517f91da22128bec199031600a28bdc2ad060d08ae2e3822aa2f3110423d517790f617c28bac4410cee11ea8b1c21522c545ce1298677052145c61f5842ea2df147c2a7516d907e1ec646787b0a2c308548b04841830621043dec8b90f7922c646788b0a2d7236c41e51698012000431f86a3089e22c4467883ea2cf221443ac8ed10e945963e9888690072384401487ba236221a43cc88f10f51e6e3cd8878a2c717248b0c3eb0459457e42188830fe145761f49140a2131724884476b8e9e1daa8adc009000218e422791598cfe455e41e88db1141455610b821b0251443630b910d1159454e1568302a2a31e74473514f81821a5c8a0514d91d623728a5c3e9085145261d28428a28f0e6c887430b86fa0f34185514581ee08b28a1c25504ae0f628a0c2ad05b144fe8978420a27b20c43e9c8e10fa544ee13083ed05a509160928244a27305c41215137888611142df455d8a32157289ac31d22670ab41f683d88447083c111513182ea07da897d11b106144b61f7912b8322109a894c22d04520fbc0d2436787ee0fd466d42f785ee0edc1b35127842e072412151258c9e118a449c7e9025f23643fa412d825a006c09748398f3e20e23c4c7891126185a405c8bf101520264768808a24705a4014512181f20b6288fc2170489447613382a0a237238446f5119905e445e47687dca22b23cc3f2c88f0fc923ae47688eaa227030416c51118732443e1f38428a21b2364449510b91d623b44175109842a03ec883c3f104591f661fb83dd041e0c3421180cd106e08943cec79d0fb108ae10a81930455109e10a822a884b109c1d68424a20b083c1ee8222a20708442e983f9046d44061c083f50849) (ReplayFast.packedGroup 6 0x41a41018047008222dc04e8adf21ab407409c9000916f01bc45b5063a2ae49da817d1f324ed22de8c990dd21be122c86d4203a0d222dc95f806f2326080c057813320c60a5c81790d921ae018c32e846d1096477c42d889f0a0619f493b84b90c66118486a5063a326417a101c20320c54afe0379257a4ae41a295bc061256d4a7632f827ca4ef18e433e526d8cde11e292fc89f0cf522de45b9068a4b313148ea48b7916e01bc92bd19324a54376242847f21b9417e80e906720be4184427c063109d44a63258460916f22dc80e906b20ce018c46cc65d225122de03788b711c24074835905f20da018446c52178cb61b6c33d92170de1494e835848520cd49463c08430a477037401451f7814e2b7a8e5c785086146be2ef911ea313170c1145145822e494413e484fa41619ac173884f0ffe09f2894c46d23be227c34047bd8f7a003a476c8b50d6d238633b847891b744dc95f48d98cbe494a468c48924ad233e20a91ca917f085489448b98cbe47da148c217052122ae3319276913b0f8c91d489b84a6462244cc43f25b5225e03d92ce911f015c95b488d80b649ea441c43f24bd2206034926c90ff10e492c487d80d24a72435c249235d08ce10882328473084411c483b8b92451212dc24904b5097e124825e844b083c112421f841e087a110c20f0441114e21b8452846f084411b4235842208d213cc24b04f111be21c846e84fb092c13e427b849609ea122c41704891f6e41d87da90cf223c446482d911e219a3e7c88f0f9d1e5641687948f6f20b43db47ab905a1eaa400c88310011e4e4418792909b220c42647c791061f1a432c8bf10c9214e45f88528f7322fc3dc482791c2209a3ddc8e10f75059e470816690c32384430482991da20a2035c8ed00d5206e476881a8f2322e43c8485d9172234240cc8cf1031216e467886a902f236c40b431b91b60c6a155c8db05551ebe46d87ae902b236440a47a191b21e823c3c8d90f0d1a2e455868a8c2f227430b48599136185a42bc8990c2d215644b86168b4322042d0482990fa1682413c87f0b4112be42e84ae90332164257481790ae12ba40ac855095d200642d84ae877320a41dc47bb904e0ee218dc81706351e8640a831a8f23206418d42ab90020aaa0b3c7bb02cd01ae3d0806a801f1e44007478f8f1e003a3c3c787001d1e4e3c9800e8f2b1e54007480d842a203296fc66f08e54a1e0319286a4ff01a493f52498882492291bc251246d14863a8852084bb190412e51ff888a47fa905c069241546f622191bca37f10fc8df514b8816452a23ac07d08e9465603e9194a20f08548834173843205ca374c7510dd10ae612a82b88ed31d3c3b4476d8e9e1db23b7c74f0edd12de22184b6844f08541134229842a08a2117c215045d09ce128827288bf10fc22f4465887e119234ac7530d2911e622084788653095c194452b888a14aa120c2170481091e10b8246847f085c11f52dd87ca1d62230c43f08c1117621f845c916f19cc45b51cd882a4732083c74f020d45ce03f9172a33310fc8cc502d80c601a481652db89be118296cc3cd078e0dd296bc1c10051232608c802885bb171c0d2427f8cbe092c963827e85af0b5c1df82dc8f1712648c846159142227c46d88d90f16232400786150e294b560598116a5a701cc968c66f23210dee24f84410ad20dea937d26f08d90cd63258334a26b104489a52cf82d24b3a3ffc82d0ffd4b3e1b881e4a59b12cc278436986d20f628fac24b23620ba48fa51f784960ba48fb52cb83ca4b26011812aa36717848d951b98ba246e2963d1f30cfd4b1631c865d24590a461298291047d48f62e4923ca48b19cc92252c38a66221c437c8e110dd4b0689e841ea57f1b842df81710a5545d603f917488a310dc22852bd849609fa944c24b0cbe4a2295dc65d08d949de125928705e249da95cc1350115498e1259262a56f197c93d40bb817616fa95ac6390cb219f2959c141011548be3d5922f0cf94ac691787aa8aeb4804043456f8aea15ba29ec53d0b7d22de220807d0af211e244ac6b70c2e22cc46d88948ff701943fd4477888201cc23b47c991a222e445b400b8cc21a1438a88cb11aa236c41688950f92185c00581be915f236c45752af8c8614c437847b391b21eca45ac8cf11694ab6163863f09924a42955c7f506294aa60118130a54f1adc3ff882d1179231e3ff86f1105a231a952c7792547177430152a1858e132406d482591da20941dc529f881e1dec217527b849649ea94ec35524fd4a6e1038043015d4a66394837888c710fc231529788da4a5608b87b5109520362e382288feb20343fa5293877e0c023dfc8d90f7d4a261aa827e866b10fc0269288865b0cd419683d88123092c04852918d0a1a8a947c161037d4a36313862900514a2e16f812aa4db10e41b0925924fe49b4426528989ce11822b7c56f0b7d4a1e331846ca50b1c64318528391b6225430b52818e2a2304908c8d9119102463349210811f023c0008090a3f310dc019845083ff07fc8d2483d8fa61f7a38bc2b507b11c4e8fc883c8c171c5c3058712a4ff092c335827ea407092c0f883552406023a93ec547239d49ee173827ca4f30b7c0985277909a49b413e52758092473a939c41b2497179412148a991521ffa40fc355103e492a938c547034149be8b58848a4db)) (q (ReplayFast.packedGroup 6 0x50be0c88346a84b0f6c1869424a85b029c0af542b8ca209ca184c7210bc21db2182c309078e0c12a14c1931019502e1f7940aa84f45dc8e3542585520b32a11c28106f11de63bc94218d82506a0e7c735039d507e140941da5b20c0aa0dc4190edd23c64788764a217442c3b2541981e208a2a0bc40f0efa0e6aa0ac80905e5504e154830f113945262059148a823043c56f439b87ce0e6c21641cf839e0ddaa07c4070bb21d9aa06c0c10595502e0c88226a79305d49e454098816451aa03c6e50a554a8e3be92a2a31b04248c65405873a10b21d7c3af06c5500e391876ca8030f9c9c753ff8a12170495253fd85020c0a9fdc3eb0859458e0789162a7f31dcc3609240a7ef0eac15253f5851a48ca9f9c6ab0d4e18c29f8c3fb0ec94bde20492f6a7df1e049d540df81d6037a9f6c2610681037e06f8028a7d7098414d53e9863a0d129f3c5af09e14f9625984f109da4f8e3258462a7c31c0c0d58378a7bf0a1c1b953dda25e1d6a9edc0f302bd4f663608419060601dc18353d587e24f529ebc52302e54f562e1939aa7a70f949e8c6970eb54f3e0c88344a79b09841a153cb87d24ea29e4c6eb06894f1e0778226a78b1e041d253c380ee00a29e0c781085d4efe43385eaa77b0e9c92853bb8d5a03cc16c53b988120e4421453b788120e4421653a5882e4e929dad11504714ece3398472a7630d249d7c3cd05a94eb60cd8426a7570e7421853a9881610ba9d3c70d0ec94e9609091ae874b0e9421853a38f06235a9d0c121060d21e643c88f2a73f12dc2df539d91ca2194267539b81de08b23e5c7d30f954e660289128a21f10241c2910ea72f06ac3818376a72b0a0418051618b8645829c9c5c304594e4603e9192a71f10241c7842ca71b191c98f538b83fa48c29c4c0570276021a98ec1f3263a1fac047512380ea448a9c3c147011d4e160b491a0a70719ac13e5381a63e05048fd537f82d60ca29bec27301f6068a9bdc07725f14aa603a92a903d14de6018814123f64d529bbd2f905fe076c09851a3811a468c04753758c7619f29b9c5dd0ed94dc603c92d0a3e714c48f9536f8ca6128444c536d8cbe19fa9b5c63b00624d8a9b4c4910d014cfe329933ea6cf15ac8bc53658c8a021c9b1c7eb04bd40be323902ea6c3178c88f535f82ba040a411c82307054d7643b8558a6b7013422f50d5892e43529acc63726af00bc0f988d0a6ab18ec98f53538ca6014c2325351a61a023a9a7c08b261b1ea4986534d8cba1224018934b8c764cf29a4c02d23e11a4e34982b8a68f00cc04653458b7e05b429553438c7619648cf931ea57300b402b92b8a68315ac24b88e0a67f014c231533da45e022a2b0c5650ac216fa99dc7a9114e46c299cc49511314cde2a391bea45b196491650df80a2437a44cc04d1131498e3329262a66b199444642f18cca00b409a82f0a667191412f53318cc600b40a191f0a65f12c434a532d863a0dda995c66500b604f4178c2f12653022c900827c8113015c94391ef0111489e0a69226a64f121433e5325840a47628acd159089d212e030884aa64701b40a680b725f94c86036814d040a02ba98fc0370586476a98ec03d04bd4c6e032835525794c662b590dc909702cc09b884aa62f00fc2409311a622097a98ac31d08220dda451c31511461a02989c3ed228107160e28172a623465c4509238a61f19dc3c5530d914e1a02985c1ad0f0d4c261868a62a60f0f1c16c53058c76467a981c19126030fbc2e48426a5ff00fc31d867d114245ac8cb844f23b612e415d9254a05f00fc12f44f58cbe40ba277c4ef0b4e13d297ec66b00d204bc945827ca5f71ab436952f985fe418e3389184919305a44649230a03b418c82b454388260dda29ec5430a79080e101901ca5ef0e3c21452f5881210aa979c5ef104e221a94ac063250e0bac94a52f1863a0d02975c2b50c6141ae8ab868091b3081c975454d85d61ada281c54d08c9080e835850300c6080c23e88d8817302e415c45038a06419a977c40d085d45b631f80b300720b1c06d916d089d4bb626191d4a5d714b40d052e9882a0f62973c1b11ae94b963e99104a5c70efc116528980ca4a22970c40b085940be81792b68d071a0c95b52dba3be482a967c89f257f11f434050d9a416477c44f9276a0bf106c82ac5e5223d1a0e0978682a037227c91c4d678d1a220a281c49f0407359c28190d90406406a6b3c2030a06436482f8d6720a949660c68172a3ef18dc33f50578072496282ac07111c241540319056a037359c80d51f38c8611426b3d1f316d130c66188c530362359a618c1b5036630c28f9cdad036a06cc6b291f3189d45160da846ea1ab151c231505fa1ba436482f485b8c7222e23c7c78f022d212e17391448a07407486e90d921aa0104833806320d241ac830865d027e11b442591df10b6227c28192770cfa12e48fb9064a4af0fac2135253881a08fa8fbc63308c1415e46c9056a3e7104c11f5125863e05ca3dac32302e51e3e3da878e8d07227c340c6830c0a1a023c6c161006a02cc3c650d5a0d2435486c91f6a1bf153489250dd80e6464a86dc5e5048d4366834925700e6494a86bc4b3017d3bbe7768eef0b7d0c2e208830a916f0f341be4203a1ae01bc101801503ca07842099069008e010445b9069223e168c2d784ed1b4a41942629000a1af) (q (ReplayFast.packedGroup 6 0x11c2798f6b0992027c550400787a60f243fa8303060e0b7c310802b000e26a473b864123b61fb4408831507a60f24a2e8306800f0f4c1e487f506060c1c310821b042e001c3d3c1330251001e027821b0432468416f802b042e001c77487a71de60b1c18a880f102622bc3d492ad010e39ac0f581ed03e63a447a38f3986da493a779ce1109063ce23d3c21b0432468404587a30f4e477c4088315058e384431f945f1c393ba616f8e231ed60b1c7d2848f1145001e10d82192342001c7748ef3011e1e943d3916b0f5e20447aa8e2325423daa7aac05900ba3d5418a82c71c22385431f8677089e46547b34ef380b2017410d82192342085c0f58ef31eaa07840ef8f9706da39bc0f98f4a9f2f01642b58f558d0a37ec74882c7099245a2779ce7b03e60a4c7aa4ee980ba11f479c8ef31dd23e1279cc47d1dd23852779c2c7062a203c45792ad1eb63ba633b92489cef00ac2de85b30b5616e44d48e031dee050473b8315101e204c45787a9255a3bac0288e651bca468c043847d00ba3bca6f2c219042e07ac0f981ed1dd23a141b681de8feb1fd46f28eaa9e2f174ca1a4ef3a4923bba73bc6570cee3bb4778805d0c6a122499e4e1fa562022a6f2cde50fea3b544d4825d0fda20446f6821b042e04c471a4de59bca18843fa8ed5135200ac7018dd50c82476c3f4812f1c3e381c02d92629c3f380c320802b23b6465c45087e90f7e387432c867d08fa123c2448e111c2a01449a088e122e637dc6fd8551069a01640f6928e9bcb37fc2d585bd0c42011c27983c107a60b643fa8ed50d0a26a410d82171bca190412e87ed1162204495686a31ece37b473b8e429bdb0bac09b83149bcb011c10d82171dd6132463982eb013e049c71c4c8582ee1e4a3faced50b5616f410d8219234213cc31083c107a60b640278045043608648d0802b04ce37941638c851bce39ac0a08ded1e0e0ba4332805b062a1fd413e4ded843608648d082931e8e3d8c0f986591bda49ac95891a29bdb0f241e7847d091212447ad8f5f22e6238433b91950ad20dda642c2c7099232126f2c685008a086c10c91a11c22375431f8de51c0e387432c945a9bcb0ba4332805b254e09f24d4c9a928c2387a4d4c2c3058e3bca4d3c9a705d60b9c78c49a78b7a16cc2d585b91c760ba48ce49538436085c098462187820f4c16c85bd043216ac10d89531e7238244d48ee50592188478b84f28c433b9416482190436269c26384c91e623ca421f802904a6188423084a3053d26a67048f3907820f4c16c85bd043208542d5821b04a2468401484f31e521104264863f00723cb44d48961019a245c6f68a1f089e02ac4228de50f56519a6f6c4811e69271e78382e71c85254e6f683c107a60b644a985bd043216ac10d8f97058a0b1c7018251234200a427989c71ece28ba728c0ab0951271e16384411c2a086c10c82c51c06468470885ab0b7a13cc70383d3079239441808df305ce1a844e34e5180d219ac7288dd50066120c7d8c21b042e04c48aa82df02664ca27d0d20101153e5e1e083d305b226b27c0c3f90841269e10c821b134e26a40144f679ece131c2618e109ecf38642648f5e935b086410d89ad136200a278bc43f135a00a2304c6090cf539460a891549bdb0f041e982d90432086c70f8ded0052094477982c3135937b61e083d305b2254c78b8e1f0436085c21f84411ece3e0401c866b00d237b477982c30c8e476c72887e89bdb187c1398ded1f413946097927b04fa49e47284ded9e2e11047c080690cd610fc7b384810c7237b47cb884d08d93e5e034866b0436085c3fe88a7256e09f49938e5105be3e5c73bc151024d37b621f8f6708823e042408f1700d200e46f682a302820cdc19c808b1cee3ec43d2916b23e5254e2de82190b56086c1298029087e110427994631c3e3d9c7c0803912a63bcc14a8ded1f420504247946980ba19744d1c6392679254e21f8f670072085416189a912a6033c7d0890908823e0421f8f67090221ac4d187f101561ea46f6946780ba022aa31c5ab0b7a10fc279844128c60b1432089a928ce384470a803f1c3a1974240919fa33e21aaa33c43f006e13247b182c5088210fc7ad86410cba21aca32d197114219eaa31c441087e0854a3182c71352254c26484c7019e3d7c7758f5b12120a546f38f63091214444d15463843208547088e151c0618fc14982951c1a375470e8033091e017432e867d1142229c8b587a908a2023429681eb03e606846fb5461858a380aa2fc21b04324684708865904a6516c01484411c2a120494382950cfa37cc6ea88a7006601743d4808b28bb04cc8aa545b843608648d08e11005601140278dd51bee123c33e88a70f5251640f982931c19516610d8217011e4e2409981291be5515e2889154846b06cc11a545585060a148bc545381ae0892a28c28107260a8a352c6a50d5218c2a27d13f0eb551361428678a897074c0ec8028a89317441078826a8570cfca155447887e110c27554458826178c0ed8242a887173c2e88da0a883104c0e4823e8397178c0e58242a87f104c0eb823ea87b43dc8b285eea87743dc8b285f0a873193c86f8463286f03dc1175435847250ce3ee85eea1ef0f840668224a1df17442e98c4a9fe343bc7f8848321ed50c614083048d1f1a3c25b45378a3214da9fbc0a727ed) (ReplayFast.packedGroup 6 0x85402783370412067a6f3c30312a5378e01680331c21378633191f09bb3474c06d4dd787160d126eac031005a380a483c47d09064b447be4569809e50aa23ac00708ea1b2400384750d1a15a423e8eb307a608641e0821b1bb6192c8d082d3120e37546f08deb058600dc9aa84850fda37a43d893711bae036425c86ae920f0f041e9821b043215a46ed91a105a611d423e8eb3042e1244244933b1c32405c8348f7904920b0c9aa937124da1fa43f881591c9615ac3d48907150a02cc02b8e9926164e2223ac5690432086c23a8dd92342376e6ed848f09223d7a6edcdeb0916379a6ecc4750ad23acc10d82171bb237546f78de11bd60b0c9aa81450fda20446f683151bae0b7c0af81269bb3086410d848f0922122499d8f5f1c32405c7cc90691ef210fc16193550fda1fc440887a9062a0ba47878253268200a474c805104ba39ca23ac56908fa3acc00384751bb2123c2448ddb1c06384470a80310c9613749cc845d1d4237dc2a2945d1be6389c02b936503d607b4a314ddb9c3e18562de85b30b5616e477786151f09376623a8eb31baa37bc6f086158cb218eca32935488eb15a423e8219043646847ba8dd51bde379c32c84811bd23a846eb821b043209442208029009e376405991a11bce00e431c8437248a11d48c991911be2376c2a8867700be05846f1867b06c218527bac21b04324684003848f0d9a3dd2750c3d30792086c10b8131230e492273dce531cf63a84447816103da3c640df834d230945fe02b8059232a38c2742c6211eb5387e8bf829e8ad33acc6ee80071c3e4ceca2c802d0ad23a147db85bd0b6616ac2dc8eef26f24d0c02d805700b23e147858e471d2a4be48d8c36d0549468e7ad934d1dd53a16016933b0b7a08642d5821b234213b42548e851eb63ede32e91f09d0b00b474294691ef13a1612882190436131450f802904ce34ca2b4c0071d66377470f94592676516c7558e1f000e3acc6ee945928c24ceca2d84410432086c12891a10052013c2b48f6b1cd646c401688a1114e45ac3d491a304ba07ac9178e848ad3110401685691142229c8b587a928ce415c8d1825d03d648bc74c4569a56a49dc32b865b0ad23edaa30d33b261a5182a33c219043609448d08029009e39cc82b8e6a9d0b086410d8e851d32468482b8e90a8c300b48d192b9011607ac02d8059245e3a1c3fa8e30a8b700b4161935526f21fb43f8805700b220443d4831523460b7c0f5922f12a638c2a2cd33b28b651847018031261a516404581eb00b2518aa30d45b0882086410d82510c9a46840148e110056013c6fb946128b209740f59463a45e37eaa30c7a50f5245ac45391f3256a49dc7138e230cb6197c3468e2b1c0e1b7c902545b8432086c70a94610cba01748d08e110066268a99dc1470282386270fcddd1d66516c70f81411bfd387e00386c91d6616f42d985ab0b72387ca30933b1dde4d0c7c2533b805a01749a6808b26763bdaa30ce031c2a4d3602e934c9c3f001c364821904364684a308e111c46385401992b500ba387aa30c21b04324684a318f6b1f0a1974a305463843608648d086591d7e51860169277114e1ea4a2fc08b00ba3b12a2dc0070d923acc24d945aa8bb04ec0a08df2a8b7085c1e983c90436464433b83030262269c67a545780d222e2956c0b3026e4a52953c063252d15a62b49178a5431a34902528d84a2094c14e52798c963d9a917c219042e15ac0f0516d8c7218ec79480531dc945a613682d29f2f192c2508f6789ba11827aac21904364a327a3c6230d5d001e0038eb29de705142628aa0800f001c768462189364b4212ec05903da021a06cc0b3026e036a003c3c107a60b64310800701b2377412e80471d7e16ac2de804709e60b1c2648813094e4b4465289a99d8a12047664813813e2a840a28ec884bb00ac6ea8047008a38444d48e031c3a18fc43587f1232e210c45092ed1c32129c9688e15090248e206ccdff000e188401583c107a60b640a088131de6017406c87a71c9e254c16f82ff1e2619ac13e8fb10fee120c8cb8f6304ba014c77847a780ba18d4244865d2679036602e843902820b1c01580b31e8e1e9c7b1805300a23bc473a824904ba1fa43f687f10f0e1ec43d480d902ee021a3d3c14109061e9a7a3c6350912197491792b89de700ac7798141058e3df47a387a50fee203c18a82df1eaa014473789531c8e4adc9c48f0b03da07cc33891851d2a0db47a54f558b7a16ac2798f5b0992123c550851119493d1e31a85bd043216cc2d585b9043645ac8cb825d1dde46847ad84c9091e113a779c1410b7a16ac337919108fa12542798ef328ae0b1c72184c90a222a82779c1410f4e3d8c73bd30d2571204e0a082c70106188401583c107a60b642de85ab09e239dc2638f671f26014c834824926aa1fa43f687f110221ea418a82df12a60564725805710264e2273bc5bd0b5613c40a082c701060f041e982d902be2a82409c02b042a2a845398907098e3d9c06480510f0e05dc7394713889e1c4c04547f58436085c17f81308f4f13248b6400787a60f243fa830705be18841e082d90436085c00387a70056204c73b8dd5008e011470889a91c0618fc18a91db1dd3465c4074e77858e0c5440788af232e4ab412e8e7700a6011c6f04e779bce011477548138b7a16ac7118def058e)))) (q (q (ReplayFast.packedGroup 6 0x193408a8021010606ac43f80811f5619c4902864505be1c6436246459da200445158055005a022c3d187b325a90a2e08a800700aa24147688dd50c2a022c3d2919705163df4796890d10d63bb2145c9051baa3b4408a86151f6e001c041829f051601ec48280551baa3b4408a861501161e8c8ef87a5232e007c79a8ef11c3a393c74d938d27024ab443f8f630c8a3e947d58d671f511856003801114fa18546f1c489145728ac2438f928c2b3df470a84911ef21b2430a4a2b8912120c7cb8f6290b729f47968f351e7a19648f84115800e020c03f8115053d0bc624a9278833f3cd42478f28822b001c03c807f00fa015448280831da20a8c08a86c91106067c79e8f291e0238fc79a8e09091e0bc20cfc19f1456394c7278e3b10b6390a515cdff0f461ea409788a7132a223c99a8fa4932b3c4c78c92b51e0d220e24a9016833f3b4423e90171bc6220c4ca848f1e0e3a440cf888f1cd61ff43d4825c932b220c6f18e1d1d363c4c4ca8e569107393c2478e42822b020c003807f05460f2403c83d3060201f402a8011120a05644418a2b022a393c2488e4a822b11f40418ed11d1612446ed8e991c323c3c9f1802d01660b9c2a381151ce61e8c12e4e8b9c3a3a6c7898995005a395e05981150f46067c12e8e74945701e403e807f00aa28ac70e8e9b1c9e3c4c4ca8f66945701fc03c8a2b003e3b44346864d004219bc318807900fa01fc02a8e8b1c7638c46f9865f005a022c3d187a9025e229c92d867d1cb218dc36f8e569d1701fc6ff87a3025e4adc7574dffa57237fa441c00700f201fc03e801f1da23c0471f8f351c123a2c798865f005a124499592b91e7a1e943d187a90d1a19bc8b5812f114e415c92d8f291e86220c8fb8f3ea03b45dc3ad501789ba46624d4c05113513dd627192189ecf00b495c80b3022a1e8a7aac04d09be4862779c3d30782085410d80ff0206012c16a4ee9890611b2708c2190436094c03f80289c07191c01f91fb23b537de0f8808e9be3016c0454def8916407208ac24b0f6604bc13e8279022a18340db87869bd7124432f934a9bd33d548c84de78bb208e24a9c07912a5341e03b81309347376c4d18f5e994b0f943ad4adda232108254fc15f025929f679a84891e5928ae4d38ab2939305fc68349a98432085493849a1a6aa3ba418a4997a56249aa3dec2e92556498a0c1c7bd030524160038eb31bfe04dc0a08e3500da3772104c03f0c8e27249c64007800e08243668ede9027192c02384a31ecd18a64d48ebe841324147c982090c52094c4d089051ebe18e470c85bd0b5613b475983d304320f0410d8297052a0b4c4cb9069263e465c4508813005211047bc89c78902197493b4813878208541e78043013e0d044098b97019e2a62482c5bd0b5608243148253134213b475983d304320f0410a83cf043637fc0a28297052a0b4c4e384410052010c04f80a5068229f4515848b120a2a62515cf631de20b0c77949c7938e3d8c7788f7d098a00e4161864723b611fc4e4d15f089d271e2de85b30b5616e44d689c720ae4074422865d0f2e4d5477749c79eb63bac32e89c5a60a4d524d6c48509163d6a4cbce19058641a2482cdf71c2118a63148de70c5224148aa491989324dc2482c6291d6608246f783c107a60b4c48c8905121a02ac9b8490d8b7a16cc2d585b91c2a0b0c7774905813e26b2314c91907820f4c6f782d31d9208247598007121a18a44aa8037058626549aa87ed0fe21ec4421890520ae271a482c1450c96011c4d089050156118425c80d91c8e011c7aa878a932b393c1738f1292ab3b8c1738e388c533acc48683c907a60c0448c83c11bde0b4c1048215132e18a44ca89550586035c77689c50f1647724cbcec91d6624340a283c907a60c0448c82090432086c6f489969343086410d843f008e00a2486c3c907a60c0448c8ec904123acc70a8e071be604fc17384410432086c4d08f5500524644055890c9343027c55949199d92082475983d304320f2410d8deb13420c0448c8e071be604fc17389c9132f2acc04f802892330f241e989a1060216f46f583c11bde0b4c76482091d66001c2d58997123213b454f84c514562b741618ca501423bca56ec1451dc640b471c866b01660b9c94b4a2b8432086c515802892330f241e98301132e051410c821b008e00a451080ab1231265e10c821b08fe2a7c023899700512a7e7758e431e0e0b0c1738c74934337ac1e083d31bde0b4c76482091d66001c2de85ab1bfe37c427689a1090a11fc7b149a1828a08544d080a5013e29f656e8a7d01ae2a7a4d0c219043626840144df18432086c0238029132e26864d080ab22a926864d082c31d55265e1e083cf08fa12149f18ef10a8a151c1618349132d379e1e983c91bcd37ae764843f1bd63844703847f0cd6436470e4deb9be20f041e98def05a616f42d5843f09da006476482091d66086c10b8129135a37ac6fbc2c31dd537ae262847f1bd537c61e9843f1d923acc1e483011be2272c6fb8f131e0e1974242901c9bef19ac1738e4308fe40747274df19c0e37cc17389ca9bdf3b2410d8219234216f42d584ed04a2082402280291bd23acc6ff821b04320944022802923423afc0a284c508fe245c6f5c0ab143d37a62208ec48aeb022c900926288eb016c2ba9262841311d4766419f8432) (ReplayFast.packedGroup 6 0x1f9c3d287a9232e229c43592b524ee399432d91f30dbd1f9e04580571c691e5e10b884522d61eac450808b011e49dc02b805903d6196c7188e5906e2493a36fcef71dfe3bec34686df0c92481239ec2170266051c09e92151c7d005e3418011002e04cc0a3813d0fcd005e34180110516045400b808b011e016c02c81eb245e3a1a00bc01f0d06012c024804d002e0a2c08a87a9114e1cf43cb805b1bd51e5e3d488a70f4a45ac2208ed11e0e2654733868d0cde47cc93b8f1d0cb6192479086df0c611cf67758ee30c724db2341c28b022a110400f8ed10432086c70886830972139c39e87970fd6022c3d287a322d604bc42d91d51dd63c1c128888f005201e444047eb8432086c02a805b005209447714797822a1104708808304b20a7a39eced1042a086c099814701fa1e5c8af885a8d0704542208e11003e020c76882150436191608282d1053d0a2e08a8441003e020c7688215043600ac0198031005e19147088147024e139c08282bb05a23b8c34188a311020b7c4a941279dd639ac32682d104e60cdc1514115803e3b4408a828b024e00ac0198031005e1cf42738ebe8e7b085410d810505a23bac732864b0a8e1192093ced1042a086c09388490fd604cc07f8f7501fa2a7c15d82d1108a1cf483447eb9092049c7db87ea953f12e443f88aa8fd73b4410a821b1ef2138c7ba814f020a391c15d82d100ae3bb404587eb10d52126093814710921e94a2f4849828e3b442de82150b6616ac2dc821b22d6465c4248ebf23aa12e408282bb05a221ac7db8eee9093051c76885bd042a16cc2d585b90436192c2738465020a151415d82d110d63bbc77d805d0cba18dc04592b1264d049e7688011009a01240258849153e12e4076812722d621fc7ad88ab1dd6359e0a3934c9093012c0248011057603ac093919710d63aaa093c1270432085c3d288490116023409d81eb1d8a1974237855122aa078471781ed1c61049e10d821700ba016c02b8f0b1c8e0bfc0934a9f809601240268215042e040c0998a9f0f4a022c047805d00b601640f58f5b1cde3bb47858e950c724c7479c8f4a953f468c8b586391f6e39bc776931d23e63d2c3a48f8885173b4410a821b1e5a0174145864501161e943d4916b232e229c3cb885b020a45b491c485b8972138c2738f3123aa3ca23cbced105760b444358ee48c8b085410d8644851701747688215043604cc145802b006603fc2738f28851704cc768821504360a2c07f8f7501fa12e42738f3105760b4479491d51dca211439ec79710d50a2e099865d042a012c772873d009a3ca48b6865d097249bc2274115803e3b4408a813305163cb479e805d10b629f610a821b01fe1ab407e485ba2da48b239ec1030576216a145c1331da216f42d985ab0b7204ec0a3828b0e7a46747cc8f750022455242dc86b23c211b239ec65d1da2085439e88ab2432040c015804d00960aec775863b233d1cf632e805d108e4ad2145ced1042a3e147bc84e31eea3d54081802b00963d6c15d8eed256a466c4354115803e086410a82170516094c42d81151f6e3e1432c873d256a18e445088a722d61ea4228808b011e14b402a805903d63a540ef836d1e9607cc93a8e6e8e7b3b4410c821b1eb610fc02680290e7a01549a54a2b85a241a2455c4e309ce3d7a08ac2531da2086410d80010056000c0198031005e22ac39e9295110201dc014843f234639ac168942b022a3dba39ec5bd042a16cc2d585b904363bbc39e8f5a9157085410d8f6b0e7a3bda440c2150436390c39e8e3890b7007c76882150436216c322c02b110115d60a791548517007c768821504360a2c02d865f0aea3cb479e88ab1c7e19148f88881806600c47948ee50e7b139c16881048c8b016c008802b1f6115d614585751da9185627384a88aeb197c02d91f48517007c0418ed11e163c6402e934d1dc61934168804b054609cc19c8f1d022b18dc916401f9da2001c482801100aa04541458077003e18542ba8e071e163c64016933101163c3c3d488a71f2e26522bac007051601dc00f8ed1022a18542ba807500aa241432f8645005a382470a8dfb1ace388ca2b92030c6e383439e8e268c8b197c0038055120a022c3d1812f253a191417491f11e59191632f890523e23e122bac00700aa241479a8e1d1e263e9401685748c2b001c00886150c8a28ac7be4645891229f200fced10d1a001c145807500ee045402a8011120a1b24440801f0c8a2a7c16f8de3120a001c02a8115051601dc03a86451baa38747038d670cba4a7436f812f1c4e227c8fb4dd5800e0154482802d01161e8c0978007051601dc02a8ecd253a3aba00fc007051601dc00f802101063b44318864d053d220676886c90cda22047be8e151e163a547bc8f8d005a12447d0925a91033b446b3802d1baa28ac7898e9b11023eaa6eac489269d359e70e8dfb1c0e38ac2448880953f0a2c76886c90106085c54f46459efa38547bc802d09224d3a145c1151da20a2c3228f7d1c8e385473b8a7d89223de423e848f202e3d6a322c00700aa241432284890cba4d2432e84891be649a46ff487f8c72113a322c00700aa00444828ed11e6a3874727802d1456022c3d1812f0c8a3a6c03d8f130f6719ac44646459da23cd47278e1d000e004451592ad1f4a1a344828055005a022c3d191df0516)) (q (ReplayFast.packedGroup 6 0x1a49c14e1980fa48ba01ec03d23e53856037938a9c230fc49cd4e0d8b8e4eb2704c05121a9381e03e93409c0710348d7483b842a20ea122c217048911d6326847484ff193c13f48e180fe23826ffc053246d37ee20681ca8d871064361828522a537ce210913d28a537ae213822d016e45f26f4c199045d375e18e819b1bad37962ec88dd11d2445c47588390472503c17591a69bc7101c3b24ddb87ca1f4c88d822327924b726eac17f153f0f941114a7d850248ca515c5d5274d288627584ef0b6a03042a78175043d26b62ee84150ed9269e1ed8313083d268e22e85c9287126562ec911711d608dc1ac876492ab17442f749538f1a18c43a8832122652436077940a8f1b0a1435f91528dc706441cf834706821b8c18f86310d7e1e32483c0f12851241639183769157173c2f748938d82223e3b9810684570fbc1154183816600d40c1488d8bae06cc11b48818bbe1e14301485b8bde21268da87648feb10449ca47eb8bca106c3b647e78392104c1b947bf879a0ef43cbc26105a91e361818307016e4f0a39ec3ed074209849d793cc8dbf01dc91146458b9208b2314c0cf044916f620c86c10ed516ce38f92848b57106c2f281070eda1af4942457581de0fc413083a122760a941e68095013e0d040c492128a07106c86d44d9876e0fd426c841e89cb0fd418682a9083e0ee426cc34f05e511d602582d104e5119e26c84e50b7d0bc602d929c8517465c817427f80a2140a12fc06f02d207f40f241158432086c08a419fa58e09f2043c35504fd005e0cf801700e6127c2338de8803f02bc105829c802f005c6ee8ecd05163b442338087003e001c19a825f0432086c5108a230051097e4d68f7909023d7a00fc08708ce3b341458ed107820f3c038806d04be007c7858f791c8e4adc173813f0ff211d440889ad062a192c92e91e9066a0aec486854704e60a641a2401f80da38d41458ecd010e097c038806f00aa119c7688215043615d423a8095120a04fc19a80fd01fe0bc47af82bb097241a431c801e8aeb10e47688481090a3d7c7878e990c9647a419a824b256e151c70c87f70f1a39ca23ac09515bd097e1e4807107a601b418082171e5a3cc471f848519ea313c04a9410810f119c1458ed107a60f24409825f010e001c038806d060215d423a8eb28aeb01b471a447580e218a475782e7012a2aba233c0110082001a178c21504360b4407e401f807e007a145c0171bba0a2c04d800685173b4402080ab14f9097e0a98f74833f005c6ee4127807e191c8ed408782663dd4482402b8042483200fc44f22be476a00bc0831da2007c00b847d066a067c01584890922123c6ed88ab1eb6021c008804b1c3d021e2208ed1042a086c7088f75020a3c1c0a782bb05a2197c7218eeb111a00c4449886a8057005c00f8ed108fa0cd40cf8083042a086c7b18483091a3df47c9844109c600ac7088644805712347c984831efa00cc23e83d307920044024802b120e39d47d28ea11c9e0c1c02b8127010e11d43d18f130f7e19dc4709173232a15441a6928f1d35049e0f581ed245e3a6a08ac251009600a2015c1330276455472740179d9a007c0418ed1042a086c08a8441002e097c0158033006200bc70888ab024e04142d98a2a84bf005c08a801f1da2097c14582f10b7a0a2c22084671c2201347428f5e85e3007c08a825f08820bc4708804d0092012c3cb42f1803e045400b825f05163b4410c821b05e246842d990691f323cc4787863b0b550bc6783857500b63ca4721813b05e2022a2d9c64b26710bc679489a70b650a2e76888ab042a086c008805500fe01e408292190dbe0b4409982f11dd64dac045425f802e045400f8ed1042a086c223825f0516004402a80790dbe138c3648f75020a04cc15d82d10116380c77289550b651b7e798873d1e1d0a2e12f80171da20a2c2dec6c91e1e016c2de865f0dbe3ec439ece4b02763e8444746df8d923b422deced10d923cc2145c25f0c72111c00b81150882007c041828b1e023cc402d85bd0d07012c14f45bd9da2138c10c821504363dd401481050266094415d8e031dc90a2e2ba89a70516015c2d985b98276022a2d9c7a30f5204bc453929d13290a2e71d828b0b57016c45c4575810604248aa828b0266053c32c8f0f00b6268a12fc017022a110400f807f1c22012412f81331d6604ec2ba91551c5d15d62d9813308823844025867700fe18e409d85ab1142229c8cb87a90fce02348aa85748b6701fc3fa86211e6204ec725425f822a1104708801f0092012c31c87eb00fe005c0418ed1042a16cc3d287a322d6465c09787bf153e097c3fa862120d221ac15d935e84bf01fc2208e11009618e4024808307a60f242dc830722e60a941b685bd04be3b922dec6770aea01fc95a8f991cf6126c2a888e08b7304242d545b388823844024804b0c721fac33b807f0116015c2ba87f50b574ad4145457580ae45fc725428b8b7a16cc2d585b9233a15d47cc4017822a007c145868300220134024804b002e1cf436f87f50f2e18e434087eb8022228445391970f52022c047805903d61f9c9178e5c8fcf097c6f247979dd639ac31d8f6b0cb219f4450919723a11b7e008804d0e7a012c36f8eeb1c8618ec02b936301151b7e008873d0096012427b844101063b4410a879723aa12e40ae81030576) (q (ReplayFast.packedGroup 6 0x1124432869709a50bd60c882f49e630f7c7988261054a081c13083ed05da0d0447387bf0f3a1ab48fd4f3187be0c448d3883122363c1e7d2875b1a2b1a5c39e42f586220bd21adc21104660aa41ad91b289b30f7c7988422869f03ec7bc42f5a34e20c488d83df05db3e947d041cf9a16345417682f5063a073c7b184d9234d0bd620a831d03922412176cf071e8634547b182ed0d6204cc2f2841b241a35dc68583df248e32ec5f587d10fa60aa41078809104a20c417a834f083d3cc641887d3248d345668a8f07826647ca68ac2ed02663c1a5f7c6fb068d0bb61b282ec89b31364417488f9ec60f7c1fb91b3234e2e8c417883110121f4c88d8ddb1eaa0bcc11187590eb60efc65981750dd61a5c997834704d24782405cddb10610d963b9924085db223c7948bef05da0d946bb44e58682172412c940d045d0d967b18f4307be108c272888f1e860f7c4178831222e446c1b28c19047217343b883c50fc73e947154365905e445c3b9876918c617841b244e5911e3454685872107be318c10883650fc61f9440584e51975136688b84d89a2b223c7a1882f222e1c848108c191e623452810c721105e445c44784d998c60d967728dcc85db2fbc1768ce5192e1f645e842ed97de223c7b18f4307be0bb4211882f1062445c3e9926f047217343b9876885db342c7b18f4305da1c841b287d1248d0d961ef911710120d9426c820f104a0aa46028ee519850bb67b18f4307be20bc418911710121f4c937821104663b94176835505e61c841548cc285db206c3819021212e1b7c176907106b70d6c412526f980a43dc5c85203a406325a923ccbb21ee2faa5f7c1330ebe48643b986d10dae1ab428a43b784c20a721b2cb911dca2fba176c3b705da0d92922c403047148f688f804b244948de10c831f226548ce1f29229a452088a86ac12521a948be0cb94369dcb043c2018ee4a45b48646ca5229a2a24b7290cc5970e7548368ee940aa40743dc5e84d6f97a218a46b751fb976e18a468151f58a0a4bea8d1c26d24353cf60838f07883617948d18f3c8e771cec6e88f0723e73ca47afc12d0ee640aa783cdd11a923d7c39d802b1e0d47867db8631055227428eed11f016e3c7279ec6bd0d720fb420d85e5042e447c78e8f3d016e0b6a783c7731e0d0b6e1f686ab04de0b6a8e9cddb0fbd46ee2f29126a3670fdc8d382a9282a20ba7bacf750fbd468e88f80bd1e3946760c48197005100ae20a831d0ee63ea492087231f1a473435c86bd0fd60dd41bb85970056481401381e0a337168c1175187a27a108a8bfd119084545de22a84eea1130fbc91448d1a23208e239dcdd11ebe35243b985bd0d82224c36b916d19760c4c2cb92470e76129c24d84a120fe42248438fcb208a420c8408637006607c4468516d8d82224c1568f3f27b2485489d515f87ee0fe460c5055a896090a44dc89b00ee41528aac0c11c3d44e63f587231e0d436e1e683bf07a63daa86cc3cd077e0d0a86ac1230051415e0c380289af7090c89c81e496b32d646bd81b3187540be18e8fb0a05b0c843744fb7936626dc3184fb185020dd23e7c7cf106d115e13484569f57325c1c08b2a9f530c8437a91ba9f4b1bac3ac4fa184c20d1a7ccc72123653e4e18f80288f2f0fb43cb4f8d8df61d327c4c3ed2266450c19086309f0b1f7c7ba8bdc9efb0bcc1ad82329c1b0fbc7068e351e393de62e4822e9eeb1f4c87b47338dd60d22396c7330e593dbe0c48028857312c425982b89eb7109c7ad822c9ed7450c97583d89ecf0fe41fa8c3a9ec70c441898c7a9e870fdc7a14f5f874235227adc04902013d5688d87d3238e18a45d14f4b86263a6a7a1c3f519c9050e0a190029e7f10648bd4f3d8e9e179420d911f1e3a450c01280bd0c623ce619083d89e6b043c11c4f31837608ca73bce7706913cb61ec9143056218c2794cd0b021e318a790cadd23913c76121911f00ea04aa78cc29305a93c4e3b9908c9e1f446420f4f0b809a1192783c5e508361fac121911f0e4201d49654f018046079277fc06d0a053bee05e82b886570cac1ec4ef784c23962778c5e508361dc2777c19b045d3bb618891a68e5b1cb43184deb8b8e37aa166c6a105993bae1fa913e9dd320e42104ee58bae08e2771c3f904713b563e986289da30fc407d82d89d5f043c755c1b104653a8636086d09d370f7c8e3889d11d20ecc41c84229d33104c1ec4e9584c21efc1a04e9187de3832745c1bb1d0f175c11b4e8584d20a926e9c1ab04ea4a646e9445788ae195273dc6311ce60a3c1ba4e77879a0b6a73ac6ed250539ce38e87270c6139be71383c512a50b3606882cc900f20b44034543863a150a735c3ef084d399e0568e6584c20a9272ec3ed04de396615682d49caf1aec35f86309ca701249be4e4f8cbe49aa725c3df289d391e03d93769c8712149164e3f8c8e4c5a71dc65d264d13d624584f49c7312049624e35802648f26ebc6fd1bad268e32789a28abb173c2ae4e318cb249aa717c05d1dd1073e20a81ce846b175c11a425d805e0972715c3ef279d389e1f693cc8f43018493d4213849e1e820b3c21302cd1e4612787908637093c18d42ab849a0aaa40cc43b1031205e21d8816895f10ec25748018876200240ac43b1029207e0f7881e9c470f84a294de38bb2378a515c4011455387e1f282249c3b) (ReplayFast.packedGroup 6 0x88a95cc1cd27e94ad61f6826d02f145b61f6826d22d94ab600c802703414aae2ec8407063a0dd4942898d8e0606ac4c6529d8b5e038c05f529787ca18a294ac6b1281d4066096901885db0bb49f78d94a51f1bac1a1502d8a4a1c6c37a902c8fcf101c2ec87e7281d3fae2408fea9ddf101c777472f87ca1cba942c31d06e53bfe0378efe8e670f94399527ba22e223a93cc24300ea447a93bc3ed032e03d4113527591ba23ac51552718b5a090a923c041015d49063bb842ca453175c2038a2b03761f9a197c32f07b148661f6826d032e0d028fdc31d0e460dd26c2c0851b09475e91e918180de07928b6c04105a53bbe156830122a604243588eef1bcd44ce2059110a22b0a9414e80712445418e03890629ecf010c1a34eefa22a503a737c1d727bd397639187ea9c8f111c29a4a09882e44ca17ac6ab1cb90bb617682ad05ea08541f6812902660f7c1308d6f22760b5407a86ab0d4e0e841db91d704a60a1490c83fb035e237447488390842391c5048e6e9c8f0fec15683ed04c20b5435386ab070226544a28b17082e254a0d7c26107da4f4416a417981ea0b4a0b3c1af02f2059a4e8c7290e77076c1bb42ed85ea0fb409483df04c21cec1fd83a1076e0a94129807105da23a441c8eed08422cf44e8838119ca0c741448e2706821bd40cb818927e6484c16a42ed84a6391c1769185032e06243138029242645b239dc26105ea0fb409481330e760e841db82a500e202bc07a804322760f341a04e47870e0c747234bb78b8e3bba447c5d92391131e263875a85eb0bd44478d6f176d3ca618e9021226a1d448c04d6f84c20e1c140829c976f0c7418883ed176e09841c383df06860d0437581752451223e0948f29111e35bc15687969adf0f7c34b86ad0eb6239c474879d107235bc7a1c3f507021082447c3df055a0fb458182612276223c16a4f2985ea0c440948f43167a33941c083df04c22edc1f6842110621f4c88d91fb0e661ab43df473384464b740ba87328cd3076412042f587420bd4334831d07f60f7c21188312236391e7d28e268cd304a417a83fb1e7a20c488d87d307be0bb483f817504462f4217ac2f50e96423217acdd11e520bd4794874f083248dc09486691ece3cf44188e4717a241fa723c3df0e5d19a620c82df0bca0914121911f03ca048c2a88f990e42391c845906f20fe0d5c305866911aa1ffc13d489b8bca106c44d523d863e05a41a04f3d884a108c1ee8bd196060e045e84f29826637443b98f3d1e5148361e683489e7b1dcc79e42f78bca041c3f58243223e1ac438181ab02120bda8f9c3df0eb13ca6099812d1e5240aa8f0c295060146366028f3518f5460618e913508221d4c73d516d81c644ea895c66d0e6d39be9f986f51cdd3df60608f5584c20b5a798c6fb04d20d1a789c6ad05ad16ae08386b90b553ba613383409d67099c1a34bf384b20d0a5d1d2c10c511b8e0878f7c86b70f743144129874604a20e7c41b0bca4832094c35b039e04cc094821507de0644371831d08220d04133940b260644ac08085a905660f624d9cee911e91b8e1ad86e313660fec1ef8423105e23ac6bb8a2b0b1237324dbc4e30a2926ce0e7835b025237440c883ef0d821b8c65d8e9b1b72172411787730dae138c368498d9bc61f9e88a823689b3378c9cb823682530d6c09484d90dc70c4c65d44d987f61362094c1cf0dc60c741408a7d0fce073409486c11ba104a61408411026650c418182b302511b8e1ad83df0dc635fc5f98cc707ea1f6e3e983130c911b8e0e7835b07be1b04789831317461b8c3ed88e90eb61a5c4b4c7730da11b8e18989b3136e1b0420c83df0c5232cc3b98fa90b7a1b4438f86a48c9320c4211425784ae3e4a1adc35b07da073c4b481910c920c749f6464983220fec15683ed07be098489d82ed285e0b541a080f511ba23a432486a704ae0f1447588390dc610845048995145626340e58a5897230fec798496987da25a418e8261050229f41a081fd053525aea07918d1bcd25a61fd82ad07da0f7c130913b05aa030434b86ad0d4e1aac00b875b11ba239c474879d1072387c6b7842112d625a44ca8953082e2e4217aceb505e9223e34b80c10eb61f8e8a88e1e8e5f446c3e98e1f0eb6030434b931289cb168c9f3435b9ba2073c099916c85eb3acc89a41cf839e0d6c17a8f63063a0f7c27283fb084620c43e98f551ec60f7c1fd84231062446c18e87e307f63d8c1ef8423105e445c79a88310fa649bc7b183df07f6108c41788eb063a104c3f381c904ea094c1bb87030cea1d943b185cd0baa1ac412381092366330c397888e89cb3d8c1ef8d19198e469c74d82a9106237143e9880317e60fbc0c884e4a12f06449f650718ea60ac41ec502187da09bc37d83429efb084488b88091efa20921adc2f51ec63d0c1ef842310621f4c1ad8f5598f63a6c87b8d0326062eda1adcf4305ea3d8c1ef84231062446c0e781331eaa40847948f431ec60f7c211882f222e0d6c6f38c6286b70f7c211882f222e35fc663835b18d540861f79303281644ac2d187590dd638aca1783c524793cd62ec8f349ef31ac43694f5585ea3d0c7b184d897e7331c87b8bf29e6323744748d11932a3ba267dc1c725ad0bd61f683df1e62064498191812816030417a8d031a22098473382ed068233ec47287bf09f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f461ef875a86c70b841b153cf8afe1c0246fc67311bd4f362248532829713ec0a553c987d64bba768c6ad1da14f0e253929aa76b186432693408acf18942b353af872a29f24c6c4110502101c2ec8a7d131a0dd2633cc6716ed4eb6358922ea74f099416946f984ca0b5a22cc6f908b14e6e1d582a2a733008c00e812aa72f1ddc9db539587d24a7a9c5c69705ad4dae203936aa7070c941ba537d85021044777522f850210448a946e987f648ba294c5290dd14dde39f9376a6af18d49ab53778e8a1ba2819d03321d204ec7fa53638ea20c9c1ec53498046005407f5317a22e23ac4b5530b8d621d825d1c31117454bae188908ca59f098c965c0a305494aae13180f905ad49be02080fea49f0c8c1bb4d7f87ea0fec6bf5241872a0dd2916c3bd06ed483e20993168fcb1044140838d241e1f944798de3281e1c0c358941ca41f0e3420385d9134e08dc08481ab22ef45dc3fa5203882a1c8c8ecc7770ed9460e3bd88d6a2ef0f3453e514f871a494244ec89d0fa9451e3b98e5ca0ff0c8c53e469385f61a4a837c28d0601411619285218de614827c2d11711d613641e6896a9e7b0ab46c688ef0fbe25aa745c50522ed116622c86549c2b0fd42104d8d87ca1f4c88d8d8c92d7101c4b54de787fe3a2a6c6ce1f229e1d6a6c2c7d3044532b6036812a98d71be43184c5b80220682624c345009e0d0a5eec04305352f46183830300ee4852595c01b002204024cac401132a1f4258bc5d9080e08da4dbc4071329269e2038de682530e8409442ed8b8a13cc2da854e82534c2c4db8b17062604a4176831d134e4cac1a682df02660a048379087053a0a8c32f827b04ce02bc09792ce962f483c6ca42ed936e0bb465d920f162e483c83f83131b292c5e6bb8d9507022dda4dbd20f2595269e4d3838b0252269c9fc8b170252269c208831d05da0a0453e8375165630146358c49062626dc846872907de1ce41518e1506892cae094841105024aac6e849b796563014624926f07c626da595cb2b09b20f8c3e8882f21ee4ce45ee4b2b9942331c1ef83f9084613644174b17a21e269e1d089a6936f44f499c49a79b1a36145e8875f026648b43b989a707de04a436081332836168c11686d1136e1b5a4d3cd7705da2cac58b81290d820ffc4d3877307fe506c2f09362934f1f7c88b87d3105e43dc5818bdd0702269a595c13318b62cac6028cad03623f34823924f23b136369658d8582522f4420c83e724812f461769147241e2f4461d8c05162f31249758b1697a335dc1769147241e4ddc7c282ed26ee0f8c1ff812917a20fbc1088f3d0362223c3ef87e1222e1f9488d87cd105e23cc8e38de3281e1ac46c2907f267241141ab8d8d20de17241419183084d361688d91c707c60c4c6c6875b0d2e0afc36987bb0a0a0d4c6c281f89e7b0ffc5b2934920fe4ce44ca882e97a32f4464b8d7f240635841fd87d3062620c479e4bd1a6ee2f447c2cda325d62e025e8cbd120fe4d241898f85111d2f461ff89950fa243dc5e88bdca5d70c4c975537787fe328462d8b2b198e0f7c9b5c4212232223a907c12907ce483a8a3d2cb228e04a420592caa6cb0acc07290d6a6c73a2c6e64cad995a2caa9a4cb6506262caa633c1b50362319a99dc175045d4cd6358810906094cae0eb93f4a52b065c1388346a45f26cc3b3425584aa094c18151b3a81e101c2ec93b4a31b0a14182515f863a1bec37a8e7a8e2f1d4c38b42a791d64a541ff8211222e23ac6f3835f0212209415383069f57075c0e880289f4b01ec180435f880217646f1835f046d3ce63a88f389edf012402583469dd301247744eff8836477275bc011025504a61d081288d2702f43494e9b9dfe02ba706c5c907de48ba6e9c3ef032e3ba262dcfab19412fce1ac81f4967b0f6c211489d8f9a07da41dce9107de08542e49303107638d444e412982521dcc99d489d9ede39aa119c6eb02ea14da094cdd10466342c9859363061e0aa444e83e3266a0fbc10a8133167a0c742098d951b7204a48d385c91c1a20c411685b11006446c06083d91f4a4d224e8c41313a12cf6685930b26c62cf499a4a35946a28e40144b3d880a0c3c154889d07c60fbc6ca8db91aee04a48d385c916ee20c411683812236030475b87590dd64caa371c6fd211108ce99a82ed26c63d8c9b2812922be46343718d0b05520c741ed84231062446c401882f222e3a6c59e810f1e6a3b948d98dd304652cf61f78c5b0b921d6411686eb01822fca371d15f07b6108c4179117167a0aa43718c62967b306468c8b3d111e33929b2cd9526c71e0499d44d98bb2101c88b88eb09b14d7e20a9402a6970d0432883449cdf104c73753498596096486c4e99863a3a62995c80326561eea99dc2ed086242347b1cf63267633c28c6cca1198e0f7c99c911923194d0614e82a500e2461215cc2b907b120b628286ce899f20b4267533b86220c3c6504eb3832a3aca99acbeb266a342c3ec930aa6730fec2115335a4a23652998c7771cb94cae18b8bf397e60b2a993c5e3048d0e6e2078777073544be89784229b0b36145b2531da25e4b7239dc31d0e7532b60428caca62f178c0ed82468dc7445c3718f351afd4c2e1768cbaa60b103c92052f9835607da975c38120fd4b5e89e8420a5ab012490e47cb8f9607ea965c1291b294b1e1ee92c582fe) (ReplayFast.packedGroup 6 0x1cdc336920b1f0d11be3a9874f0aa211bc788409185323aeca86812f01223b72236c0ad052a54348ef931908da3c32734c56b272138f61e883cb052a0a641bd837508821d4c3a882512a0e18c478486511e3e00f4734856b04bd02b6056847b1c793c46a848f869c7b0a5471e40ad852a02b471ecec700d23ac266dcf4d00d23c12056c295053202b47588ebb06ae3b72056c3d107960a5414c83752a1a3c0c097875307aa1d3c056830119b638f495b82e908e2395271ec7530e9e38f417584711e35336e13d8cdb1c7a12740558f11027e2aaa056c2952a1a04bc056827b1d6102b614a82992a1a3c0c3a9874f05be02b479182e91f7211c633786c4815b0a5475882950532543478182e905be0f441e5837500de4844a8780ad015611043a987510e9e09440958f010aa211c438a86310d8a1b6c3288fb4aa1f0a5414c83d107960dd46b24f03825e3c0c79392891d1a543c7a2835724fe3cbc98cc49f2631543e8ef837b24163cbaa86c89f2a171a0476755098cda1b12a83c7530ea2094421f86530c61541616f86c4aa073c541ab83d5079619bc1818fa705d2127c66d5501a4d647dc7d954ff8cba197c78654fd9d623ad495b8e369ee318e431b8f70a9f701a40cf54f9a64a53de022829ca9eb0b148ed54f391524adaa78c06105ce067aa77c063257553b61f58226a9d719c414f419f8cbe067aa74c95508663852a73c17f113a4b12a72c3e9085d470e1fc85d32385538e41b94e190ce17baa6fc17f153e459445551d9881e4762a6ec5df081a090a307c6f10c1e1a8aa6dc0f109dd4ace01692b2a9b3016404652098cd64822a6bc2c504b5535620d8242a9a7461c882510b87f617548859338a77f4efc9f848498ba2212262dc01d18b541562069054a9a306c41ff83329cef0fb41308e76a99f10cc2f950e5880a216a871d0e5091e122487152ef91961c528fdc38b23f500ae1c5802a876f0e841db4e35842a38d283fc39320fd3ace1cf8eb29baf0fbc6eb452987d24bba193c3270a510f4e1e980170d2e0f0416c526980d249a2464c075119153361f7919d04ae0d22a5bc3dd296d4d8e10c93629c970fd4725545f9422517c4cf4de587ee37928dbc5d1236e17ba23cc56b08f1532e1fd83f707ea339aa64c34321be0d02a63c3e30eb153161f08224a9870eec1bb54c19722471aa5fd1c7173552f66178a2b189552ee00d8011020952e67118c8ea96f4b5c11241c5830e0712a5ac5d10ba6173c6345439821e50e2a59c5d10ba62a52a58d151238d52be1fc888ca46301ec91854ad8fa6387c06083ed05b20f346ed51139bb6387c1e69112a3c70fe48f15245a38e2a72873c10f2489407e94b8ba49ff709fc86c447980fa11e23eec7dd0be13ef633b86309f77174c3e887d3222e221c11c813f0be13c2e80f8fbb1f7a05047fd469589ce3c2a15bc2b70d294396872848321cd52ae1909376a94f1beca5354a9a8ba117aa53c26f0ca952962e891c2a9473f7c7ed84811fb951d6a3a854ea943186423c549f87c2088a9dfd3bf11e5212642485f0a93b0c441898c7ca9370f141dd8342a933132480554978dfa153a0d0c16d0341468e1f682d523460b62a4ac3fb23713dbe7b7921aa92745cc1514bb787de2eda18fc523063d3a6610b8e989be70f846f95491a33a109aa47c79f134d5236060948b87ba089299cc3df2671522699f84eea90f2b9427c8ae29c73017471c54859ede48920e2c5270389520ea418b9b06222e52a41c313061e2eaa327d1c7150911768cc845d237e193c1a34aa195422b4a7e5cfcb08bd52065ef8d8f019e2b6aa3fc3fb225d5176029945c90b7174442d4fcb87de065c026822682873f2c0a1547d87de095c1a2834304a24672a3dc5c909d551e61ef8f80a8ef06ac1995473a8e62a12a3ad199068d51ce5388e23152151c60678b82a4b32fec7118b8a81db03b4014431f863e49620e2c31f03893d1e30c8f46a8df1bfc1a1546d87da0d12796c3ed1e5951ae082815aa0af012482b54698fa6388a9d8c3ed2761519e325845c9e17192c7854fbb827604dc7dd546383760cca3eec7dd046d0cce2e99433046d0cae199832aa5d31d3c18e92e8810f0194043545d87da01340288e76a10b2a1ca2e4fcb9f96402c0a08fd29f9705140a38fba828742140a18fcaa8c31894295528580ea01dc9424aa195620c34550545f89f2509a8a1c3ef042a3e4e8a18f9307b151765fd8c0d061e2a32897c3df225e47ca322c0f10c89392e1c08e4aa8b7446c8e34a87950e2fd41888a84950f0c341898a86a8b3174c1fc94538be21f7411c544f816e0104080543988063c5a4b7c981238e25baa1ac5d307f250d2a1bc6a11c9550be04284ff092550ae1888313163550762e785589e03006c780496b91d6445c156841112d5506e2e38e1098d7007400881a68de71bcc635513d9c4644f459e538b814e0572633c3e50fa6446c70f875b01824e2a5acd14d0eb50e666338b58871b171c1164329871a0e6419452d9872a0a0496c87f4a82b19341394f3187423cc20bcc26302f1504607a818f044d407e8018fcb026a407a75bc0131d6d1dbe2f0876ea81b05a411f53e78b92063c9f3507f838641fa82ac5e320a90d3e1f8834e9e7b0fa42058f3c9bd3171c1f880f51bd13cd62028f34a80710447c253e781ee08a29efc323275d)) (q (ReplayFast.packedGroup 6 0x3e2c7ae91f7006637bc4508e1722d6475425c83391f0511c63a9875108823ef21ebc46d02861d4c3a882511efe3e8c220867708e10dc60ff846d02860a4c3a9875104a2195ca83837107ae3dfc7d1844108e3193431843d782860a4c23681ff0cae541c12883710ea61d4432d865907ae051c238864d0c6211047c386c71f2111c67a990cb0d02229c3d48df708e23a7a1ebc46d0ea616ec1eb85b10b5209447978f451e76110432688de86e311e47a48f651e563d7432d81471ee61a0445387a91bee3a4c2bc837088f3195c30280330986113c422916b0f5622843408f511e6e3dfc0a3807f011e07c49b38e9c88e315b41b8446d8122377c76784890d02122432e805d108d114601988a1114e45ac3d4887f011612e409981410276383c9128e4086e31d443a7867506e21cda0a1ceb1028607fe0488dde82873b3c0a1812f113e07fc244950a85c318e424791f883ff050c097889f0ffa1ea4767865f08f21d24170867b00b618d431b81ff1e823e2c7d984912566125c19a8e2885c311e43a48143025e227c767865f05c10ce616886ae85c33dc433d414380b63b3c23c814308fa1244247848907420ce479582e11e650ce695b926306720b847ae887d1ed90b861708dfe86733e6c7bd93711c990b8602983d50786208a0ffc6350c6e3ecc7ce88831f15050e7678479028607fc3a38f7700660ce20ffcecf028611440ff82e11db107fe02d84791d9e050c75a88a70f524acc44f91df24c64adc32f92bd069a0bc416f8f6d1c8a384c05b846d24b63a4c03a84711eba482497e8551026607fc045802f1cd911c63a9874f08e111b67b687530e9e54247b942e19d9e050c22888a122d63dc432f824b086e47e473a8ecf02863ad422888a70f5200cc6f88147114245ac02d887f25660bc417092630d3212ac267868a88a33dc49b643398c721d4419c86510e0214b4228915726d9050e75a805b1d9e197c23c926319b6050c7cd814708da0ce419b8fb51cfa18dc017866d8cfa4ac46f8446d80b6498c95b8e550ca610fc32f92bd0ea616ec1eb85b10b5209443368fb911be3e1c98692b3011e389423a8faf1c9e227c8ef9209036a3a8c03a846c8cdb016c93192b71caa541c381925b0cf23a8c03c846d1c4a4c34959446d80b611d405b8faf2342393c0b488a71cfa1ea4017808a82873b3c3408ecf08f2197c02d92bd256e336ca83866d1c3a0bc416f930d1c5a496c959834d113e477c9048551074211e423681431c6637d2236ce331bf9050e04885b1079601d495481ff08da04cc8ee814288db022c2368e3388ea1d2c36c4e2d80b64acc1a68e5b1f3e38b40a3808b011e00bc0f58e7f066e11d48658e4f113e477c9048551036a3a9c03a91a49c3b541c336866f256e39247c78f7b24b6051c74b930d00ea016c959808b1c2e00bc05b93851ce1336e02d92632a16229c3d492b319b611e41ea83c30d924dbc16c83a11bfd336e9b78e2490fb1d4c1ea83cb0e9e19bc9b883010d89208e9b78f9705b118860f5922a88f30244151446f82d208040f2446d805a00bc6fc437b90462292181c65f23ed09f6264844e84f7123c9a34279a4ca271a056c6350cf5024614a829901223b3c13e830308fa0dec13c9507267e151c0568f4d1e1a11e474b40ad86f609e492e8485015a19b4a7f873f0cf6227c097827b1e4e3c147ab8cdb24c509ee792806910fa3a349318ea284f309ec2408278860709f4767809108fa0a6414a830329fe11bc3108f4d1e1a3a5c7ae846d2511231e29685988c431204760446f8b6216dc2bd933f24ba14b42a3846f1eb23c8c753881f1cfd11be1e183d1068a0f2c1b9846f1e0a3a3c7a683610c4111be2378e891e1a0d64310c5571a4111be1ab846f1d4a3a5c31b86db118e49fa237c46f0aae11e640f8e7088df0d5c690430384fa3b3c0488299052a0c0c7658ebb1dba3a0c758848b0cb64a24760812f24ba227c76c833f8c6e19ea181c073088209f4767809108fa0a5402283d50b7616c41e583d10b6e09443108303067e4a6c0b98243005204b405f936f1dba53f4760865b08db04bc31c925e867f01cc220829507a209f4767809108fa01141ea85bb078616a42db8251014e05440a9822d017e00a40b990dd2322195c30c8e090afe068c19f8f710cf6227c09794fc84fb024423e8e6905320244767847d008a11b499f93250a8e09f2236cec109023b1a1aac355090a122c7ae43559ef612047b0427d88fa01141ea83c307a2194c230925d068a4eec139427b8e7e3e4213cc73f1eed02b631a86371ee23e744098fb281230a6414a83cb07a2543409780ad1ea23c5479b82791d3a02447bf837b093e3eb41ba950308f10246056950d025e0a5478a8f3723be1d3c0348e1d24fe482493182df069a02442a892671f4d09e63a9874f00ca4c6c1aa92630cae09e4a828fa6815b54348ef812f05320a541e583d11e0602b41b9846d256e197c13e8e8f1c6611bc753835724fe09ec74b82e9093e4dc4751446f8e9e0dec74b80691c3a482493182df0aa2499c751427d8cbe1d4c3a780652636496c13e92631eae3d6416f950888db0a5475840ad852a1a04450916b015a195c32f8e3d29fd02b614a82992a1a3c0c09787510e9e02b423692bd069a024423786730af21cda237d1df025e498c95e834d04fa0b7c3a8874f08de) (q (ReplayFast.packedGroup 6 0x1f8c2c54063887e3b048558ebf0bed00e621f8039088242741768823214215242f988870fa62a7c2448fcf08fa427c229911b194a4b7437580630416423c1029049103e41cc0ba82952102319c1a382c71335018e34b803502ea030421f8441213a10d40108019015e05448409023058e018c059853104921e4c0bb85ff126109261258249099115262298039087e110484e82ed104642842448fcf213e10d447c874702a2420481180630166029c4a285310a9240e401a8c848a930bb421f80390882427485084891f9e1d1c05389f308a6030410e92ad0a921942298c7fd0fe24adc9aa84c9a0e60a548324453807210fc220909d05da208c85084891f9e427c70f90070fa6054c298403985da208c3f78483090242e47ea80390182054c70f87d30a6100e617687ef0902208c23e90b909063f5486480210032403401c84c90c864a6c99280af207e413c0f5816108a614c644385f30e8d114e298884108a5190e17688230fde120480690c92172421c32182c71089190e17687ef0902208c2418fd521720544813908721924034264803901b21ec441f8453110e17cc5244453a23614c496e864308a5132626488458d9a430a3f7c2ed08fa110441190ad215e42dc2478fd108821cfc3a58745216a424485986db0cb618e410e84410fde419c14a908320ea2114220802100324a6c992903b103e412a422c44102a60544804884b20491fbe2208027003200fc99987ef118a4abc37888d92075208e17687f3888210fc3f9909d090a42823f9c47f091642ba3f1c441087e42ac23f90b68f7b123c7f546518c5a189c30f80270042006431780250ca228d43de88e70f3a2a7c71181751f6e0fb4130920d22751ef631686270c3e18bc65291c70d2e3d547db4651888610fc22285c50a9e13cc0ba86970ca22a7a3a4c31d07da4fb2319d4b11c4517f6126824f0f7515f64928eed14390bb61768a490afa162e3198ec91d9617dc860456d87ce0c741c28dda85db15f451187f30bfa162c2b6843f110e1f4c88d8531153e387c96e8ca502ea0304375869705da28fa2fec56d0bfa221c3e9911b1c3e132465245fd8afa1fcc511458b8afa17cc2b68a23110e14c43a4456d9446163c3f1858b0f7a15f42b68a2307ca294c51885fd0be2221c28887d30c5224823f9c5fd0be11f8e3de85051445162e3de8a230a0a162a2ffce771255162e2be8a23041e17fc2fe85f1110a221c3e9911b153e387c96e8ca50a5e20a4260858a8bff15f42b68a488bfb173c2c38a428bf3110421f8e508adb17f42b6843f0bf217fc7608ebf226d1ef62be85fd887e427a2beca2307ca15f43de85870b26165c2c78a59128a294c28c87e28bef17f42fb91368fc74b140bf87d58faa21c429a47bd8f7a1a2c3f147bd8f7a1f8e44385870e251ef627b843f0fa6387c060911b194a1a5c277858b0e9118861f3842e8b1737542cb893c8afb288c33684f70f7a162c310857d110e446c652843f0fa6387c060869709de1d262c78a308afb1c4c2be8a3e8b1713dc2c58749146118865298a390b8a18823deca2309ee110421f8531110e164c2c387131ca21d1a389c7130bdd1eae1fd84208e9317043104747924604a44f947138b9e290a345c3e50fa6446c2638e1e8cdb131426185788ca3454465245318fa6446c54f853125b919063758175246518ce3008edf0c0217d42fd8ee1226d1886221843f288e13b4307c6970c0b03042bcc7e3194915b621f90aa86d30dac1b445458c6e0b1c33d88a1115e230c30744eb80ae04f4248808a899f04bc8ef9145257911c61f593a888db438ca51445187d637aa104c4c5041109ae31f826a889f1904a7a43d787ca44fc65243718d2a1b4a19cc65f028e19b2170c2e905e109f60a0805b265109ee33886c484d700e413e41ff9efe3d9423f8f9482871c5434288ed1199024603087bc80ff1a14921403d828600f423e926107ad00f61eb82e1012200f40ff81430526094433b84710c9a0994135807f06723b3c22783710d02229c3d48e8300b207c413d444f9e4e3a3402c81f10d024ac413d4339826616ec2d48339028204ec8ca84eb1c3648947264339a32a3cca03fc1430cee00f40ff829300fe3cdc7938f33232a0ce203fc251028611c4135826500fe19dc17081ff05264d9c767833906e33a3c02c84510d010ce634088a70f5237dc74142e19d820246236814304a20b8201ec1ff08da050c1498251007a19442388f4d1efe3cbc0a380911eba0ce4340409184a2050c01e865108e211b40488f831efe07fc3a983710972131435782d11c2d0dc631c803320d6113a048c14308da094401e865108e213dc04887530b761d442d4869706e213ac2548f5d0986287c90286d286e307fc0a1846d04a200f432884711e5e051c7bf82931e9a541c32b926b0673229c3d48df7011e3a5c0f581f31ce215143f9403d83fe050c149825106e200f41eb867708e2541c3198479099e19f445088a722d61ea419c8f491e563a4c0a38df6899f3cdc7b28e9d028e00cc26180590e2511e603f867726cd0f5e2368ec6867300cc976403d88da050c128803d05c3194c2388ec6807b0f5c1b881ff02860a4c19c864d04d609a47a98f691e763ecca8081471142229c8b587a905c200f46fb808f0a5a39e43108e9e86730f5c1b881ff08da050c3a9825108e2) (ReplayFast.packedGroup 6 0x26f2490c025245e221c88d892107be47cc3ad86eb0d2e1cf44984921912220e4443911b108a0f7c8f9875b0dd61a5c39e89d4922f0fec2e88e0e91f74b9444348618242105c8bd4663882e4e822cfc83908223e041bf8f848a730f7c91f4531a86a48fc17591b685db178c124407f8496018c524891705da11f40ef93bd09da391403f8a19143a284429885d10bd6293c44383f101de2484430886f044e05d429a85390b3e1bac68a84ca80ff0bb423e80631492245c2cc824b09da39142a881df004a110421a843f133623ec52b8a3b089220fc84e90a5213e1cfc3a290a10cc61b3485490a70c6e428c36d807e93370bb40318a49107e11f412584ed1c8a37d436687450ba217ac443911b13361cf41d2c3df074a1d6a4cdc06314920bb423e824b09da39142e889211335245e2bf824b28363a440318a4903be245c4f14a4fa77a517a4f1c06314920bb43f984ed1337266ca1389e2945f020c15242ed85da288a50fc3dd0f55285e9de8a1692e710244b94a07870a46a24ecc40b22a5272e1f49148933f03bc16949898a221b5a3a3c5d10e8d25ee1f092c492e70e149964961880e22324acca57149e28ac50349178ba2173c52d4909a62e462a481c5ef0ba22932411c4ff1239190e1f592f68c5f1e049e4462d922e1a84484442b85d6272a214c7990eb50e9651786a113610da624284911fc50cb63bf8602865345540ad42fba81e1d9c2ea8988804b0094013c063149100964ac8781074a077c31686270d8a0da42068a1f13b2208c215862d0c3e009c01286c729ca1aba012c025003203fc21f8e2d00722582013c369081a085c50f842b004e006401283eb2792386c363832902023d6ca7685a30b52171c88f81a505f60cb2194c40d042e009c317894f055a0ca41ec4369943e27644cf85d1104610ac0ef86b1088210fc4818ec9213e42b476583eb0c8637d485c91b90c720fcc2038405080210a44b994fb12f60ab41b4907694b3083c1dc4a1f92b2077c31686270d8a287c238c78108e1190e32185f0943f1ac44cf89d90856256441181df0c5a189c00c80252372101c52c86c50242056c0ae8e1d020925664ec8959133d283e053939a8a6314c450749d98856208c4ec8e290c4e18b40ef86c50242105c4cf86b1143e285c724c3fb236d287e3c08a1e9c8b28bc27c8a229c53267c3588985080e46da4ecc91d085613f4517495d9e1e52ba411c1df149a208c27b89598d62525450b482390460f9c4ac48df87ce237a4acc6cb03be18b431393a90d891d862e887609047208c27b81df0d6252545264823807225644ec86cb03be208a4adc5e90a29208e316862708e21b12215c8230972077c31686270882110c21f842b12b651ec36390f321f243fc714865d0c723914834915900663fd414a86c521c20b7ca7d495b8856208c28286cb0c4e18b40ef86c508e21b2c0ef86b112b620fc514495ba3720fec41f8a0e885700e40ef896d10461ac48dc83fb080225744ad8781072210aa722c639007e4562411c443087e13dc411947b0495390608491b284930484124499f83be2932411c8230d5a1a5c0ef8a4d133e23bc88d875b07c626c24cfc6b1281e26124b2cb59281d208e34b86ad1046259436393c91c82267c3ad4e419046259436393c903be23744758a4d0d6217443b383fb142d267e1ef83e3133d38f6060815a9c670fdc2114e2da13e526485d4e29888210fc87990f9090243fa70ec5f9052e452a4c0c3e1058e08924b6c03912d925be2e885d31321190e442888711d6446c4b7940f0c85253e01e83d507860b52481c5d1237217c41d68407110e240c4a78ed51301386e1f584289c2f048482f4e0f87be47026fec395284537d63f98441087e427c85684812171377e1ee94e699b70f748e14c8587be470a52cc039129d12f625e92f2907f10fc41f90aa94a712247f247cba58a05fc3e541df8ee6077c2cb843f215620fc511494184e64fda49ec8651115077e49e877303bd24f63b980270042294c9af81e5127a53544c2493d928224f2529c93d0bca26144a0c94107f20cca51fc79f295d28e60d983329283290c0d98940946b106447c443388661082476c5a30a9d066e0cd88ec9463106c1844a1fa2e2006401294e528d527ce2548598928b0efc982493da306285a495c3e7253d248e0da94e6888b104c0e4932c83bf0c2420d8441004e00842228773239a178439081df0af51ede221843f0d5a1eda490c02700320fc449044ed888610fc2e4850d01e213b2490c0ef283606941134905a29a503a47cc6c1060d23b621f84450b8e525a46fc38525e9211e1f388468397106c0e548d98b92506245ec31d082a2412236c441087e11b2441c4831fa921f614082a090971efc7134847863a0e141a2484587be3d0a1b9c31d070a10241b94841881a501241fc4410fdf42dc24090c88fc70e847d047dda2ca17ca3dbc5c901f613ca3d8c41523f51d1e27e85f08ca317449f846439476471c4dd45ff881a4d822fcc40b23d917de45e81178f6e045a093c2c5024d162e17f812a8a93105c0e545319422112450c44c98b46109a215c40908560f9c4ac44538ba60ffc3ee42ed8a2217e2125c03912c9092620b911e80c7018c2c98a2280c71104031403988820bb401c806380c6092c1248ec508fe162a125c4411d8e120476742498bee)))) (q (q (ReplayFast.packedGroup 6 0x1294325912923fa119a280c4850a0221a495d458b80ee162a06dc2c701b5274e05b80490031273688f89bd877608b2318c62307160c7431286190c6126b639189ac93771a3435745b980ae16e2389c1ed0e2526c603c919293434adc9009388933742fc814813d1fad26460b2835106361f040df4183953e060c70f49858efe1b5a4b7c5190b9e156a285c5c10a16180a4b6c14f244925662439386803300648914451803211424a9c01920a9252e00c949092830064a3e492580325332490c0191e59095e00c8256923b00647c949118032450a481c01920ad23fe00c919c8de7006437948fd80323eaa47bc01919f5232600c915e9077006441d483f80324352411c0191f111fce00c8f6a8f17006486d45ab803216aa3a9c0191e511cb600c872c8d4b00646f5465b8032254a2d9c0190b65195600c92a08aeb00642ba463f80324fca318c0191cf5187e00c8e568b6f006473945778032512a2b8c0190d4914fe00c917c81bf006406f44ed80322322236c0192425110600c920487a300643184029803200a21e1d1912326188c2bb857108ce1184a338013096e14fa1aac5e10e421da219fc0730f150a2e1c591a884f7051c9a841ff8cb60cfa058c5d10851019e2368067007a0a72033c46d007a0a940ff846d007a0f0c1e88067040e0d0469a406780e207fc0588ecf24c20a2c13d80670c3e3ad2033c03d087e3b1c7568ed71d963a0c31d80671c8509ee058827a851709ec0389261007a0d542db828b1c163b9c79780370c764c42145c35508821a0445084ed232e16dc1e185a9268647446fc80430516384c116927c8b6f01049904441807a3e1c77c863b247222848cb9355244e38921aaced70d023b1c44f91df250e38da0ffcecf06aa49840ff427b8ea61d3c13d43559dc23b3c3a283550e7e1b2c36687f30cf622848cb803d1d6a3ab4a6b8ed283ff3b1c2428eca81630064770846d1d9e0a0c3a8875304a60a14318873f01621fcc1ea83cb060e110423683c3007a0f4477087450686006493087510ea6094c31886d30c9607fa220c03d054a1d141aa83c30b52054494d84270d9a19ec32a8e591142011c8cb92350882096c75640b180321d443a98253050a18c414082831dc249849bd86c70d623b3c236803d054a3b843a282df0b760f0c2d883cb0b52195472c80470efe1b2c88f8823107e16dc10393f7084e03f40588ec71d6a3b2c71b865d090a04fc95345b7807a0f441e1846d1dc21d141a1873f1d9e16c42db85990af606ac7638ecb090a18fa41fc03d07a20f0c1a185910a8e15fc0f18ebb1cc618b47414823808e13c40ad845f0b2202ba40bc04708bd1fce32d86591f711c4e01894d88c930e049b54441807a11047738e0b05923cea31fcc210fce1d3c69c462d83de2d0458581bb169507fe0ff8d348c4f02bc021822e86ab00f431d86371df907fe1aa81fe8c3f00f47568ed71d9e4d0c700457d8cba4dd2220c03d0afa110477a457d858a0b0c71044ed807a3ab2236c74b1dc1110e31f803f058a467a220c2c71c0910fe0a99246885704dc12541fd808601bc0fe80ae874b0fe41ee82250fa63eec324422182fe088217dceed22323cd2148c01908220ab418e9135246e086c1e98ee900524a148374273879a0efc1a0424b85862682076c01901c203b20efc01901d248ea08ad0471f9a07b481b407f803219349504007803204540034003a54e000c8f84063802a493200cc0631492077c00c402787124c52012c37f280500660138597144601fc50b8273110e446c00c83a5004a13b4125427380c6240c524401980c6292400c896f04e622142f74273804e16245268273148648a45014273804a285c52683fb0032018c524896f222e08e447580270b120bec4b580a7085611b20cdc313167900960318a491046009403fc019130900960318a49142e29342f9888511d6445c1fd801912de084411c91030212247479a810b00fe009c2c88589004a2564a1889cc80ff009c2c48a43149a018c5248a170032009c2c483fb0be6221447582fb0ca21984445885312de110421f85190aae4bcc34486b71166205c22484930276438a010c31b10490066125802700c629240ef85890e262214475859700fe20fc3a587451bea066c4fb8019224e27b451589d48033018c52480270b12165c389888511d601fc41f874b0e8a37d40cd861f0032168c0108e11128100862d1802700c629242c485970e262214475807f107e1d2c6fa874503361fcc366888b0f72189c30f80210032110c21f8515221213cc13980c1054a020c992801f052204240a489108337018c0139303225a502c71585a3078a447c0a7851480ff009c0318a4903be16244ee8a27145244b451585a3224e27fa01cc1212881009e0138a17007201fc9de81df124a252c4b683df0c5a48fc4c88903110a224443a88390afa2114212842313a628341bf83f313ee066c18e828114ae4ebc4e891a90356296c3dbc7030ab918b601283110626274c4dd922f0f6e283451d8435908a13f4a674039807217a403f8025086a0fec49088f711fa23fc1ef8955236e216c44388910cc2446c41c91f30eb6211437586db0d2e1a1431e92831222232c0cd873d0e2a18b436985510a0a1662490c921136224c618989169243245c1888955110e446c49083df23e61d6c37586970e7a) (q (ReplayFast.packedGroup 6 0x465c45090c701b609ee31d865d0cf50976863804120da410401d844f0fe21ea400f907b04ba4d348288e07216902b6020906d003e41ec8639041007602b417590cd0ce20b7c31d864b066a404c09b80b326aa0b0c6ec87f109721ea42308011008e46147eb82a504ba0db482840ad803e41ec2159013015a036e93090b4815b197431d8335219651942274041a18e41043298041006a00bc8098fd7052a41ec95b87fd025e213444f80ad216a39f485f84a3113101060208fd7052a01047eb8653218e41ec95b87f70ffa04bc3d7884d113e02b485a8e7d217e128c40991991132432c25c9013026e02cc06d40ada18e41ec32f86531db63b7419f8073093219bc866829904f619ec056863721960f0c867427ba13241ec86390410413207c82840418ca6014c86390411db63b7409d803703e607b484c9051052641ec95b87fd0f5213ac6f890bf08fa122426d90b50aca4e4201bc03708fa010485a8495011309ec85f4041806e11f49c487a323be04ec3d380891cfa19aa01bd3890f46477c4d0907b0276466493090b50f4e39f486584dd217d00c6845801f806e42d40188fd7008242a486382092052246486682e9003e04cc0a6824b2025007e02090a900623f5c01b90b5008e1264039825904ea007a104c0311fae00dc85a80412152431c10490bf09320b9c95b842b027e1fe48098811066a0c5416290ca8413431c32f863b041253cc814420980623f5c01b90b5008242a4023849900e6096413a8151003d01060188fd7008240a410490bf02a2110a104c041205200c47eb8037216a138c866937108fa082486390130cbe4bfa271c041205200c47eb866509c6082480992ff218d138e24590c688870104814803f00623f5c01b90b51cf6431c221886b0fd204bc46884c5a6324142221c2bb058a0b0c865901309c6513a020c037216a00c47eb807304b209d4221901300821314099813f217e127400f44c5807e131485f84f5218d13160188fd70886404c03082e7021200dc85a807304ea127473d843f02a643341829263155e1fdc8cb844f2196138c5588449156a160486e444380c2191c0188fd7006e42d4161938d026e02cc3f48dd9025e131493190bf011b39ec8664031a18e023485486470062016c32f848f088622e419c866ba1964334267c6c9217d0236018805b006e42d4863863b0cbe023493192b7219a40a49b8847d092a0ce485f408d80621fdc09791971d3a4d54227847d20260cd4865403780d2431c31d8037099e3f5c01883391ce6023485f44cfa18e00dc42790bf099e4d5496d87e8806f431c335825904ea11f4244848509023f5c85f90a9006e133c023801f26aa01b43f49029025e1e82267d0c704b209d4809808d08fa12242408fd7215200dc02084df003e293c595935b0b8e0fc42a38426811b404c33580691bc23f5c0188e9d025e1ecc178902905be053c05b812b00ea4144267926901193a7631d889f0cf9378631d901b138b04bc99192b72051213e335884f2052431c31d8e3b138a227c9919012806f19ac0a98151202640a416180370f421fdc8cb886b218d11e632c81470922378499e90b500b211e482849bd8022464a29dc241047e168c4de44db88c2118c26d84d50a7616fa34ac5470d293a5e00a801103c93a4e0b0835903de06fa747c21901be0f4a746c3dd23813a2609f93389d071434a6d48c987162322420c3e71081282610b8a088f7b122c3de4e7f80b64aca056c65901591dc620c8770804700540114a078812281a45ec38b117939f624294ee8f170f1c3c549ad8eea26b273dc49d25a50bde1fe82f69af749e46bd465b85ea196a510c5c51441232620888c89cf3519ca54494b87de252a166c3e305991d4e1c587529ce700dc9c04a0d9d223f2a195c03d06551e2e1ea878a8b571dcc2d5476d8bc228343b64e7187f2066a736c40f0eee0c2250cd24b1432417a731c2ad1da110ce21985ee9cb703cc7894e5788320f624cfc3f1133d33ee67d8f809cab269c175940e9ca311f424492d1216d376601b8dd923b523460329263219a496c862413987ba0fe42e98cdb084604e44684e4f87ba534a726c3fb29493916295939e9c871b241824e378742526a716c887115519b633690aa9c530e1c8174e25868619041a04e218a264a923bcc5dd0ef133ee417911711d638124f3c9e707424a3256ecadd19f6400270ec5d32391384e98e84209c170f7496b92c69c0b269c99a940e9c0706ac2ad4e018ba21d9a6fcc7430fd537d62e990e69bd71dd45184cfb858a400a5a0c5d30bb2374209ac1351fb12b7616482c720c1296e051826305351dc6360877094af03440678ba48cab0c1c32a830084ab0c1c12a883e949f006c00880fe913b227454f4a4d95ba08da524c31d27e9290e18e8389068928ee2ef850a94530fdc186913c944f0fe4188917f21cd288e20b8121047d287635087da93bb105c4ee4a19823200624e9c3eb0b864e4c4e98426942f13f42f94a11874e386a011c023003a2502506c7310e560f42501d181002a4c924e9d4dd13a6380a3edc3df27ba108a066c3dd019a1f6ca6249ff87be407203fc2ad0602450403f82d28efb17743be840f0ed927de2fb86b68f9f07ec3e7842093db0c4c99c49e38bc21da24eec5df235e006412149d587f6216a434d3330db61fa4908871488cf) (ReplayFast.packedGroup 6 0x47eb802d215200cc02b88a70f5216e48148077006200fc85f84a9028e19dc02c403f808241ec0008fd7005a42a40198057114e1ea42dc902900ee431c450916b10fe12e48cb82531db63b7401f826b024e404c83680b7029e4854025812b082e20fc90d810105f20fc41ec816f02d6016e2648242807f00047eb802d2152015c863889f23be00c486586c9219a1964717803e80b3022c02c91790ad6414202bc681218d01060008fd7005a42a401990c70c720ce485f8031008200fe24d90b4800300c402e80012196422c01f907b003e41b40228251218e197c01690a91bde015c27a9013216a40a40a680b708ea0b440399255246a13a44a54001a18e00fc83d865f211600c401690a90c7219f4a7888a1113e40a48b5806d04d6404c991814d016e42d424e90bf25da0004945819e807f431c018803f0cba127c85a403f807e00c401690a9218e18e433e9159113e12e48ef8061217e130c6f790cb2026127c85a8e7d20524bfc92a82d120d900fe01690a9007e016a030c4a70061017625390be8063017484588a70f52227c0978061216a00b485480311fae00cc86385b920524dc492490cd0cee0b8483d4061805a42a40188fd71c72431a02ec02d2152431c31c92390cfe42d4029d0c70cbe00ea018d0c700a642d4018907b005a42a414a8e3f20d9014e01d80318062432c863802d215218e48458053216a515c86684cf00af431c32f802d215218e471d889f1bde27148094053a116015c029902880af00b485490c70c7213d403090bf11720232029d08b218e00b4854863926e2433445c8065098900c6018906d008a431c32f802d215218e433e88a1113e45ac097826b20260a648459099256e4a24814932120a1010601690a9218e09e48638069257500de1028a02805b431c02b802d094a3f5a017c29520f500b6863802d20f6021c85a805708fa020c01790bf006e41b4020829300ee01ec84c90291336414473e91ef1bed00de04390b51ace422a017c4a100ad00b602b84a100ae014c22a80370f4604bc17882df005a020c017805100ba41b419b8dff211644249ed92b7034e31ac964902880bb00dc3d488a70cbe015c23e937480a700dc3d488a700ae11f4017827f0606433a01bc053005a015c23e802f0ca60cdc8458e7f202600dc22a84df1ca642fc0f59386806f00bc2a39352805b422c84c80830112404c151802d00ae11f404390b500ba4de4836804100ee01ec814905103e200da044c08f010e0222047c0830545022685a9099145e010403d80888083422c04390b500ba1974129805708fa00bc14990990082404c01681410f4e022c86587a9114e47dc867827f0d5a15a2020d0b50082022682881f10cba015c23e802f09421a5485f90cb132e2562020c02f00a205a40148547040201049a94087892e015a02dc29520d9015e01790df219e18dc0288547237e4cfc9f1908b097241b486582c504b61fb48cb88b1114218243514053806241b2020ce35239d00be017908a8077498483d402f80b6154402b90b5008240a4017803b20da014c8639041094a49748678637010e0a5485f907b090a38ec932920880b7015c85a802f007641b402980412052431c82084a5010e42fc242805a810f054414c8295264a4264104907a80b7431c017925d219e18dc02b90b50cba19f444f812f218e00bc92e90cf0c6e00ec83684a5233212e432991e90a5a015c85a865d00a601048148edb1dba0a6414a909920f6021c4e2927f20a2404c1a682050a8a078c865823d08cd015e017803b20da01048149041067e19dc83d84990cae26c42a8856b053241443fd9098805f00ec83680412052431c8208edb1dba3f5c0178057011242d402d847d09224cfc8cc90bf0a8213542b089b080b741ec7eb90c700b602b4047866f2199016e7eb907b00b6036c86340899fae015c83d805b218e410401784890112036e85f8147269d02268639041005e00ec83680db21961e9c0a0808881b7014c7cb408f8cbe016c02982e9117209f431a90132196139c168896c80af431c820802f007641b404790cb00ae42d43d38147028242fc044d36f2025015e8638089219a196404790cb0c6a00ec83680412052410433b813b015a19f485f88a70f52015a044c08f2196431c01d906d008240a48208671052642640f99357216a04ec04480ad892a4922047d0c7007641b404787a9114e02b49b490be815b4afc80b408fa18e00ec83680532082015c7cb90be80af12440a3808f03e60a4c84c403b808240a486390410076007c31d907b00ae3f5c12e90cb0c9602b4450919726aa21ac80982bb009a139c4b689bb217e11e486640ad9fae431c06d80ad2169036e00f907b218e096433b813b01b619dc03b825326f60bfc34682a506d645e436286c70ed909767eb801f20f6431c01d8259089e1fc48cb87a9114202b485a867702764dd4389865920a243348d8937a827711f492440ad891215f202bc01f20f6431c02b9197114202b413d90b4815b01dc9874057a6aa21ac22790130576432c27392548083431c020906d0c7602b402b8fd70932128c85a90bf1cfa499471d4057815a11f4020906d218e410401d8057027616e49bc825d0f4a1ea480990cb232e229c32584e710d60aec4dd80dba19a19649ba40ad808241b400f907b208200ec05690cb089e))) (q (ReplayFast.packedGroup 6 0x10dc21e84790a6a21bc44388ab092511e6029843d087210ec23c89d713e20f7c2e785ef25e6221444883b510ea20e42d544798926173c23c85ee8927014c5234479887a10e421d8885112221d441488390ab60ed41d881ab036a07bc21088bd13f50e3e798825080a711e4525877f00a61df4207838f0e864fea1c7c9630b7211e424985d7099e13b41c781b312910e3e02984790926133c2eb84ed0376282c20481ab041e1dfc1c7938f077a18d41bb44ed841e13b2267c5d7041e014c31a877c8927260c23c8a4b00a6182421c94dd035610dc21e877d0e06157c43b886f0a6a05fc49f941713d111e60298609086e10f42dc85d50ab2083c30f886d08f216dc2bb85350a6606ac38681750dd653744bc884712e911e62dc85d50ab2083c23c87df0efe014c2c98407111a124c49c8de713fa50044ed44938ab2101c2dc85d50c12083c23c87df111a187c4368851099e014c21b843d0872124c2db85770a6a020c0d581bb0e0605d431c83a9041915664b185a10b8216e42ea877f099e014c3048593086e10f4173925722c605d42d9897d1202156429a89290ad221ca2d9c0530b42170492b81750b72182421b843d0422187c43685348b4316e42ea877f00a616844af85c305ce15644bf84dd127516862dc85d500a6182421b843d0b4208442d9885f10c621d443886310b86495c0ba85348c63014c21e8439129a380ca6e45b38efe133c02984370876132c26686a1018245844a88529129916862dc877f099e014c21b843b0c3e217c26584cd0d2e1a84060916112a20fa498394e4899f014c3c184f700a616cc9518a4b09ee16cc26785b88ab3014c3048437087a10e492b83eb02ea4e3c2ac44cf8c06177c2e680530c1210dc21e84390b2a1684267925707d605d49db85598a6a21b443a861f0ab208443868978899f253426789268b43014c304820f0b4215dc276840907224edc38181ab2459168621b843d0876083c2d0857710e21c3429a817f126916ce2d986308c73014c49a8973125d18d638185768c63014c525840f085e0f9c4f445b38b8616cc2c186310baa2902318c0530c12160c21b843d0876168443885350c6206aca6e863512ce25342ca81b3124d18d6304843d086e10ec2d088710a661bac29a817500a605fc31a85770e1a16544978847126918d62c18595128518c630485830b6e259c2ca817f1285187e21e843b0baa20a2304c58d147915de21e84390aed16e62c18a408b6f1754276405380a628522d9c20f12c513b621e843909d9152e04287ce8353046409588d880a7152c51685c100a606a22d5c55b03de10820d4c5830b2a29044c181a9127d15a642985688afb19cc92442f187e2441c071842701ea0bc22bbc47926b915c69398d7b1e0246f22b4c43708720214249454b8b1a160c25c877f0b2610dc21c90b70a9642aa262c3ef27d106a62eb84c5035252ba2b2c775020d152e4de845e8a8b1a5c7aa4541886e10f40bf87d5258d14fe34b86ce89eb0c744e844ed88f221dc2ad44eba38e1a84472886509a113a63e9929689cf170402944e38bbe170c30144dd8bae133e108843d0876209c43b84c4899339b452044c5887a10e40d9855a89870c741c38dd31cde00a2251c2ad077a0c8c16a9141009600a224ed11711d6395224dc261222912561f493c088f310ec21e882688cf1044a0f421fa5ae087a22ac3f101de4502228c3df1dd647ca227c1df25c602fa221c5df087f09ec12143b387660b0415f9187044910ae2e18e2087a31f746ea43c387b6393219cc54b06710db618e946c86d70fc4116433f8e1a275219ccef113c6078a19bcbbf168a05fc69b403193ce00c2196c9e71d1d0c0e4f38a1885e3279c4ee42e993ce18c2173c9e713a50a464f3829083bf279c0ef40ed93ce03b200cc9e700310b864f3845085bb279c4a942d193ce252a162c9e712490b0e4f3890284ff279c47f427d93ce1bca13dc9e711f909e64f388f684bb279c464425b93ce20ea129c9e7107d09464f385aa8417279c3a9420993ce1cb20d3c9e70d49067e4f3865a82d7279c2d9416993ce18fa0a0c9e70c3d04ee4f385b6826b279c2bb412f93ce15c2095c9e70a7d037e4f380de824f279c27640db93ce0f42014c9e7005102b628c91ea811f1a5c7bc408d844e08a41dd808b8b46090a044c50702bd021e1f7864480d3472488c910080cb0b74113406189fa393202ec5d3144d01661f692e880af47fc2df40538bbe14241964041a22e23ac58b93e11bc500fe1328e58807740ac09a901480671b5c34686d880630494091802911fa4f7a017d4f7054500b60b0805f0f0d007e02f80b30f1d0006863802d2152000424090b508fa014c31c88a9218e00b48548001091e3f5c24590bf090242d400f906d211639ec018856b20a223440174031a18e00b48548001091e3f5c24090b508fa437200fc0312132000423e802d2152431c24090b500a6123c7eb801f040a081c828904123a21fa4097931b0075007e000847d005a42a4863848b217e120485a848f1fae01cc21f90132116431c01690a90002123c7eb848b217e120485a8e7b219a11f431c801e8063431c01690a90002123c7eb848b217e120485a8e7b219a01cc23e8639041610fc8459013053241b400fd31f003e0b0c3f6907b102219dc6f6924920510006845804120f6) (q (ReplayFast.packedGroup 6 0x174457485f1110e1f4c5f48613a1ee322229fc5d107ca17bc442888711d6446c3b3875b0d6214fa308c5f100d317446e7405d9b9a4ef4574805d0c26318403486108c770e04790406996ea1b041fc85d300d23cfc0848239222e20bc422863880d3174c65c831300d218e636083651ae9187e1fa8c388c272dd457493bd00ba318430894b50c26373c574861f07be192415685f1110a221c98b911b082247cc9e886eb0d2e18d639e8d208c27373c1ef86490c26187e2f788851122445c41c8e89134d184e6429459292a0c4c08486b1060a0a0464a4611a77a364a306c00507c6101c2f891b9110a221c475911b1bc6531c3ad86db0cc218f434d889480bb31845748d9307be017468443a587be017209cc3a50272182609b814528b1181e3c093ca8bff363444345b79e6a223c67145ab87d64ee2024c5c32726109c02485778826110c05b91ae8ab749dca0580b704f1128e0b484a286c71f7c3f087bb103a0d8a2a0c3ed0df609bc35582d72762529c36c804909be487229dc3ed04c20c7471244d184c2319a264c5c10a1222020b7c16f09251316058808f236d124e03d81e4887b0504183443b855a106436085bd22a62f44373867502d245021afc4070422445c475835f1049072e3e888dd130232920c9c407296e2654a4540bb87761362002c4d1149602ec51e843b098a24fc0c981cb000909c61388bee8877132450a40bb8afe00160028493041e10f421d92f30176124a263c7d1110a237470f84c70be113ae13093f68327064c24944c989d6124c002843d0876083c97985cf099113ae52584d189261744002843d087651248f2427d84fa1d32266c7250e36036a262c5410009125e159827a88f305d421cc6eb148510de318911e87971cd43b843b5814641fc04c80288607178c09a824681ef039407b802885bb174c1ef83f90be2108c09f8238837b106c18140bb8b9e2902004c5e30a3e171c10a8241223e273409a83cb017500160048963037a124c52080050b1224fa006c3f1278d001652085d1086e10f421c843b001a001497983b522c63af47618497141a4cdc16e8974876b17bc4458853086e10e41da82dd120250bc2c3897c876b05d4266843708723af47618547092e247ca178a24800b134450a843d086e17442f7888710de14cc3758891107210ec97983b510b646dc26681750a5a184c002860d08f221141bf88690e2a233445a853b09d6131229dc5ef112220e430686111dda1ada262c90f098a244a275c8d91d7a4d4c75444d1942a10f421d85d125e60ec42f7888722361d644488839076a216c309860d0c0e211494086f0899b10dc21e85b688f71f2438a42dd8bc610dc21c85ff081a53b405b824305ba01342b5909c881f103c3bd917085c3106c39a873a837b0024525849314821c840c987730fd5064e0068982811b149c0e981892249014e35e8354801b174c2bb400992c60b84304808d00a6124c48d81eb142a173c309800d001210f430686070c2210e41ef85770c3e17bc23c8885110e224443a911b107250742ad875b1dda0d640de87c10f861f1c45788b511a61a8c38884fd0d6e5252029c053148e064c48d8a2d0b9e53b40608437087613320c9c4930326063c21b843d087210ec2e792f31d7a18e4761408d8c120b8404684eb2851070e0e181cd814e08320e1c1c3039a077a046c2e10c1216ac0468185031e05d421b843d08f614d4436887509d6064402989f1032206140c7843912de06ac4ba84cf8c6214ea23dc05314a2261c318863520be281452a870d08f50236029808d146e262c31d80e901ba13442678a1a8c77014ca0589f089a3014c21b843b018203a406e80ef04f226d451186a1139e13444039424811b173c21e843909d6502c11383f10c7621dc2ad81ab011a25d231dd11b13c2471c4cc44eb818203bc51689af086e10ec27544cf84f2133a2d5c2e10c1216aa31cc49708bd16ae2eb821100a610dc21e843b0c72502c48680c11052217c2bb89b50b5628da31cc5d70aee014c4f84631823a18c231ad4410b4218c608c80288c131824170461f887a10ec18992f3076a4702304d30313d116e620b8253047d16de29a886f23c90b86170893e8b67168420985c7047e447c0e885af03be113c2b445a1823a50fa2bbc43d08760844979447b8b9e10f421c941d0aee1e6c1da88f085c30b844b14479887a10ec2f785b3110a0ec441442e18aa2124c2e785a108f20b8450a8437087a10ec1ef92f30b6611ec75e81ef0a8e397a2d9c43d087610cc1da92f286e70ddc1bc8323050e00a2170c3eb036606ac17084270b8e133c4c342e18366260c0d581b30b660fac0da925306e60b849dc8a048b670fac0cc8049130e08b4206808a899b13f42f7893d09990dce0d5801d00f201dc2d981a506e628122d9c4370872151c84e45ab8d4213422d0c493087210f42e7855b0f3622242f74569825620320d4c11d035111e623c84928abf01cca5091e688f311e42af852d0aa211ee029843708723b0c23d8ebc8abf175421e843b25e513763c08840899f1034045925688f3137423c84cf131d156620693c0899f014c52e85cf087a10e426788ab13ea1c0c44288750ab606ac0da8a0b082613b61c5932c88f311e44c1447b892e166223cc4790fd610e4939847b216d133e21e8439283a459c45544798eee) (ReplayFast.packedGroup 6 0x37345748d9307e2146c731821505e200b433f94b50cae17c444288870e6a446c35893d10d2e165c28a86d28cff0ab43a7841907b21dcc21d451b839e146c57442f1839e2ba428d82f10ce71cec6c946118c7a1c4228dc67f1b25111e94b91650e8d103620b82ad07e21e2402d85b904a609e494e911e80b707040c2805a839f073c2ca802c839f073c20e840c839f37340e786731b25073e6c98ae9039e00b43a88611088e146c3a946118a360f7c211883710ce184432b93031a8d1d4644981ce88f711ec35b467387be48fc630455b82d22f448a0444797d2111c28dc3fb1b9d111e1ef8423106236341f68782839f37346c9802d0f0e2ba42ad81cf0a361d4c6a38447106e219c1ef93030ea21d1c72684ff0b2e36a20e7cae90ab6179489386770ea6073c6a3455b8ab619cc28d877d0f09146e1fd851a8efb1df45f44673888e20dc43382bb221219cc308455b8bca49cc82f91270cee156c5f4877d1a8d156e2ad8d468cef0fdc33b478987e250423c3cae907be1324211882f222e31846fa8d088ea71d4c5f4478587be108c3c1d4e30ba235523bec7db0d2e0f7c21188310fa63df470f47118e224a423bbc8010c2d0d3e1a786168edb0fac8a447658d8210641568bd126251b9e3e991128cbf174c630440d805a4f146c942e78efe1b62016cb750cbe00b402e805905ce1de465c8ae906261b9c59e882f0e6a1ac488b8dcf18c2269c206810928610b9e02c84e70cbe0b9c02e4753819a32e23a8cdc31e96331239dc31319711cd64758dcf281e3182396c3fb07ea35f2392c63d0e371bc446284a68e271d448d6465f80ba197c02c802d0ef20ab46308713105e21146e7937d1ae91c4e88b840d1b9e104498b46e787f60fe4634466b8e2a2174253461f87f2187a32fc02d05e3085c33540498b860bc2016c05d00b200b40248d0915d24ffc3738ae91dda20c43e985090efe1634271865f17d11c46458868c8de71bac39e4049805a012402e46e79b9e0bec63040499a1244245f48ae906220fdc77687db225e20c434b86eb0fa6522c54f80c102ea39dc6a3402d80b2012402e4005800a00b200fc005003d060e00281828d9f001473a400f800a003a352c0050f291a56002878680170014005468d800a215230bc00510b1184e00292828a97001430b44a7800a215a22bc0050f110d3e002879280930124173cae91b6e3d2c65c404980922ba46db835b0fa620c468483df07ee0c4420f93390702373c4d68d7482970abc13d404980921dfc574812d0296305c173902a82973bb44179117094e26b463082e7069d01266db845707be2ba40a58bb50b860fc40248593084e338c67c81750702152a0a5c3111dda20d43dc8be9220e164c060814b1b5913261fc83f7182d115e1fb83f5176a338c166c3f1009101765ba805d1b26016416684570c0e1de42648ae917d244cc30987d1222e318420683912395115e02c8be9059a1324574868d18c20b9c22b834f0fbe1f4c87b8dd50b1a32fa22bc5dd240632e47ba84568d1b14243c285b68cbf43dc6ea8cbe8b6f1ab436c434f934e373a166cdb700b22fa4166877915d24a5c06787d1069e445c630840d0fca373a206cdcf111e35d2166cdb715d24a5c06787d10fae445c402834f0cbe31842db867d081a0b3468b82e7134d19f61f493b88b6f16dc6be8d1707fe3aba32fcae90bba480c253cc6108af0b9c6848d7508063aaa206cc791e6a33121a7c785081a2104a72858d0206068c1a78ffe878747246ba434f82fe3532166c30f05520b3212ac417042e1ab41f682ad05ea4c4c79c894f01f2050491b8254829702140a5405d80ba364c02c8c6107d61e0c9db81e325ce414a173c10f1a1101a61f7804880bb01641738d9280b337345ba805900ba2ba425383c309fa01a46db8e6319720c4c449865e80d32ba427f84fd069e0c4c6848db71b5a0fdc776912f0fb620dc375869710ce17bc0348d4708ae0942223ceed2672345a1a7c4ff09fa13dc65c8d091b6e36b477686ad01f60d3c41888371d1613bc0ba886f10ce371c22385ef0b3614d2339c00509fa34046e18a3307ee3bb42e8947f0fb620bc31e88eb0ece1d9435a86b325221b6c88643c395d21a341898f4b078619f444986111b86221c448911b107247cc42286eb1afa19cc6aa468d8d1a32e429f88930c22224441c88451aaa34849d694948d1b19f4574467f8622342233ecd09299e3bb233bc3f519c5146e1fb8d16894f129c6c94167800a1b6c377885710b221743c987150a36059a29fc2ad07e2105c10b82f51e724ad40a0830704aa0494091853f246d19ce70683ef063a0e2c9f4932b004609fc338c25326c9196e18983c28a7f16a416840bda46e44d40f24059894e2ba402e853f0cb6224c82f92730836179410b8f1d017a3c0402c8d468cb7085c5f4865b0cd7105c6a3866587da067c13086a71cb1196e6c9865b0cbf245c6e7465b8622345c66a826118ce221c4aa453f8a7e2fa44498cb91b261f64684453f8a7e32e46c98dcf0cb30fec066453f97b62fc44988ba0894f373429f84a68caf13f46db464789fa509a29fd1331a8d129e02e853f26621ddc44d82510bca476438f83a705464d049da80450db2129c74d453f80ba14fc31fc40d092914fe2068a110f022ba426e8dcf0ba218fc27b8be9287a31e4202853e8c7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac11d932523ba1f5c99f82d690234aac3be47ff9a720f7c40847418bc6090488f81d303b20eec1e391210e811e8669580fb103e15442c481a30ff2511481e874b066e424c3f494950d6220d43d084170f921ffc3be47a1a5f61e8241ad4450bc61544120911f0ad6074c0ec84170ffe1d043d0481f8ee628c209ed0e9206204f47f047f9834643043fc9042903b13f43a848119c9a0c44666413787be0fec2e88bbf29c6308409b8422901b068c69c84ff207a424c82681ef169d20160d58d4b162e2e1c60f835b18451ffe85690b90902122484f80471fa51fe627f83368faf1f5c3fc848111051fe6857848f1fa11f5e84e90a109123f3a3a0c7d701ce00a2387c39f1ccd199e2e98a928a4b1d3c1568e5681f716242bf866701f61d042f083f10e421dcc8e6805306aa1ae4884870f0b4a14943e3842702d2036ca538587237d1c3e82980010af6161c930907d06c22b2a333c0fb0e8206ac3b98a3106120fcc88485e90666161c5478a910a2a13e486040fb8afe03ea305c5d328a503ee3a087210ebe0fc42f485510b0e03ec2b5910900021f5428a90c1215a1d1433390bd21721b6c387885d114a271c84f91bf26b6089a07dc5870e821c843af85e90aa203ec930910900021f5428a9077218241341b0874b0c1642e484988d50ffe4a2207dc5870e8217a43fc80fb0faa14543b990c08ff3178439087f90af51e0e0ee81d500511d063c1874115861d043c18805101a15442c4881090270fec4428d11112120461fd85d112aa27548db8885110e2244330911b10724ce41ef8811016247cc544849d08660d34342863d0db60dfc38a94031196242c309480d900a1d043c1880c9023255455d88911072201a406c3df07f617441f8858912aa2754058843311221c0c34b837f1072201c55d920f03b627441bc8077079a0c8c37282d8900f211453348058e821e0c55e47418b0e1e0c884874115b62b9457183df09f217cc443911b0eb61e548f947418ff61d023fec6eb1c4d1d062c391090afe1d043c18ad715a22b4c22484f90bd2145484f47fb92aa221c88d879e89eb0e2c27a47f98b4a0daa3fbc26f21b20b6a1bec31d06f91f5e3eb80288fe313342bd44b1896213ca3a0c3f1134639e239cc7390e820d12197c03d065d1fb67f887bd14a643aa3f4c7dd169d1f9627f8db08fc313fc27e8daa8fbb0e0469247018c321c023ebc46d21ad1f5627f84fd1b491f3e2d380be82f30ab40bc47c9a4c24dc48a947c1872a0a6a3d7c0f504c60b5a0bcc3f102f10b7646e88e711d2445c433883905b91b9607186e48f071e0c2c487af1a96174c10a8b790bde221488b8df5239234341058d788f5f1f043c184070b12174c8848551286a17bc42d91b7021e221c88d87af29a2050e33091f327a21b6c0a147af8aa21eba3e3c3f10b4a149c1b5842701ea06923e1c7af0f861f1627e8d3a8f870bec2e994950be22214443889111d6446c41c8de31a8a11ec69d47af8f5e2dba3e0c78312aa221488b8df5162e34ac2c48783042a161c0338b5f0362356c89a8cea8f6713f46dd47af89fa1d1ca4a9459110a221c448810d223620e43d4c8eb1bc6445c88191f327a251e436d863d136e002a3c9c4fd16dd1e0e3c985890f0631942bf85510f5111ee33093d123e6211434c86ed08f51ea688487a507f6174410a87af18460f7c2f784330f520e041058c328f5f44243d282150e8e224441c87a90f5e309c422820b186d1ebe27e94950e8e221447586510cc2224441c888722361ac41f882ad108a4f448f986970d3a1a6437691410e2a2f44465841112ee184a3d4c8911072221c88d93d123e63bb43d3c6970dd61cf460447a596221d1c443911b27a247cc34b86eb0e7a2c2a3c9c58918861e0e3c18793288a44243d292771a862d3c21ac4351a491e96884877d1a1a3bb441b8867142e36ea3c9c7830afe511488483f10aa21e4c07a9277044e013c3c787a08f271e4c3c147a18f4a1e8466980611a791e861fd85d10bde27548db88871122198488d88391dda1e8466747a5968e018459747a387be39323c9d1090afe1df4a2287930f4620dc43387471b691e8e3d18eed108a33823d1ceed16711e4e884877d0ba251143c98b6f0bde224441c8eed108a33723c9c4fd292a1d1c44288eb0ca219844488839110e446c3be94450aa21e4c77687a187be1d643ad88450dde1bb434c89bf0cd51e4e4488839110e446c3c9879f87be3c1a3cdc75b0f2b1bac68a47939dda2cba3c7c2ad05a51e1e057932500da09023c1c57f1a5636448848d870b0e1e0a3c2c3c724f211b23c1c7710bd2283428a909f089236023bec5e3082e447c12181d304a51dc627e8d868e6313f462a406187be0c44030472b89f217aa2adc2ad0bc2106436087710e561cc42ad476b8d823e623a9c3f1212d1d462e9879f1be91cee381930b06091cd600e8011034905be0b7830089a711242f6893d09a51b9607a8028837f06fc361c7c5001d19ce159932b128105c637281710a55195e1c593148a370e1c130831d1d3209cc7379219055e062401442f18d861b0420c87731d421dac38c8168839f10449fe4099850602649cd414587564b3a016c02d0b2a00b49e281ce826f174c2038fbb1c3e051409b948e839f0bc428d81cf15d2364c6e68c6107f218247dd8e1f17d1146e0e78ae90ce6) (ReplayFast.packedGroup 6 0x1a5c375873d1a7515162e8942687a3151442e83d111022cdc63a8f4b238e2acc4748863107251142f0489987b63d0a440c54510ba0f4444085f3110e224488d8839238e3bb4551488190c617cc43fc8872236471c643486d861a28722a2c85d07a203ec40f85448bc321146644545a88a218c4368d4b0ba217c44488839108a347a1e8c81f0a8a226443f83d117da2e7c18687a287a328a41e8857f196d151640f8545166e17846868bb10ba20f4445285f08a8b22042a28bed0ba217c4443911b27a247cc34b86eb0e7a2f0a2a2c3f707a222942f885d11a9613d46bc8381296e0f5c0608544914b0f744438891223620e49e884210d2e0dfca56857f1a89228e1f6829291032de444085d10d2e27fa44ccc750c662ec244ac37f052522364228ba891070fdc441488b9636388c57a4883861a2cf2440caff16f217442f888870fa6522c0608f55169121fe57f8a29164d21a61ee8e1490bb21fc43487a110ba2b5243fcb5f19d6284c5eb881f1b2e174420291b9109217c41e886b30d6a221c88d92dd194a18f436d871a90ef144436c4873826a090a436c863169121ae06f815a8013171c2f1800901d22732434cd2b10c7178c046886301d2037431881350481218e2f1808d032e133c09a86310f9d065e1f78197044d217642e8cea90bf298c4228a9a90bb361ca098c9a90b318cc5514857861a2a8a3e7d11f078e1f3c4e644b5a05a1bec06d42b7896a0ada42acca32826363a429ccbd1e9636ea428c3df0865001e15680068947005c25183d28e03221c149d11b052518163028a6e8dcf098473286e7053a01c44a080e30f8d1b9e021827322d90c96380874c85274f4c37341478f1a0ab414982830f1e3964372936302d104fe44d87f8827b40cc09e8147027e3efa003c28d064a001c1ec45f9855a0fa491085f90d8e3c62251c6971de50c96192828f0945213e14685f8907f0f340b9846c90772dcc62e94d11ae120d69a98ffa90234dec151480d855e02fa402c49f29251ffe14f94eb23091fe6132829e8f431fe43d080fa8ff31e0407d407783e23f02036c07700da0a8a3e3c26121b244ea3e1c6d700661b123d2cb37021e2c4a3d0c431074e03ea28fc51f0f8d1e1614681dd25311da601486e5017d0cde8e48cde843f1f3497c413797be520470f40fb8f0a04dc81680fb05ea05043d287690b0e0cda07dc21f15aa03ec35681370f0a087c3d087f881f7087c56a8785043e03ec3e18a310ff304b43eac2db20551f26a7088f28f0b16243c247c39b2e1dc42e88d870be2221c3e9929717ad1e162bf80fb043e1dcc6cb8d9117ae2d7c2e886098bde45946ea42db8f0a310a10fc609043e0b6c09b902d05ea05043b487a58d5a1b423b4c2df205a0bd40a0876912b61b5a3b4d08d057611f445190c88c13087c09b82f50ee60ab407d82db205a050430486ad04aa4c4ca5980c117a2104497d84f70be2221c3e9948b150629e453883df1025182609b877305b603ec3b4421f81f60b6c09b83ed0b12087c3d294b30bde221c536860914fe1ee618e838b1bb51e963d286ad026e1e862f187a08f4b03ec09b82db043e1da62c385890afe1fec3b447a19eaa1e5c1e391dc8ed329bc5418aef290e0f42270c3ed04c20e1c7aa92d509c118263fd86059596534454a421f843e29fa270c3ed1d290cde2f485150faa430216dc2db09c20cdc09b83ed205a0bd40a086050d5a4c4c060948b25f61f4c27b88870be518162ff8139142e3152184c3fb07ea30f216dc4e1066e04e41ee82db0796304a16dc137066e087c27081390ab6319210fd02d07ba0fb439087730612278c02983c5078e0fcc35c80db04de1bec16d9021069203041bf8175043d138619b813701f6138420b82ad07da085c79c82f50282095418391a30d2e1df413686050f1d17861fd83f71a19138619b83dd026e0fb427a881f29961784356860908461084188837f19be211413083b71eaa1efc27082a500e2039c16183408c13207c27a94cb0bc21ab441887d31efa522a2f0c3dd0bc2108c1888d0d088e33f22f0c8310fa60d6c2ad8dba8ac30fd46bc455b8ba2538a270ceed166d0cde19b88911072221c88d813701f60fb477693d117621a5c77b4337826e40b427083ed01f615842f0855b17da2e3c17d8bb105ea0cda2adcb8f0ab60e945d845e181f615845f184fd0be2174c5c7456181f6207c4aa8bec89c303ec2f984ff17c10f2e1888e32826f161c09b4337828247d209bc137157d05262f083ca826f15fc11d80fb02920cdc2708d2b0be6221c3e98d4b292a04dc48b86b10ac21824a458bc28ac30c442f485150d5a2e1ca4580c105ae4cfc60482ad22820eec18391530f920a543eb44e19a5613846a594950d624bea270d0c10e96424c2c481a3207a17cc44387d3110a445c2a88805209a20340f787c30f490cde07d8589034617a403385e10e421dcc1848edf0ff21da482183bb078e1454364833705aa0b64864933f09ae13848558561090242da3c2c10f19d505262bf81488e8317449df4149829208ee27f8d34829317a43d085150d5a08ec69388110be6222c3dc85e90a2a019c0a4423b8bd2145435688110be6222c3dc85e90a2a207c03387ff02931ab42f182170e8204249cc8eb70f0a08ec12183bb05aa0b6499f80c109ae13840a4856101061f5a11dceb70bc6)) (q (ReplayFast.packedGroup 6 0xf7c7c0898b1343471c5cc498b86fe262a42ec5d3110a445c8e488870fa61dac08985e128060e2c42e8bd69333181c621429187160a42276c0fb0c0e1dac27689990e5e266e3b589788e5f221c462872e933303ec303876b09da25e4443872f133235bc5c349998fa64b1ca4580c107a6082c2bf8c268e5f2e2c3978c1e89db174c27688d30bdd25fe1ef863a91a7174c1568885110e224488b87d3223620e48e48999220623245dd897f078a0f7c3ac88d328f126661568d6317924c5c1dd8d8c89db174c39484ed0bdd265e4b584c689db104444288871122445c4b587d31072265488181ab119213b45e3499597be36341f68d3090bb224441c88870fa6221488b885d1192440a4c7cb8f0c662ffa089c11317bd262e2e985ef110a221c88b94030fa62fb41f282231c4607bc8818ca28c0f03ec2388606828f102c70d917107d611540a386c713b125f6443946912f9261e7118bf6898f0f9426349779c463232303c0fb12ee181c5c789838f0239b42e985ef110a221c88b911b2392471c5cc892f174925fe88b931723922f4a4bbce6d0c6625dc5ff86330f0244cc73685d30bde25f64429117239232344978c7e92ef0fa433e8d8d0fbe221c4bb8979927e17ba4bbc5d31e7a47246bc497589f213f456f456ba4c215ac94c496392c61b6243bc4fd14d91a9627c8b688633144443b416782ce0c64352496d8d4202c24b3c7a1154521de43b89639e8e1f0a4afc0d1114d25364a6901492b7161c28a4959a84e2a6a4a9ca9b0c6629e24a8d1c7154d253606894709297471c60347518ea2199c4a547518ea2504c5ff494ba84e2a8a4a4c63315fd250e2f8893f8ba2319249ed1c718f90cde19b8b36927711d4369493987ce24d61ce8292925f10241c893b7077a136207dd3bd01f524b61f28b8692532f4c7118c98924f2db42248b7c924b301c7118b92923f405406780d1173d246e52b8a8301ae2a9a48ccbb11c4631d2489cce729a2306a47dd2c7044607bc199857f18ad1f860f788fa8ee31dc456a47698fc2521a28dc46d0ed10cee1f8851a865f0cec1974753873e1d4a221c41308850c261fc83088abf1e8401644998932157a029c77300a5243e15687f49207104471442e988220ba217bc41b05ed1b3e31e86ce92030f7470948ff87f2293247ec39510f90a461f682908baf175c51f48f787ba14c246ac3f707ea3372465c3f707f60fe460d48af87b610ca1e8c3f707f62ae207dc8af07a233f45b783f701f631541ef94d1066614c46b481ab1b7622f469d40fb915e0f4467e83f701f613dc40f87151b7522be1e880fb09f2161c67a83f716d20f7c4578c4f119614c46d848cb8ee64734a688d64915f13e427b881f1b6222361ef83f709891ece3d98aec90d30f74219471587be1312226c38110d10f4607d8587069f361c27c8d80846f388c64d41139c46328a07dc3d10aa222bc089844d069e223407d88d50e82525433085d30be2221488b91c9110e446c2a8857f046e270c67f93d123e61a1437786db0d9e4bba11bc741292a19841fc85d30be2221488b8237035a4724443911b042215441ef93d123e61a6434e86db0e2a232c18d8613049a209246ac5d30be2224441c8885222e4724443911b1a0a339c66b831d284e47cca3c8c7d11a71bac1bf8e2681f7304460d85d10be2509c4438bf5223603ec07793d10d2e3d54604488d967e2c241fd85d1292a51642f88885110e224488b911b107208dc361c05f0f510d3e1a786c30ba60fe42f88885110e224488b87d3223620e411b88c9175e2e9c446942723e60e2c18e87fd17291b0e6088c1b170a1744a1385f117ea30244438891107223521a7cb3f16120fe42e98b35125a2bd43a085f128b222144438891222e1f4c41c8237220a522c50f816100be3a4c01a80c90d85035696e86db1c3e329406a80c90d321a741a7444d99d6044e22683d1022617442f88885112220e444188d3093a1e8a469cc2511ee234c5ff48f78ba217c44488839110e2ffc5c788d587da225450f4113889a0fdc08988af07a231942e985f1110a221c44891170fa6446c41c91c9046e220c46488d111aa352a478c29505ad235665e88d38aea03ea468cba517a62f1c466d1f304c20e8418e83ed251d23261ee910503de3e02226cd2b089a0f4445790ef0be2221488b88c9162e06ac08991c90ea210144248703110e356c6c38ad507160c74a13932d19360eec6ed857517ad11364578d9688971134225834e91930f44621411387a22d7c2a88113162522be45788c90ba617c44488839110e446c1ef875928f21bac1bf87210ee61d32089c3f90ba617c44429117046e224441c8887223651640898211190a0f7c3ac947905c620ac36e899091930f4460988af07a22c4c3b991cd0be6224441c88c5110621145fc48c587be221c448911b10724f443ac88450d2e1bac39e8c1c90db0fdc43648b58ba617c44429117116a221c88d88a5239222e68e38c8e916b2d748e48d58915f22bc458c773239922be1e888af0be2221488b8b5f1ab6472462148af8ba6310a454cd051e9631f2453d427238e1a842ce939c914b2d74a138b209103328c5ef86331b1d21767118c808bc352e45e443d190ba0f4440f85e11a0a2cd42e885f1112220e44228ccf09ea33722f0cdbb0f46174418685f1195e221c88d93d123e6) (q (ReplayFast.packedGroup 6 0xe2c45148d38f0219f44978c02916b35f4a688c68914b472488b84c690ef18cc66246c38b9e373a1d9cbb91726076e2018a3883970fec07d83df17220d7c1d98ca481f720bc0e58b3c81ab03545b780fb0ed6035436183df03b621da42ec85d238121de43b8dbb114a0e046b448a58ba210ca43bc3fb07ea35c242fc6eb23e521762198381103d076e06a80fb03b6075469d47858ba618ea367c6db0d9e4bba0eac729082208541f7838b05d20c7481686570f0a1c5c06d81d504ba4d2c94a802906860acc197481f95920c4c64847e187ea0fe4619459f87f218ea0edc0d517c60354361872f18aa076c40f8dba83b7167c06a86c30e5e3154a2287a103b62172397c3dd0ba60fe42f784330fc20cca361d3bd01aa361a2cfc0fb0ed603549de859f1b76048490785d10d860fec1ef872f17960e04219472f8ba2105c090932703b2074c907872f10bb2554429c3fb110e22443e98839143e108c1c08c91130202c2397c2ad22f6037c358913b0dd20e0468e46c38ba22f54304857f1b11167e07d876b01aa167c41d859f01aa214c1ef872f0d85214e2cf80d5277a1eae62094d11ab1167e9de80fb0ed60354394859f18ba363c1fc83331a8606ac32b459f9b0e0f7c3978b8d12aa22142cf88908e5f25541fd888711221f4c41c88fb143d1b0e5c686491795193e469872e83b70f6c1ee8b9c836f2c94535943b15f9035606a864f10ee06dc32780d512be29b20dbc64f0f422c9c06ac1b7103e03520dbc64f036e161c4ba41b78d86193c3d081b710a6076a361c1db036e193c3a388872236525435885e927a21a5c4ad86d283b706dc32780d503b603ea2a2c3db1531076e3d081db0a8a2a9c56786a11c9515162e885f1110e224488d8839238e217a0edc3df03b62bb42e887410be21c0c44888390f560dfca1141b78c9e03540db87710c5e151427e863314fd151627e8966836f193c06a81b70c5e21742a286c290bb1e843178c9a8f53099c15246c392be2b6a0dbc64f0f42262c0db945b110e1b0c2f841b781f6193c3d081b722661e842e885f1110e1f4c54c9297172d1b0e2e881b68c9f03542f1824901f50bf61c08df2836f32f43198bec826f1444055815e81ab035409b8b12828f0a540aa40d581f61dac09b814701aa1e840db8b6714de3d2c59641b78f42154443b84070ba617c48dc860b114a22144438891222e446c41c86c3162d03560a3813716f204dc06a8b27238e0f8c46e8b5f0c9e2e445a940d581f604dc0db84f7055a0354077845513321a5c17e88dd27a22d7a17ed11711d64c5c70282fd054f0a540ac40d5854e174c06a84c715fd03562e98551222e23ac58b89a7281e378c02f80d50bdd0a9e42e82a68c9f03ec203940306fe2d7ca1b8b26854f174c4a48aff132e2c9a0dbc551054d03564429117162e221c88d87d30cc2193c57d893716a206dc06a464f912220e4443911b0f522212153c4070c16174c2f88885222e2c5c02f88911072221c88d91b90f522d7a0a3c13701f6051c89987a10ba62c7443b9426828f04dc5bc80fb08161e048b881471292102c2e98af307ca131c153892f163d051e0a38f3d15fd181e35f918c826f04dc3b580fa8293240c5fc4143910e446c4a841378292050c09b894d128504de0a1813702921e8407d88872236181c23891c709fa2fec4cf8729138d181e443911b0c9d050e2e985ef0ba604dc0a487a101f60b7c2a88885110e224488b88eb223620e48e4847112fa13f430388b50bc219440a194948c0f1ca430391c7194651e4881837f0356508a303c7290c0d25f62e991172392254492283df0f560dfca018953a38e2a6a4a6c4fd1525232620892068bc3509c64c413782921e8409b85e1128613f45388633150921664a6901514e2035c54245e1826e05243d08103110e26bc3e989a328e61e044a6413782921e842e981370be213f442c8a7e826f03ec0a487a112fa22144488839110e446c3e985e112a204dc7a5901e8bc3174c88b91c911d61e842038de3162e1c0c2f083df11923e04211837f2806254c1898b988bc32c5c0d585d323921e842f086571a5525f62e991330f0225f44c1447b8d7e1b5a0a4c0fb08f605244cd499f912220e4443911b129617444e64999855a267a0a4c999029211ec4488839108a30d24e6c84509db509c5fc414988f603ec276814912f113b6443911b08f613b407d91c70e52270c4e3c90317ed270e20882151385266623d8998938b104410a91c717f6270e1f882ad08aa1c4c3c68168833306640c589bd8236047c01448b7916e1fd24ddc3950502263e05582a28c0f26f458b447b89da181c07d89bb1386174c2f7876b0ba6221444391172236472423d91c727a2263c64c447b910a445c44888390ba64724443911b11d60b7c2a8940f1bc615fc23d8d729387174c39489c30bdd217620883f1055a2174777899f0236001e01e80069387221488b9103137b06ac6fe49bb8ba617bc2e98885222e47246ad8887223622143b582151a56082c1c59403136f471c651498f8d2e115242ec411042a0fc415680ef08aa1c4c9d3865489db181c07d84ed10ba263a4d7c8870fa6446c4d789b5a38e2e0a4d7d2c71c4615fc60049a397f618cc5c5485d8ba621742f7498b993618cc5eb485d8ed6174c44288871122445c3e9911b1072472442e91031192) (ReplayFast.packedGroup 6 0x1d6c110869d0de11ff61fd91b70d6625544488839110e446c3e9888513aa1c34384870507be108c17283df173e26ac3ad820f220a1a744128177094f1e4425347fb8f5e03544aa8887223608da0a5c14b0a851ebe1b987fb00311816443856da2360f7c8f9875b08661bac34b837f1095134688d87fd23e5125688d88cc86e7006424a8747112220e427e94950d620354099802d0e821c34381865b07f617441b983df10a231fc1e5837f09a10dce00c83df003212543a388911072221c3e9835b09fa525435880d5026600b43a0870d0e06175c1fd85d108660f2c1bf85591a3e0fc49178c090162104c34b88410f5e038c13d83728ab32eec9178ba689a3119c6364497918e1bc224acabf092a21fc4aa4495803203546a389d50e121c1424a8955110e446c1fd91b70d6203541ef80b10eb21a5c34c869d092e14b436984bf8bd20a5a24bc6f11182115ca0d89ea892b2554443911b07f6219c4ea87090e0a17441ef80b10eb21a6434e849508ae2304378860917851256126824f14b2255a0a1c3fb0e2900660a18d970286006424a87470767221c88d83b280630e54140802f00621fd424b9176803300640a180d5288612542f788872236491224ac019028612fc24a417982f200c448741a5a456493c0d244bf81aa00b456a8747110a23ac5158d5b1a56035401683f1042a0db41c5831d24324084621841320e204ec2a181d703a211b43728e990b520daa24ac0d50032050c0169443092a17bc443888511d628ac25f84d10ab2111c5e4455987da085c209838b063a4084838813b2352138471382890dea05a2268c447177912fe53d8ac511f62af224ac02d06da13442238a8c8287006425f856d07d615642b680d5005a0fac24a814309fa173c2f688872236173c4a594d1277217820a1c49501aa00b42e781430bdd125606a856d005a1e0431793ab092a0fcc51c8c2c8adb03542b684fd0c0a246c43b8bf1174a173ca134877805a216645588870fa6387a302c56d09fa157c2e785ed110e1f4c94b8bec8adb2b0c26e910f0c0912fe00c84bf0ad91a2e442888711d6446c5158952897f18bc25f44eda84e2fd225fc0d5005a0db42e885ef110a23ac51584bf09fa1a2c2d584ec8d1718bc06a802d0ba217bc44288eb14560db433e8c34897f03542e885ef110e446c25f863fa38e2a8a25fc02d06da00b42e885ef110a23ac515867d0c5e2a2a110c86f0fa614640bf8221289212fc29a456d803218fc2e885ef110e446c2b684fd0d16471c539456d80321cec2e885ef110a23ac515863f0ada111ca138b9e89d317bc27488868adb17bc4438959284e2a642b68a7290830b6416b83cd055e098c13d83768c7f0fa42ac863e8e770354016463f81aa00b41b6863f02061e0442c463f81aa00b41f485d10bde22144758a2b06da4ee431f84471515193e140873b25b117e667191c9182d10c6386885a88173e9405e43c38482097c0aa43ad8826447c11f85a3078508de8e38cb8822728ac5e6401981aa044c00c8471288608dc2f78885110e23ac88d83ad0242092451185a31c220f0c45c8a2b136d0f0e2d085b303a2077c45f8155008608a21d6c471075a26dc238836d1456271461743ad88e2270c22a86970eb60eb451c94bc846f11c46c94019822603549de9443046e364c2f78887223600641d9d1c719350066a2185ef110a23ac2f483f101de506c70882270b4600641d985751a610ece5158d5a8033104c88f82430232006418cc04302be0a5e2888598846f22946c9836d1885044e06a831902262f5c06a840b0f0208dc09083b3229e494c9d484311e023a5c1df810506020a5c0aa4237a96a2fa42f78885110e23ac88d83c317d9044e9de81131b2622ac44387d3046d044e0898121082e085c156917b0bf234aa089c64f108222ac4428887222e1f4c92c8961022521063198c9e8c9f21044558885110e193c469896b13292106a218da1188e131c88b896b111e357a2fcc2f507da14a679c81408767048429485f922950c6606a831907662f5c3c0914f0a522fa42e785ef17da22144758963145613dca138b9887670ecc268463f86da28ac5c444d197be2f6c1b68b8a876752d45f485ef110a221c475911b07660f0e515836d1712471c33e8b8286db101c51c431981aa0f0c18c836d1156221c3e9863f02261344698463f8f022104294897686db368431f8876863303541e1836d063222ac442888711d61f4c5158e231ab61e04420852918fd0c662e880d50786364c3c08529063222042f8891389f236b2440c8870fa6388c65c436da29e244c6d088ab07ca220444387d322362a7c3ac8d3102ea1bac1c5836c9227453c48988ab110e1f4c88d8e23125e0f944ce8c7129be02c43ac90e50d321a7449bc705126b1c2438d492fa29e23ec6954913a29e364a452cc4b19e6076c6d043c3a96a0f0c49788a51156221c489911b03b6252c625893918592296a5a8d7d114a31a2497c92f1156221c4698a3903b60fcc679911119ad24be6d0867d10ed0f0e1e188ab110a221c88b88eb0fa625845158e2311a630745fc8939185d234e3e98e2311a62fec47d8c1e91a71e0433e88df130d0f0e46983c3188e357c93d84c6878717bc44387d31c460f0c60183e9126a30a21e1c5ef110a445c1e148d38bde221444387d31c46234c64f8d2d11f7)))) (q (q (ReplayFast.packedGroup 6 0x85c3a78213055a0484205421387da226c13083a123ae0a6a03ac01901aa01d4104c74f083248dc15683ed146a4f6408d832d01be45a448e407583c6364c03a81b50ee6414a0fcc92b003107de0a38d2a80eb33640ed8c2e80c3006403080750e9e0a4203ac06100321d3c06a81f700ea364c05c8aad03b60cec546407583ee018418e83ed01aa364c2e785ef110e01d453d826103f101d603a801883f3446c3e9873280eb173c2f7888710de0c741f68075071609841a1834103f21bac0ba8c670a6e2f620fcc74f07da3a641578415063a085c83881f906921bdc37f892104121af477841f9833a063413d86310a0501d62e785ef11121f344438885063a0fb40fc8ddb06fe01d20fccbab03b62e2a03ac20f22361f4c18e83ed082a329470f8c670d2e1304060826f10520f4c16c9071055e0824000855503f2020c0aa81311a0e01d41be41f7a21e0182035c109121d0186035801901aa01846c98abd0b9e17bc442911703ee04240908235183d07de1568a34828f4e5400c406b803201ac0309147028d0186030801880d7006406a806a828f307c0ed8cca80d7364c030c3e9272d006606a801900c2051c09984fd005a17cc2e78891107201ac0fb821307021782109c4250626211464c41f780d600640a380d5026600b427e85f3110e446c2eb806103ee00c44a541ff856623220fbc06b0032051c27e85f3112220e4443911b00c23bb449e406b8032051c06a8133005a13f42f988911072175c035806103ee07fc21a853f04e907fe099802d05c6532c11941f78032051c06a8133005a13f42eb806b00c207dc0bc8c6483ef01ac1f88019028e0354099802d09fa17cc4488839110e21bc03081f71d223bb40ff8d1283ef01846a5414780d6018400c80d50426051c10f8dcf0b9e17bc44288891122445c3e68839295e09ac15b81f7154e226456741f7882e048411f911f0356168c735817503ee0b8e1c08d78856f301c44c8c3c84d7173c2f788911072532c15b8c991106339a10fc21f0fba373c2e785610865087e1ed8c8c828f09ac0a3821f005a2b3c15bc5cf052f0e04428421f87e203bc10f85cf147217bc448883904ea09de93b8e11044e168c0c48631078509d64228c3c843f03bc1f88d7d116a0e0493b8227108a05d40c48833043e133a135c1470fba09aa0a3c3f307ea532c1848acf055a04840778301028e2662135cd550467173c428421380d6018400c80d5042608cc1358dcf0b9e17bc4428887222e446ca5789511296048412485a11446168c2d781d1089e0b42135c2131b9e173c2f78885110e224488b911b107252bc110826b154e220c55c426b8b420c748f983871ba61bac4a08119075908ce06a801900c201ac1098dcf0b9e17bc44288871122445c88d8839295e08cc1358ab900622a52135c26b129604841d6426b9a1a08ce4418c8c8443301c4418c1a84270fc46e785cf0bde221c4378d4b01723a4457781ff863a0e1c13083410466389a064c0ef07e249dc1b582270b4216a40c4846d1d3102e6077838704c244ec13982af04fe025414393ea80d7018400c806b09fa17cc44387d306b62fb2035c0610032035405c806b01922fc45e98ba50b9e0e041fa88ae81930f7406488ab110e22443e988391e8624a2064c72d1afa0bf4662406b81aa006403080b91b9e173c2f78887223601ac8e38ba480d7018400c80d50172373c00c83dd0b9e17bc44387d3044a0324882817d02ee018471189b9258a083c4429117295e249488d834d0eb61a6434e84c125e61474035803118f901ae2e785ef110e446c8f988911072219c44283f7234e10840f981ef00d502e605c81ff0426173c2f788851122445c40d8839295e08841358a8317262ee45e982ad082e04841c083f5036a0c0470a8275075d09ae2f7888707da09ac6c694ca84d718142f742218b9e17bc1fb8604842707fc5f88d7d07020f7470a883122361e6c22841ff8fba35542e781ff07ea34920ffc43307ba2f1a05ccd4b1b9e173c2f78885222e52bc05c888722360c740ff8b93177228241ef875b0d2e253a0ffc5cf0bde23ec44340b9863a0d342f783f7110e446c15d88d10bde221c3e983ed07ba4414219817506fe4fb2035c6f11182115c1098695077211ac13b82e300d5018600c80d506e6088409984fd005a1d0432d870d052e138464980d500320dcc110829709c21d1c443911b10de221443a8133005a13f432d80610e821c0c2eb85d10c7e240c1c587410e06150c0e881ab0826375c18e83ef042a525435887090e0a17a44c98c7709860f7c8f9875b0a3225bc37586ef0d2e1a642cc93e90686185c22b82b708fa05d41978843109a227c77d80b90a6a09ac94381ff1ff918fe4e384ec89c31d1c443911b074247cc262c6eb0dcd0a5e00c8221052e1d1c44387d306b613f432d8b9e852f006411081330e8e221c3e9835b01aa00b427e87410e1a2f3400c82210e8e221c88d837302660f7c3ad869709c108863d7822112aa221c88d863e844300643fd8955110e446c3d78221238e27543868c9284430dcc06a80190f5e1fec1108dd707f617a41ef8297098908864aa88872236275438682210ffb471c6494315879a0efc1a2422192aa221c88d91c70ffa2554448883907f6275438183df08460c5440788c312060f7c4aa8887223627543828b9523e6) (q (ReplayFast.packedGroup 6 0x31743758d7108260a441f7838b063a01849f48c49068632d419788830ce63412148c0191a8509f611b82130032035413e8291053622ac4ea888711221c14384870d223620e44ea870307f646dc2e8801901aa0f7c48b91f327a210cc375863d0d2e1a141bf82b71402115c39e88c10e2a2174378852d097d0ade1f7841d042a104c18e854300c24fa4624834303ae09ec197812b05662a84776831318e50a6e1fd85d1005a02f41ef8cb1122e10cc18683811a0200c46b6429184fa0fec20e801901aa0a441b688ab13aa46dc44387030e1a1ac41ef8917223630cc05891f30716375c34b86eb08ce1cf438a84bf21090a461fd85d118b20f7c31d8d6d071617bc29888852806340213ec3fb0032035413e8291115627548db888711221c14384870d223620e44ef8d1d23e64f4431e868508ae00c44568ccf11061a8a148c0d5003234fa13ecd3f06da308a11bc019046e363c109878127921e0410983eb01aa00646e18c5d1076076c1c892e11a0908de10982370032035414888ab06da221444388eb223628ac13e829a83eb1464455888710de14d444487cd110a21d487287030e124cb430b81ab109a25bc71781f4853703546208c33226619f46088bfd21ca531c38186eb12e6281c918884685234fbc6c542378032035469f88ab110a23ac515836d046e35643178c32846f16ac6c342138426006406a83df05222f945f3823711562754058888711221c3434b911b10722f2c3ac8bc10dd600c439e8baf11062e72148c3df0e5e0a444558887112220e47a1829b18ba350c6b888fb196a220c0188d0485370f7c45588870fa64b1c88d85cf07f627548db87050e120a6c15b856d10a50ade88d83fb236e0a6c47d83fb236e02c413787590d0a2694392429b93be02c43ac86850e490a465198dc30ba20fec30482911ada0e0442284510dd20f5c417863d0d0a23ac32887070e161c6a148cd3f0ba218246de86fd0e5e31640308cb104df0fec2e891c112aa02c444387d31301084e109801904de09f626e8d8684ef1014872882b0e0a1c24253426f84de22ac44288eb003234a46a18a2b229e3472137c213003203546c580d50032137469f4213842600644558237110a221c88b88eb04de09dc6208c5d07ce1ee45158c3284ef22ac442911712c2076c6c791331a0909be61189611a8508de5f3836d1719084e06a801917ca362c06a801918b21e0469f88df07ce0e743108d6d078a474c70e41a7836a06cc617402b8e460d94015838b0d721af413e8598829728d4467894482570fbc62480231282077c318822d0b461f3a064c5a10b6604640d3856902560ef407481df04f64f5a05ec3f101de032413b406187da085c209838b063a4fa4624834320e24084197813b0295006606a801900c202f411b877304263974449826f1156221c88d88450ff909be33b83df108a108c64a830d19c5084e1098237906220dc88d8867115608da109c213115622144439117223652bc8e38bfe8427211431c884507be197c2648d7508420dfc13740bd817a018400c80d50426224c3b987eb1cba01d401685cf0bde224441c884519be21141ef83f71dda108455d837f093509d634b93d0842702f4030801901aa0bc4109802d0b9e17bc4428887222e446ca57827527a21e9c8f942758b9e17bc4429117295e224441c83f70521084e13a883710ce22ac109427585e209d414d85cf0bde221488b94af18250a6e2ba8cd484eb0fdc13a85cf03b617bc148c8c50b9e17bc443911b0ee61c8c1ef91f308421bac1bf874c84eb0fdc32f83df08420dfc13788451ae909be3b987230e9a1bac0a3c79923e501d61f880ef00e902f60a38061003203541ef826f017a173c2f78885110e224488b911b107252bc4da8f43228e2682137c14700c2006406a80bd04de22ac44387d3220a0f7c44888391c4605d47a182510ee639747988c7e84df0f7c05e88ab112220e47a188870fa6522c711911b0b9e1cbc107898717f24f4439188bd09820004413802b0ee6154c9c890b684d7106c10b874f055a48dc09091350a06124c18042338d7a036a0a3c0d5003201841198146837b094437d86ab294e517413787730a8206f49d842338b9e01842f78887223600648f986eb046609443b98e5d110e446c9e8869704d609bca538541276251740de426b912220e44228bbb110e099463342338b9e01842f7888722364f4434b91f30dd6221488b94af0e7a309210fc2090ec9051e3b9814704a2397435586d909ee17cc4438891223620e48f988450dd618d20a3c1470427197c2f74147912220e442288871aea12546a34061803201840a3813303f31dcc4499138828f07e4030814702661cec27e85cf076617b20fcc0610266051c39d8019026613f42e785ed110e1f4c442911703f24a5c5c5821507e219fc09982db1ebd07e651c823507e6042416d82ad11f1051e09980d5005a051c00c877b03f20fac10985bd0e864b82109c4fd0b9e04cc109875109d9084e27e85cf0bda221488b8ee5284e31d20fcc1330206247a0fbc43b0a49049e0da81b3151501860fb8061024e173c1d985ee83ef03546c98127a306006205eccb90c662fa203ad27320be3a5c093822680c301840fb81f900321d3c06a8075158a534454682170836179493992791e0202f478e40758032035403a92730836) (ReplayFast.packedGroup 6 0x242c27a80591156221c058885b236e446c38487050d0a47cc31e84570e2a230428284968c3f185c1e1914719a2052c25c85e907160c7427a80591156221c3e9886f22364f448f986970dd618f4030861f07f631f487b8e6f1772375c1f78e0d0b92008c4a08d1327d203dc259851902ea391c279461f8b9e0f7c8e0949d0626216c8db89930e121c1434287108c2f0f0c30b8abf07ee0f7c2f484f500b2173c45588872382446c18691f30dd6018455146178bd23bb441b88671156511402c43c383f20f0c5a994cb0786185c1ef814b0c6a0dfc30f8aab19ce174431f88ab110a221c8e080b111d60c4c34b8c6f295a4424089463f9556157c4988c6e8c3f0f7c30f85cf1156221c8e0911b06220c349e891f30f2a2a6a30fc55f0c3e2b3c54d86398ab6220a30fc61f1dd918d6a6583c307be108430fc83710ce25546bc43c383f20f0a14bc5cf07ea0a5a1e1c3c3166e0f7c1c094e91a190f0e30f8b790786245c310c31126110f0e2af8a2b0e1a23bc47a910b223620e418883c28c3f211441b886712aa2bb42f48845106e219c45580590be6161c3f246179a3e07e430b83811691185e1ef8e15106e219c4aa8d4a8b6f14342db460f87f22572302c15d02aa143408245ed8a1a03c40ad45e18ee6175e36086d68b670afc3dd40098352002221fc413087d16ae272846a81430ef40b940978142025c01445a9812e04c22d2c1730c62091a136c2d705b209b41e382af04f2090c11f85ad023a065441f42c384f216942d1824304820f1408e8631058605ca28dd441039216841c4851a8b3714440ae45718a1a1b622b6c0d7232115a641e8b168ac30a0409085a114461fd40e882b30052027c34181548aa703b42924541870a036a29fc0ab0a0e0562292c4ef09e2116c2598028837f05ec0df451d814e514228dc119014e065410644cf81de18c426781c70a35140e1f8878901de089c12781851379063e0c78228830f061c106426584ca0a9206fca23024207040e380df049d13b6140907f121e0e4c08f811b14b600a2127c0a702a906560c3819500510936126824f104913860dd8b5289930f941f18af2898309b401444bf8f22003a24ad275238d041e20d93730e46041a249c821070511ae3b9935e8877178c439443583a621aa205c0ad16f10cee598870d167502b65a9870d16e9012602493a316ed01265bb833b015a01245af438588220a041ca813b270501265b7840b070a0ab45368b1300922bfc06785790d2e1e5c5a44385870a10d41ef8b53172247cc9e886eb0d2e1cf45a44435a6fa0e12205d3a5070a2c4c289840a875f0ebc3078796815b02b45b744258d561b62056cb5f16ee02b459b877f25d629b2205c77f0db2261434b86b107650f0e1ef875b0eb21a5c375873d100d02b65bb833b0efe144c17389850d2e1ac405683fb07be4f4446e88e311d223ac43888390ece1d8c210859b0baa1c0c1bf874d0b0616342c986eb16f64f345b543b3920a4f42056c51305ce1a9c3558697130a1dfc1ef80ad16920e841db90631cc902b64d6839502761d3437585830b1a164c3ae8b7f16fa249c05643af9eaa0d2434b837f07ad0d26130913b0f8e1904139433b96ee0d245b78b5f06762c9a1c8c6970da10cee19d877907223d2c53783fb14390e461898a6c86772dbc19d8b5e85c70b8c239433b86762c9a1c7d4670db10cee9d2838f070a1a849e8863311ba2bc488b88eb067638141408af8871f144c2e1838507f6471c46e88eb0efe180c2e687670d6226121c2c77916f10dce1f78e6b03120d6e0ef822c86932dbc59b8b2710da2d7a19dc3db298102f643180bc865f26cc9f8432d8dd2225447742fd81a24052171c9b101af19bc930830481a3035c06880cf15e5035e52f80d714c5060e0b08182820f1dd40838deb0b860b8a150c07b05410b8e2f2841b0e9e15c2135c3a1046f09a488a414b842617a406a823700b200640a582db04d622ac4488839108a361a135c5cf1ab22b242f783df110a224488b883905c60f2c4498cdc846f0a440a582130032035416d823704d601d61f7874f0836179403a927324f2417c7808e9704ae244413f8693020e1ce4778426b84d6173c3d587e1052e28e4619426b9ada362c62c861f07be1e1211bc23705b6052c00c88ab110a224488b883905c609ac45588911072221c3e98291042600644228bd5153e05d41c7426b8032052c16d82371156221488b889110720b8c443911b0fa6173c14882131ab22f2c9e891f3220a1bac0ba826b06fe0d1c134825084d70a440a5821300320354434826b08490b8e3d5829b2206211461942db852224ac109426b91aa26041358c90856f20dc43388aa853706d40d98c32832f49cc2d0905f03a2077c0cb863082970b6c15b8213003203540a58d3f1156221488b87230ee616f414d8c228297052c207821285b7451c1094291803234ea0a5c213228e035400c814b1b6e22ac442911705220ade10980d50bd200ae3b9802a853752bc0ed8ce8852334a4a578c228297084c99880d50032084c6db814b070a0c741f388ab110e376c5c6877b25c2076c5d7414b81aa00641098db71156221488b8c2303b608d466781090ef61b040a5427d880210c211bc01901aa36da109c213042a006406a823704fa370c45583df110a221c4489117223620e4a5791f31e86))) (q (ReplayFast.packedGroup 6 0x2284046827b02120bcc1ab835d0cf620941d08f4e811b0c3c154808d0b923834062810905e639ac1ab8361226103161e386eb10060f8c18782a90aa2031416582591c6d031606080cb018a435c014805502cd09ee706857f0b920fbc18180e5096613c427990d70a0a0f341d0933f068507d6016827d0296172470683ef11564394443870310de3a445098d5b1b22104c1c5854304f607d4072933b0a6d07d620291b70d66439438286eb0dde4fa40ba81f4857316ec15c427794562d42030c05900c213745af406180b208942e884dd04ee137437e857f1b2609f403a8d5b00c2326a13bc6091b21089626e8d9682c717442f78887223646dc10783e501621d642fe8610817b1bf40304075880a0aa41f0820f115646dc87280b1110a221c44886b30e1a1a7c41287d30bfa09dc0b1822280b301d46688059044a02f48dd889b141d0a460068e110f1206142d384ce817b016403a8225017a029c9fb8a0f0b1245d42cb8d3523321f5a13ad37b127509c628680f32859089603a822504d70a445a44225844a09b402c422580ea02f41098b48817b01d402c83f71a9646dc31c86b10a1a4bec64340ad81e61ab4a448e5a813b1f4c88d861680eb02b402c809d032e01d406e8225017a2ec2112c41b0bca417c9399279023207040ca8271005102f61d180bd044a341431988ab18fa228c4434225874638b4451851b1c5a1f4c06e89190b9e18d466e40bd9a0218cc2758c7880eb065c05e822500ea052c57a422584262cda05ec19702962cd41128b3f0c6602f458d42259676087445589d5110e0cec3e988fb1115065e2c480d4813b02b402c808704d62ec428d822520be49cc44d811904f202740cb422587ba14342ad88870fa60894060942c84d70164056826b04e90b0e1fd864084eb021c5d8426b815a0164161826b0a1a0f7421082750ab6221c3e99105098e05fc59f83fb122e02c419689811635131e1ee8d1307f6245c058832d130231da13ac3dd0ab6221c3e9911b044a0304170827505c2171420993d10d2e13942a981d7048d09d61ee855b110e1f4c11280c12236171408e82750a491086a6583dd0ab618fc44288910fa6446c4758839044a1084211837f098e339c67180b10c420b1c63742c3815a1694161857f0c7e1f4c88289c9166d1696a22855b112220e42d2463f9062169659b844d19bd156e4aa8d0c898f0e0459f93d1011e3802222ccb910da36da0dec5d117d902b613580ac832f0e8c88e4075832e01d205ec0bd037909c612883a304e109ae8a382510ee609ac3f543c38b9e2dd2170c1d1063d0b0e1c382e084db143412887730d521b62056c2c300b213ac05640eb81e60fb4356826c815b0b0c02c80ad01d60f0c0a580bd16090f0e8848bec81d70b0c1fb8059043a0e8413083af069239941e390d904e603ac0a6823f0dfa473a056c2c300b202b405e83c302962bfa1e1c3f707861ac48db432d87ba17441f683c30d620cb470043c38a1a4bea056c2c30786052c22280d50ba20fb45b784c711d6194405687b91c59111606a8b748787016416180f307731ab47aa4353823204740ca85a501da05340e0820c85cb14349c542c380b2156c17280dda25a502c07480dd05850b962ad863f0cde0f0c65e83df173e0fdc10789170bde21448db90e510ce0dfc1728703077211141a98c928cdf18e45f68a291b7518fe31f8cbd00b20fdc320c50d0e2918fe02c855b110620c43e9863917da522c06085a58a1a50b22adc0590ab60fbc322814b164e052c31c886d16e5156e02c855b173e18e45f6455b8ab6052c5938a2916dd156e2ad8b270a1a156c1e183f7111a182466086fd0b8a0e841a585ef10a2221c1c087d322363264882948b27a2104c18e817501821a5c73791ab09ca154c2da81d10b49156e441863f0ab62de231fc639110620dc43388ab07ee0c34727817f1b9e15fc6e5461793024f421e1c5d119790a4e2ab90b6846f1c3451588790ab903d637587e280b30f0c02c8cd1046e04ec1d180e307da157c30b8a75155603d455c82931455185e11b813b0746038c2af80f50c2d18d63e48a2a8c2f0fb41d186350c2e2ee231ac3a30c6904ee1f683a3042e104c18e8445204241c409d46358e1e18845d48bad0e1a13fc3a0462187da185a149c29311dd08de55983a3046e162401685cf0c4222a463e9303287a2ee2310c3a307f60f44189833f18de1114381885a88af0f441898c7487a3174489787db26721e8c31e882f09fe23ac3b386510d0a198436d86b70b2e22cc4e0861287870f442af83c308ae2afa30fc71d20890f0e1e1805907a20e8c07183ed0abe03d430f86171505187e02c83a301c60fb42af88ab110e439414987030e1a111453c4617852638b224bca2b11d6131a07ac5e50746094437d8eff0fed038e0c8940b1cd603d407185a304f20904656820c88af0fdc18885cf1c1d0f461e18abf078601641d183d1046f09443b99147046e1faa1e8c85707ee0f7c211855b15d90f0e02c83df06220fdc2c48457005901661e183d100b1115e2e791c080b3451c02c8b2f14ca2cfc4aa88871122446c41c91f326721bac030942a80b301645338457110e224488d883923e6469c37580610c41115e8a3895514dd0166776883710ce2d242f484f5115601621e8c14b07860f7c2f491470c2e187c55c83d11552) (q (ReplayFast.packedGroup 6 0x174c2f78885112220e44418cbd06bf127448b435da05a1dcc390805306aa1ae406d8f8d06fe174c2018850865b0abc07a858906ba15fc6c8832d0676100c2e982110bde0ccc44288871426365c5af8c9b11d6446c70094d1035a0aa41f194c70d6a1acc41286ef0dda129a1aed02d0ee6014c097857106590d4e2e985ef112220e44418403173e23dc65e432da8722b52157c059055e3182187c0f3004602b2157c57f055d08861fb871504410abe02c80f518860cb4187850d06a624fc2f7889110720cdc1f693bb01e602b4157815f0b52056a1a9c50d205a1dcc029812f0db10cb6043832c867714342c380ac866f220c5ff432d98861e8454391a7106e219c2f785f30cce13fc2c38c4e861f0fdc3d08a87171e3a3433387d917fd0af60a58b14837f264441240f580163342044c7d300b9008e05480888017008c9e28023001633ac15e80f5121a06fc5d840f58746157c07a88ab063a134444342bd857a0164011800b19d6306c2e883df0746025c0588b850d2e1efc3a942f38dd60b6e2258532857b0164011800b182633ac27583f904f603d62af83f9115606fc19988870376446c5d491f3032203d204bc3ed0e0217ba005c0230b220af40118059012e33ac1fc85d307460b6c2c4800b18ee344c687922919c20c740e18bb301f613641dd87b923c9070e0c881c32815002e09983f907be174c108800b18f231f428c9435247e0ccc05889d5236e4bcc02f86850e1202d42fb854c8017008c0f580210016345a010c3f907be174c10888ab247e21441998885110e06ec0dc911b070647cc9e888210dda0afc01042db8046016404b82bd19d60fe468682db08ae2a5a16dc3f915660c4c1e8400b87f20f7c2e985ef286a0ccc05889d5236e221c409805f0d3e446c00586ed23e50b462e980b10bde2214443835f0fa60b0470f42c38ba6191c20382110a3202c442d8f1725e61a7c34d87050e12042c3bb42bd80b2008c04b8c0d17ea306c46585d107be01644b8802303d6162460b80b113aa214434f869b0e0a1c24386826d8c26124a04bcc1319d60fe404b87730b1209ec13642b98d2e1b62136c3f907be09b4455923f0666221c0dd87d3223631bc9e891c7130233749818ba884db0fe41ef85d3042231e467182b9176a538c31991e301f62cf468091170a1a440c36c83510d2e09b441242b9a8164c0c0608d01114e13e42cb8cf884f751dc45e426d857a15e204bcc1319d6162401683f9066606ac0dd88bd012d007e1fc85d3110a221c88b87d3220608e400f910483031ae425a401fa91606040bd801e84d313e426941bf87da0fe42e985ef10d22254443418380be060c111409798de2aac030c3db062648fa02ec3e1298a031c1118035037d008e6688b3700b2008c030826904da01742e985ef29a2221404b911719c62584673405d84da018416d8781073a0f9c20e916300ba28e41f9842c84db018413d85d30bde025c136427b8aa20b6c10a91630b92157c13d826d8ba617bc442911704d909ee1f38409063a161c39482b900ce158c4b9426d8ba60cda134c92b0045018616d83e71256306c2e88269170a01842f742698f020f9c8b18269182e09f49db8c0a84d317443c0839d0f422fd42f788872236531c37582690e521d32134c781073a302c200885b0e061d3204bc887110a0e741f38409063a1ee426c8bb880c317443048c15110a221c88b87b90afe17e413e8c0a80472cdc02c85e90296008c60985d3012e1cbc1fc83df0c762ea40158bb907f228e45da83df247e0b0c3d08060812f174c2f48bab04d218240158ced19e60db42bf8cee8047052c8848c130ba6052c74885ef110e446c1f7826d19d60fe419981ab286a042451c85c91c1a09ec18e838b27a247cc34b86eb00460d0c16880f10a1a3a0c27881590ca6118c259809685a30e2c74885c9005a38d494c828705a109ee2e985ef110e446ca6883f91472339c13d89bf18de27548db93d123e61984165c69b0d9d09b62f48c13005609b4134427b87f225fc670426d87f21dcc2e98a3929a2338c390805306aa214435c837f096a1d32134d4d119b100ae3b991cd005506a60dd845280c3520c53a405980b2018466884dd19d5062e00d8011012604743024157819206a40c5823f2302055a12cd43d190d08eea7c82a2844b0a74017941480c301640308d2b074e018402c92511a55031611d8abe80c30184062825124e6080479840c580c20164062892b16be09b40a541f590f622aa0b3c26928dd038e28286d8818b07e4030c05900c2031426e80e282774dec36940e39b2e04ec07185892886146c1d1859102ce0d4c17241679ab636446c38a2b0a3223bc47994492236219c65284bb0bd504ee2c48d9281c703745eb40c589ba01646cb806100b203140b3802d01c604ec6ad870d21c9038e0718ad482cf2b543d080e38ba250f464d40c589ba2f5c1d1930301c6031442a8ada818b1624a2193030746038c2c4802d032239ac2d19127011a4c0c3b885ea811b221444388eb223628ac45c8d5880c30164030808d09ba0312065cb6f238e2c9a062cb5f0426021c5eb408d80c2016426e8b5f09ba052c1128bd703ea2b542bf84f50f4210142e88a131ab6364464d85ef05520c3c1f190e5236e2214443888901621c2c38386b31012446c3e686970d3e531c2a586130dd6) (ReplayFast.packedGroup 6 0x10b406a821704160fb415686fd082e0294091812501960cac16980d11bd20b12068d21b033a3a5c02682430b5a23b2065c1250246032c6f4894081970fb41568f6f22d2032a052c3a101aa085c10586fd014901fe015807b00fe000c3d084170dfa085c105812b0742032e1f682ad082e085c0528123024a094c48e831f007a48f2052c417047e05bc713407b8742000c052814b01aa00ac44986fd0bd201ec0909485005a04f42258bb701c617c40db80cb0206221406885150d9a1b2c475900f201a401423e901114560dec718407b80f600c4015407b814a000c74881970056224c20b807b048e16b42d185cf02961bf42c785ef28ea2214443817511d61f4c26384570d4a509a03dc02b0c0e000c37e834b014a03f474881970b9e035444984171e0205bc12d810506020c1c03d86b10d7607940c683471e620a5406d81590a4213dc38182fe814b0e84052412b8b8a116c0ce916f0a9e3a5c93840a58056000c37e834b0afe08f409080a505c609dc18f812b012a0a0c04042778242181c01886fd082e3c040b7825b060201ec0f2818d1d220d2c1a382950c09096e37e83bf088a0d14290825f04ed08f601580030dfa0d2c2bf80310b8a085c07e8123024a094c4a0831f0a46063411e858f1e62153c01b823b00ce136c21084f5067503f60158417047e00ac00186fd069615fc01884171e0205bc84480fd04b509de44b82a284b700ac20b80030dfa00c40b7911f0b5a00b4449858f006e08ec742825b1e1601ec18384f102824ddc7ec8e51219109ce6c2888683b31d2c6fc413d8ba21b0a095c3d10051038e0a582848197052c25d4003805609dc21688930242000c06a84170bd204f433183010d7e45d407183a104e60a0c0ec912b01960c8409588ab032d07663a686cb0b3202ac0ec40cb8296032a17fc14b0be222144758761050b0a14596413d805609dc090800301aa105c1e683bf074209cc30380e3068a04f411f812b04be0a0c151413d805609dc1d081210c0e038c1e683bf068a137409e42fd819617ba0cbc14b01aa065c58042778056105c10b866504ed067e353819e84ef000c06a802b226600b42e780311126052c22585f1110a23ac13b84c7050a28ac32d8a68850b052ca138b7284b70efc1e6834509a60acc1ea841705460fcc141940d00510766152935313e5040e06a802d0b9e052c0814003805617a40018121074213740ec80a50b3104f68e78a2281c71bec37a878b0282198a052c3a109ba143429f80ab01c23a1415180a50506515401484cf0db21b4c39f83270281029637a874501c5000e001802b0bd202942cc83a1082e178c816877d223e00bc23782ff05f20a1425a812f265d029601585e900060e8415282670efa166204dc6f5067a0bf2001c02b0006026c12d802b0006029404d850508fa12e43be813d08f643248bc8681094a42dc44f90ab0cba477c8ad92ba827b00ac00180a5013614140188255093e129439f8745027a48d412984ef064e1b1ca26812e827b1df41d08417047e134419840038742105c10b82a31d0a10841528283007a099c00183ef07e64d9412b89410dea1fca001c5050b0e0e841519455054a099c14184211d0a11f401882df09ea0cec7ec90c9216e04f4815865d000513d612a873f0e8a0cc412982ff064e13ce09786d28663105c11f911f1e020cc40f280fd077e0c9c32a84e489e32b1c13e8ae286071c5c12e41d98242105c99381d903a60c0c1e8c0ed07a1137604f87a889a70f341df8c4880ef07bc03b44d187423cc47428043239d133e28380ab0c2a14fa263cb1f14562cb213bc27716cd11be1338f66866305bc237834485fb0cc43f941038896040c17e81b6885b105c10b82ad05ea0fb4294886084e709cc21640e38a0a11ec09780e28977040c0db80d12015115e54f8afc88971e4c5364445879a059c3c5442d870e45da139c2810fea075c1c381d1056609cc01440cb910e446c065427384ce2f741394421850a0a8a0b7c3cd02dd0fce0928123082e085c15282a305f2099c48e407f8242105c10b82ad07da21840798f3900fd0f4615990d680574ef401542218c3a186439b40b98f4a29b204bc3ed07be48a46f381bb160a1f7c44a88fe805703d400c822107a20fcc01583a507be0fdc2e7853910a20ccc298830d06fe06ec5378b2d012e2d6c05c8b04805717a401583f709c20cca1f9c22100b20f4400c80f507be0fdc2e788ab110e470488d830d27a247cc3ca8b0687a308845af43a796a248a45b3422180b203d400c81db074e052c45588871122446c41c82210d5a1bcc8f94221874e220c0a585e9234e0a5c5438bf90a1a00ac11043a783b6310a0d3c55100561dcc0f181a720a50e765878de716a10abe617827d1895065e1ce814b0c662ca200cd3ef01ea0abc0cb802d1b260f4400c83f309d60e9a1f9c019121a111200cc01916e90f4615781971b6d09a6016890d2816327c06086a104d20ee62cb8d82874f2fa45148cb8873b052c5b84197855e065a1c1c4030a6248fc1868cb486bb0f942e98f17066617bc8b28182865b21a41bf8096855f03d4157832d005a364c1ae80f1077214e41868cb88113174c30483e50bde0b44044888686bb100c2e9853910a20c341bf8cb9012e2fa219dc8110dad0cb619d832d055e03d41ae8360867715fc19d855e86c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c2e98bd50a1a05845ef807f0b122f6a0b0c6c10ee61b520a4c5d30bde221c88d80c301c60f8c3ad94c7110a445c108800303d62a0489986ed029229ea071c5d30bde221c88d87d3110a445c108800307c25314a4f875b0d2e2604160923f01c650240c6817b032a101c42d91b7162e058408141958a3a358a0c3c5d30bde221c442821106663c5c2fe882500be12fa0bdc3e10ba617bc44387d322361d6c4c0923f110a445c1688de70b123682071c3e10ba617bc44387d322361d6c4c0923f298a0b0434b949f110a0844061913315ae05ec0c680e315b505ae3b98a350b7a0f341df82b5269605aa0a4c3f9247e50d4428910300420afc02f81be81c7101c42d91b705a2040a061c0e3029244cc5cf85d30bde221c88d87d3110a084409c83e51c3e327431482230eb21d6c06186ef0a5e20a434386a3102a22b20b1c63d00fd052607185d30bde224441c943d1ce244cc5eb40e38266038a092c31306122cf2082c3090845038e04b8b8f2266000c071943d0b9e0412071c3e5012e2fec0718c0707f625544ea91b7088e02c444386850cc2446c0b186db23e5038e00180e3020b162401640e39156221c88d87730d820e449e840e1a5ba531c5c140cb9e8e1b42051c31d2572065404dc21b03fd025e04d8003082e081c102823f0486048c09285ad0146025c2dc409b80060e8c2cb809b1d6603841008e690196434484d8fd9208642dc9ac90c88197080479880ca81c3061c2dc40cb9d660e8c20b81c10402094c18a80cb223d026e00183a30dfa1bec20b821708420a9401e809a819710f42d694aa812f095c0b9405d91561464961400380ba00ac6b7812b017e01741f6802b055a000c07193bb04120354a5a809708aa1a5c06580e107be10a2065c0d5057a0414587409782560174015820900060ab41f693bb01aa52d407180bf0292032c0708197012e0ebc5804197817e04ac02e802b04120ab41f693bb01aa000c0a480e301c2032ca5a832d15f1052606a94b516220af458c8b0d092e2bc2095c05d005635bc001802b00ba44cc2af80bf055a22ac4428887222e446c1ce811ba7a21a5c3cb410596320cfc58640d1a09a155c85640bf8296017401582ad01131ab43cb407b83c6414a02ec05d029603541e182fc80bb00ac082802b000644cc04480a500f60174748852d097204ac05f811a811315fc02ec02b0bd2017404484190d820342044c02b000644cc02e80a500f612e404480bf16fa2d9c5bf8021165902fe2f788872236221488b802b080e216c58b87030356195c07083df27a247cc409863d16ae01fe10885ef110a445c4438407236e216c4d38b170bfa1a1433087050aaa1a3497980b51031017603d802b2266000c2a8876b00ba075404482110ba6032c2f78333110e446c03f8b67165a2d6c1ef8539017e214203fc5d30bde221c88d80cb042215445af83df27a247cc40985fd00fd02265838b19161e0f8c48b80b107f60c4c34b91b714c21ac40a4405d899204ac2e985ef110e1f4c88d875b00ba2c145b38b2d07f226048e0405d8ba617bc4429117110e0844264840700ba2c5c4d385fd16422d8457d805f011104ae2648b0716322c3c1378af082372d9c4a38b0507f20d7205fd3d106a216ca02ec5d30bde221488b8b17134e017c20388870fa60f7c219881306fe500c57c8b551266017458f407b805602fc10885d300f61cbc1fc83df0bde2144a68943514720ccc443889106fe04240d5911b0bfa20e49e891f30d2e01fc08d930126ca09fc524812b031b1b044b4412b993239c40438ace8237046c18e93ae82372f4c3b58bce80ff18f44ea91b70cc21b6c342866a80f702fc2e980e3000600ac2f494d10bde221443a811b02563a44980807b27f21b047cc81a71abd01ee1f782151ac636741c581d500f6104403f8da1056606cc13f855d051a1c0c145412b823602fc2e985ef110e446ca6880e30056365c36093f90319046e05f85d30bde221c88d8885222e534410880e30056101c1b691b710b62c5c4d387030cc206ac0d6810902563a44980936504fe046c64789f91aba0f8ca6382cb016104ae3818657025506366478bc9287a3294562869702931434369412ba2361f4c6478bc90206387c1608ca482371044146837c817f02fc001802b18ca041620c86c10ee616f47d4871f025e1b42068c7730b7a3ea438f8599025e20b205fc0e3000600ac2e885ef112220e409580bf17f627544228703029102fe00185d10bde224441c8887223600aca6386eb017e0fec4ea884503361c0c48183fb0c822a2a05fc00326023a441f782150ba217bc44288750056311405f8c2f08220c741c581d500fe311c159827f051a4fd414581ab0f6d02fe001930102ea17442f788890f9a1d7c015834d0802034442d81050106063405f80f10a1a046c0ac418d951a02142c38c3e8257038c25c8003188617442f788911072221c88d87d3000600ac1fd891713aa4f448f98845236e1c0c33086850db604ac4c081628257240c5c4411b823e09fa082cbf303f5040e330911b25ba1b6c07ed11b07ca329496e85fd104a18f434284a681c744cc01540e1874e2d8a068c2af188d032e1fc83ff16a102fe159811b0966038405f40a58b9e197a03fc31d119200f41a1407b85d21bec37a825d0f1604bc0a0932e800700ac001807b00fe) (ReplayFast.packedGroup 6 0x174c10888ab0a322214a1a8361066646dc414805f016a1a2408b84ae81a74fe460e409380722a4a011c0bb01a619141df88d9030a4f9c07889070b9200e408983f902ca04244de860b09ee008c0af809327ca04c20b2d0d70052024c0aa4149983a4f4434b85aa81a702ec0a480d30212002c08985d307f208e43ef9117105e321c1fc83dd013a108a09cc7730a1a175a088c1112859034e05d80d3029204e408941618ed600b209cc139013105260058bc2828f1644573413d89f234d2092c51d1ad5048e4c683cd0fe9034e01c800b05ca034c0918c1f0ba617bc44387d31902388c694412397ae034e17281230ba617bc443911b07f2002c0928e8d190e0f742f7888722361f4c069412580162f048e38b9682470b9401c800b17ee308c3198b86815302a42cd41138072002c612411192764fda072c0a702b1034e4c0875a81430bb46aa40398b220164449803880b70fec8e0403980b2016c07180d3013200e42a4802d0ba2002c3e285eb110a221c44888eb223620e4515876d0016079c07286510e060282072cd29238e3202050c5d100160fec700843303361ac41bf846718fd016e01c805927ce016c0e0867104f1016e20b85b90486061402d85ad0141034e01c80590492288c09085a30b5e071c0e081df089e063c01440a59126016201cc059112600e405280e501a6002c55f85d100160962069c0d31bf6365a069c00b01a61f4c44388ab00590396052803901c9041632c8c8681cb038c1fd800b0132033464340e38016352a069cac321ee3232052c0590a922fa42a4813d0bde221447580a52882048c0e4907f076a0e4c2dc820d009e23f2052c00b011b2f1c5158bba807300e470b8058807300e40058d448073016401c808d01a6039201cc0390a92048405380bb01c622ac44387d3291a055201cc5490072048405380a481cb37ec071c00b1a8d034e6fd813d001601640538a23024200e40d5815d09ee034c11b8d1e81a7002c64694271a8502ee0058d2a814b2fa40de815d09ee17ac44288eb02262fb204cc00b157d02360538a230242071c0e080ed02a901d61a3831523c1007e0dd82368017038c00f800b011a01d400c85cf00b217bc44888391106310a046c075003e006402c800b01c62fec455889110720cda03ac0750132038c06940758132038c001807503220fbc00f800b080600642e7855128720ccc2f781bb110e224488d8839110602ec11588d9014a023205dcac50872531a04cc099003e002c2018019066606ac0dd88bd19250266071800300ea064400f800b08060e8c00c85cf28720ccc2f781ab110a0734553835f153901d604c80750176034e00f800b080600642e783330bde06ac0dd8891117a20e44418d5a8133000c1cd80758176007c0058019000607ac0718075069a173c2f788871122446c41c888301322f7ca5f83e300ff02c434f807e8133173c2f7888722361f4c4428403066606e478b811105520f9470f809901a64b74376818680eb038c05d801f0032002c20185cf066617bc0dd88911072220c6b180751791038e9e280028177007c005840301c609ec07180e5003e002c00183a30032173c2f78353110e221418e8b9b194602ec3dc40e580060e8c00f8019115610241f3831d110a221c26c87b91749038e00f800b0032100c08240e182ca357204cc3e50131030e201833303762b2a04cd117042208e41268182812f0acc3fa401f8006164404b8003003e064407180e1013244b446c85890b46030c0b594b50bde221444388eb2236471c6198c5914563172061cbf9180622ac44288eb145605ac6034099812e038c001801f01ca051c061802d0b9e17bc07081250746064404c8160824b224441c888511d6049454a8a2b1515051e04b80e30006007c07083a303222fe4061802d115622144758a2b0132058460340e5812e038c001801f278a2fec5468003074606441f7809902c2052487786471882172411780e501ee25040e286eb188e07d4a6340e38006007c0c880e3281244b446c85a3014a0e8c2c4816b011a0fe40539477041902362e98147011a05946b1416b8ee650820a3c0031b1609a46cc40e3803e000c9e280e10746030c01680e303220fbc04b8099029205840b5817b031a172411780e512821bac0a3418d87b6174c2f7923f0626207c3458ace82f70fe4a31416b82ca35744fc8ac51ac60f8c161416587fe518a0b0c3ef0ee605aca1092152335023604688aa828f174c0a3414984ce4b2a071c01f0006030c01680e101c60fe4082c3330376324a071c003278a326a070c19107de085418e84110606290a061c589000502961c481c2804b0094442401f814a007c04b8bfe803f02945cf80c305be000c0f580e107f20f942e982110bde50d419988870fa617f400f818281c3029400194091935029604b80e3171e038c04b8149014a03844bc800307c2025c44388910fa6446c41c94c50eb60b1c28e810481c302940a48003281218cc1f080e3012e310462590ef0a1a0e8c05885ef0d2e221c3e9911b298a527c07080c102ea1bac27783470b2e4cfa052c3e1012e1dac05285ef110e446c3ad86970319052607180c3012e2a4a071c00303d608442e985ef110a221c88b911b01c60f8ca63875b238e18f40a4940902c20fe491f885122060afc41286dd02ca0d4418d849282c3)) (q (ReplayFast.packedGroup 6 0x3d4a1c80f515ce017c00c8099080e08442af88ab003e221444388911e2e0ccc87291b7093a20e40dc87090e0a0bbc8d380fd14f219f453d40198ba600145618a8300160fb400c94331156379c44387b9159d017e07a943900be060c0158abe80bf029407a80b5278a017a05ac1130056299a02fc05f01862b5a02fc02107e203540169229080e174c10888ab0a32221444392f31e2e0ccc87291b7093a21bc05a868900be06e4384870501a2064429c8ad3158a24541798a4281a314e455e40c387be037a052c0d5005a00140528ab9004222ac20183f11586221c1998191223606ec56786431486217c56d40a5822600145b98b3f103a29ba051c00518c9026e5f68005814a028c0059183000600142af85cf0f420fb43a780c308321b0491b821f05ea0ab48a9809b0d5a1a9c9ec8f3f094645d441181e9021207dc33a86cd000217bc442911701a2056477187708187028c0059183000600142af80f501a60fdc0618311021e471427f8597189d043e06191830146000c00280f5021e3d7a061c0a32306000c0028a93029203d4051800b2306000c00280c30abd05260518003071204b63b987230291034e8c180a30006001409640a3814a30940c380a3011a036401a91830ba61dcc2db81e71692167c6a388b11a3d028e0518161031e0634585818701460a5c069418f830e028c0c6816107f228e45a4418d80420bc4051c0f5030e2afc1d28c2481370fb41c4809b01460c7497892b90981061e8c18d2a830b00d45a441598e622a4a096c12d0ee605620c1d109004105663ea8ad481ab03543d0802082af458c06c4149882a0d943d88fa90d723e34220412b8256299a037c06f03c104f627e8d68827311cc9d98625064903c61de94c280f343748c9807902a9023606c813b011a02fc0ab8139081e03c460f81db027903c606c813901e204ec04685cf0bde221c88d8885222e055c05f850d052e52bc0a44139827602342e785ef110e446c0ab80bf01b214343b9813901ea076c5c382b91949055e09d808d017e036428685cf0bde221488b815722c6060c60f89611a61055e09d808d0b9e17bc443911b0fa6221488b80bf01b214342a88183030a34c45e38c2d0f0218241f28e1f25ba329411a85b71aa2030437586970212323451081590592055a0c2c13b011a173c2f7888722361f4c05f80d90a1a09f41b68c1f170e24b460e87810c12387c96e8ca50cfa309c375869717ee28844c082c91bfe434a0c1c5cf0bde221488b80bf295e050c616408d80b2385c06c80590b9e17bc44387d30242143419485cf01b2016407280f3001617bc44288eb02422f1c327808c82af37fc10141458c8a0eec46c80f102ad04f609c80f4827700d405940f38242105c28682ad01e6396c153830081cb04842f640d9806a000c13540b380062d22030c773084a094201ad3c5000b008401a813b0b2e00d401082f1055a001403085d3028a0d3c2f888871b1a0eec1f681831a6100d6059803500420364283830e81b302cc01a80ad004102ce0108061046200d407986ad0a1a46ac50780e50966341a01ac597000a01842e98021069e17c44428887222e21bc2c88d871b0236442248d2b07da006428c8de700ba14d423c8d5a800b018409e800509ee008407994350212056a002c4b907f205141ee85d3041e0494a2c8cdb0be2221444391170fa6440ca459105016600d406c87ad0bfa001209ec59700420614275813c830b05142e985f1110e1f4ca4580c128b20424127413d827a34ea09dc6ad01e614342768a0f02760392030c06109d60082030cc2500c200820c1c5d1121105ee616817b0b9e00620bdcc4b185a232c19641458042051405380ef1c22140c0af81550b4613dc084817b0306182c20183ff080e4ef46cb846b19b1060e0bd8021028a0a449de8c4282f700840a280ef014e057c0aa810909ee24341489459184905162cb8021014e283c0a283ab04ca09c493084610fae2f82051c389014505ae2e28552820f1654083414b8b0e15aa056c50d0159051e30e8384824b0aec01040bf83d602fa08bc1eb0425044e0f5814a8223176430640df87ee14c2049c3fd06c501fe25084da80c3037c02c40398afe00b2010d3c50041008e2e982730bdd008601180211935008e01080390b0236440118021238e1a8447288e710ca219c03f85971b0100e601c802100c2008c8e3942711ce13e443388ab077101862e785d3188d008e01080231b0d0086010806080ff13e4224872b0b3a132a010c5890b22008202dc37f22ed0086089805b00fe0084016809310da3422049c5d30ee61b044c48913284d008600581eb0042351203fc1130046002c69f802303d600846da405b80fe04cc01680390016016c15b8e7080b752d4616831307b6016a03fc039296a0444016809307b6045c4b683db00fd045e0058ac28223164401c94b507b6008c0058147022e34fc6e794270d4213dc4b286b10221045e1ed811712da04920b2c3f9042222ac28c8885105214c4a1a91b713aa0ccc25584ad00be19844fb412583d600846e5411787b607ac0b29229022e04941c18cfe82cb00846df41478072008c0058147115631820a3c8872236471c61140238016008c69541318d121adc40088ba8047008c030c00b190d008e08980610b12044c011802d03d600840a3411787f2) (q (ReplayFast.packedGroup 6 0x67c8d140058042000c011800b00320fb4015805f0042002c00180192812009401c800500460fb49148099223636343cf8bc8807300840058d6f00310016010801900160ab4044805b0042002c0018019006a008c2e783ed000a363444387b30be100869de8021003200e4176806b00b2174401e86090042006406c803901e60484286808d1a5a32246a683fb1c9203ec35888eb0cc64fc41e687030a42181c279403d8042006401c808d006a00f202cc021003200e40468005014100f61768b4a807300e4612806b0e5e34aa01cc185004301ac01c85d1157e008412c4039804200140714021804200f401c4021804a00e400c855f004200145e38af7022e0db413e86ad170e2eec4a7805880730174047809b0072041405d40398136023c02e85d1004204ac55e8a990c122b0401c88ab122e0274443409b811e0f94107805d0042157c04d83fb1692537c4558e4913aa02c444288870d0a1c24382824d22361c9496e409b8abe017400c802116860db413e8c1f0062346a047c05d004a29dc5de808f12622e5a047c02507f6006416f855f04fa46dc35885588043006401089cb00d6008c0f5805d1a56023c2cb80c4811f0fec1f2820f0b9e52543a085f10cc21c343828885110e2244126911b10724b746528a1f0c7a1a14136406b804a2f0a02fc025171d00f600c803d0abd016e012809a80b3085c20882ad07d245741ec80f901ce0c8c129884f005100f61f4802b8bfe22aa012c059000a00ac08b8025003200f428680e5028600940ab802b017e079c02c8019000a30b42e983f9286a0ccc219805f021206ac02d405f80b200ac05f81eb000a30b43f485d310a10166012815700b1009602f806b07f6174401280050056045c00c8e63017e023c48b885106260e04051408f80be01ac1fd85d1005621441c0808e814700c463f408f803200ac01280bf00622aea035c0250c5e016202fc02b017e017202cc02b017e34aa012c0250032001401581171cc602fc02c805f185a24c45fb405f80b2174c0128019000a00ac08b8e63017e17bc44888391ce2321a02cc019005602fc02c8471183d016600c80050056045c73180bf05be01642038c8713ca0f8c08891b7016213dc0474059800a00ac05f8d3107d653449dc8d24804b0064002802b022e398c05f94b315862a2402c8abd0a8a192455d8407003217bc012843280b300ac05f83eb29a24ee455d403d80be00ae059802b00b201ac0c180a3003200842068023007a029427e84ff18461c3c62640a587f6173c00c82ad109217c43868887183a446c08d403d81460fec00c8021081a0ab41f8803d184613f4052403d842a00f2052d3ad2371028e01091090032008420680230146103415683f1042a190c60f803d83220e24978803d1191028e4e58005188252f48da874680d7001402c8019004210346324059830600ac10880230b9e006409282df00b2101c91480a300d652543a094590be21984382810b110a445c58b81b90aaa20a434486b711660c6c15583df104901ae035802300b248a409e40a380d6008400c802300b202644378407245208442e782ad139627e46ac84fd0e8e182c42491b9110a043408587090e0a445c98b8d1b162e0f141d181b90aaa1b8c715882901c21bac34482da80d7016400c937d0041016600c8021055a008c099800500b201ac05181bb08a613f43b4870f1a85028e0028d2507be0b740d7406b826600143d9806b28b1001e15684110e2605040034059800a01643218d9680b3008c0108019139600146c78d6309fa06a2003c2ad08221c4c8a9828f000e05a416a402b827629b410a80190042008c20689cb005601641fd80a3151244241058a8b0e1a056442440a38b22008c015922900320854010840d139601642e780a32212082c5648acd07be0592051c0992236173c56083df0eb61d640b2816280b32af4546820b24522b12015c0190042008c2068215000a2b0c54a910904162b3c0dd87b308a5008e01080350abd00260048144803301640118019006a028a011c0f50ba6084400c8403014a00ac1f280b5004646dc2f794d121ca3c5c0bb8885110e0bbc081402b814a006401a802b1786055c0618d2a816b00d40158b48814b006401a802b00bb00146a540198032304c9de80a50056006402e80d1080a2a24069855f0169034e06f8c1e81a300ac0028c2c80bb017400c8b8e816b310c0668bfe814b017400c80a5080a00842af80b501a61ab406883e90cfa1e0421783c705b2030442c84311711034620285cf01aa037c45587c9110e28ac06840df880a173c1888e8c81ab2e2c1888e0e81a7173c4558885110e2244475883914563bb4068867d186613a45c440d1983e2e2c47d8c2e816b157c2e78a7111561f244438a8914560fb43dc8a8a814b017400c8005172600842af8019000a22ac443817b185a0ea4451405d80320174051c02b1849017605180a500321644010855f221200842e880b51156224441c8eed278a22ac443911b110a23ac28c802107e20014a5e8c41183e0e5c0c893e90dd61d643aa805d076212f205ac40518ae13f43a3884911221c3441c8c371dda19f462240a38032028a02fc00500bd0296549801981ea50e40528019016a00e41b68a6c816b00ac0028ac2814b164400c40998ba6479202fd109022d007e14380408033) (ReplayFast.packedGroup 6 0x1a6047842d05da048451185611e023a5c03a8561082e048451182ed011e01a4044911f0b62168c10b808707de39ac748837307b2097c41a807d02ba1444049c7d7000d01d6302825f00e9023e2b0806b274a105c090911f0b9a417c047809302424e94176817901fe17b4056408982420bb49d28561074202242f6817901fe024c056c12b01e6125407e40938242417c9d280a481130e849d285610112105c090911f0b9a417c047c0d501f2039c08180a5030a04aa044c39f00d501d609084170742181c79880b50dea01d2034c31d02dd0186254818d000d007e2248007800e4e8c04740079b02001c034808f003e26b46b2836700c22f841ee80890126000c1c0858d0b0600b40da8ae119ee2e8c6d340938b2a023a044c01f27fe023a030c01f011e4ffc00f808f0b2a0222003c08f0b1a001c00f8069011e26b41b38d650eea16542158be107be160c5b48069070202cc20f8cf71b6620bc307880910360bdc6284007800e36c4047859500d210ac4d6858d17c20f7c6b28061166633dc0da858319f1018604789ad1aca10ac1ef8be1019e16342ca830d00c22c8c65481b50b0632aa030c08f08562f841078069135a0d9c6b283df0b1a165403080ad00060e042c18c31020e31446d98e87113a024c69b8175062e060a083c1b51b59033e289808e8113041c0014069811e1de400fcdb1000f059456f8069000e007c6f188f5107239c4653401f800e023c627801f194d01a60348c4f038e023c0b2805f0e060f7c1fd82110bb20bec0448f4b13da20bc4188b6919ea445c47581930c92269c58b87670bb63594084810b03561ac4330830b026249842bd8517104d02260038ca680d3059456f8007194e023c00fcf4b09ce3692003c0cf17c244240678be1042a019c0e383fb011e001c130819f1aca01a489a831d070e065c90c8e2703121bac8f9912f11ba0c44044801f181d067e003808f019e2f840e0800307020e842628450800f023c0678be10382000c003819f1ac9001e0e382bb011e0b3400382fb1841067e0478165108a20bc4758a2b0b0600b2067c1c702ca023c0e480cf043a0fb41d083b71cca0d2403880c1269215e434b819e819f033c69941cd870e14ea0e4c5090d5a0b9a0e3cadf02cb05942c1808e82cb023c289877f0b1a1b640b286970d620ecc047877f0a26071c62984e709c636a41c78be10cda43020e3c08f02ca1ac4289877f0db21a5c1fd85d507be2d643b3419b91364ed4151817b0db106161c083fb07be06120c9c9611b59033e1ee86290fa620c41fd819b07961f4447580cf0266064c6b28007999a001c64141939456064c226802d1842000c2a48ccc836b06d41c094e682cb144c4c2411588e618943119193003600747224077822a01dc0b241c58e4e1afc1478678820f1dd40838595135a160c618807a83874cfca64418387da060a0e0d3d500bd06164808e0b0dd206141eb86db0d0a1c2c392419584c2065206cc3df07c603620dfc05b004106f602d8058837702c4180411d8a2202ac09b815d0dae1b64090811d08ea1ffa09ac1b90bc609040e981df0f9e055404f81348373178c08e8668836f0e841db8e650936418c19c904681af035c23b41b1a31e46420d7c1b3036a30d20c7c18f053635b20d6c10d01aa03f405285691c4506a620888b6834f0a7c152836f0dbd03161c0812a816f02dc0628405017d02de1fd83f7016d067e13082d50f7e3ba4236419d8bc610d41204197870e1d220cac3ed06421bd41a14191893e43720c6c18d0fda1ef41b441639c32058a0c7c29b036231620c6c7ed031a123423f8fec831b3f9c24390ec830f237447391170f3a3b8ca4581091c7906161fd832e83070e849f6417b82a2417a0bcc2490b4638420b2c1151f8607cc81a41639cc237740f68e8082c3192c36c40498e321bd43a64003800601220acc0030a01055e00183988293000c6bf4145800631ea0a1c003183104f60018db88277000c672412b8006348a094c0031ac104960018d9a8237000c661411780063732089c0031b8104460018d9e821f000c61d410d800630aa082c00316c9040e00189ee81ff000c64540fd8006350207cc003169903d60018d4e81e7000c6a940e7800634ba072c0031701038e0018b0281c3000c60240df800632ca06cc003194103560018bc481a7000c52240d18006340a062c00319e1030e0018b76817f000c6d140bb8006371205bc0031a3101b60018cc680cb0e84732404b80220074032836a800f001c91784110f1a1aec2a0803f8d561be2003c00702f20e54077890f00da4852003c90f0502001c16787c1016e0534937401787f652da003c90f016e48bc1568411000e0b5401f804b028203fc9b189bc800f1a5c3558017000d02d60a0878b060d02ce1ee92c1258d02c61dd9306814b000c6ab40a38266017a050c5c31cd502760018c970e1a330a04dc00317d5026626f935a811b02340018f62811f000c6d7408d80062b64552830d156d02261f8846d0dca0b4a035c59500b1017e2ca805d80060164094802080b7000c09440598006352201ec0031b9100e60018cba806b000c6bb402b8006318a012d3bd0015008e0018d0a8043000c575401980063742005c0031b2900163948fb08007001410b8019082e008400582ad04aa0094001803507da3ce417a8141060e)))) (q (q (ReplayFast.packedGroup 6 0xb6440683bd07e215fc2e5856300f900562668014809700c41db80270d9214340c682a3053e1fe41bf83952332098c02d821501de0fc4a0d8e11044e012c28f80b1033e168c91592d10fe1016e289818d0136024c9b881550182002c00b80a480630edc2868027031a144c96f803100b6019614f805da332024a02dc513004e063496f850d0d961b240a9809f007e0b5c230829900b6002c007804e80b7144c00680c5213500c6a0d8598804f144c0c680270062054c01f850d013e118415d815100ba04cc02d9083215e4024858902505d602441259075052a419a02ec305052a062202dc05d02564204852805b204501768629027210e016e1758022809f078c0ab8045a096413c09590488063144c0328058804f063493083b70a26016200ad3cf0e9900368a3914f001a013c0058031002a01e40464015806202dc07580150006002c027800d0afe011401080c9013601b401387da808b0054005804f00b603fc7a580fc802b00c400680eb011600842c78015010a030a00ac0eb009e022c006800b004206fc04683df016e108c41880bd0136163c1ca857f08260054022805d27220a946ff817680bb0e542c785c506f20ddc0789261050e0c8c07b822f0a8e05da00ac00d009e002c045808d0afe00b43818014808b0e542c785c5008a0de40788287248e189a022c3950b1e171430f81d703fa491c057822f08b601141de805d0d52116205ec7d321ee03fa045c00b001a01e6064800e80bb104c737837506ee0a240e880db025e03dc258404f801a02f402c4015a2160062006d14f0016003c209805d0212168408c800d06e6130c0e8808a801b0e5402e85a1288a03ac00681d103be04dc2cc400d80ba168420982430b5a168c00682290f6a077a006c05d0826090c0849445001a027c0a68151015601e406393e309ca46fa006c0eb00ba0034a22810900d2104c02782a3002a45d40d281a71bfe04c4030404f80ba104c12185a30b42042403481df0c6208b402781a701e103ae035851b00b90036084811901de384400685a30289027698180cf01d6027400c40eb81d600aa04ec09b01ea027401a80cf029203ec4758a2b0b12045a04ec0e100d216240c5809d0002488c50740f58072072c01a40cf80ba014c07a80330a1a06343b980cb00b2066c22e80cf014e06a2065c47325be032a0d4c033031a014c2cc403380661dcc36c4049910600e2019c12d0336016402487730bc21b5c01993b50465066e1d080588237029c0c140f5830e04b4029939501ea0dfc06282610236166207ac0a300a6061c0619395025a055c07a800b1bbe026c2ba805881eb061c178877300a6028c0968157036e03d20c3c4eb00d5028e0c381f9030e028c01041878ee601a42f2825108d605f60ec819a824b04940948923022105de7ed8fdd02563f7a0b5c5c7243e0d6a0a2d445063210fa098c18d0b3104862e092cc823702ac15241139f9e05bc7ea40dfa07a40fc06e8fc081a73f348498171211d034682e817120b5007e00f909e819f3f648558131216d03369ad881702bd031e06780c72142048485740c782de051c84e4055a122423c0959094804f0f741078423225e034441788310c7a09343e992c5004e037c08d8699126e442a013c3dd084620c43e992c5041e20bc126912f0c7a18cc34d82a90226209488586dd1269003e0a2812d01360f741a6820f01a6006401c83fb019a008402c802700d2146c01180c3061a0aa4211912f0fb618cc07d88310d2e04f441287d30a1a1b744bd8a9f1c3e00f40be8177018e0b840b5879100aa003a013c12d003201641fd809b019a008406983dd069a00ac31980fb168204f488b88eb0ece4fc428686610e06009c06194af030e4b743ad863d0db61a6c335402787f603ec88b8b1703560c741c4802709b2008c1dd880b1105051604d81cd00b10346068913d028904b602c838b0259068e370874c833f18ac9bf9070819f42b484f812b217102e65bc819f01861de42ee87750006142c05c407da27601f406740b980a600b44d680b909c22c4a05cc0b900a626b40f19018833f2de4061841b0bca090c82f8053000626b42c987750aca3c0451d93730b161d0c11d419787764a4a0c9c3fb0031031606280e6831b143c02c850f0a2206fa0c4c78f077645ea0c2ce43055a06ea0a0c141039d035619a80d483070a8c15288e1267e024a0c0c2a3054a039647080e482f3020c152933f02f2428409890ae82f30594003909c82eb004423140bba1ba26c40ae406d80da18cc05d4007891e001a0b9c4fb000d05c6246800682df122c00341658912001a0b0c487000d051e24280068263120c003412b8902001a090c47f000d042e234800681bb124400340498ee60122002c4110009012e1f8804a80bf037402f4009920e0022084d4410759041e3158146820b15cc0b840f98b86462402188be80a7160c02940c5818a03e2081c1dd023e0a340d4405380b20e843b9805281e70e0400540e5a67e0182029c3550e421d34029818081c716342fd85f526890216042800681ab01849b886d6819f027c04a8028816716d4293880d005102b67ea80a9852a0d1a04cc0070fde42aa047d2d10da5022608280e5002e038a03ec1a302e501d60b0846280d34ef451182ed024201a40549391000e029c0aa815d00ea02643eb40758b22) (q (ReplayFast.packedGroup 6 0x284002404b8aee0012024c443000901069c98004807f46bc002403d8bea001201cc585000900d62c1800480671dfc002402f8bbe0012015c5090009009630180048047180400240218bf6001200cc5c10009005e2c68004801f003c00b8ff302de3fda00bc00702e243f2007d0f51fd20374878400d8b2a0012005c59300090026002859300cd00160de80210016003c1ca80091376041c140800505c60a740e2864d00950026012802f037a00840068019001e0e540058697002e1c9c1448379131e06ac0048225063a008c3f380410d62237433c8757194a1bac04d908902961662011c019006600aa004c00f002e0a24012802f0032002c34b8009076e008c01e810c802f00940178019001e0e540058697002e05a40ca8023007a00240864017804a005c00586970fb600940198025005e0064026800a80670024070830d028500ae0049339105e445c58b802a805f06f401080150065003e0de8021002a0034012841d006600d2005c1bd0042005436c878100160024007802a800b1ca41ca800505024b64191802f1379003e0de8021002a1b643b987810da61ac400c8e41003200240158039001e013c02c819316821d9c47a8839037a0084011803f00921a5c0778f54809f00e435886d3009b1a5c01fc023007b37949e84039807200f401f83df050233ea01fc03906fe048a007c00f007100f6004802a807300d40de8021001b162400a80a7141e00349fb40358016030c1ef8009007d00362c8859701c9002601a852d001206f401080150dfa00f439f8001001a42f485c8637242d00360068035007a1d2c00486fd0b1e06f4010801500d2013401c9173018e42bc2a38161015900e601e874b212a1cfc000803920f1013601e874b001200d437e858f0afe06f40108015001a01a406e8147009a0a8c0c8803d0e961cfc000909120ea00e61ab8038809b45cc0638fd10a8e02a201ec035037a008400a86d700121bf42bf80a3001a01a41d092670e9900d600481bd0042013401a809b10c6017c2cc4035809a06f4010800927de028c00a800d006a162405d803d018e04a405f81110062118c3868221000100f60de8021001216240268015001a08c405d80c7013a033201ac0c3001a00249f7803d01e600d201ec04d037a00841f2821d00124fbc0518015009e0304044803d0f9605fc04180df0742034c7428e0902f1013e0de8021009a16640dc8009002a056c08c83a109ba424c84a843b04ae05bc1dd81c3211d01360de8021001200340278053009a026a029c01500d2021c1d084dd01562014742846500c1013e0de8021002a0034034837f015604dc4c7880502ba4dec1b88060809b06f401085970b0e00249f7804d018204da026c1bd004200341f2821d014601a405b8089296e0492004c1bd00420054006804d001205740af804f0545002602681bd004200240dc93bd002a003405580a7013e031484a909302de051c84790910afe4f8c047404d837a008400481b90bc600540268241026a06740ad81d3013603fc0768633027901360de8021001200342c3805b013e0a64026801500d204640a6843b07760f1c3a582d30db21f0c7a3864500a5016e00a815d02be1d2c06a86d8801306f40108015001a002408e80ab026e05743a580ab002a263c027c275054900260de8021277a0054006800900d6031484a909301ba051c7e690dd2121002602781bd00424ef4034800d009a02dc00a837f0176031c018846308c2002404d8053018252dc0734053837a0084006809b277a0dfc026801502be0a6472d80ff15ba039c0de8021277a01a405b83d68063027c018404f837a0084006804d002a01a430c861b00a64ed402740538c3206f4010800d009a0054034874b0f85013e36286d2809b01a43b9817d04a1005e0c983f907ee0fd400b889327f2043a025c78b028100e60068034806301340af402798b64a6a00bc143001a04ea00ac513002e00547488058802b009c2898015013618cc01c40278a26143409e40178a26005c9f78058802f143400b80270005005e28980cf006201a400b801501b200fe00c800b006a192401540318a26143400a813d0072008c436800a804f16240c683ab0235005e28e8513031a4ef400b800b001e01640ea8598802f00c40c6803f01ae0714208861f016a144c0138017002a143403482810fea0e540cb83cd14fa059c0d581ad01fd00fe0188027002a14340c68155297615b401f8605009a024a01fc097006310440c6803f079a0be4018857d248100fe08f8411031a06c4018c1510a1a06341408064804f171c013814f033208a2013c7f50b8e085400b80690a1a144c1df83d505660ad425b803102a6053c074842702d60a3401385e70a7900c61df838c804f040c3c1856f0101005e289812d0a1a005c15a851300d200540c687730d821064067876f01961b4435785910c96013a00bc4190d8206349ec81b10a26033c51a815100d21dcc3b7859102ae078c7e1904f02ca412a00ac0270d96235c0c380270d96144c00a80530d8204b400b825102f604fa00bc15700f5005601386c9002a00c40c692610a1a017401386c90a260a9416b837f018203bc04d800b002e0062018c15311e1005601386c9129e1b2c289850d076e00c4025815102a6025404f818501660f4c01f82d70ace0a6400a82b10d22) (ReplayFast.packedGroup 5 0x240118035002e0072009c7352535003e002800b002601847348059004a002c01a80050026003405c875f00c223849d9800f06f2102a009c005001600d40c880c6800700140058035001a000c00980270036007c0108191004b034c0f881131fa5007e00980350322007c01e8009004e006c009800d0006002c01a8017022a3ae40f88ddc803f00cc0128033004e006c0058035002600340018005002e4ecc4708379031e007c028807c803f00b40d9812718be05cc00f4027801639a4009401b802600140058035002e006c02c803d004200247408114803b013c0b694070345006e00980350321004e0178013001a000c002800b0126015400d806503de011200dc0150016003400b93c3004e010c00d801d00e21cd4018805280270014005802f0026024a018c3b70201004e0118015001600d400693250026018c10b8031237a1a3c36840318012008401e8023006a005c039402f800a002c063400580de002c01a800d002e001401c802f006200fc02340498526414a023c003102e01da01fc02b000900c60048021007a018c231845f0c3a135402b402f801a002c0028015007a00bc0238786805f002c00b933f05490016006803500d600140178031007e3a5c1208243082e3ada01fc017001a002c0358005005e00c499f84630c3200fc1229340807f02bc152400580d600c40058017000a011c209803f267e21f475b4005a7c6117c024804b000900c6035802f006201a4209805b048501a6035800b002e4cfc03d861900d24d0203ac0b90e1a29a2035c00d00ea00d4016800b00f2005c035873f00fe018c992818280ff000403f8557212242b4857835901ba3f4402380af00e20de40d78b5280d701e40408047001601aa040c075006a00b403c800b002e117c25c90c9216e4304085815880ff412c8278147209901d60058017006200cc03a406f80de00344d4800b002e4cfc01a821703c60f041e783411d0239843168eb880df086410b800b002e4cfc01a800d00fe01bc15081e080ff0f241e783770e7e3b7a03cc035002e002c03c40738b7e236c082874c80b30164068800701ba4162035c07f00d601cc0b08ff880ff43fc87c81651fe901ce0a3806a804b00bc012405180e6014203ec015030101ee00a803108c5014600a926d0dad00e60048021007a4cdc028854709be135403f805f0c3a01ec0b680390a5501ee028816d117e068203cd19308e618640ba406da32611cc00e946080d743ec06e8fee80cf47fc02f4065a07e40ec095903880bf00242df405d82c6000a02dc41303a210da02ccfc71f8a05bc7e4400582420012029c0f90009013e0718004809b))) (q (ReplayFast.packedGroup 3 0x316c0144001800a000c3a18001002a1d2c01a80490059001600a800b006a003400b80050126001c010803d1d2e078c231845f042e187426a8066800f0e5400140058006002c01a8395006d000e0058005001e008c04c800f000600d40058005000e006426b8013002a00b4011800d002e23840c88e69232626c49d98c5b06f2000403b803b00e9001e7668ebf0256001c76281911bb90066001800f007a008c00c8005001600d400b805f00da0262009c01d0006003c0118215002a00140058035001a005c00d84d700820fbc09c8013012500760078023000a002c01a8017009a04e404c401b801e00f4001801900be) (q (ReplayFast.packedGroup 1 0x5bc06e90ab09323f62002c00100061d2c00590c12192051c85b4001801600d40068017007a00840048001032200ac8c98011022a086c10a821900ba) (ReplayFast.packedGroup 0 0x2000c3a5800b006a005c00290c12192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36746 : (runProg 6 (evenMask 217) (s36746,get4 s36746 0) p36746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h26 h39 h46 h56 h62 h64 h80 h84 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R (R Z6932 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u108 Z595 108),Z4477,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1566 29),Z5215,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2478 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z139,Z3737,(R (R (R Z7424 u16 16) u80 80) u88 88),Z139⟩,⟨(R u84 Z967 84),Z4761,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R Z5432 u26 26),Z1821,Z1821⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6234 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z296,Z3983,Z296,Z296⟩,⟨(R Z1195 u88 88),Z4915,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5553,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2997 u126 126),(R Z6402 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,Z4220,Z477,Z477⟩,⟨Z1419,Z5050,Z1419,Z1419⟩,⟨(R u108 Z2272 108),(R (R Z5709 u39 39) u103 103),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6582,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7071 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4558 u39 39) u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5237 u26 26),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6084,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3794,(R (R (R Z7447 u16 16) u80 80) u116 116),Z180⟩,⟨(R (R u84 Z1039 84) u116 116),Z4804,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u108 Z1855 108),Z5459,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2754 62),Z6278,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,⟨(R u93 Z1287 93),Z4955,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z5592 u26 26),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),Z6442,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z507,Z4330,Z507,Z507⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5096,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z5742,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3340,(R Z6654 u116 116),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z7200 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R (R Z4627 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5259,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6128,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3842,(R (R (R Z7467 u16 16) u64 64) u80 80),Z247⟩,⟨Z1105,(R Z4831 u26 26),Z1105,Z1105⟩,⟨Z1934,Z5493,Z1934,Z1934⟩,⟨(R u120 Z2822 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z365,(R (R Z4092 u39 39) u103 103),Z365,Z365⟩,⟨Z1354,(R Z4979 u26 26),Z1354,Z1354⟩,⟨(R u108 Z2173 108),(R Z5620 u26 26),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3085 124),(R Z6484 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z539,Z4381,Z539,Z539⟩,⟨(R u93 Z1487 93),(R Z5118 u26 26),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z5802,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3424,(R (R Z6749 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨(R u84 Z920 84),Z4734,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,(R (R Z5286 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,Z3875,(R Z7611 u64 64),Z277⟩,⟨Z1149,Z4861,Z1149,Z1149⟩,⟨Z1965,Z5525,Z1965,Z1965⟩,⟨(R u113 Z2927 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z5005,Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z5658,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6540,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z560,(R Z4435 u26 26),Z560,Z560⟩,⟨(R u29 Z1508 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z5974,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,(R (R Z6828 u64 64) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R (R Z6937 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u108 Z607 108),Z4496,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1580 93),(R Z5222 u26 26),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R Z6054 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z163,Z3760,(R (R (R Z7431 u16 16) u80 80) u88 88),Z163⟩,⟨(R u84 Z971 84),(R Z4771 u26 26),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,(R Z5437 u26 26),Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z6244,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,Z3992,Z300,Z300⟩,⟨(R Z1199 u88 88),Z4923,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2070 120),(R (R Z5560 u39 39) u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3016,Z6412,Z3016,Z3016⟩⟩,⟨⟨Z491,Z4232,Z491,Z491⟩,⟨Z1442,Z5061,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5718,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3318,Z6590,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7080 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4588,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5241 u26 26),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6092,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3800,(R (R Z7451 u16 16) u80 80),Z185⟩,⟨(R u29 Z1044 29),(R Z4813 u26 26),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u116 116),Z5466,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2772 120),(R (R Z6293 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4055,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1304,Z4960,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R Z5599 u26 26),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),(R Z6454 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z511,Z4336,Z511,Z511⟩,⟨(R u124 Z1458 124),Z5103,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z5755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R Z6662 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R Z7297 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4632 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6136,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3850,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z256⟩,⟨Z1114,Z4840,Z1114,Z1114⟩,⟨Z1943,(R Z5509 u26 26),Z1943,Z1943⟩,⟨(R u120 Z2869 120),(R (R Z6318 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4119,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1358,(R (R (R Z4983 u26 26) u39 39) u103 103),Z1358,Z1358⟩,⟨(R u108 Z2178 108),(R (R (R Z5627 u26 26) u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6496,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z544,(R (R Z4390 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1491 93),Z5127,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3430,(R Z6773 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R (R Z7403 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z924 84),Z4739,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1774,Z5302,Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6184,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z3879,(R (R Z7666 u64 64) u88 88),Z284⟩,⟨Z1155,(R (R Z4877 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1970,Z5533,Z1970,Z1970⟩,⟨Z2942,Z6358,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5013 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u108 Z2223 108),(R (R Z5672 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3258,Z6552,Z3258,Z3258⟩⟩,⟨⟨Z564,(R (R (R Z4439 u26 26) u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1528 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨Z3488,Z6846,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R Z6942 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4520,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5226,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2500 49),Z6062,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3764,(R (R Z7435 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z988,Z4775,Z988,Z988⟩,⟨Z1837,Z5445,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6254,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,(R Z4000 u26 26),Z314,Z314⟩,⟨Z1209,Z4928,Z1209,Z1209⟩,⟨(R u120 Z2075 120),Z5567,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3021 u60 60),Z6420,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z497,Z4252,Z497,Z497⟩,⟨(R u124 Z1446 124),Z5068,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5725 u39 39) u103 103),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3323,(R Z6600 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7117 u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z724,Z4596,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),Z5248,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6106,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3813,(R (R Z7457 u16 16) u80 80),Z194⟩,⟨(R u93 Z1077 93),Z4817,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5475,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R (R Z6300 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),(R Z4072 u26 26),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1342,Z4967,Z1342,Z1342⟩,⟨Z2156,(R Z5607 u26 26),Z2156,Z2156⟩,⟨Z3042,(R Z6462 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z518,(R (R Z4340 u39 39) u103 103),Z518,Z518⟩,⟨(R u29 Z1471 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z6678,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R (R Z7305 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5270,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6150,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3855,(R (R (R Z7487 u16 16) u64 64) u80 80),Z263⟩,⟨Z1140,Z4849,Z1140,Z1140⟩,⟨(R Z1949 u46 46),(R (R (R Z5513 u26 26) u39 39) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z6330 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,⟨Z1363,Z4991,Z1363,Z1363⟩,⟨Z2189,(R Z5637 u26 26),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6512 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨(R u93 Z1495 93),Z5133,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R (R Z6784 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R Z7412 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z929,Z4751,Z929,Z929⟩,⟨Z1799,Z5420,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6200,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z3883,Z7746,Z288⟩,⟨Z1167,Z4904,Z1167,Z1167⟩,⟨Z1974,Z5537,Z1974,Z1974⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6378 u116 116),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4197,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5023,Z1406,Z1406⟩,⟨Z2230,Z5679,Z2230,Z2230⟩,⟨Z3263,Z6560,Z3263,Z3263⟩⟩,⟨⟨Z573,(R Z4451 u26 26),Z573,Z573⟩,⟨(R u93 Z1534 93),Z5182,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6022,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R Z6857 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R (R Z7053 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4528,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5230,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6070,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3771,(R (R Z7442 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1029 84),(R Z4800 u26 26),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1848,Z5453,Z1848,Z1848⟩,⟨(R u62 Z2742 62),Z6262,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z328,(R (R Z4018 u39 39) u103 103),Z328,Z328⟩,⟨(R u29 Z1266 29),Z4936,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z5580,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),Z6434,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z503,(R Z4319 u26 26),Z503,Z503⟩,⟨(R u84 Z1450 84),Z5090,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2290 108),Z5732,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3331,Z6614,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z7192 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6114,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R (R (R Z7462 u16 16) u80 80) u116 116),(R u65 Z226 65)⟩,⟨Z1091,Z4825,Z1091,Z1091⟩,⟨Z1924,(R (R Z5482 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u120 Z2815 120),(R (R Z6306 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z357,Z4083,Z357,Z357⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5616 u26 26),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3079 124),(R Z6474 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z525,Z4365,Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),Z5114,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z6696,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,Z7354,(R u1 Z90 1)⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6162,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3866,(R Z7516 u116 116),Z268⟩,⟨(R Z1145 u88 88),Z4854,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z5521,Z1956,Z1956⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z6340 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4140 u26 26),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z5654,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6528,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z556,(R Z4428 u26 26),Z556,Z556⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z5962,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R (R Z7417 u16 16) u80 80) u116 116),(R u65 Z127 65)⟩,⟨(R Z957 u20 20),Z4756,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z5425,Z1815,Z1815⟩,⟨(R Z2626 u116 116),Z6216,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z292,Z3954,(R Z7775 u64 64),Z292⟩,⟨Z1186,Z4909,Z1186,Z1186⟩,⟨Z2041,Z5545,Z2041,Z2041⟩,⟨(R u124 Z2986 124),Z6388,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z463,Z4207,Z463,Z463⟩,⟨Z1410,(R (R Z5035 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2235,(R (R Z5686 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u120 Z3298 120),Z6570,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4469,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1556 29),Z5210,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6036,Z2469,Z2469⟩,⟨Z3501,(R (R Z6873 u64 64) u116 116),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u1 Z4 1)⟩,⟨Z599,(R (R Z4484 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1567 29),Z5216,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z6046,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z141,Z3756,(R (R (R Z7425 u16 16) u80 80) u88 88),Z141⟩,⟨(R u84 Z968 84),Z4767,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R Z5433 u26 26),Z1822,Z1822⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6236 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z297,Z3984,Z297,Z297⟩,⟨(R Z1196 u88 88),Z4916,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5554,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2999,(R Z6404 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4223 u39 39) u103 103),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),Z5058,(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5711,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3309 124),Z6584,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7072 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4560 u39 39) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5238 u26 26),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6086,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3795,(R (R Z7448 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R Z4805 u39 39) u103 103),(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1857,Z5463,Z1857,Z1857⟩,⟨(R Z2757 u56 56),Z6280,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z340,Z4032,Z340,Z340⟩,⟨(R u93 Z1292 93),Z4956,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z5593 u26 26),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),Z6444,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z508,Z4332,Z508,Z508⟩,⟨(R u124 Z1455 124),Z5097,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),Z5746,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z6656 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R (R Z4628 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5260 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3843,(R (R (R Z7474 u16 16) u80 80) u116 116),Z249⟩,⟨Z1107,(R Z4837 u26 26),Z1107,Z1107⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,⟨Z2831,(R (R Z6313 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,⟨Z1355,(R Z4980 u26 26),Z1355,Z1355⟩,⟨(R u108 Z2175 108),(R Z5624 u26 26),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6486 u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z541,Z4385,Z541,Z541⟩,⟨(R u93 Z1488 93),(R (R (R Z5119 u26 26) u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z5806,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3425,(R (R Z6764 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,(R (R Z7400 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z921 84),Z4736,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,(R (R Z5287 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z3876,(R Z7643 u88 88),Z281⟩,⟨Z1151,Z4867,Z1151,Z1151⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨(R u113 Z2928 113),Z6350,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4159 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5006,Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z5662,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6546 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R Z4436 u26 26),Z561,Z561⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5157 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),Z5978,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z6839,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R (R Z6938 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u108 Z611 108),Z4511,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1581 93),Z5223,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R Z6056 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3761,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z972 84),Z4772,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1830,(R Z5438 u26 26),Z1830,Z1830⟩,⟨(R Z2705 u61 61),(R Z6246 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z302,Z3993,Z302,Z302⟩,⟨Z1200,(R Z4924 u26 26),Z1200,Z1200⟩,⟨Z2071,(R (R Z5561 u39 39) u103 103),Z2071,Z2071⟩,⟨Z3017,Z6414,Z3017,Z3017⟩⟩,⟨⟨Z492,Z4235,Z492,Z492⟩,⟨(R u124 Z1443 124),Z5062,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2279 108),Z5719,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,Z6592,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R (R Z7081 u16 16) u64 64) u80 80),Z35⟩,⟨(R Z720 u80 80),(R (R Z4590 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5242 u26 26),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6094,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3808,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u84 Z186 84)⟩,⟨Z1065,Z4814,Z1065,Z1065⟩,⟨(R u45 Z1879 45),Z5467,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2773 120),(R (R Z6294 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4064,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨Z2133,(R (R (R Z5600 u26 26) u39 39) u103 103),Z2133,Z2133⟩,⟨Z3037,(R Z6456 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z512,(R (R Z4337 u39 39) u103 103),Z512,Z512⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5104,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2317 109),Z5760,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z6666 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R (R Z7298 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4647 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,Z5267,Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6138,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z259,Z3852,(R (R Z7481 u16 16) u80 80),Z259⟩,⟨Z1116,(R (R Z4841 u39 39) u103 103),Z1116,Z1116⟩,⟨(R Z1945 u46 46),(R Z5510 u26 26),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2874 120),(R (R Z6320 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4120,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1359,(R Z4985 u26 26),Z1359,Z1359⟩,⟨Z2179,(R (R (R Z5631 u26 26) u39 39) u103 103),Z2179,Z2179⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6498,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z545,(R (R Z4392 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1492 93),Z5129,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u126 126),(R (R Z5822 u39 39) u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3433,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z113,Z3691,(R (R (R Z7405 u16 16) u80 80) u116 116),Z113⟩,⟨(R u84 Z925 84),Z4742,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1785,Z5306,Z1785,Z1785⟩,⟨(R u49 Z2591 49),Z6194,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3880,Z7733,Z285⟩,⟨Z1158,(R (R Z4878 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1971,(R (R Z5534 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2946,Z6362,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5015,Z1391,Z1391⟩,⟨(R u108 Z2224 108),Z5673,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3259,Z6554,Z3259,Z3259⟩⟩,⟨⟨Z565,(R Z4441 u26 26),Z565,Z565⟩,⟨(R u93 Z1529 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5998,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3489,Z6848,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R Z6944 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4521 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6064,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z172,Z3765,(R (R Z7436 u16 16) u80 80),Z172⟩,⟨(R u84 Z1017 84),(R (R Z4776 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1840 u44 44),(R (R Z5446 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2720 113),Z6256,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,Z4003,Z317,Z317⟩,⟨Z1215,(R (R Z4929 u39 39) u103 103),Z1215,Z1215⟩,⟨(R u120 Z2076 120),Z5571,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3022 u60 60),(R Z6426 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z498,Z4313,Z498,Z498⟩,⟨(R u84 Z1447 84),Z5072,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5726 u39 39) u103 103),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3325,(R Z6606 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7151 u64 64),(R u1 Z39 1)⟩,⟨(R Z745 u16 16),Z4597,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5249,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6108,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R (R Z7458 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R Z4818 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,⟨Z1344,Z4969,Z1344,Z1344⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5608 u26 26),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3043,(R Z6464 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u29 Z1474 29),Z5108,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z6680,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5271,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6154,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z264,Z3856,(R (R Z7511 u64 64) u88 88),Z264⟩,⟨(R Z1142 u88 88),Z4850,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1950 u46 46),(R Z5514 u26 26),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z6332 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z392,Z4132,Z392,Z392⟩,⟨Z1364,(R (R Z4994 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2203,(R Z5638 u26 26),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6516,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,Z4420,Z551,Z551⟩,⟨(R u93 Z1496 93),Z5137,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z5856,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R (R Z6785 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R (R Z7413 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z934,Z4753,Z934,Z934⟩,⟨(R Z1812 u103 103),Z5422,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6202,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z3885,(R Z7747 u64 64),Z289⟩,⟨Z1169,Z4906,Z1169,Z1169⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨(R u124 Z2975 124),Z6382,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,Z4200,Z455,Z455⟩,⟨Z1407,Z5028,Z1407,Z1407⟩,⟨Z2231,(R (R Z5680 u39 39) u103 103),Z2231,Z2231⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6564,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z579,(R Z4452 u26 26),Z579,Z579⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6030,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3496,Z6861,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7054,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4535,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5234,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6072,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3773,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u84 Z177 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4801,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u108 Z1849 108),(R (R Z5456 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 Z2743 62),(R Z6270 u116 116),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z329,(R (R Z4019 u39 39) u103 103),Z329,Z329⟩,⟨(R Z1278 u26 26),Z4952,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2090 45),(R Z5587 u26 26),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3028 124),Z6436,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z504,(R Z4320 u26 26),Z504,Z504⟩,⟨Z1451,Z5091,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z5733,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z6616,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7193 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z767,Z4620,Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R (R Z7463 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1095,(R Z4826 u26 26),Z1095,Z1095⟩,⟨Z1927,(R (R Z5483 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u120 Z2817 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z359,Z4087,Z359,Z359⟩,⟨Z1350,Z4973,Z1350,Z1350⟩,⟨(R u108 Z2164 108),(R (R (R Z5617 u26 26) u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6476 u88 88),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z531,Z4368,Z531,Z531⟩,⟨(R u93 Z1484 93),(R Z5115 u26 26),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3403,(R (R Z6716 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7356 u116 116),(R u1 Z91 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4692,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1756,Z5280,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6164,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3868,Z7522,Z270⟩,⟨Z1146,Z4858,Z1146,Z1146⟩,⟨Z1961,Z5522,Z1961,Z1961⟩,⟨(R u49 Z2895 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4144,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1374,Z5001,Z1374,Z1374⟩,⟨(R Z2211 u44 44),(R (R Z5655 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6534,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4431 u26 26),Z557,Z557⟩,⟨(R u29 Z1502 29),Z5142,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z5966,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R Z6819 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z958 u20 20),Z4757,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1817 u103 103),Z5426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6218,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z293,Z3970,(R (R Z7786 u64 64) u116 116),Z293⟩,⟨Z1190,Z4910,Z1190,Z1190⟩,⟨Z2043,Z5546,Z2043,Z2043⟩,⟨(R u124 Z2987 124),Z6390,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z466,Z4208,Z466,Z466⟩,⟨Z1411,Z5036,Z1411,Z1411⟩,⟨Z2241,Z5693,Z2241,Z2241⟩,⟨(R u120 Z3299 120),Z6572,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4471,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1557 29),Z5211,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2472 108),Z6038,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3503,(R (R Z6886 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R (R Z6935 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u108 Z600 108),Z4487,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1568 29),Z5217,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6048,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z159,Z3758,(R (R (R Z7426 u16 16) u80 80) u88 88),Z159⟩,⟨(R u84 Z969 84),Z4769,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1824,(R Z5434 u26 26),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6238,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z3990,Z298,Z298⟩,⟨(R Z1197 u88 88),Z4920,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2068 120),Z5558,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3011,Z6408,Z3011,Z3011⟩⟩,⟨⟨Z486,(R (R Z4224 u39 39) u103 103),Z486,Z486⟩,⟨Z1440,Z5059,Z1440,Z1440⟩,⟨(R u108 Z2275 108),Z5712,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u120 Z3310 120),Z6586,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7073 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4563,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5239 u26 26) u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6088,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3797,(R (R Z7449 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4808,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨(R u108 Z1859 108),Z5464,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2763 120),Z6284,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,⟨(R u93 Z1293 93),Z4957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R Z5597 u26 26),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R Z6448 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z509,Z4333,Z509,Z509⟩,⟨(R u84 Z1456 84),Z5101,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z6658 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R (R Z4629 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z250,Z3847,(R (R (R Z7475 u16 16) u80 80) u116 116),Z250⟩,⟨Z1108,Z4838,Z1108,Z1108⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨(R Z2839 u103 103),(R (R Z6314 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z369,Z4104,Z369,Z369⟩,⟨Z1356,(R Z4981 u26 26),Z1356,Z1356⟩,⟨(R u108 Z2176 108),(R (R (R Z5625 u26 26) u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6488 u88 88),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z542,Z4386,Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z5122 u26 26),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z5810,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3427,Z6769,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R (R Z7401 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z922 84),Z4737,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,(R (R Z5291 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6178,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3877,(R (R Z7646 u88 88) u116 116),Z282⟩,⟨Z1152,Z4875,Z1152,Z1152⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z6354 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4160 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,Z5007,Z1382,Z1382⟩,⟨(R u108 Z2220 108),(R (R Z5664 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6548 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R (R (R Z4437 u26 26) u39 39) u103 103),Z562,Z562⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5159,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2424 109),(R Z5982 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,Z6840,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R (R (R Z6940 u16 16) u80 80) u116 116),(R u1 Z16 1)⟩,⟨(R Z612 u80 80),Z4512,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),Z5224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6058,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3762,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z165 u20 20)⟩,⟨Z979,Z4773,Z979,Z979⟩,⟨Z1831,(R Z5442 u26 26),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6248 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z3994,Z305,Z305⟩,⟨Z1203,Z4925,Z1203,Z1203⟩,⟨(R u120 Z2072 120),(R (R Z5565 u39 39) u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨Z495,Z4236,Z495,Z495⟩,⟨(R u84 Z1444 84),Z5064,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5720,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3320,Z6594,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7082,(R u1 Z36 1)⟩,⟨(R Z721 u80 80),(R (R Z4591 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5246 u26 26),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6096,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3810,(R (R Z7453 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u93 Z1070 93),Z4815,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z5468,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2776 120),(R (R Z6296 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4065,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1336,Z4965,Z1336,Z1336⟩,⟨Z2136,(R Z5602 u26 26),Z2136,Z2136⟩,⟨Z3038,(R Z6458 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z513,(R (R Z4338 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1468 29),Z5105,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R Z6668 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z7299 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4648 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,Z5268,Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6140,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z3853,(R (R Z7484 u16 16) u80 80),Z261⟩,⟨Z1119,Z4842,Z1119,Z1119⟩,⟨(R Z1946 u46 46),(R Z5511 u26 26),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2880 120),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,⟨Z1360,(R Z4986 u26 26),Z1360,Z1360⟩,⟨Z2182,(R Z5632 u26 26),Z2182,Z2182⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6500,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z546,Z4396,Z546,Z546⟩,⟨(R u93 Z1493 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R (R Z5823 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3434,(R (R Z6782 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R Z7409 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z926,(R (R Z4743 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z5418 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6196,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z3881,(R Z7735 u116 116),Z286⟩,⟨Z1161,(R (R Z4882 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1972,Z5535,Z1972,Z1972⟩,⟨(R u62 Z2952 62),Z6366,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨(R u108 Z2225 108),Z5674,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3260,Z6556,Z3260,Z3260⟩⟩,⟨⟨Z567,(R Z4448 u26 26),Z567,Z567⟩,⟨(R u93 Z1531 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6010,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3491,(R Z6850 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4523 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z5228,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2503 49),Z6066,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3767,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u84 Z173 84)⟩,⟨(R u84 Z1018 84),Z4783,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,Z5448,Z1845,Z1845⟩,⟨Z2731,Z6258,Z2731,Z2731⟩⟩,⟨⟨Z321,Z4005,Z321,Z321⟩,⟨(R (R Z1224 u20 20) u56 56),Z4931,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2078 u103 103),Z5572,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z3023 u60 60),(R Z6428 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z499,Z4314,Z499,Z499⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5088,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5727 u39 39) u103 103),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3327,(R Z6608 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R (R Z7173 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z4602,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1659,(R (R Z5250 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3821,(R (R Z7459 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u93 Z1083 93),Z4819,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5480,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2805,Z2805⟩⟩,⟨⟨Z354,Z4075,Z354,Z354⟩,⟨Z1345,Z4970,Z1345,Z1345⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R (R Z5609 u26 26) u39 39) u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3044,(R (R Z6470 u88 88) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z522,Z4351,Z522,Z522⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z6692,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7311,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4671,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5277 u39 39) u103 103),Z1749,Z1749⟩,⟨(R Z2574 u116 116),Z6156,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z265,Z3857,Z7512,Z265⟩,⟨(R Z1143 u88 88),(R (R Z4851 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1951,(R Z5515 u26 26),Z1951,Z1951⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6334 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4134,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨Z2205,(R Z5642 u26 26),Z2205,Z2205⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6518,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z554,(R Z4424 u26 26),Z554,Z554⟩,⟨(R u93 Z1497 93),Z5139,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5954,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R (R Z7414 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z936,Z4754,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6210 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3886,(R Z7757 u116 116),Z290⟩,⟨Z1170,Z4907,Z1170,Z1170⟩,⟨Z1976,(R (R Z5543 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u124 Z2976 124),Z6384,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,(R Z4203 u26 26),Z459,Z459⟩,⟨Z1408,(R (R Z5030 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2232,(R (R Z5681 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u124 Z3296 124),(R Z6566 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4467 u26 26),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2466 108),Z6032,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3498,(R Z6862 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7068 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z671,Z4552,Z671,Z671⟩,⟨Z1606,(R Z5235 u26 26),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6078 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3774,(R (R Z7444 u16 16) u80 80),Z178⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4802,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z1851,Z5457,Z1851,Z1851⟩,⟨(R u62 Z2751 62),(R Z6272 u116 116),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z331,(R (R Z4020 u39 39) u103 103),Z331,Z331⟩,⟨(R u93 Z1281 93),(R Z4953 u26 26),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2095 45),(R Z5589 u26 26),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3029 124),Z6438,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z505,Z4325,Z505,Z505⟩,⟨(R u124 Z1452 124),Z5093,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),Z5737,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R Z7194 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z768,(R (R Z4623 u39 39) u103 103),Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5257,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R (R Z7465 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1098,(R Z4827 u26 26),Z1098,Z1098⟩,⟨Z1930,(R (R Z5487 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u120 Z2818 120),(R (R Z6309 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,⟨Z1351,Z4974,Z1351,Z1351⟩,⟨(R u108 Z2166 108),(R Z5618 u26 26),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3082 124),(R Z6478 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z533,(R Z4372 u26 26),Z533,Z533⟩,⟨(R u93 Z1485 93),(R Z5116 u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5796,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R (R Z6733 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R Z7371 u116 116),(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z4707,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1759,Z5284,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6170,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z3873,(R Z7525 u116 116),Z275⟩,⟨(R Z1147 u88 88),Z4859,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z5523,Z1962,Z1962⟩,⟨(R u49 Z2902 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4148,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1375,Z5003,Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z5656,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6536,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z558,(R Z4432 u26 26),Z558,Z558⟩,⟨(R u29 Z1503 29),Z5143,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R Z6820 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R Z959 u20 20),Z4758,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨(R (R Z2651 u20 20) u56 56),Z6220,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z294,Z3976,(R Z7806 u116 116),Z294⟩,⟨Z1191,Z4912,Z1191,Z1191⟩,⟨Z2045,(R (R Z5551 u39 39) u103 103),Z2045,Z2045⟩,⟨(R u124 Z2988 124),Z6392,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z470,Z4215,Z470,Z470⟩,⟨Z1412,Z5041,Z1412,Z1412⟩,⟨(R u108 Z2270 108),Z5697,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3300,(R Z6578 u116 116),Z3300,Z3300⟩⟩,⟨⟨Z593,Z4475,Z593,Z593⟩,⟨(R u29 Z1564 29),Z5213,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2473 108),Z6040,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3505,(R Z6895 u116 116),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3533,(R (R Z6936 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u108 Z606 108),Z4488,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1569 29),Z5221,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6050,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3759,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z970 84),Z4770,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1825,(R (R (R Z5435 u26 26) u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2687 49),Z6242,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z299,Z3991,Z299,Z299⟩,⟨(R Z1198 u88 88),Z4922,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2069,(R (R Z5559 u39 39) u103 103),Z2069,Z2069⟩,⟨Z3012,Z6410,Z3012,Z3012⟩⟩,⟨⟨Z488,Z4227,Z488,Z488⟩,⟨(R u84 Z1441 84),(R Z5060 u26 26),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5717 u39 39) u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3317,Z6588,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R (R Z7076 u16 16) u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4568,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5240 u26 26),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6090,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3799,(R (R Z7450 u16 16) u80 80),(R u84 Z184 84)⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨(R u108 Z1862 108),(R (R Z5465 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2764 120),Z6288,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z347,Z4051,Z347,Z347⟩,⟨(R u93 Z1299 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z5598 u26 26),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),(R Z6452 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z510,Z4334,Z510,Z510⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5102 u26 26),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2315 109),Z5754,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z6660 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7296 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z776,(R (R Z4631 u39 39) u103 103),Z776,Z776⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6134,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3849,(R (R (R Z7477 u16 16) u80 80) u116 116),Z255⟩,⟨Z1111,Z4839,Z1111,Z1111⟩,⟨Z1940,Z5502,Z1940,Z1940⟩,⟨(R u120 Z2868 120),(R (R Z6316 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z372,Z4117,Z372,Z372⟩,⟨Z1357,(R Z4982 u26 26),Z1357,Z1357⟩,⟨(R u108 Z2177 108),(R (R (R Z5626 u26 26) u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3091 124),Z6494,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z543,Z4388,Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z5126 u26 26),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3428,Z6771,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R (R Z7402 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z923 84),(R Z4738 u26 26),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6182,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3878,(R (R Z7654 u88 88) u116 116),Z283⟩,⟨Z1154,(R (R Z4876 u39 39) u103 103),Z1154,Z1154⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨(R u113 Z2934 113),(R Z6356 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z429,Z4167,Z429,Z429⟩,⟨Z1383,Z5011,Z1383,Z1383⟩,⟨(R u108 Z2222 108),Z5666,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6550,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z563,(R (R (R Z4438 u26 26) u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1527 93),Z5164,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),Z5990,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3467,(R Z6842 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R Z6941 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4516,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6060,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3763,(R (R Z7434 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z980,Z4774,Z980,Z980⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6252,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R Z3999 u26 26),Z308,Z308⟩,⟨Z1204,Z4926,Z1204,Z1204⟩,⟨(R u120 Z2073 120),Z5566,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3020 u60 60),Z6418,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z496,Z4251,Z496,Z496⟩,⟨Z1445,(R (R Z5065 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5724,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3321,Z6596,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7084,(R u1 Z37 1)⟩,⟨Z722,(R (R Z4592 u39 39) u103 103),Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),Z5247,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6102,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3811,(R (R (R Z7455 u16 16) u80 80) u116 116),Z189⟩,⟨(R u93 Z1076 93),Z4816,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),(R (R Z5473 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2785 u126 126),(R (R Z6298 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4071 u26 26),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1341,(R Z4966 u26 26),Z1341,Z1341⟩,⟨Z2146,(R Z5603 u26 26),Z2146,Z2146⟩,⟨Z3041,(R Z6460 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z515,(R (R Z4339 u39 39) u103 103),Z515,Z515⟩,⟨(R u29 Z1469 29),Z5106,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z6676,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R (R (R Z7301 u16 16) u80 80) u116 116),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R Z5269 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z6146 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z3854,(R (R Z7486 u16 16) u80 80),Z262⟩,⟨Z1138,Z4848,Z1138,Z1138⟩,⟨(R Z1948 u46 46),(R Z5512 u26 26),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z383,Z4124,Z383,Z383⟩,⟨Z1362,(R Z4990 u26 26),Z1362,Z1362⟩,⟨Z2187,(R Z5633 u26 26),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6509 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨(R u93 Z1494 93),Z5132,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3437,(R (R Z6783 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z927,Z4750,Z927,Z927⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6198,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z3882,(R Z7742 u116 116),Z287⟩,⟨Z1164,Z4888,Z1164,Z1164⟩,⟨Z1973,Z5536,Z1973,Z1973⟩,⟨(R u62 Z2963 62),Z6368,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5021 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2229,Z5675,Z2229,Z2229⟩,⟨Z3261,Z6558,Z3261,Z3261⟩⟩,⟨⟨Z568,(R Z4449 u26 26),Z568,Z568⟩,⟨(R u93 Z1532 93),Z5178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6014,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3493,(R Z6855 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z6951,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4524 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5229,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6068,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z174,Z3769,(R (R Z7440 u16 16) u80 80),Z174⟩,⟨(R u84 Z1023 84),Z4799,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u108 Z1846 108),Z5449,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2734,Z6260,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),Z4016,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R Z3024 u60 60),Z6430,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z502,(R Z4318 u26 26),Z502,Z502⟩,⟨(R u124 Z1449 124),(R Z5089 u26 26),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z5731 u39 39) u103 103),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3328,Z6610,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R (R Z7191 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z4603,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5251,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3822,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),Z4821,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),(R (R Z5481 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6305 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z356,Z4077,Z356,Z356⟩,⟨Z1347,(R (R Z4971 u39 39) u103 103),Z1347,Z1347⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5610 u26 26),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3051,(R (R Z6472 u88 88) u116 116),Z3051,Z3051⟩⟩,⟨⟨Z524,Z4352,Z524,Z524⟩,⟨(R u29 Z1477 29),Z5110,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3390,Z6694,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R Z7314 u116 116),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5278,Z1750,Z1750⟩,⟨Z2575,Z6158,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3861,Z7513,Z267⟩,⟨(R Z1144 u88 88),Z4852,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,(R Z5520 u26 26),Z1954,Z1954⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z6336 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4137 u26 26),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨Z2209,(R Z5646 u26 26),Z2209,Z2209⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6520,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,(R Z4427 u26 26),Z555,Z555⟩,⟨(R u93 Z1498 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R (R Z6791 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R (R Z7415 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z955,(R Z4755 u26 26),Z955,Z955⟩,⟨(R Z1814 u103 103),Z5424,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6214,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z3894,(R Z7770 u116 116),Z291⟩,⟨Z1172,(R Z4908 u26 26),Z1172,Z1172⟩,⟨Z2030,Z5544,Z2030,Z2030⟩,⟨Z2982,Z6386,Z2982,Z2982⟩⟩,⟨⟨Z460,Z4205,Z460,Z460⟩,⟨Z1409,(R (R Z5031 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2233,(R (R Z5682 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u124 Z3297 124),(R Z6568 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4468 u26 26),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1555 29),(R Z5209 u26 26),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2467 108),Z6034,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3500,(R Z6872 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4556,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5236 u26 26),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3793,(R (R Z7445 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4803,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨(R u108 Z1853 108),Z5458,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2752 62),Z6276,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,⟨(R u93 Z1286 93),Z4954,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z5590 u26 26) u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),Z6440,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z506,Z4328,Z506,Z506⟩,⟨(R u84 Z1453 84),(R (R Z5094 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2306 45),Z5738,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z6624,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R (R Z4624 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6122 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7466 u16 16) u80 80),Z244⟩,⟨Z1099,(R (R (R Z4830 u26 26) u39 39) u103 103),Z1099,Z1099⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨(R u120 Z2820 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z363,(R (R Z4091 u39 39) u103 103),Z363,Z363⟩,⟨Z1353,Z4978,Z1353,Z1353⟩,⟨Z2170,(R Z5619 u26 26),Z2170,Z2170⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z6482 u88 88),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z536,Z4373,Z536,Z536⟩,⟨(R u93 Z1486 93),(R Z5117 u26 26),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5801,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z6747 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4733,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1760,(R (R Z5285 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3874,(R Z7533 u116 116),Z276⟩,⟨Z1148,(R (R Z4860 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1963,(R (R Z5524 u39 39) u103 103),Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4155,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1376,(R (R Z5004 u39 39) u103 103),Z1376,Z1376⟩,⟨(R Z2213 u44 44),Z5657,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3211,Z6538,Z3211,Z3211⟩⟩,⟨⟨Z559,(R Z4433 u26 26),Z559,Z559⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5147,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R (R Z6823 u88 88) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),(R (R Z4760 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,(R Z5431 u26 26),Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),Z6228,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z295,Z3980,(R (R Z7807 u64 64) u116 116),Z295⟩,⟨Z1193,(R (R Z4913 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2048,Z5552,Z2048,Z2048⟩,⟨Z2992,Z6394,Z2992,Z2992⟩⟩,⟨⟨Z472,Z4219,Z472,Z472⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5701,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6580 u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z594,Z4476,Z594,Z594⟩,⟨(R u29 Z1565 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,(R (R Z6042 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3506,(R (R Z6902 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36746 ok36746)
